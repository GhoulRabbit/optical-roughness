import OpticalStability
import OpticalNumberWeights

/-! Optimality over physical inputs. The two constraints on a universal
constant are obtained from a one-photon pure state and from a sequence of
normalized number states in the same fixed mode space. -/

open MeasureTheory Filter
open scoped Topology

namespace OpticalRoughness

def admissibleRemainder (d : ℕ) (t C : ℝ) : Prop :=
  ∀ (F : Modes d → ℂ) (hF : Differentiable ℂ F)
    (hunit : (∫ x, ‖F x‖^2 ∂bargmannMeasure (Modes d)) = 1),
    C * (1-vacuumProbability (bargmannMeasure (Modes d)) (balancedOutput F hF.continuous hunit)) ≤
      physicalRoughnessSq F t - vacuumValue t d

private theorem number_prob_nonneg (n k : ℕ) : 0 ≤ numberProb n k := by
  unfold numberProb
  split
  · exact mul_nonneg (central_weight_nonneg _) (central_weight_nonneg _)
  · rfl

private theorem number_prob_unit {d : ℕ} (i : Fin d) (n : ℕ) : HasSum (numberProb n) 1 := by
  rw [← funext (physical_number_prob i n)]
  exact normalized_even_photons (numberState_entire i n) (numberState_unit i n)

private theorem one_photon_zero : numberProb 1 0 = 1/2 := by
  norm_num [numberProb, centralWeight, Nat.centralBinom_eq_two_mul_choose, Nat.choose]

theorem one_photon_excess {t : ℝ} (ht : 0 < t) {d : ℕ} (i : Fin d) :
    overlapRoughnessSq (numberProb 1) t d - vacuumValue t d = (1/2)*evenGap t d 0 := by
  rw [overlap_excess (number_prob_nonneg 1) (number_prob_unit i 1) ht d, tsum_eq_single 0]
  · norm_num [numberProb, centralWeight, Nat.centralBinom_eq_two_mul_choose, Nat.choose]
  · intro k hk
    simp [numberProb, show ¬ k+1 ≤ 1 by omega]

theorem number_state_excess_limit {t : ℝ} (ht : 0 < t) {d : ℕ} (i : Fin d) :
    Tendsto (fun n => overlapRoughnessSq (numberProb n) t d - vacuumValue t d) atTop
      (𝓝 (2/(1+t)^d - 1/(1+2*t)^d)) := by
  have h (s : ℝ) (hs : 0 < s) := escaping_overlap number_prob_nonneg (number_prob_unit i)
    number_prob_escape hs d
  have hu := (((tendsto_const_nhds (x := (1:ℝ))).sub ((h t ht).const_mul 2)).add (h (2*t) (by positivity))).sub_const
    (vacuumValue t d)
  have he : 1-vacuumValue t d = 2/(1+t)^d-1/(1+2*t)^d := by unfold vacuumValue; ring
  simpa only [overlapRoughnessSq, mul_zero, sub_zero, add_zero, he] using hu

/-- The optimal remainder coefficient of the original physical roughness
integral, with the relative vacuum probability given by an orthogonal projection. -/
theorem physical_optimal_remainder {t : ℝ} (ht : 0 < t) {d : ℕ} (hd : 0 < d) :
    0 < optimalGap t d ∧ IsGreatest {C | admissibleRemainder d t C} (optimalGap t d) := by
  let i : Fin d := ⟨0,hd⟩
  refine ⟨optimal_gap_pos ht d, ?_, ?_⟩
  · intro F hF hunit
    exact physical_stability_general ht d (modes_real_dimension d) hF hunit
  · intro C hC
    have hmodel (n : ℕ) :
        C*(1-numberProb n 0) ≤ overlapRoughnessSq (numberProb n) t d - vacuumValue t d := by
      have h := hC (numberState i n) (numberState_entire i n) (numberState_unit i n)
      rw [← pure_zero_photons (numberState_entire i n) (numberState_unit i n),
        pure_roughness_as_overlaps ht d (modes_real_dimension d) (numberState_entire i n) (numberState_unit i n),
        funext (physical_number_prob i n)] at h
      exact h
    apply le_min
    · have h := hmodel 1
      rw [one_photon_zero, one_photon_excess ht i] at h
      linarith
    · have hleft : Tendsto (fun n => C*(1-numberProb n 0)) atTop (𝓝 C) := by
        simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub (number_prob_escape 0)).const_mul C
      exact le_of_tendsto_of_tendsto' hleft (number_state_excess_limit ht i) hmodel

#print axioms one_photon_excess
#print axioms number_state_excess_limit
#print axioms physical_optimal_remainder

end OpticalRoughness
