import OpticalPhysicalMinimum
import OpticalSharpSpectrum

/-! The quantitative estimate for every diffusion scale, and strictness for
every noncoherent input at t = 1. -/

open MeasureTheory Filter

namespace OpticalRoughness

noncomputable def optimalGap (t : ℝ) (d : ℕ) : ℝ :=
  min (evenGap t d 0) (2/(1+t)^d - 1/(1+2*t)^d)

theorem optimal_gap_pos {t : ℝ} (ht : 0 < t) (d : ℕ) : 0 < optimalGap t d := by
  apply lt_min (spectral_gap_pos ht d 0)
  have h : (1+t)^d ≤ (1+2*t)^d := pow_le_pow_left₀ (by positivity) (by linarith) d
  have hA := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1) (by positivity : 0 < (1+t)^d) h
  exact sub_pos.mpr (hA.trans_lt ((div_lt_div_iff_of_pos_right (by positivity)).2 (by norm_num)))

private theorem tail_mass {p : ℕ → ℝ} (hs : HasSum p 1) : (∑' k, p (k+1)) = 1 - p 0 := by
  have hh := hs.summable.tsum_eq_zero_add.symm.trans hs.tsum_eq
  linarith

theorem sharp_overlap_bound {t : ℝ} (ht : 0 < t) (d : ℕ) {p : ℕ → ℝ}
    (hp : ∀ k, 0 ≤ p k) (hs : HasSum p 1) :
    optimalGap t d * (1-p 0) ≤ overlapRoughnessSq p t d - vacuumValue t d := by
  have hle (k : ℕ) : optimalGap t d ≤ evenGap t d k := (sharp_even_spectrum ht d).1 (Set.mem_range_self k)
  have ht' : Summable (fun k => p (k+1)) := (summable_nat_add_iff 1).2 hs.summable
  rw [overlap_excess hp hs ht d, ← tail_mass hs, mul_comm, ← ht'.tsum_mul_right]
  exact (ht'.mul_right _).tsum_le_tsum (fun k => mul_le_mul_of_nonneg_left (hle k) (hp _))
    (weighted_even_gap_summable hp hs.summable ht d)

private theorem unit_strict_levels (d k : ℕ) :
    2/(1+1 : ℝ)^d - 1/(1+2*1 : ℝ)^d < evenGap 1 d k := by
  norm_num [evenGap, decay, pow_succ]
  rw [← one_div]
  exact (div_lt_div_iff_of_pos_right (by positivity)).2 (sub_lt_self _ (by positivity))

theorem unit_scale_strict {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) (hs : HasSum p 1)
    (hn : p 0 < 1) (d : ℕ) :
    optimalGap 1 d * (1-p 0) < overlapRoughnessSq p 1 d - vacuumValue 1 d := by
  have hk : ∃ k, 0 < p (k+1) := by
    by_contra! h
    have hz k : p (k+1) = 0 := le_antisymm (h k) (hp _)
    have := tail_mass hs
    simp [hz] at this
    linarith
  obtain ⟨j,hj⟩ := hk
  have hlt (k : ℕ) : optimalGap 1 d < evenGap 1 d k :=
    (min_le_right _ _).trans_lt (unit_strict_levels d k)
  have htail : Summable (fun k => p (k+1)) := (summable_nat_add_iff 1).2 hs.summable
  rw [overlap_excess hp hs (by norm_num) d, ← tail_mass hs, mul_comm, ← htail.tsum_mul_right]
  exact (htail.mul_right _).tsum_lt_tsum (fun k => mul_le_mul_of_nonneg_left (hlt k).le (hp _))
    (mul_lt_mul_of_pos_left (hlt j) hj) (weighted_even_gap_summable hp hs.summable (by norm_num) d)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [InnerProductSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem physical_stability_general {t : ℝ} (ht : 0 < t) (d : ℕ) (hdim : Module.finrank ℝ E = 2*d)
    {F : E → ℂ} (hF : Differentiable ℂ F) (hunit : (∫ x, ‖F x‖^2 ∂bargmannMeasure E) = 1) :
    optimalGap t d * (1 - vacuumProbability (bargmannMeasure E) (balancedOutput F hF.continuous hunit)) ≤
      physicalRoughnessSq F t - vacuumValue t d := by
  rw [← pure_zero_photons hF hunit, pure_roughness_as_overlaps ht d hdim hF hunit]
  exact sharp_overlap_bound ht d (fun _ => photon_weight_nonneg _ _) (normalized_even_photons hF hunit)

#print axioms optimal_gap_pos
#print axioms physical_stability_general
#print axioms unit_scale_strict

end OpticalRoughness
