import OpticalOverlaps
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic

/-! Removing positive Gaussian damping by monotone convergence. The even
number spectrum forces the undamped pure-state mass to be one without a
finite-energy hypothesis. -/

open MeasureTheory Filter
open scoped ENNReal Topology

namespace OpticalRoughness

noncomputable def dampingScale (n : ℕ) : ℝ := 1/((n : ℝ)+1)

theorem dampingScale_pos (n : ℕ) : 0 < dampingScale n := by unfold dampingScale; positivity

theorem diffusion_overlap_limit {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) (hs : HasSum p 1) (d : ℕ) :
    Tendsto (fun n => diffusionOverlap p (dampingScale n) d) atTop (𝓝 1) := by
  have h0 : Tendsto dampingScale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hd : Tendsto (fun n => decay (dampingScale n)) atTop (𝓝 1) := by
    have h := ((h0.sub (tendsto_const_nhds (x := (1 : ℝ)))).div
      (h0.add (tendsto_const_nhds (x := (1 : ℝ)))) (by norm_num)).pow 2
    simpa [decay] using h
  have hle (s : ℝ) (h : 0 < s) : decay s ≤ 1 := by
    unfold decay
    rw [div_pow, div_le_one (by positivity)]
    nlinarith
  have ht : Tendsto (fun n => ∑' k, p k * decay (dampingScale n)^k) atTop (𝓝 (∑' k, p k)) := by
    apply tendsto_tsum_of_dominated_convergence hs.summable
    · intro k
      simpa only [one_pow, mul_one] using (tendsto_const_nhds (x := p k)).mul (hd.pow k)
    · refine Eventually.of_forall fun n k => ?_
      have hn : 0 ≤ p k * decay (dampingScale n)^k :=
        mul_nonneg (hp k) (pow_nonneg (show 0 ≤ decay (dampingScale n) from sq_nonneg _) k)
      rw [Real.norm_of_nonneg hn]
      exact mul_le_of_le_one_right (hp k) (pow_le_one₀ (sq_nonneg _) (hle _ (dampingScale_pos n)))
  rw [hs.tsum_eq] at ht
  have hden := ((tendsto_const_nhds (x := (1 : ℝ))).add h0).pow d
  simpa only [diffusionOverlap, add_zero, one_pow, div_one] using ht.div hden (by simp)

theorem normalized_integral_of_damped {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f r : X → ℝ) (hm : AEStronglyMeasurable f μ) (hp : ∀ x, 0 ≤ f x) (hr : ∀ x, 0 ≤ r x)
    (hi : ∀ n, Integrable (fun x => f x * Real.exp (-dampingScale n * r x)) μ)
    (hlim : Tendsto (fun n => ∫ x, f x * Real.exp (-dampingScale n * r x) ∂μ) atTop (𝓝 1)) :
    Integrable f μ ∧ (∫ x, f x ∂μ) = 1 := by
  let V (n : ℕ) (x : X) := f x * Real.exp (-dampingScale n * r x)
  have hv (n : ℕ) (x : X) : 0 ≤ V n x := mul_nonneg (hp x) (Real.exp_pos _).le
  have h0 : Tendsto dampingScale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hpoint (x : X) : Tendsto (fun n => V n x) atTop (𝓝 (f x)) := by
    have h := (tendsto_const_nhds (x := f x)).mul
      (Real.continuous_exp.continuousAt.tendsto.comp (h0.neg.mul_const (r x)))
    simpa [V] using h
  have hmV (x : X) : Monotone (fun n => V n x) := by
    intro i j hij
    have hij' : dampingScale j ≤ dampingScale i := by
      unfold dampingScale
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hij') (hr x))) (hp x)
  have hnon (n : ℕ) : ENNReal.ofReal (∫ x, V n x ∂μ) = ∫⁻ x, ENNReal.ofReal (V n x) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal (hi n) (Eventually.of_forall (hv n))
  have hl := lintegral_tendsto_of_tendsto_of_monotone (μ := μ)
    (fun n => (hi n).aemeasurable.ennreal_ofReal)
    (Eventually.of_forall fun x i j hij => ENNReal.ofReal_le_ofReal (hmV x hij))
    (Eventually.of_forall fun x => (ENNReal.continuous_ofReal.tendsto _).comp (hpoint x))
  have hl' : Tendsto (fun n => ENNReal.ofReal (∫ x, V n x ∂μ)) atTop (𝓝 (∫⁻ x, ENNReal.ofReal (f x) ∂μ)) := by
    simpa only [hnon] using hl
  have hOne : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) = 1 := by
    simpa only [ENNReal.ofReal_one] using tendsto_nhds_unique hl' ((ENNReal.continuous_ofReal.tendsto _).comp hlim)
  have hiF : Integrable f μ := ⟨hm,(hasFiniteIntegral_iff_ofReal (Eventually.of_forall hp)).2 (hOne ▸ ENNReal.one_lt_top)⟩
  refine ⟨hiF, ?_⟩
  have he := (ofReal_integral_eq_lintegral_ofReal hiF (Eventually.of_forall hp)).trans hOne
  simpa only [ENNReal.toReal_ofReal (integral_nonneg hp), ENNReal.toReal_one] using congrArg ENNReal.toReal he

#print axioms normalized_integral_of_damped
#print axioms diffusion_overlap_limit

end OpticalRoughness
