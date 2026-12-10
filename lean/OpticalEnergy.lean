import OpticalWeak

/-! Pointwise and absolute integral estimates for the physical characteristic
function and its Gaussian-damped squared modulus. -/

open MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate

namespace OpticalRoughness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

noncomputable def characteristicEnergy (F : E → ℂ) (z : E) : ℝ :=
  (gaussianMass E)⁻¹ * ‖weylCharacteristic F z‖^2

theorem characteristic_measurable {F : E → ℂ} (hF : Continuous F) : StronglyMeasurable (weylCharacteristic F) := by
  have hc : Continuous (fun p : E × E => conj (F p.2) * weylDisplace p.1 F p.2) := by
    apply (Complex.continuous_conj.comp (hF.comp continuous_snd)).mul
    unfold weylDisplace weylFactor
    fun_prop
  exact hc.stronglyMeasurable.integral_prod_right' (ν := bargmannMeasure E)

theorem characteristic_uniform_bound {F : E → ℂ} (hunit : (∫ x, ‖F x‖^2 ∂bargmannMeasure E) = 1) (z : E) :
    ‖weylCharacteristic F z‖ ≤ 2 := by
  let μ := bargmannMeasure E
  let D := weylDisplace z F
  have hF : Integrable (fun x => ‖F x‖^2) μ := Integrable.of_integral_ne_zero (hunit.trans_ne one_ne_zero)
  have hm : (∫ x, ‖D x‖^2 ∂μ) = 1 := (weyl_norm_sq_integral z F).trans hunit
  have hD : Integrable (fun x => ‖D x‖^2) μ := Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero)
  have hB (x : E) : ‖conj (F x) * D x‖ ≤ ‖F x‖^2 + ‖D x‖^2 := by
    rw [norm_mul, RCLike.norm_conj]
    nlinarith [sq_nonneg (‖F x‖-‖D x‖), sq_nonneg ‖F x‖, sq_nonneg ‖D x‖]
  let J (x : E) := conj (F x) * D x
  have h₁ := norm_integral_le_integral_norm (μ := μ) J
  have hn : 0 ≤ᵐ[μ] (fun x => ‖J x‖) := Eventually.of_forall fun x => norm_nonneg (J x)
  have h₂ := integral_mono_of_nonneg hn (hF.add hD) (Eventually.of_forall hB)
  have h₃ : (∫ x, ‖F x‖^2 + ‖D x‖^2 ∂μ) = 2 := calc
    _ = (∫ x, ‖F x‖^2 ∂μ) + ∫ x, ‖D x‖^2 ∂μ := integral_add hF hD
    _ = 2 := by rw [hm, show (∫ x, ‖F x‖^2 ∂μ) = 1 from hunit]; norm_num
  exact h₁.trans (h₂.trans_eq h₃)

theorem energy_damped_integrable {F : E → ℂ} (hF : Continuous F)
    (hunit : (∫ x, ‖F x‖^2 ∂bargmannMeasure E) = 1) {s : ℝ} (hs : 0 < s) :
    Integrable (fun z => characteristicEnergy F z * Real.exp (-s*‖z‖^2)) := by
  let W := diffusionWeight E s
  have hW (z : E) : 0 ≤ W z := by unfold W diffusionWeight gaussianMass; positivity
  have he (z : E) : characteristicEnergy F z * Real.exp (-s*‖z‖^2) = W z * ‖weylCharacteristic F z‖^2 := by
    unfold characteristicEnergy W diffusionWeight
    ring
  have hc : Continuous W := by unfold W diffusionWeight; fun_prop
  simp_rw [he]
  refine ((diffusionWeight_integrable (E := E) hs).mul_const 4).mono'
    (hc.aestronglyMeasurable.mul ((characteristic_measurable hF).norm.pow 2).aestronglyMeasurable) ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (mul_nonneg (hW z) (sq_nonneg _))]
  have h := pow_le_pow_left₀ (norm_nonneg _) (characteristic_uniform_bound hunit z) 2
  exact mul_le_mul_of_nonneg_left (by norm_num at h; exact h) (hW z)

theorem damped_energy_eq_diffusion (F : E → ℂ) (s : ℝ) :
    (∫ z, characteristicEnergy F z * Real.exp (-s*‖z‖^2)) = physicalDiffusion F s := by
  unfold physicalDiffusion characteristicEnergy diffusionWeight
  apply integral_congr_ae
  filter_upwards with z
  ring

#print axioms energy_damped_integrable

end OpticalRoughness
