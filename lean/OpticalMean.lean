import OpticalWeyl
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod

/-! Rotation invariance of the normalized complex Gaussian and its mean-value
property for integrable entire functions in finite dimension. -/

open MeasureTheory Set Filter Metric
open scoped ENNReal InnerProductSpace

namespace OpticalRoughness

theorem phase_circle_mean (f : ℂ → ℂ) (hf : Differentiable ℂ f) :
    (∫ θ : ℝ in (0)..2 * Real.pi, f (circleMap 0 1 θ)) =
      ((2 * Real.pi : ℝ) : ℂ) * f 0 := by
  have h := hf.differentiableOn.circleIntegral_sub_inv_smul
    (c := (0 : ℂ)) (mem_ball_self (by norm_num : (0 : ℝ) < 1))
  rw [circleIntegral] at h
  simp only [deriv_circleMap, sub_zero, smul_eq_mul] at h
  have hp (θ : ℝ) : circleMap 0 1 θ * Complex.I * ((circleMap 0 1 θ)⁻¹ * f (circleMap 0 1 θ)) =
      Complex.I * f (circleMap 0 1 θ) := by
    have hn : circleMap 0 1 θ ≠ 0 := circleMap_ne_center (by norm_num)
    field_simp
    ring
  simp_rw [hp] at h
  rw [intervalIntegral.integral_const_mul] at h
  apply mul_left_cancel₀ Complex.I_ne_zero
  calc
    _ = _ := h
    _ = _ := by push_cast; ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [InnerProductSpace ℂ E]
  [IsScalarTower ℝ ℂ E]

noncomputable def phaseRotation (θ : ℝ) : E ≃ₗᵢ[ℝ] E where
  toFun x := circleMap 0 1 θ • x
  invFun x := (circleMap 0 1 θ)⁻¹ • x
  map_add' _ _ := smul_add _ _ _
  map_smul' r x := smul_comm _ r x
  left_inv x := inv_smul_smul₀ (circleMap_ne_center (by norm_num)) x
  right_inv x := smul_inv_smul₀ (circleMap_ne_center (by norm_num)) x
  norm_map' x := by
    change ‖circleMap 0 1 θ • x‖ = ‖x‖
    simp only [norm_smul, norm_circleMap_zero, abs_one, one_mul]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem isometry_gaussian_preserving (e : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving e (bargmannMeasure E) (bargmannMeasure E) := by
  let W (x : E) := ENNReal.ofReal (bargmannDensity E x)
  have hW : Measurable W := by unfold W bargmannDensity; fun_prop
  have hWe (x : E) : W (e x) = W x := by simp [W, bargmannDensity, e.norm_map]
  have hm := e.measurePreserving
  refine ⟨hm.measurable, ?_⟩
  ext s hs
  change (Measure.map e (volume.withDensity W)) s = (volume.withDensity W) s
  rw [Measure.map_apply hm.measurable hs, withDensity_apply _ (hm.measurable hs),
    withDensity_apply _ hs, ← lintegral_indicator (hm.measurable hs), ← lintegral_indicator hs]
  calc
    _ = ∫⁻ x, s.indicator W (e x) := by
      apply lintegral_congr
      intro x
      by_cases hx : e x ∈ s
      · simpa [hx, Set.mem_preimage] using (hWe x).symm
      · change (e ⁻¹' s).indicator W x = s.indicator W (e x)
        rw [Set.indicator_of_not_mem (show x ∉ e ⁻¹' s from hx), Set.indicator_of_not_mem hx]
    _ = _ := by rw [← lintegral_map (hW.indicator hs) hm.measurable, hm.map_eq]

theorem gaussian_mean_entire (F : E → ℂ) (hF : Differentiable ℂ F)
    (hI : Integrable F (bargmannMeasure E)) : (∫ x, F x ∂bargmannMeasure E) = F 0 := by
  let μ := bargmannMeasure E
  let T := 2 * Real.pi
  let ν : Measure ℝ := volume.restrict (Ioc 0 T)
  have hT : 0 < T := Real.two_pi_pos
  letI : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
  let g (θ : ℝ) (x : E) := F (circleMap 0 1 θ • x)
  have he (θ : ℝ) := isometry_gaussian_preserving (phaseRotation (E := E) θ)
  have hgc : Continuous (Function.uncurry g) := by
    change Continuous (fun p : ℝ × E => F (circleMap 0 1 p.1 • p.2))
    exact hF.continuous.comp (((continuous_circleMap _ _).comp continuous_fst).smul continuous_snd)
  have hin (θ : ℝ) : ∫ x, ‖g θ x‖ ∂μ = ∫ x, ‖F x‖ ∂μ :=
    (he θ).integral_comp (phaseRotation (E := E) θ).toHomeomorph.measurableEmbedding (fun x => ‖F x‖)
  have hgi : Integrable (Function.uncurry g) (ν.prod μ) := by
    apply (integrable_prod_iff hgc.aestronglyMeasurable).2
    constructor
    · exact Eventually.of_forall fun θ => ((he θ).integrable_comp hI.aestronglyMeasurable).2 hI
    · change Integrable (fun θ => ∫ x, ‖g θ x‖ ∂μ) ν
      simp_rw [hin]
      exact integrable_const _
  have havg (x : E) : (∫ θ, g θ x ∂ν) = (T : ℂ) * F 0 := by
    have hd : Differentiable ℂ (fun z : ℂ => F (z • x)) :=
      hF.comp (differentiable_id.smul_const x)
    have hc := phase_circle_mean _ hd
    rw [intervalIntegral.integral_of_le hT.le] at hc
    simpa only [zero_smul] using hc
  have hc (b : ℂ) : (∫ _ : ℝ, b ∂ν) = (T : ℂ) * b := by
    change (∫ _ in Ioc 0 T, b) = _
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hT.le, sub_zero, Complex.real_smul]
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hT.ne')
  calc
    _ = ∫ _ : ℝ, (∫ x, F x ∂μ) ∂ν := (hc _).symm
    _ = ∫ θ, ∫ x, g θ x ∂μ ∂ν := by
      apply integral_congr_ae
      filter_upwards with θ
      exact ((he θ).integral_comp (phaseRotation (E := E) θ).toHomeomorph.measurableEmbedding F).symm
    _ = ∫ x, ∫ θ, g θ x ∂ν ∂μ := integral_integral_swap hgi
    _ = _ := by simp only [havg, integral_const]; simp [μ]

#print axioms gaussian_mean_entire

end OpticalRoughness
