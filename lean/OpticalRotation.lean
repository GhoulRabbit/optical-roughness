import OpticalAngular

/-! Averaging over all phases of the difference coordinate preserves the
expectation of an integrable two-port observable. -/

open MeasureTheory Filter

namespace OpticalRoughness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [InnerProductSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

noncomputable def relativeRotation (θ : ℝ) (p : E × E) : E × E :=
  (p.1,circleMap 0 1 θ • p.2)

private noncomputable def relativeEquiv (θ : ℝ) : (E × E) ≃ᵐ (E × E) :=
  (MeasurableEquiv.refl E).prodCongr (phaseRotation (E := E) θ).toHomeomorph.toMeasurableEquiv

theorem relative_rotation_preserving (θ : ℝ) :
    MeasurePreserving (relativeRotation (E := E) θ) ((bargmannMeasure E).prod (bargmannMeasure E))
      ((bargmannMeasure E).prod (bargmannMeasure E)) :=
  (MeasurePreserving.id (bargmannMeasure E)).prod (isometry_gaussian_preserving (phaseRotation (E := E) θ))

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

theorem relative_rotation_average {J : E × E → Y} (hc : Continuous J)
    (hi : Integrable J ((bargmannMeasure E).prod (bargmannMeasure E))) :
    Integrable (fun p => ∫ θ, J (relativeRotation θ p) ∂angleMeasure)
      ((bargmannMeasure E).prod (bargmannMeasure E)) ∧
    (∫ p, (∫ θ, J (relativeRotation θ p) ∂angleMeasure) ∂(bargmannMeasure E).prod (bargmannMeasure E)) =
      ∫ p, J p ∂(bargmannMeasure E).prod (bargmannMeasure E) := by
  let μ := (bargmannMeasure E).prod (bargmannMeasure E)
  let f (θ : ℝ) (p : E × E) := J (relativeRotation θ p)
  have hm (θ : ℝ) := relative_rotation_preserving (E := E) θ
  have he (θ : ℝ) : MeasurableEmbedding (relativeRotation (E := E) θ) :=
    (relativeEquiv (E := E) θ).measurableEmbedding
  have hr : Continuous (fun a : ℝ × (E × E) => relativeRotation a.1 a.2) :=
    (continuous_fst.comp continuous_snd).prodMk
      (((continuous_circleMap 0 1).comp continuous_fst).smul (continuous_snd.comp continuous_snd))
  have hf : Continuous (Function.uncurry f) := hc.comp hr
  have hnorm (θ : ℝ) : (∫ p, ‖f θ p‖ ∂μ) = ∫ p, ‖J p‖ ∂μ :=
    (hm θ).integral_comp (he θ) (fun p => ‖J p‖)
  have hI : Integrable (Function.uncurry f) (angleMeasure.prod μ) := by
    apply (integrable_prod_iff hf.aestronglyMeasurable).2
    constructor
    · exact Eventually.of_forall fun θ => ((hm θ).integrable_comp hi.aestronglyMeasurable).2 hi
    · change Integrable (fun θ => ∫ p, ‖f θ p‖ ∂μ) angleMeasure
      simp_rw [hnorm]
      exact integrable_const _
  refine ⟨hI.integral_prod_right, ?_⟩
  have hcst (θ : ℝ) : (∫ p, f θ p ∂μ) = ∫ p, J p ∂μ := (hm θ).integral_comp (he θ) J
  calc
    _ = ∫ θ, ∫ p, f θ p ∂μ ∂angleMeasure := (integral_integral_swap hI).symm
    _ = _ := by simp [hcst, μ]

#print axioms relative_rotation_average

end OpticalRoughness
