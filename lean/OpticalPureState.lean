import OpticalVacuum
import OpticalGaussian
import Mathlib.MeasureTheory.Integral.Prod

/-! The vacuum criterion applied to the actual balanced transformation of a
single normalized pure Bargmann input. Input normalization alone supplies the
two-port L² bound and the unit norm of the output. -/

open MeasureTheory Filter

namespace OpticalRoughness

theorem squared_norm_toLp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖^2 = ∫ x, ‖f x‖^2 ∂μ := by
  calc
    _ = @inner ℝ _ _ (hf.toLp f) (hf.toLp f) := (real_inner_self_eq_norm_sq _).symm
    _ = ∫ x, @inner ℝ ℂ _ (hf.toLp f x) (hf.toLp f x) ∂μ := rfl
    _ = _ := integral_congr_ae (hf.coeFn_toLp.mono fun x hx => by
      change @inner ℝ ℂ _ (hf.toLp f x) (hf.toLp f x) = ‖f x‖^2
      rw [hx, real_inner_self_eq_norm_sq])

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The two identical pure inputs remain normalized after the physical balanced
beam splitter; no assumption on mean energy or photon support is used. -/
theorem normalized_split_pair {F : E → ℂ} (hF : Continuous F)
    (hunit : (∫ x, ‖F x‖^2 ∂bargmannMeasure E) = 1) :
    ∃ h : MemLp (splitPair (beamScale : ℂ) F) 2 ((bargmannMeasure E).prod (bargmannMeasure E)),
      ‖h.toLp (splitPair (beamScale : ℂ) F)‖ = 1 := by
  let μ := bargmannMeasure E
  let Q (z : E × E) := F z.1 * F z.2
  have hQ : Continuous Q := (hF.comp continuous_fst).mul (hF.comp continuous_snd)
  have hfInt : Integrable (fun x => ‖F x‖^2) μ :=
    Integrable.of_integral_ne_zero (hunit.trans_ne one_ne_zero)
  have hQm : MemLp Q 2 (μ.prod μ) := by
    apply (memLp_two_iff_integrable_sq_norm hQ.aestronglyMeasurable).2
    simpa only [Q, norm_mul, mul_pow] using hfInt.mul_prod hfInt
  have hQnorm : ‖hQm.toLp Q‖ = 1 := by
    have hprod := integral_prod_mul (μ := μ) (ν := μ) (fun x : E => ‖F x‖^2) (fun x : E => ‖F x‖^2)
    have hu : (∫ x, ‖F x‖^2 ∂μ) = 1 := hunit
    rw [hu, mul_one] at hprod
    have h : ‖hQm.toLp Q‖^2 = 1 := (squared_norm_toLp hQm).trans
      (by simpa only [Q, norm_mul, mul_pow] using hprod)
    nlinarith [norm_nonneg (hQm.toLp Q)]
  have hform : splitPair (beamScale : ℂ) F = Q ∘ balancedLinear E := by
    have sm (x : E) : (beamScale : ℂ) • x = beamScale • x :=
      IsScalarTower.algebraMap_smul ℂ beamScale x
    funext z
    change F ((beamScale : ℂ) • z.1 + (beamScale : ℂ) • z.2) *
        F ((beamScale : ℂ) • z.1 - (beamScale : ℂ) • z.2) =
      F (beamScale • (z.1 + z.2)) * F (beamScale • (z.1-z.2))
    simp only [sm, smul_add, smul_sub]
  rw [hform]
  have hT := balanced_gaussian_preserving E
  refine ⟨hQm.comp_measurePreserving hT, ?_⟩
  rw [← Lp.toLp_compMeasurePreserving hQm hT, Lp.norm_compMeasurePreserving _ hT, hQnorm]

noncomputable def balancedOutput (F : E → ℂ) (hF : Continuous F)
    (hunit : (∫ x, ‖F x‖^2 ∂bargmannMeasure E) = 1) :
    Lp ℂ 2 ((bargmannMeasure E).prod (bargmannMeasure E)) :=
  (normalized_split_pair hF hunit).choose.toLp (splitPair (beamScale : ℂ) F)

/-- Equality criterion with only hypotheses on the input: a normalized pure
Bargmann function has relative-vacuum probability one exactly for coherent
inputs, including arbitrary finite multimode inputs. -/
theorem pure_vacuum_iff_coherent {F : E → ℂ} (hF : Differentiable ℂ F)
    (hunit : (∫ x, ‖F x‖^2 ∂bargmannMeasure E) = 1) :
    vacuumProbability (bargmannMeasure E) (balancedOutput F hF.continuous hunit) = 1 ↔
      ∃ L : E →L[ℂ] ℂ, F 0 ≠ 0 ∧ ∀ z, F z = F 0 * Complex.exp (L z) := by
  have hnon : ∃ z, F z ≠ 0 := by
    by_contra! hz
    simp [hz] at hunit
  have hc : (beamScale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr beamScale_pos.ne'
  exact split_vacuum_iff_exponential (bargmannMeasure E) hc hF hnon
    (normalized_split_pair hF.continuous hunit).choose (normalized_split_pair hF.continuous hunit).choose_spec

#print axioms normalized_split_pair
#print axioms pure_vacuum_iff_coherent

end OpticalRoughness
