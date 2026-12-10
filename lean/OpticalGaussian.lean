import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-! The balanced beam splitter preserves Lebesgue measure on the two ports and
the product of the normalized Bargmann Gaussian measures, in every finite
dimension.  Its Jacobian has absolute determinant one by involutivity. -/

open MeasureTheory MeasureTheory.Measure Filter Set
open scoped ENNReal

namespace OpticalRoughness

noncomputable def beamScale : ℝ := (Real.sqrt 2)⁻¹

theorem beamScale_pos : 0 < beamScale := by unfold beamScale; positivity

private theorem beamScale_sq : beamScale ^ 2 = 1/2 := by
  rw [beamScale, inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

section Linear

variable (E : Type*) [AddCommGroup E] [Module ℝ E]

noncomputable def balancedLinear : (E × E) →ₗ[ℝ] (E × E) :=
  let fst := LinearMap.fst ℝ E E
  let snd := LinearMap.snd ℝ E E
  (beamScale • (fst + snd)).prod (beamScale • (fst - snd))

theorem balanced_involutive : Function.Involutive (balancedLinear E) := by
  have hdouble (x : E) : beamScale • beamScale • (x+x) = x := by
    rw [smul_smul, ← pow_two, beamScale_sq, ← two_smul ℝ, smul_smul]
    norm_num
  rintro ⟨x,y⟩
  apply Prod.ext
  · change beamScale • (beamScale • (x+y) + beamScale • (x-y)) = x
    rw [← smul_add, show (x+y)+(x-y) = x+x by abel, hdouble]
  · change beamScale • (beamScale • (x+y) - beamScale • (x-y)) = y
    rw [← smul_sub, show (x+y)-(x-y) = y+y by abel, hdouble]

end Linear

section Gaussian

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem balanced_volume_preserving :
    MeasurePreserving (balancedLinear E) ((volume : Measure E).prod volume) (volume.prod volume) := by
  let T := balancedLinear E
  have hs : T.comp T = LinearMap.id := LinearMap.ext fun z => balanced_involutive E z
  have hd : T.det * T.det = 1 := by rw [← LinearMap.det_comp, hs, LinearMap.det_id]
  have hn : T.det ≠ 0 := by intro hz; simp [hz] at hd
  have habs : |T.det| = 1 := by
    have hh := congrArg abs hd
    rw [abs_mul, abs_one] at hh
    nlinarith [abs_nonneg T.det]
  refine ⟨T.continuous_of_finiteDimensional.measurable, ?_⟩
  change Measure.map T ((volume : Measure E).prod volume) = volume.prod volume
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar (volume.prod volume) (f := T) hn, abs_inv, habs]
  simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem balanced_norm_sum (z : E × E) :
    ‖(balancedLinear E z).1‖^2 + ‖(balancedLinear E z).2‖^2 = ‖z.1‖^2 + ‖z.2‖^2 := by
  change ‖beamScale • (z.1+z.2)‖^2 + ‖beamScale • (z.1-z.2)‖^2 = _
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos beamScale_pos, mul_pow, beamScale_sq]
  nlinarith [parallelogram_law_with_norm ℝ z.1 z.2]

noncomputable def gaussianMass : ℝ := Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem gaussianMass_pos : 0 < gaussianMass E := Real.rpow_pos_of_pos Real.pi_pos _

noncomputable def bargmannDensity (x : E) : ℝ :=
  (gaussianMass E)⁻¹ * Real.exp (-‖x‖^2)

noncomputable def bargmannMeasure : Measure E :=
  volume.withDensity (fun x : E => ENNReal.ofReal (bargmannDensity E x))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem density_pos (x : E) : 0 < bargmannDensity E x :=
  mul_pos (inv_pos.mpr (gaussianMass_pos E)) (Real.exp_pos _)

omit [FiniteDimensional ℝ E] in
private theorem density_measurable : Measurable (fun x : E => ENNReal.ofReal (bargmannDensity E x)) := by
  unfold bargmannDensity
  fun_prop

instance bargmann_probability : IsProbabilityMeasure (bargmannMeasure E) := by
  have hI : (∫ x : E, Real.exp (-‖x‖^2)) = gaussianMass E := by
    simpa [gaussianMass] using
      GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E) (by norm_num : (0 : ℝ) < 1)
  have hInt : Integrable (fun x : E => Real.exp (-‖x‖^2)) :=
    Integrable.of_integral_ne_zero (hI.trans_ne (gaussianMass_pos E).ne')
  have hd : Integrable (bargmannDensity E) := hInt.const_mul _
  have hD : (∫ x : E, bargmannDensity E x) = 1 := by
    change (∫ x : E, (gaussianMass E)⁻¹ * Real.exp (-‖x‖^2)) = 1
    rw [integral_const_mul, hI, inv_mul_cancel₀ (gaussianMass_pos E).ne']
  constructor
  rw [bargmannMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hd (Eventually.of_forall fun x => (density_pos E x).le), hD]
  simp

instance bargmann_full_support : (bargmannMeasure E).IsOpenPosMeasure := by
  have hac : (volume : Measure E) ≪ bargmannMeasure E :=
    withDensity_absolutelyContinuous' (density_measurable E).aemeasurable
      (Eventually.of_forall fun x => (ENNReal.ofReal_pos.mpr (density_pos E x)).ne')
  exact ⟨fun s hs hne hz => hs.measure_ne_zero volume hne (hac hz)⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem density_product_invariant (z : E × E) :
    bargmannDensity E (balancedLinear E z).1 * bargmannDensity E (balancedLinear E z).2 =
      bargmannDensity E z.1 * bargmannDensity E z.2 := by
  have h : Real.exp (-‖(balancedLinear E z).1‖^2) * Real.exp (-‖(balancedLinear E z).2‖^2) =
      Real.exp (-‖z.1‖^2) * Real.exp (-‖z.2‖^2) := by
    rw [← Real.exp_add, ← Real.exp_add, ← neg_add, ← neg_add, balanced_norm_sum]
  unfold bargmannDensity
  calc
    _ = (gaussianMass E)⁻¹ ^ 2 * (Real.exp (-‖(balancedLinear E z).1‖^2) *
      Real.exp (-‖(balancedLinear E z).2‖^2)) := by ring
    _ = _ := by rw [h]; ring

/-- Both ports together carry precisely the same Gaussian measure before and
after balanced splitting. -/
theorem balanced_gaussian_preserving :
    MeasurePreserving (balancedLinear E) ((bargmannMeasure E).prod (bargmannMeasure E))
      ((bargmannMeasure E).prod (bargmannMeasure E)) := by
  let T := balancedLinear E
  let weight (z : E × E) := ENNReal.ofReal (bargmannDensity E z.1) * ENNReal.ofReal (bargmannDensity E z.2)
  have hw : Measurable weight := ((density_measurable E).comp measurable_fst).mul
    ((density_measurable E).comp measurable_snd)
  have hinv (z : E × E) : weight (T z) = weight z := by
    change ENNReal.ofReal _ * ENNReal.ofReal _ = ENNReal.ofReal _ * ENNReal.ofReal _
    rw [← ENNReal.ofReal_mul (density_pos E _).le, ← ENNReal.ofReal_mul (density_pos E _).le,
      density_product_invariant]
  have hT := balanced_volume_preserving E
  have hprod : (bargmannMeasure E).prod (bargmannMeasure E) =
      (volume.prod volume).withDensity weight :=
    prod_withDensity (density_measurable E) (density_measurable E)
  rw [hprod]
  refine ⟨hT.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hT.measurable hs, withDensity_apply _ (hT.measurable hs), withDensity_apply _ hs,
    ← lintegral_indicator (hT.measurable hs), ← lintegral_indicator hs]
  calc
    _ = ∫⁻ x, s.indicator weight (T x) ∂volume.prod volume := by
      apply lintegral_congr
      intro x
      by_cases hx : T x ∈ s
      · simpa [Set.indicator_of_mem, hx, T, Set.mem_preimage] using (hinv x).symm
      · change (T ⁻¹' s).indicator weight x = s.indicator weight (T x)
        rw [Set.indicator_of_not_mem (show x ∉ T ⁻¹' s from hx), Set.indicator_of_not_mem hx]
    _ = _ := by rw [← lintegral_map (hw.indicator hs) hT.measurable, hT.map_eq]

end Gaussian

#print axioms balanced_gaussian_preserving

end OpticalRoughness
