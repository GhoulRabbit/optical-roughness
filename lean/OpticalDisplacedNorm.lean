import OpticalTwoCopy
import Mathlib.MeasureTheory.Integral.Prod

/-! Absolute integrability estimates for the weak Gaussian integral of the
relative-port displacement, including two-port states with infinite energy. -/

open MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate

namespace OpticalRoughness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem weyl_norm_sq_integral (z : E) (F : E → ℂ) :
    (∫ x, ‖weylDisplace z F x‖^2 ∂bargmannMeasure E) = ∫ x, ‖F x‖^2 ∂bargmannMeasure E := by
  have hp (H : E → ℂ) : bargmannPairing H H = ((∫ x, ‖H x‖^2 ∂bargmannMeasure E : ℝ) : ℂ) := by
    unfold bargmannPairing
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change conj (H x) * H x = ((‖H x‖^2 : ℝ) : ℂ)
      rw [Complex.conj_mul', Complex.ofReal_pow]
  apply Complex.ofReal_inj.mp
  rw [← hp, ← hp, weyl_pairing_preserved]

private theorem weyl_norm_sq_integrable (z : E) {F : E → ℂ} (hF : Continuous F)
    (hI : Integrable (fun x => ‖F x‖^2) (bargmannMeasure E)) :
    Integrable (fun x => ‖weylDisplace z F x‖^2) (bargmannMeasure E) := by
  by_cases hz : (∫ x, ‖F x‖^2 ∂bargmannMeasure E) = 0
  · have hae := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg ‖F x‖) hI).1 hz
    have h0 : (fun x => ‖F x‖^2) = (fun _ => (0:ℝ)) :=
      Measure.eq_of_ae_eq hae (hF.norm.pow 2) continuous_const
    have hF0 (x : E) : F x = 0 := norm_eq_zero.mp (pow_eq_zero (congrFun h0 x))
    simp [weylDisplace, hF0]
  · exact Integrable.of_integral_ne_zero ((weyl_norm_sq_integral z F).trans_ne hz)

noncomputable def differenceDisplace (z : E) (G : E × E → ℂ) (q : E × E) : ℂ :=
  weylDisplace z (fun v => G (q.1,v)) q.2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] in
theorem differenceDisplace_continuous {G : E × E → ℂ} (hG : Continuous G) :
    Continuous (fun p : E × (E × E) => differenceDisplace p.1 G p.2) := by
  unfold differenceDisplace weylDisplace weylFactor
  fun_prop

theorem difference_displaced_mass (z : E) {G : E × E → ℂ} (hG : Continuous G)
    (hI : Integrable (fun q => ‖G q‖^2) ((bargmannMeasure E).prod (bargmannMeasure E))) :
    Integrable (fun q => ‖differenceDisplace z G q‖^2) ((bargmannMeasure E).prod (bargmannMeasure E)) ∧
      (∫ q, ‖differenceDisplace z G q‖^2 ∂(bargmannMeasure E).prod (bargmannMeasure E)) =
        ∫ q, ‖G q‖^2 ∂(bargmannMeasure E).prod (bargmannMeasure E) := by
  let μ := bargmannMeasure E
  let B (q : E × E) := ‖differenceDisplace z G q‖^2
  let A (q : E × E) := ‖G q‖^2
  have hbc : Continuous B :=
    ((differenceDisplace_continuous hG).comp (continuous_const.prodMk continuous_id)).norm.pow 2
  have hp (u : E) : (∫ v, B (u,v) ∂μ) = ∫ v, A (u,v) ∂μ :=
    weyl_norm_sq_integral z (fun v => G (u,v))
  have hpos (q : E × E) : 0 ≤ B q := sq_nonneg _
  have hiB : Integrable B (μ.prod μ) := by
    apply (integrable_prod_iff hbc.aestronglyMeasurable).2
    constructor
    · filter_upwards [hI.prod_right_ae] with u hu
      exact weyl_norm_sq_integrable (F := fun v : E => G (u,v)) z
        (hG.comp (continuous_const.prodMk continuous_id)) hu
    · simp only [Real.norm_eq_abs, abs_of_nonneg (hpos _), hp]
      exact hI.integral_prod_left
  refine ⟨hiB, ?_⟩
  change (∫ q, B q ∂μ.prod μ) = ∫ q, A q ∂μ.prod μ
  rw [integral_prod B hiB, integral_prod A hI]
  exact integral_congr_ae (Eventually.of_forall hp)

private theorem mixed_abs_le (a b : ℂ) : ‖conj a * b‖ ≤ ‖a‖^2 + ‖b‖^2 := by
  rw [norm_mul, RCLike.norm_conj]
  nlinarith [sq_nonneg (‖a‖-‖b‖), sq_nonneg ‖a‖, sq_nonneg ‖b‖]

private theorem mixed_integrable_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (A B : X → ℂ) (hm : AEStronglyMeasurable (fun x => conj (A x)*B x) μ)
    (ha : Integrable (fun x => ‖A x‖^2) μ) (hb : Integrable (fun x => ‖B x‖^2) μ) :
    Integrable (fun x => conj (A x)*B x) μ ∧
    (∫ x, ‖conj (A x)*B x‖ ∂μ) ≤ (∫ x, ‖A x‖^2 ∂μ) + ∫ x, ‖B x‖^2 ∂μ := by
  have hs : Integrable (fun x => ‖A x‖^2 + ‖B x‖^2) μ := ha.add hb
  have hj : Integrable (fun x => conj (A x)*B x) μ :=
    hs.mono' hm (Eventually.of_forall fun x => mixed_abs_le (A x) (B x))
  refine ⟨hj, ?_⟩
  rw [← integral_add ha hb]
  exact integral_mono hj.norm hs (fun x => mixed_abs_le (A x) (B x))

theorem displacement_product_bound (z : E) {G : E × E → ℂ} (hG : Continuous G)
    (hI : Integrable (fun q => ‖G q‖^2) ((bargmannMeasure E).prod (bargmannMeasure E))) :
    Integrable (fun q => conj (G q) * differenceDisplace z G q)
        ((bargmannMeasure E).prod (bargmannMeasure E)) ∧
      (∫ q, ‖conj (G q) * differenceDisplace z G q‖ ∂(bargmannMeasure E).prod (bargmannMeasure E)) ≤
      2 * ∫ q, ‖G q‖^2 ∂(bargmannMeasure E).prod (bargmannMeasure E) := by
  let μ : Measure (E × E) := (bargmannMeasure E).prod (bargmannMeasure E)
  let D : E × E → ℂ := differenceDisplace z G
  let m : ℝ := ∫ p, ‖G p‖^2 ∂μ
  have hd := difference_displaced_mass (E := E) (G := G) z hG hI
  have hD : Continuous D := by
    unfold D differenceDisplace weylDisplace weylFactor
    fun_prop
  have hc : Continuous (fun q => conj (G q) * D q) := (Complex.continuous_conj.comp hG).mul hD
  have hJ := mixed_integrable_bound μ G D hc.aestronglyMeasurable hI hd.1
  have heq : (m + ∫ p, ‖D p‖^2 ∂μ) = 2*m :=
    (congrArg (fun b : ℝ => m+b) hd.2).trans (two_mul m).symm
  exact ⟨hJ.1, hJ.2.trans_eq heq⟩

#print axioms difference_displaced_mass
#print axioms displacement_product_bound

end OpticalRoughness
