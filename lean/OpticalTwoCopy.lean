import OpticalWeyl
import OpticalVacuum

/-! The characteristic function on the difference output of a balanced beam
splitter is the squared modulus of the single-copy Weyl characteristic. -/

open MeasureTheory Filter
open scoped ComplexConjugate InnerProductSpace

namespace OpticalRoughness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [InnerProductSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem half_sq : beamScale ^ 2 = (1/2 : ℝ) := by
  rw [beamScale, inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem factors_split (u v z : E) :
    weylFactor (beamScale • z) (beamScale • (u+v)) *
      weylFactor (-(beamScale • z)) (beamScale • (u-v)) = weylFactor z v := by
  let δ := beamScale • z
  have hinner : ⟪δ, beamScale • (u+v)⟫_ℂ + ⟪-δ, beamScale • (u-v)⟫_ℂ = ⟪z,v⟫_ℂ := by
    have hc : (beamScale : ℂ)^2 = 1/2 := by
      rw [← Complex.ofReal_pow, half_sq, Complex.ofReal_div]
      norm_num
    dsimp only [δ]
    simp only [inner_neg_left, inner_smul_left_eq_smul, inner_smul_right_eq_smul, Complex.real_smul,
      inner_add_right, inner_sub_right]
    calc
      _ = (2 * (beamScale : ℂ)^2) * ⟪z,v⟫_ℂ := by ring
      _ = _ := by rw [hc]; ring
  have hn : 2 * ‖δ‖^2 = ‖z‖^2 := by
    dsimp only [δ]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos beamScale_pos, mul_pow, half_sq]; ring
  have hc : ((‖δ‖^2/2 : ℝ) : ℂ) + ((‖δ‖^2/2 : ℝ) : ℂ) = ((‖z‖^2/2 : ℝ) : ℂ) := by
    exact_mod_cast (show ‖δ‖^2/2 + ‖δ‖^2/2 = ‖z‖^2/2 by linarith)
  unfold weylFactor
  rw [← Complex.exp_add, norm_neg]
  congr 1
  change ⟪δ, beamScale • (u+v)⟫_ℂ - _ + (⟪-δ, beamScale • (u-v)⟫_ℂ - _) = _
  linear_combination hinner - hc

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem splitPair_balanced (F : E → ℂ) (u v : E) :
    splitPair (beamScale : ℂ) F (u,v) =
      F (beamScale • (u+v)) * F (beamScale • (u-v)) := by
  have sm (x : E) : (beamScale : ℂ) • x = beamScale • x :=
    IsScalarTower.algebraMap_smul ℂ (beamScale : ℝ) x
  simp only [splitPair, sm, smul_add, smul_sub]

noncomputable def differenceCharacteristic (G : E × E → ℂ) (z : E) : ℂ :=
  ∫ q, conj (G q) * (weylFactor z q.2 * G (q.1, q.2-z)) ∂(bargmannMeasure E).prod (bargmannMeasure E)

/-- The identity is valid for every displacement; the input label is the
difference-port displacement divided by √2. -/
theorem difference_characteristic_two_copies (F : E → ℂ) (z : E) :
    differenceCharacteristic (splitPair (beamScale : ℂ) F) z =
      (‖weylCharacteristic F (beamScale • z)‖^2 : ℝ) := by
  let μ := bargmannMeasure E
  let δ := beamScale • z
  let J (q w : E) := conj (F w) * weylDisplace q F w
  let H (p : E × E) := J δ p.1 * J (-δ) p.2
  have hpoint (q : E × E) :
      conj (splitPair (beamScale : ℂ) F q) *
        (weylFactor z q.2 * splitPair (beamScale : ℂ) F (q.1, q.2-z)) = H (balancedLinear E q) := by
    rcases q with ⟨u,v⟩
    let a := beamScale • (u+v)
    let b := beamScale • (u-v)
    have e₁ : beamScale • (u+(v-z)) = a-δ := by dsimp [a, δ]; simp only [smul_add, smul_sub]; abel
    have e₂ : beamScale • (u-(v-z)) = b- -δ := by dsimp [b, δ]; simp only [smul_sub]; abel
    rw [splitPair_balanced, splitPair_balanced]
    change conj (F a * F b) * (weylFactor z v * (F (beamScale • (u+(v-z))) *
      F (beamScale • (u-(v-z))))) = J δ a * J (-δ) b
    rw [e₁, e₂, map_mul, ← factors_split u v z]
    change conj (F a) * conj (F b) *
      ((weylFactor δ a * weylFactor (-δ) b) * (F (a-δ) * F (b- -δ))) =
      (conj (F a) * (weylFactor δ a * F (a-δ))) * (conj (F b) * (weylFactor (-δ) b * F (b- -δ)))
    ring
  let e : (E × E) ≃ᵐ (E × E) :=
    { toFun := balancedLinear E
      invFun := balancedLinear E
      left_inv := balanced_involutive E
      right_inv := balanced_involutive E
      measurable_toFun := (balanced_gaussian_preserving E).measurable
      measurable_invFun := (balanced_gaussian_preserving E).measurable }
  calc
    _ = ∫ q, H (balancedLinear E q) ∂μ.prod μ :=
      integral_congr_ae (Eventually.of_forall hpoint)
    _ = ∫ q, H q ∂μ.prod μ := (balanced_gaussian_preserving E).integral_comp e.measurableEmbedding H
    _ = weylCharacteristic F δ * weylCharacteristic F (-δ) := integral_prod_mul (J δ) (J (-δ))
    _ = _ := by rw [characteristic_neg, Complex.mul_conj']; norm_cast

#print axioms difference_characteristic_two_copies

end OpticalRoughness
