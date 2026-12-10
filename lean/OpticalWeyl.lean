import OpticalGaussian
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Group.Integral

/-! The Weyl operator on Bargmann wave functions. Translation covariance of the
Gaussian density proves isometry for the physical pairing and hermitian
symmetry of the characteristic function. -/

open MeasureTheory Filter
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace OpticalRoughness

section Operators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

noncomputable def weylFactor (z w : E) : ℂ :=
  Complex.exp (⟪z,w⟫_ℂ - ((‖z‖^2 / 2 : ℝ) : ℂ))

noncomputable def weylDisplace (z : E) (F : E → ℂ) (w : E) : ℂ :=
  weylFactor z w * F (w-z)

theorem weyl_inverse (z : E) (F : E → ℂ) :
    weylDisplace z (weylDisplace (-z) F) = F := by
  funext w
  have hfac : weylFactor z w * weylFactor (-z) (w-z) = 1 := by
    unfold weylFactor
    rw [← Complex.exp_add, inner_neg_left, inner_sub_right, inner_self_eq_norm_sq_to_K, norm_neg]
    have hz : ⟪z,w⟫_ℂ - ((‖z‖^2 / 2 : ℝ) : ℂ) +
        (-(⟪z,w⟫_ℂ - (‖z‖ : ℂ)^2) - ((‖z‖^2 / 2 : ℝ) : ℂ)) = 0 := by push_cast; ring
    exact (congrArg Complex.exp hz).trans Complex.exp_zero
  unfold weylDisplace
  rw [← mul_assoc, hfac, one_mul, show w-z- -z = w by abel]

end Operators

section Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem gaussian_integral_flat (G : E → ℂ) :
    (∫ w, G w ∂bargmannMeasure E) = ∫ w, (bargmannDensity E w : ℂ) * G w := by
  have hm : Measurable (fun w : E => ENNReal.ofReal (bargmannDensity E w)) := by
    unfold bargmannDensity
    fun_prop
  have hp (w : E) : 0 ≤ bargmannDensity E w := by unfold bargmannDensity gaussianMass; positivity
  rw [bargmannMeasure, integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp _), Complex.real_smul]

noncomputable def bargmannPairing (F H : E → ℂ) : ℂ :=
  ∫ w, conj (F w) * H w ∂bargmannMeasure E

theorem pairing_conj (F H : E → ℂ) :
    conj (bargmannPairing F H) = bargmannPairing H F := by
  unfold bargmannPairing
  rw [← integral_conj]
  apply integral_congr_ae
  exact Eventually.of_forall fun w => by simp [mul_comm]

variable [InnerProductSpace ℂ E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem density_weyl_norm (z w : E) :
    bargmannDensity E w * ‖weylFactor z w‖^2 = bargmannDensity E (w-z) := by
  let a := (⟪z,w⟫_ℂ).re - ‖z‖^2 / 2
  have hn : ‖weylFactor z w‖ = Real.exp a := by
    simp only [weylFactor, Complex.norm_exp, Complex.sub_re, Complex.ofReal_re, a]
  have hsub := norm_sub_sq (𝕜 := ℂ) w z
  rw [inner_re_symm w z] at hsub
  change ‖w-z‖^2 = ‖w‖^2 - 2 * (⟪z,w⟫_ℂ).re + ‖z‖^2 at hsub
  have harg : -‖w‖^2 + a + a = -‖w-z‖^2 := by dsimp [a]; rw [hsub]; ring
  rw [hn]
  unfold bargmannDensity
  calc
    _ = (gaussianMass E)⁻¹ * Real.exp (-‖w‖^2 + a + a) := by
      rw [Real.exp_add, Real.exp_add]; ring
    _ = _ := by rw [harg]

theorem weyl_pairing_preserved (z : E) (F H : E → ℂ) :
    bargmannPairing (weylDisplace z F) (weylDisplace z H) = bargmannPairing F H := by
  unfold bargmannPairing
  rw [gaussian_integral_flat, gaussian_integral_flat]
  calc
    _ = ∫ w : E, (bargmannDensity E (w-z) : ℂ) * (conj (F (w-z)) * H (w-z)) := by
      apply integral_congr_ae
      filter_upwards with w
      unfold weylDisplace
      rw [map_mul]
      calc
        _ = ((bargmannDensity E w : ℂ) * (conj (weylFactor z w) * weylFactor z w)) *
          (conj (F (w-z)) * H (w-z)) := by ring
        _ = _ := by
          rw [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, density_weyl_norm]
    _ = _ := integral_sub_right_eq_self (fun w => (bargmannDensity E w : ℂ) * (conj (F w) * H w)) z

noncomputable def weylCharacteristic (F : E → ℂ) (z : E) : ℂ := bargmannPairing F (weylDisplace z F)

theorem characteristic_neg (F : E → ℂ) (z : E) :
    weylCharacteristic F (-z) = conj (weylCharacteristic F z) := by
  unfold weylCharacteristic
  rw [pairing_conj, ← weyl_pairing_preserved z F (weylDisplace (-z) F), weyl_inverse]

end Measure

#print axioms weyl_pairing_preserved
#print axioms characteristic_neg

end OpticalRoughness
