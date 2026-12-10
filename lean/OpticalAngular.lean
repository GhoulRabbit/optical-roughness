import OpticalMean
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! On a complex ray, angle averaging the overlap with a dilation gives a
power series of squared Taylor coefficients. At dilation one this is Parseval
for the boundary values of an entire function. -/

open MeasureTheory Filter Set
open scoped ComplexConjugate ENNReal

namespace OpticalRoughness

noncomputable def angleMeasure : Measure ℝ :=
  ENNReal.ofReal ((2*Real.pi)⁻¹) • volume.restrict (Ioc 0 (2*Real.pi))

instance angle_probability : IsProbabilityMeasure angleMeasure := by
  constructor
  simp only [angleMeasure, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    Real.volume_Ioc, sub_zero]
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le),
    inv_mul_cancel₀ Real.two_pi_pos.ne', ENNReal.ofReal_one]

theorem angle_integral (f : ℝ → ℂ) :
    (∫ θ, f θ ∂angleMeasure) =
      ((2*Real.pi : ℝ) : ℂ)⁻¹ * ∫ θ in (0)..2*Real.pi, f θ := by
  rw [angleMeasure, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr Real.two_pi_pos.le),
    Complex.real_smul, Complex.ofReal_inv, intervalIntegral.integral_of_le Real.two_pi_pos.le]

private theorem angle_integrable {f : ℝ → ℝ} (hf : Continuous f) : Integrable f angleMeasure := by
  rw [angleMeasure, integrable_smul_measure (ENNReal.ofReal_pos.mpr
    (inv_pos.mpr Real.two_pi_pos)).ne' ENNReal.ofReal_ne_top]
  exact hf.integrableOn_Ioc

noncomputable def angularCoeff (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  ∫ θ, conj (circleMap 0 1 θ)^n * f (circleMap 0 1 θ) ∂angleMeasure

private theorem cauchy_at_one (f : ℂ → ℂ) (n : ℕ) :
    (cauchyPowerSeries f 0 1 n fun _ => 1) = angularCoeff f n := by
  rw [cauchyPowerSeries_apply, circleIntegral, angularCoeff, angle_integral]
  simp only [deriv_circleMap, sub_zero, one_div, smul_eq_mul]
  have hp (θ : ℝ) : circleMap 0 1 θ * Complex.I *
      ((circleMap 0 1 θ)⁻¹^n * ((circleMap 0 1 θ)⁻¹ * f (circleMap 0 1 θ))) =
      Complex.I * (conj (circleMap 0 1 θ)^n * f (circleMap 0 1 θ)) := by
    let z := circleMap 0 1 θ
    have hn : z ≠ 0 := circleMap_ne_center (by norm_num)
    have hcon : z⁻¹ = conj z := Complex.inv_eq_conj (by simp [z])
    change z * Complex.I * (z⁻¹^n * (z⁻¹ * f z)) = Complex.I * (conj z^n * f z)
    rw [← hcon]
    calc
      _ = (z*z⁻¹) * (Complex.I * (z⁻¹^n * f z)) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hn, one_mul]
  simp_rw [hp]
  rw [intervalIntegral.integral_const_mul]
  push_cast
  field_simp [Real.pi_ne_zero, Complex.I_ne_zero]
  ring

theorem hasSum_angularCoeffs (f : ℂ → ℂ) (hf : Differentiable ℂ f) (z : ℂ) :
    HasSum (fun n => z^n * angularCoeff f n) (f z) := by
  have ha := (hf.hasFPowerSeriesOnBall 0 (R := 1) (by norm_num)).hasSum_sub
    (y := z) (by simp [Metric.eball_top_eq_univ])
  simp only [sub_zero] at ha
  have he (n : ℕ) : (cauchyPowerSeries f 0 1 n fun _ => z) = z^n * angularCoeff f n := by
    rw [← cauchy_at_one]
    simp [cauchyPowerSeries, ContinuousMultilinearMap.mkPiRing_apply, smul_eq_mul]
  simpa only [NNReal.coe_one, he] using ha

theorem angular_parseval_dilation (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    {q : ℝ} (hq : |q| ≤ 1) :
    HasSum (fun n => (q : ℂ)^n * ((‖angularCoeff f n‖^2 : ℝ) : ℂ))
      (∫ θ, conj (f (circleMap 0 1 θ)) * f ((q : ℂ) * circleMap 0 1 θ) ∂angleMeasure) := by
  let z := circleMap 0 1
  let a := angularCoeff f
  have hz : Continuous z := continuous_circleMap _ _
  have ha : Summable (fun n => ‖a n‖) := by
    have h := (hasSum_angularCoeffs f hf 1).summable.norm
    simpa [a] using h
  let V (n : ℕ) (θ : ℝ) := conj (f (z θ)) * (((q : ℂ)*z θ)^n * a n)
  let M (n : ℕ) (θ : ℝ) := ‖f (z θ)‖ * ‖a n‖
  have hc (n : ℕ) : Continuous (V n) := by
    unfold V
    exact (Complex.continuous_conj.comp (hf.continuous.comp hz)).mul
      (((continuous_const.mul hz).pow n).mul continuous_const)
  have hbound (n : ℕ) (θ : ℝ) : ‖V n θ‖ ≤ M n θ := by
    simp only [V, M, norm_mul, norm_pow, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
    have hzn : ‖z θ‖ = 1 := by simp [z]
    rw [hzn, mul_one]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg q) hq)) (norm_nonneg _)
  have hInt : Integrable (fun θ => ∑' n, M n θ) angleMeasure := by
    simp only [M, ha.tsum_mul_left]
    exact (angle_integrable (hf.continuous.comp hz).norm).mul_const _
  have hlim (θ : ℝ) : HasSum (fun n => V n θ) (conj (f (z θ)) * f ((q : ℂ)*z θ)) :=
    (hasSum_angularCoeffs f hf _).mul_left _
  have hsum := hasSum_integral_of_dominated_convergence M (fun n => (hc n).aestronglyMeasurable)
    (fun n => Eventually.of_forall (hbound n)) (Eventually.of_forall fun θ => ha.mul_left ‖f (z θ)‖)
    hInt (Eventually.of_forall hlim)
  have he (n : ℕ) : (∫ θ, V n θ ∂angleMeasure) = (q : ℂ)^n * ((‖a n‖^2 : ℝ) : ℂ) := by
    have hp (θ : ℝ) : V n θ = ((q : ℂ)^n * a n) * conj (conj (z θ)^n * f (z θ)) := by
      simp only [V, mul_pow, map_mul, map_pow, starRingEnd_self_apply]
      ring
    simp_rw [hp]
    rw [integral_const_mul, integral_conj]
    change _ * conj (a n) = _
    rw [mul_assoc, Complex.mul_conj', Complex.ofReal_pow]
  simpa only [he] using hsum

#print axioms hasSum_angularCoeffs
#print axioms angular_parseval_dilation

end OpticalRoughness
