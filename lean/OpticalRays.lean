import OpticalAngular
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Angular mass bounds, evaluation inside the unit disc, and the disappearance
of odd relative degrees for even wave functions. -/

open MeasureTheory Filter
open scoped ComplexConjugate

namespace OpticalRoughness

noncomputable def angularMass (F : ℂ → ℂ) : ℝ := ∫ θ, ‖F (circleMap 0 1 θ)‖^2 ∂angleMeasure

theorem angular_mass_series (F : ℂ → ℂ) (hF : Differentiable ℂ F) :
    HasSum (fun n => ‖angularCoeff F n‖^2) (angularMass F) := by
  have h := angular_parseval_dilation F hF (q := 1) (by norm_num)
  simp only [Complex.ofReal_one, one_pow, one_mul, Complex.conj_mul', ← Complex.ofReal_pow,
    integral_complex_ofReal] at h
  exact Complex.hasSum_ofReal.mp h

theorem angular_evaluation_bound (F : ℂ → ℂ) (hF : Differentiable ℂ F) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖F z‖^2 ≤ ((1-‖z‖)⁻¹)^2 * angularMass F := by
  let M := angularMass F
  let a := angularCoeff F
  have hm := angular_mass_series F hF
  have hpos : 0 ≤ M := integral_nonneg fun θ => sq_nonneg _
  have ha (n : ℕ) : ‖a n‖ ≤ Real.sqrt M := by
    apply Real.le_sqrt_of_sq_le
    exact (hm.summable.le_tsum n (fun i _ => sq_nonneg _)).trans_eq hm.tsum_eq
  have hg := hasSum_geometric_of_lt_one (norm_nonneg z) hz
  have hs := hasSum_angularCoeffs F hF z
  have hb (i : ℕ) : ‖z^i * a i‖ ≤ ‖z‖^i * Real.sqrt M := by
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (ha i) (pow_nonneg (norm_nonneg _) _)
  have hl : ‖F z‖ ≤ (1-‖z‖)⁻¹ * Real.sqrt M := calc
    _ = ‖∑' i, z^i * a i‖ := congrArg norm hs.tsum_eq.symm
    _ ≤ ∑' i, ‖z^i*a i‖ := norm_tsum_le_tsum_norm hs.summable.norm
    _ ≤ ∑' i, ‖z‖^i * Real.sqrt M := hs.summable.norm.tsum_le_tsum hb (hg.summable.mul_right _)
    _ = _ := (hg.mul_right _).tsum_eq
  calc
    _ ≤ ((1-‖z‖)⁻¹ * Real.sqrt M)^2 := pow_le_pow_left₀ (norm_nonneg _) hl 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt hpos]

theorem angular_zero (F : ℂ → ℂ) (hF : Differentiable ℂ F) : angularCoeff F 0 = F 0 := by
  simp only [angularCoeff, pow_zero, one_mul, angle_integral, phase_circle_mean F hF]
  exact inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne') _

theorem angular_even_odd_vanish (F : ℂ → ℂ) (he : ∀ z, F (-z) = F z) (k : ℕ) :
    angularCoeff F (2*k+1) = 0 := by
  let z := circleMap 0 1
  let n := 2*k+1
  let f (θ : ℝ) := conj (z θ)^n * F (z θ)
  have hper : Function.Periodic f (2*Real.pi) := by
    intro θ
    simp only [f, z, periodic_circleMap 0 1 θ]
  have hz (θ : ℝ) : z (θ+Real.pi) = - z θ := by
    simp [z, circleMap, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
  have hodd : Odd n := ⟨k, rfl⟩
  have hf (θ : ℝ) : f (θ+Real.pi) = -f θ := by
    simp only [f, hz, map_neg, hodd.neg_pow, he, neg_mul]
  have hi := hper.intervalIntegral_add_eq Real.pi 0
  rw [zero_add] at hi
  have hs : (∫ θ in (0)..2*Real.pi, f (θ+Real.pi)) = ∫ θ in (0)..2*Real.pi, f θ := by
    rw [intervalIntegral.integral_comp_add_right]
    simpa only [zero_add, add_comm (2*Real.pi) Real.pi] using hi
  simp_rw [hf, intervalIntegral.integral_neg] at hs
  have h0 : (∫ θ in (0)..2*Real.pi, f θ) = 0 := by
    linear_combination -(1/2 : ℂ) * hs
  change (∫ θ, f θ ∂angleMeasure) = 0
  rw [angle_integral, h0, mul_zero]

#print axioms angular_evaluation_bound
#print axioms angular_even_odd_vanish

end OpticalRoughness
