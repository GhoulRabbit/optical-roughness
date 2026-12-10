import OpticalNumberPolynomial
import OpticalGaussianMoments
import OpticalNumberTail
import Mathlib.Data.Complex.FiniteDimensional

/-! Physical relative number weights for two identical normalized input
number states, with all other input modes in the vacuum. -/

open MeasureTheory

namespace OpticalRoughness

theorem modes_real_dimension (d : ℕ) : Module.finrank ℝ (Modes d) = 2*d := by
  rw [← Module.finrank_mul_finrank ℝ ℂ (Modes d), Complex.finrank_real_complex,
    finrank_euclideanSpace_fin]

theorem numberState_unit {d : ℕ} (i : Fin d) (n : ℕ) :
    (∫ u, ‖numberState i n u‖^2 ∂bargmannMeasure (Modes d)) = 1 := by
  simp_rw [numberState_norm_sq]
  rw [integral_div, coordinate_gaussian_moment, div_self (by exact_mod_cast n.factorial_ne_zero)]

private noncomputable def numberScale (n k : ℕ) : ℝ :=
  ((n.choose k : ℝ) / (2^n * (n.factorial : ℝ)))^2

private theorem coefficient_norm (n k : ℕ) (u v : ℂ) :
    ‖numberCoefficient n k u v‖^2 =
      numberScale n k * (‖u‖^(2*(2*(n-k))) * ‖v‖^(2*(2*k))) := by
  have hp (a : ℝ) (m : ℕ) : ((a^2)^m)^2 = a^(2*(2*m)) := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm m 2]
  simp only [numberCoefficient, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
    mul_one, Complex.norm_natCast, Complex.norm_two, mul_pow, hp, numberScale, mul_assoc]

private theorem central_factorial (m : ℕ) :
    (m.centralBinom : ℝ) * (m.factorial : ℝ) * (m.factorial : ℝ) = ((2*m).factorial : ℝ) := by
  have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2*m by omega)
  rw [show 2*m-m = m by omega] at h
  exact_mod_cast h

private theorem integrated_coefficient (n k : ℕ) (hk : k ≤ n) :
    numberScale n k * (((2*(n-k)).factorial : ℝ) * ((2*k).factorial : ℝ)) =
      centralWeight k * centralWeight (n-k) := by
  have hc : (n.choose k : ℝ) * k.factorial * (n-k).factorial = (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have h4 : ((2:ℝ)^n)^2 = 4^k * 4^(n-k) := by
    rw [← pow_add, Nat.add_sub_of_le hk, ← pow_mul, Nat.mul_comm n 2, pow_mul]
    norm_num
  have hchoose : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  have hf (m : ℕ) : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  rw [numberScale, div_pow, mul_pow, h4, ← hc, ← central_factorial (n-k), ← central_factorial k]
  unfold centralWeight
  field_simp [hchoose, hf]
  ring

theorem physical_number_prob {d : ℕ} (i : Fin d) (n k : ℕ) :
    evenPhotons (numberState i n) k = numberProb n k := by
  let μ := bargmannMeasure (Modes d)
  change (∫ p, ‖angularCoeff (rayFunction (splitPair (beamScale : ℂ) (numberState i n)) p) (2*k)‖^2
    ∂μ.prod μ) = _
  simp_rw [number_angular_coefficient]
  by_cases hk : k ≤ n
  · simp only [if_pos hk, coefficient_norm, numberProb]
    rw [integral_const_mul, integral_prod_mul (fun u : Modes d => ‖u i‖^(2*(2*(n-k))))
      (fun v : Modes d => ‖v i‖^(2*(2*k)))]
    rw [show (∫ u : Modes d, ‖u i‖^(2*(2*(n-k))) ∂μ) = ((2*(n-k)).factorial : ℝ)
      from coordinate_gaussian_moment d i _, show (∫ v : Modes d, ‖v i‖^(2*(2*k)) ∂μ) =
        ((2*k).factorial : ℝ) from coordinate_gaussian_moment d i _]
    exact integrated_coefficient n k hk
  · simp [hk, numberProb]

#print axioms numberState_unit
#print axioms physical_number_prob

end OpticalRoughness
