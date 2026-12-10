import OpticalPhysicalSpectrum
import OpticalAngularPolynomial
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Nat.Choose.Sum

/-! The actual number-state ray after balanced splitting. Its angular
coefficients are computed before taking any Gaussian expectations. -/

open MeasureTheory Finset

namespace OpticalRoughness

abbrev Modes (d : ℕ) := EuclideanSpace ℂ (Fin d)

noncomputable def numberState {d : ℕ} (i : Fin d) (n : ℕ) (u : Modes d) : ℂ :=
  (u i)^n / (Real.sqrt (n.factorial : ℝ) : ℂ)

theorem numberState_entire {d : ℕ} (i : Fin d) (n : ℕ) :
    Differentiable ℂ (numberState i n) := by
  have hi : Differentiable ℂ (fun u : Modes d => u i) :=
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin d => ℂ) i).differentiable
  simp only [numberState, div_eq_mul_inv]
  exact (hi.pow n).mul (differentiable_const _)

theorem numberState_norm_sq {d : ℕ} (i : Fin d) (n : ℕ) (u : Modes d) :
    ‖numberState i n u‖^2 = ‖u i‖^(2*n) / (n.factorial : ℝ) := by
  rw [numberState, norm_div, norm_pow, div_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity), ← pow_mul, Nat.mul_comm n 2]

noncomputable def numberCoefficient (n k : ℕ) (u v : ℂ) : ℂ :=
  ((n.choose k : ℂ) * (-1:ℂ)^k / (2^n * (n.factorial : ℂ))) *
    (u^2)^(n-k) * (v^2)^k

private theorem number_ray {d : ℕ} (i : Fin d) (n : ℕ) (p : Modes d × Modes d) (z : ℂ) :
    rayFunction (splitPair (beamScale : ℂ) (numberState i n)) p z =
      ∑ j ∈ range (n+1), numberCoefficient n j (p.1 i) (p.2 i) * z^(2*j) := by
  let u := p.1 i
  let v := p.2 i
  let c : ℂ := beamScale
  let r : ℂ := Real.sqrt (n.factorial : ℝ)
  have hc : c^2 = (2:ℂ)⁻¹ := by
    change (↑beamScale : ℂ)^2 = _
    rw [← Complex.ofReal_pow, beamScale, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hr : r^2 = (n.factorial : ℂ) := by
    change (↑(Real.sqrt (n.factorial : ℝ)) : ℂ)^2 = _
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]
  change (c*u+c*(z*v))^n / r * ((c*u-c*(z*v))^n / r) = _
  calc
    _ = ((-(z*v)^2 + u^2)^n) / ((2:ℂ)^n * n.factorial) := by
      rw [div_mul_div_comm, ← mul_pow, ← pow_two r,
        show (c*u+c*(z*v))*(c*u-c*(z*v)) = c^2*(-(z*v)^2+u^2) by ring,
        mul_pow, hc, hr, inv_pow]
      ring
    _ = _ := by
      rw [add_pow, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      rw [show -(z*v)^2 = (-1:ℂ)*(z^2*v^2) by ring, mul_pow, mul_pow, pow_mul]
      unfold numberCoefficient u v
      ring

theorem number_angular_coefficient {d : ℕ} (i : Fin d) (n k : ℕ) (p : Modes d × Modes d) :
    angularCoeff (rayFunction (splitPair (beamScale : ℂ) (numberState i n)) p) (2*k) =
      if k ≤ n then numberCoefficient n k (p.1 i) (p.2 i) else 0 := by
  rw [funext (number_ray i n p)]
  exact angular_even_polynomial n k _

#print axioms numberState_entire
#print axioms number_angular_coefficient

end OpticalRoughness
