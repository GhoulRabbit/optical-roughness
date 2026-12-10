import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Gaussian radial matrix elements of the displacement integral.
The Laguerre polynomial is in the ordinary (parameter zero) convention. -/

open MeasureTheory Set

namespace OpticalRoughness

noncomputable def laguerre (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) * (-x)^j / j.factorial

private theorem radial_moment {a : ℝ} (ha : 0 < a) (j : ℕ) :
    (∫ t : ℝ in Ioi 0, t^j * Real.exp (-(a*t))) =
      (1/a)^(j+1) * j.factorial := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (j : ℝ)+1) (by positivity) ha
  rw [Real.Gamma_nat_eq_factorial, show (j : ℝ)+1-1 = (j : ℝ) by ring] at h
  simpa only [← Nat.cast_succ, Real.rpow_natCast] using h

/-- Exact one-mode diagonal integral, including the vacuum and all odd and even
photon numbers. The optical setting has a = 1+s and b = 2. -/
theorem laguerre_laplace {a : ℝ} (ha : 0 < a) (b : ℝ) (n : ℕ) :
    (∫ t : ℝ in Ioi 0, Real.exp (-(a*t)) * laguerre n (b*t)) =
      (1/a) * (1-b/a)^n := by
  let r : ℝ := 1/a
  let coeff (j : ℕ) : ℝ := (n.choose j : ℝ) * (-b)^j / j.factorial
  let moment (j : ℕ) (t : ℝ) := t^j * Real.exp (-(a*t))
  have split (t : ℝ) : Real.exp (-(a*t)) * laguerre n (b*t) =
      ∑ j ∈ Finset.range (n+1), coeff j * moment j t := by
    rw [laguerre, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [coeff, moment]
    rw [show -(b*t) = (-b)*t by ring, mul_pow]
    ring
  have momentInt (j : ℕ) : IntegrableOn (moment j) (Ioi 0) := by
    apply Integrable.of_integral_ne_zero
    change (∫ t : ℝ in Ioi 0, t^j * Real.exp (-(a*t))) ≠ 0
    rw [radial_moment ha j]
    positivity
  calc
    _ = ∑ j ∈ Finset.range (n+1), ∫ t : ℝ in Ioi 0, coeff j * moment j t := by
      simp_rw [split]
      exact integral_finset_sum _ (fun j _ => (momentInt j).const_mul _)
    _ = r * ∑ j ∈ Finset.range (n+1), (-b*r)^j * (n.choose j : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [integral_const_mul]
      have hm : (∫ t : ℝ in Ioi 0, moment j t) = r^(j+1) * j.factorial := radial_moment ha j
      rw [hm, pow_succ, mul_pow]
      dsimp only [coeff]
      have hf : (j.factorial : ℝ) ≠ 0 := by positivity
      field_simp [hf]
      ring
    _ = _ := by
      have bin := add_pow (-b*r) (1 : ℝ) n
      simp only [one_pow, mul_one] at bin
      rw [← bin, show -b*r+1 = 1-b/a by dsimp [r]; ring]

/-- The radial coefficient used in the relative-port diffusion overlap. -/
theorem displacement_radial_coefficient {s : ℝ} (hs : 0 < s) (n : ℕ) :
    (∫ t : ℝ in Ioi 0, Real.exp (-((1+s)*t)) * laguerre n (2*t)) =
      (1/(1+s)) * ((s-1)/(s+1))^n := by
  have ha : 0 < 1+s := by positivity
  rw [laguerre_laplace ha]
  have ratio : 1-2/(1+s) = (s-1)/(s+1) := by
    rw [add_comm s 1]
    field_simp [ha.ne']
    ring
  rw [ratio]

#print axioms laguerre_laplace
#print axioms displacement_radial_coefficient

end OpticalRoughness
