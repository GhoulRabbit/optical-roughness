import OpticalWeyl
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Gaussian moments of a single coordinate in the standard d-mode Fock
space. Haar uniqueness and normalization remove the change-of-coordinates
constant, so the calculation is independent of volume conventions. -/

open MeasureTheory MeasureTheory.Measure Filter Finset
open scoped ENNReal

namespace OpticalRoughness

instance modeMeasurable (d : ℕ) : MeasurableSpace (EuclideanSpace ℂ (Fin d)) :=
  MeasurableSpace.pi

instance modeBorel (d : ℕ) : BorelSpace (EuclideanSpace ℂ (Fin d)) :=
  Pi.borelSpace

private theorem gaussian_flat_real {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (g : E → ℝ) :
    (∫ x, g x ∂bargmannMeasure E) = ∫ x, bargmannDensity E x * g x := by
  apply Complex.ofReal_inj.mp
  rw [← integral_complex_ofReal, ← integral_complex_ofReal, gaussian_integral_flat]
  simp only [Complex.ofReal_mul]

private theorem complex_gaussian_moment (n : ℕ) :
    (∫ z : ℂ, Real.exp (-‖z‖^2) * ‖z‖^(2*n)) = Real.pi * n.factorial := by
  have h := Complex.integral_rpow_mul_exp_neg_rpow (p := 2) (q := ((2*n : ℕ) : ℝ))
    (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (2*n)])
  have ha : (((2*n : ℕ) : ℝ)+2)/2 = (n : ℝ)+1 := by push_cast; ring
  rw [ha, Real.Gamma_nat_eq_factorial, show 2*Real.pi/2 = Real.pi by ring] at h
  simpa only [Real.rpow_natCast, Real.rpow_two, mul_comm (Real.exp _) _] using h

private theorem coordinate_moments (d : ℕ) (m : Fin d → ℕ) :
    (∫ x : EuclideanSpace ℂ (Fin d), ∏ i, ‖x i‖^(2*m i) ∂bargmannMeasure (EuclideanSpace ℂ (Fin d))) =
      ∏ i, ((m i).factorial : ℝ) := by
  let V := EuclideanSpace ℂ (Fin d)
  let P := Fin d → ℂ
  let e : V ≃L[ℝ] P := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℂ)
  let a := e.toHomeomorph.toMeasurableEquiv
  let ν : Measure P := Measure.map a (volume : Measure V)
  letI : ν.IsAddHaarMeasure := e.isAddHaarMeasure_map (volume : Measure V)
  let c := addHaarScalarFactor ν (volume : Measure P)
  have hν : ν = c • (volume : Measure P) := isAddLeftInvariant_eq_smul ν volume
  have hchange (g : P → ℝ) : (∫ x : V, g (e x)) = (c : ℝ) * ∫ y : P, g y := by
    have h := (integral_map_equiv (μ := (volume : Measure V)) a g).symm
    change (∫ x : V, g (e x)) = ∫ y, g y ∂ν at h
    rw [h, hν, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
  let C := (gaussianMass V)⁻¹ * (c : ℝ) * Real.pi^d
  have hprod (m : Fin d → ℕ) :
      (∫ x : V, ∏ i, ‖x i‖^(2*m i) ∂bargmannMeasure V) = C * ∏ i, ((m i).factorial : ℝ) := by
    let g (x : P) := ∏ i, (Real.exp (-‖x i‖^2) * ‖x i‖^(2*m i))
    have he (x : V) : Real.exp (-‖x‖^2) * (∏ i, ‖x i‖^(2*m i)) = g (e x) := by
      rw [PiLp.norm_sq_eq_of_L2, ← Finset.sum_neg_distrib, Real.exp_sum]
      exact (Finset.prod_mul_distrib).symm
    have hgi : (∫ x : P, g x) = Real.pi^d * ∏ i, ((m i).factorial : ℝ) := by
      change (∫ x : Fin d → ℂ, ∏ i, (Real.exp (-‖x i‖^2) * ‖x i‖^(2*m i))) = _
      rw [integral_fintype_prod_eq_prod (Fin d) (fun i z => Real.exp (-‖z‖^2) * ‖z‖^(2*m i))]
      simp_rw [complex_gaussian_moment]
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [gaussian_flat_real]
    simp only [bargmannDensity, mul_assoc, he, integral_const_mul, hchange, hgi, C]
  have hn := hprod (fun _ => 0)
  have hc : C = 1 := by simpa using hn.symm
  rw [hprod, hc, one_mul]

theorem coordinate_gaussian_moment (d : ℕ) (i : Fin d) (n : ℕ) :
    (∫ x : EuclideanSpace ℂ (Fin d), ‖x i‖^(2*n) ∂bargmannMeasure (EuclideanSpace ℂ (Fin d))) =
      (n.factorial : ℝ) := by
  let m (j : Fin d) := if j = i then n else 0
  have h := coordinate_moments d m
  have he (x : EuclideanSpace ℂ (Fin d)) : (∏ j, ‖x j‖^(2*m j)) = ‖x i‖^(2*n) := by
    rw [Finset.prod_eq_single i]
    · simp [m]
    · intro j _ hj; simp [m, hj]
    · simp
  have hr : (∏ j, ((m j).factorial : ℝ)) = (n.factorial : ℝ) := by
    rw [Finset.prod_eq_single i]
    · simp [m]
    · intro j _ hj; simp [m, hj]
    · simp
  simpa only [he, hr] using h

#print axioms coordinate_gaussian_moment

end OpticalRoughness
