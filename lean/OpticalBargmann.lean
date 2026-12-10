import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The equality case in Bargmann coordinates for the optical roughness problem.
The variable in the difference port has been rescaled by the invertible
beam-splitter normalization. The result applies to all finite mode counts. -/

namespace OpticalRoughness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Independence of the difference coordinate is the midpoint identity. -/
theorem difference_port_iff_midpoint (F : E → ℂ) :
    (∀ u v, F (u + v) * F (u - v) = (F u)^2) ↔
      ∀ z w, F z * F w = (F ((2 : ℂ)⁻¹ • (z+w)))^2 := by
  constructor
  · intro h z w
    let u := (2 : ℂ)⁻¹ • (z+w)
    have hu : u + u = z+w := by
      rw [← two_smul ℂ]
      exact smul_inv_smul₀ (by norm_num : (2 : ℂ) ≠ 0) _
    have heq : u - (z-u) = w := calc
      u - (z-u) = (u+u)-z := by abel
      _ = w := by rw [hu]; abel
    simpa only [show u+(z-u) = z by abel, heq] using h u (z-u)
  · intro h u v
    have heq : (u+v)+(u-v) = (2 : ℂ) • u := by rw [two_smul]; abel
    simpa only [heq, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)] using
      h (u+v) (u-v)

/-- The nonzero entire functions with vacuum in the difference coordinate
are precisely constant multiples of exponentials of continuous linear forms. -/
theorem difference_port_iff_exponential {F : E → ℂ} (hhol : Differentiable ℂ F)
    (hnon : ∃ z, F z ≠ 0) :
    (∀ u v, F (u + v) * F (u - v) = (F u)^2) ↔
      ∃ L : E →L[ℂ] ℂ, F 0 ≠ 0 ∧ ∀ z, F z = F 0 * Complex.exp (L z) := by
  rw [difference_port_iff_midpoint]
  constructor
  · intro hmid
    have h0 : F 0 ≠ 0 := by
      intro hz
      obtain ⟨z, hn⟩ := hnon
      have h := (hmid ((2 : ℂ) • z) 0).symm
      simp [hz, hn] at h
    have factor (z w : E) : F z * F w = F (z+w) * F 0 := by
      exact (hmid z w).trans (by simpa only [add_zero] using (hmid (z+w) 0).symm)
    let L : E →L[ℂ] ℂ := (F 0)⁻¹ • fderiv ℂ F 0
    have hder (z : E) : HasFDerivAt F (F z • L) z := by
      have hshift : (fun w => (F z / F 0) * F (w-z)) = F := by
        funext w
        calc
          F z / F 0 * F (w-z) = (F z * F (w-z)) / F 0 := by ring
          _ = F w := by rw [factor, show z+(w-z) = w by abel]; simp [h0]
      have hlin : HasFDerivAt (fun w : E => w-z) (ContinuousLinearMap.id ℂ E) z :=
        (hasFDerivAt_id z).sub_const z
      have hz : HasFDerivAt F (fderiv ℂ F 0) ((fun w : E => w-z) z) := by
        simpa using (hhol 0).hasFDerivAt
      have h := (hz.comp (f := fun w : E => w-z) z hlin).const_mul (F z / F 0)
      change HasFDerivAt (fun w => (F z / F 0) * F (w-z)) _ z at h
      rw [hshift] at h
      simpa [L, smul_smul, div_eq_mul_inv] using h
    let G : E → ℂ := fun z => F z * Complex.exp (-L z)
    have hflat (z : E) : HasFDerivAt G (0 : E →L[ℂ] ℂ) z := by
      have hlin : HasFDerivAt (fun w => -L w) (-L) z := L.hasFDerivAt.neg
      apply ((hder z).mul hlin.cexp).congr_fderiv
      ext v
      simp [smul_eq_mul]
      ring
    refine ⟨L, h0, fun z => ?_⟩
    have h := is_const_of_fderiv_eq_zero (fun x => (hflat x).differentiableAt)
      (fun x => (hflat x).fderiv) z 0
    change F z * Complex.exp (-L z) = F 0 * Complex.exp (-L 0) at h
    rw [map_zero, neg_zero, Complex.exp_zero, mul_one, Complex.exp_neg] at h
    calc
      F z = F z * (Complex.exp (L z))⁻¹ * Complex.exp (L z) := by
        simp [mul_assoc, Complex.exp_ne_zero]
      _ = F 0 * Complex.exp (L z) := by rw [h]
  · rintro ⟨L, _, hF⟩ z w
    let a := L ((2 : ℂ)⁻¹ • (z+w))
    have twice : a+a = L z + L w := by
      simp [a, smul_eq_mul]
      ring
    have he : Complex.exp a ^ 2 = Complex.exp (L z) * Complex.exp (L w) := by
      rw [pow_two, ← Complex.exp_add, twice, Complex.exp_add]
    calc
      F z * F w = F 0 ^ 2 * (Complex.exp (L z) * Complex.exp (L w)) := by
        rw [hF z, hF w]; ring
      _ = (F ((2 : ℂ)⁻¹ • (z+w)))^2 := by
        rw [hF ((2 : ℂ)⁻¹ • (z+w)), mul_pow, he]

#print axioms difference_port_iff_midpoint
#print axioms difference_port_iff_exponential

end OpticalRoughness
