import OpticalReproducing
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The Gaussian integral of Weyl displacements acts by radial dilation on
entire Bargmann functions. Real dimension 2d accounts for the factor
(1+s)⁻ᵈ in Lebesgue change of variables. -/

open MeasureTheory MeasureTheory.Measure Filter
open scoped InnerProductSpace

namespace OpticalRoughness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [InnerProductSpace ℂ E]
  [IsScalarTower ℝ ℂ E]

noncomputable def diffusionKernel (s : ℝ) (F : E → ℂ) (v z : E) : ℂ :=
  ((gaussianMass E)⁻¹ : ℝ) * (Real.exp (-s * ‖z‖^2) : ℂ) *
    weylDisplace (Real.sqrt 2 • z) F v

private theorem rescaled_displacement {s r : ℝ} (hr : 0 < r) (hsq : (1+s)*r^2 = 1)
    (F : E → ℂ) (v y : E) :
    diffusionKernel s F v (r • y) =
      (bargmannDensity E y : ℂ) *
      (Complex.exp ⟪y,(Real.sqrt 2*r) • v⟫_ℂ * F (v-(Real.sqrt 2*r) • y)) := by
  let l := Real.sqrt 2 * r
  have hl : 0 < l := by dsimp [l]; positivity
  have hl₂ : l^2 = 2*r^2 := by dsimp [l]; rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have hdis : ((Real.sqrt 2) • (r • y)) = l • y := smul_smul _ _ _
  have ha : -s * ‖r • y‖^2 - ‖l • y‖^2/2 = -‖y‖^2 := by
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hr, abs_of_pos hl, mul_pow, hl₂]
    linear_combination -‖y‖^2 * hsq
  have hinner : ⟪l • y,v⟫_ℂ = ⟪y,l • v⟫_ℂ := by
    simp only [inner_smul_left_eq_smul, inner_smul_right_eq_smul]
  have harg : ((-s * ‖r • y‖^2 : ℝ) : ℂ) + (⟪l • y,v⟫_ℂ - ((‖l • y‖^2/2 : ℝ) : ℂ)) =
      ((-‖y‖^2 : ℝ) : ℂ) + ⟪y,l • v⟫_ℂ := by
    rw [hinner, ← ha, Complex.ofReal_sub]
    ring
  unfold diffusionKernel weylDisplace weylFactor bargmannDensity
  rw [hdis]
  simp only [Complex.ofReal_mul, Complex.ofReal_exp]
  change _ = (((gaussianMass E)⁻¹ : ℝ) : ℂ) * Complex.exp _ *
    (Complex.exp ⟪y,l • v⟫_ℂ * F (v-l • y))
  calc
    _ = (((gaussianMass E)⁻¹ : ℝ) : ℂ) *
        (Complex.exp ((-s * ‖r • y‖^2 : ℝ) : ℂ) *
         Complex.exp (⟪l • y,v⟫_ℂ - ((‖l • y‖^2/2 : ℝ) : ℂ))) * F (v-l • y) := by
      push_cast
      ring
    _ = _ := by rw [← Complex.exp_add, harg, Complex.exp_add]; ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem gaussian_weyl_dilation {s : ℝ} (hs : 0 < s) (d : ℕ)
    (hdim : Module.finrank ℝ E = 2*d) (F : E → ℂ) (hF : Differentiable ℂ F) (v : E)
    (hI : Integrable (diffusionKernel s F v)) :
    (∫ z, diffusionKernel s F v z) = (((1+s)^d : ℝ) : ℂ)⁻¹ *
      F (((s-1)/(s+1)) • v) := by
  let a := Real.sqrt (1+s)
  let r := a⁻¹
  let l := Real.sqrt 2*r
  have ha : 0 < a := by dsimp [a]; positivity
  have hr : 0 < r := inv_pos.mpr ha
  have ha₂ : a^2 = 1+s := Real.sq_sqrt (by linarith)
  have hr₂ : (1+s)*r^2 = 1 := by
    change (1+s) * (a⁻¹)^2 = 1
    rw [inv_pow, ← ha₂, mul_inv_cancel₀ (pow_ne_zero _ ha.ne')]
  let H (y : E) := F (v-l • y)
  let w := l • v
  have hH : Differentiable ℂ H := by
    have sm (y : E) : (l : ℂ) • y = l • y := IsScalarTower.algebraMap_smul ℂ (l : ℝ) y
    apply hF.comp
    change Differentiable ℂ (fun y : E => v-l • y)
    simp_rw [← sm]
    exact (differentiable_const v).sub (differentiable_id.const_smul _)
  have hp := rescaled_displacement hr hr₂ F v
  have hiR : Integrable (fun y => diffusionKernel s F v (r • y)) :=
    hI.comp_smul hr.ne'
  have hiH : Integrable (fun y => Complex.exp ⟪y,w⟫_ℂ * H y) (bargmannMeasure E) :=
    (gaussian_integrable_flat _).2 (hiR.congr (Eventually.of_forall hp))
  have hscaled : (∫ y, diffusionKernel s F v (r • y)) = H w := calc
    _ = ∫ y, (bargmannDensity E y : ℂ) * (Complex.exp ⟪y,w⟫_ℂ * H y) :=
      integral_congr_ae (Eventually.of_forall hp)
    _ = ∫ y, Complex.exp ⟪y,w⟫_ℂ * H y ∂bargmannMeasure E := (gaussian_integral_flat _).symm
    _ = H w := gaussian_reproducing H w hH hiH
  have hjac := integral_comp_inv_smul_of_nonneg (volume : Measure E) (diffusionKernel s F v) ha.le
  change (∫ y, diffusionKernel s F v (r • y)) = _ at hjac
  rw [hscaled, hdim, pow_mul, ha₂, Complex.real_smul] at hjac
  have hl₂ : l^2 = 2*r^2 := by dsimp [l]; rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have hq : 1-l*l = (s-1)/(s+1) := by
    apply (eq_div_iff (by linarith : s+1 ≠ 0)).2
    rw [← pow_two, hl₂]
    linear_combination -2 * hr₂
  have hw : H w = F (((s-1)/(s+1)) • v) := by
    dsimp only [H, w]
    rw [smul_smul, ← hq, sub_smul, one_smul]
  have hn : (((1+s)^d : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [← hw, hjac, inv_mul_cancel_left₀ hn]

#print axioms gaussian_weyl_dilation

end OpticalRoughness
