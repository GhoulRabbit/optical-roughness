import OpticalMean

/-! Fock's reproducing integral under exactly the weighted L¹ condition.
This form also applies to dilations that need not be square integrable. -/

open MeasureTheory Filter
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace OpticalRoughness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem gaussian_integrable_flat (G : E → ℂ) :
    Integrable G (bargmannMeasure E) ↔ Integrable (fun x => (bargmannDensity E x : ℂ) * G x) := by
  have hm : Measurable (fun x : E => ENNReal.ofReal (bargmannDensity E x)) := by
    unfold bargmannDensity
    fun_prop
  have hp (x : E) : 0 ≤ bargmannDensity E x := by unfold bargmannDensity gaussianMass; positivity
  rw [bargmannMeasure, integrable_withDensity_iff_integrable_smul' hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp _), Complex.real_smul]

variable [InnerProductSpace ℂ E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem translated_kernel (x w : E) :
    (bargmannDensity E (x+w) : ℂ) * Complex.exp ⟪x+w,w⟫_ℂ =
      (bargmannDensity E x : ℂ) * Complex.exp (-⟪w,x⟫_ℂ) := by
  have hn := norm_add_sq (𝕜 := ℂ) x w
  change ‖x+w‖^2 = ‖x‖^2 + 2 * (⟪x,w⟫_ℂ).re + ‖w‖^2 at hn
  have hconj : ⟪x,w⟫_ℂ + ⟪w,x⟫_ℂ = ((2 * (⟪x,w⟫_ℂ).re : ℝ) : ℂ) := by
    simpa only [inner_conj_symm] using Complex.add_conj ⟪x,w⟫_ℂ
  have harg : ((-‖x+w‖^2 : ℝ) : ℂ) + ⟪x+w,w⟫_ℂ =
      ((-‖x‖^2 : ℝ) : ℂ) + -⟪w,x⟫_ℂ := by
    rw [hn, inner_add_left, inner_self_eq_norm_sq_to_K]
    push_cast at hconj ⊢
    change -((‖x‖ : ℂ)^2 + 2*((⟪x,w⟫_ℂ).re : ℂ) + (‖w‖ : ℂ)^2) +
      (⟪x,w⟫_ℂ + (‖w‖ : ℂ)^2) = -(‖x‖ : ℂ)^2 + -⟪w,x⟫_ℂ
    linear_combination hconj
  unfold bargmannDensity
  simp only [Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc, ← Complex.exp_add, harg]

variable [IsScalarTower ℝ ℂ E]

theorem gaussian_reproducing (F : E → ℂ) (w : E) (hF : Differentiable ℂ F)
    (hI : Integrable (fun y => Complex.exp ⟪y,w⟫_ℂ * F y) (bargmannMeasure E)) :
    (∫ y, Complex.exp ⟪y,w⟫_ℂ * F y ∂bargmannMeasure E) = F w := by
  let G (x : E) := Complex.exp (-⟪w,x⟫_ℂ) * F (x+w)
  let B (y : E) := (bargmannDensity E y : ℂ) * (Complex.exp ⟪y,w⟫_ℂ * F y)
  have hp (x : E) : B (x+w) = (bargmannDensity E x : ℂ) * G x := by
    simp only [B, G, ← mul_assoc, translated_kernel]
  have hi : Integrable B := (gaussian_integrable_flat _).1 hI
  have hi' := ((measurePreserving_add_right (volume : Measure E) w).integrable_comp
    hi.aestronglyMeasurable).2 hi
  have hg : Integrable G (bargmannMeasure E) := by
    apply (gaussian_integrable_flat _).2
    exact hi'.congr (Eventually.of_forall hp)
  have hd : Differentiable ℂ G := by
    apply Differentiable.mul
    · exact Complex.differentiable_exp.comp (innerSL ℂ w).differentiable.neg
    · exact hF.comp (differentiable_id.add_const w)
  calc
    _ = ∫ y, B y := gaussian_integral_flat _
    _ = ∫ x, B (x+w) := (integral_add_right_eq_self B w).symm
    _ = ∫ x, (bargmannDensity E x : ℂ) * G x := integral_congr_ae (Eventually.of_forall hp)
    _ = ∫ x, G x ∂bargmannMeasure E := (gaussian_integral_flat G).symm
    _ = G 0 := gaussian_mean_entire G hd hg
    _ = _ := by simp [G]

#print axioms gaussian_reproducing

end OpticalRoughness
