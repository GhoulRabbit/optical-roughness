import OpticalPhysicalSharp

/-! The one-copy heterodyne interpretation, the unsquared one-mode minimum,
and the optical-scale coefficients in arbitrary dimension. -/

open MeasureTheory MeasureTheory.Measure Filter

namespace OpticalRoughness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [InnerProductSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

noncomputable def husimiDensity (F : E → ℂ) (z : E) : ℝ :=
  Real.exp (-‖z‖^2) * ‖F z‖^2

theorem vacuum_heterodyne (d : ℕ) (hdim : Module.finrank ℝ E = 2*d)
    {F : E → ℂ} (hF : Differentiable ℂ F) (hunit : (∫ x, ‖F x‖^2 ∂bargmannMeasure E) = 1) :
    vacuumProbability (bargmannMeasure E) (balancedOutput F hF.continuous hunit) =
      2^d * ((gaussianMass E)⁻¹ * ∫ z, husimiDensity F z ^ 2) := by
  let μ := bargmannMeasure E
  let G := splitPair (beamScale : ℂ) F
  let J (u : E) := ‖F (beamScale • u)‖^4
  have hd (u : E) : Differentiable ℂ (fun v : E => G (u,v)) := by unfold G splitPair; fun_prop (disch := exact hF)
  have hsm (u : E) : (beamScale : ℂ) • u = beamScale • u := IsScalarTower.algebraMap_smul ℂ beamScale u
  have hc (p : E × E) : localNumberMass G 0 p = J p.1 := by
    rw [localNumberMass, angular_zero _ (ray_differentiable hd p)]
    simp only [rayFunction, G, splitPair, zero_smul, smul_zero, add_zero, sub_zero, hsm, norm_mul, J]
    ring
  have hflat : (∫ u, J u ∂μ) = ∫ u, bargmannDensity E u * J u := by
    apply Complex.ofReal_inj.mp
    rw [← integral_complex_ofReal, ← integral_complex_ofReal, gaussian_integral_flat]
    simp only [Complex.ofReal_mul]
  have hsq : beamScale^2 = 1/2 := by rw [beamScale, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hker (u : E) : Real.exp (-‖u‖^2) * J u = husimiDensity F (beamScale • u)^2 := by
    rw [husimiDensity, mul_pow, pow_two (Real.exp _), ← Real.exp_add,
      norm_smul, Real.norm_eq_abs, abs_of_pos beamScale_pos, mul_pow, hsq]
    rw [show -(1/2*‖u‖^2) + -(1/2*‖u‖^2) = -‖u‖^2 by ring]
    unfold J
    ring
  have hj := integral_comp_inv_smul_of_nonneg (volume : Measure E) (fun z => husimiDensity F z^2)
    (Real.sqrt_nonneg 2)
  rw [hdim, pow_mul, Real.sq_sqrt (by norm_num), smul_eq_mul] at hj
  rw [← pure_zero_photons hF hunit]
  change (∫ p, localNumberMass G 0 p ∂μ.prod μ) = _
  calc
    _ = ∫ p, J p.1 * (1:ℝ) ∂μ.prod μ := integral_congr_ae
      (Eventually.of_forall fun p => by change localNumberMass G 0 p = J p.1 * 1; rw [hc, mul_one])
    _ = ∫ u, J u ∂μ := by rw [integral_prod_mul J (fun _ : E => (1:ℝ))]; simp [μ]
    _ = _ := by
      rw [hflat]
      simp only [bargmannDensity, mul_assoc, hker, integral_const_mul, beamScale, hj]
      ring

theorem optical_gap_closed_form (d : ℕ) :
    optimalGap (1/2) d = (16/9)*(2/3:ℝ)^d - 1/2^d := by
  unfold optimalGap
  rw [min_eq_left]
  · norm_num [evenGap, decay, div_pow, div_eq_mul_inv]
  · norm_num [evenGap, decay]
    exact (div_le_div_iff_of_pos_right (by positivity)).2 (by norm_num)

theorem optical_one_mode_minimum {F : E → ℂ} (hdim : Module.finrank ℝ E = 2)
    (hF : Differentiable ℂ F) (hunit : (∫ x, ‖F x‖^2 ∂bargmannMeasure E) = 1) :
    1/Real.sqrt 6 ≤ Real.sqrt (physicalRoughnessSq F (1/2)) := by
  have h := (physical_roughness_minimum (by norm_num : (0:ℝ) < 1/2) 1
    (by simpa using hdim) hF hunit).1
  have hv : vacuumValue (1/2) 1 = 1/6 := by norm_num [vacuumValue]
  rw [hv] at h
  simpa only [one_div, Real.sqrt_inv] using Real.sqrt_le_sqrt h

#print axioms vacuum_heterodyne
#print axioms optical_gap_closed_form
#print axioms optical_one_mode_minimum

end OpticalRoughness
