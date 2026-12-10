import OpticalDiffusion
import OpticalDisplacedNorm
import OpticalPureState

/-! The positive-scale integral of the actual single-copy characteristic
function is the expectation of radial dilation on the difference port.
Absolute Fubini follows from unitary displacement and the Gaussian weight. -/

open MeasureTheory Filter
open scoped ComplexConjugate InnerProductSpace

namespace OpticalRoughness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def diffusionWeight (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : ℝ) (z : E) : ℝ := (gaussianMass E)⁻¹ * Real.exp (-s*‖z‖^2)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem diffusionWeight_integrable {s : ℝ} (hs : 0 < s) :
    Integrable (diffusionWeight E s) := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E) hs
  have hpos : 0 < (Real.pi/s)^((Module.finrank ℝ E : ℝ)/2) :=
    Real.rpow_pos_of_pos (div_pos Real.pi_pos hs) _
  exact (Integrable.of_integral_ne_zero (h.trans_ne hpos.ne')).const_mul _

variable [InnerProductSpace ℂ E] [IsScalarTower ℝ ℂ E]

noncomputable def dilationPairing (G : E × E → ℂ) (q : ℝ) : ℂ :=
  ∫ p, conj (G p) * G (p.1,q • p.2) ∂(bargmannMeasure E).prod (bargmannMeasure E)

theorem weak_difference_dilation {s : ℝ} (hs : 0 < s) (d : ℕ)
    (hdim : Module.finrank ℝ E = 2*d) {G : E × E → ℂ} (hc : Continuous G)
    (hd : ∀ u : E, Differentiable ℂ (fun v : E => G (u,v)))
    (hi : Integrable (fun p => ‖G p‖^2) ((bargmannMeasure E).prod (bargmannMeasure E))) :
    (∫ z, (diffusionWeight E s z : ℂ) * differenceCharacteristic G (Real.sqrt 2 • z)) =
      (((1+s)^d : ℝ) : ℂ)⁻¹ * dilationPairing G ((s-1)/(s+1)) := by
  let μ := (bargmannMeasure E).prod (bargmannMeasure E)
  let W := diffusionWeight E s
  let J (z : E) (p : E × E) := conj (G p) * differenceDisplace (Real.sqrt 2 • z) G p
  let K (z : E) (p : E × E) := (W z : ℂ) * J z p
  have hw : Continuous W := by unfold W diffusionWeight; fun_prop
  have hpos (z : E) : 0 ≤ W z := by unfold W diffusionWeight gaussianMass; positivity
  have hww : Integrable W := diffusionWeight_integrable hs
  have hcK : Continuous (Function.uncurry K) := by
    unfold Function.uncurry K J differenceDisplace weylDisplace weylFactor
    apply (Complex.continuous_ofReal.comp (hw.comp continuous_fst)).mul
    apply (Complex.continuous_conj.comp (hc.comp continuous_snd)).mul
    fun_prop
  have hB (z : E) := displacement_product_bound (Real.sqrt 2 • z) hc hi
  have hnorm (z : E) : (∫ p, ‖K z p‖ ∂μ) = W z * (∫ p, ‖J z p‖ ∂μ) := by
    simp only [K, norm_mul (W z : ℂ), Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hpos z),
      integral_const_mul]
  have hki : Integrable (Function.uncurry K) (volume.prod μ) := by
    apply (integrable_prod_iff hcK.aestronglyMeasurable).2
    constructor
    · refine Eventually.of_forall fun z => ?_
      change Integrable (fun p : E × E => (W z : ℂ) * (conj (G p) * differenceDisplace (Real.sqrt 2 • z) G p)) μ
      exact (hB z).1.const_mul (W z : ℂ)
    · change Integrable (fun z => ∫ p, ‖K z p‖ ∂μ) volume
      refine (hww.mul_const (2 * ∫ p, ‖G p‖^2 ∂μ)).mono'
        hcK.norm.aestronglyMeasurable.integral_prod_right' ?_
      filter_upwards with z
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun p => norm_nonneg _), hnorm]
      exact mul_le_mul_of_nonneg_left (hB z).2 (hpos z)
  let Q := (s-1)/(s+1)
  let C : ℂ := (((1+s)^d : ℝ) : ℂ)⁻¹
  have hev : ∀ᵐ p ∂μ, (∫ z, K z p) = C * (conj (G p) * G (p.1,Q • p.2)) := by
    filter_upwards [hki.prod_left_ae] with p hP
    let H (w : E) := conj (G p) * G (p.1,w)
    have e (z : E) : K z p = diffusionKernel s H p.2 z := by
      unfold K J W H diffusionWeight differenceDisplace diffusionKernel weylDisplace
      push_cast
      ring
    have hid : Integrable (diffusionKernel s H p.2) := hP.congr (Eventually.of_forall e)
    have hH : Differentiable ℂ H := (hd p.1).const_mul _
    exact (integral_congr_ae (Eventually.of_forall e)).trans (gaussian_weyl_dilation hs d hdim H hH p.2 hid)
  calc
    _ = ∫ z, ∫ p, K z p ∂μ := by
      apply integral_congr_ae
      filter_upwards with z
      exact (integral_const_mul (W z : ℂ) (J z)).symm
    _ = ∫ p, ∫ z, K z p ∂volume ∂μ := integral_integral_swap hki
    _ = ∫ p, C * (conj (G p) * G (p.1,Q • p.2)) ∂μ := integral_congr_ae hev
    _ = _ := integral_const_mul _ _

noncomputable def physicalDiffusion (F : E → ℂ) (s : ℝ) : ℝ :=
  ∫ z, diffusionWeight E s z * ‖weylCharacteristic F z‖^2

/-- The physical overlap in the preprint, for a normalized Bargmann pure state.
All absolute integrability needed for the interchange has been proved above. -/
theorem physical_diffusion_as_dilation {s : ℝ} (hs : 0 < s) (d : ℕ)
    (hdim : Module.finrank ℝ E = 2*d) {F : E → ℂ} (hF : Differentiable ℂ F)
    (hunit : (∫ x, ‖F x‖^2 ∂bargmannMeasure E) = 1) :
    (physicalDiffusion F s : ℂ) = (((1+s)^d : ℝ) : ℂ)⁻¹ *
      dilationPairing (splitPair (beamScale : ℂ) F) ((s-1)/(s+1)) := by
  let G := splitPair (beamScale : ℂ) F
  have hc : Continuous G := by unfold G splitPair; fun_prop (disch := exact hF.continuous)
  have hd (u : E) : Differentiable ℂ (fun v : E => G (u,v)) := by
    unfold G splitPair
    fun_prop (disch := exact hF)
  have hi := (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).1
    (normalized_split_pair hF.continuous hunit).choose
  refine Eq.trans ?_ (weak_difference_dilation hs d hdim hc hd hi)
  unfold physicalDiffusion
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with z
  have hb : beamScale • (Real.sqrt 2 • z) = z := by
    rw [smul_smul, beamScale, inv_mul_cancel₀ (by positivity : Real.sqrt 2 ≠ 0), one_smul]
  change ((_ * _ : ℝ) : ℂ) = _ * differenceCharacteristic (splitPair (beamScale : ℂ) F) _
  rw [difference_characteristic_two_copies, hb, Complex.ofReal_mul]

#print axioms weak_difference_dilation
#print axioms physical_diffusion_as_dilation

end OpticalRoughness
