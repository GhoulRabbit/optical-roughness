import OpticalPhotonWeights
import OpticalWeak
import OpticalOverlaps

/-! The even-photon expansion for the physical positive-scale diffusion
integral of an arbitrary normalized pure multimode state. -/

open MeasureTheory Filter
open scoped ComplexConjugate

namespace OpticalRoughness

private theorem even_reindex {A : Type*} [AddCommMonoid A] [TopologicalSpace A]
    {f : ℕ → A} {a : A} (hf : HasSum f a) (ho : ∀ k, f (2*k+1) = 0) :
    HasSum (fun k => f (2*k)) a := by
  have hI : Function.Injective (fun k : ℕ => 2*k) := by
    intro i j h
    change 2*i = 2*j at h
    omega
  apply (hI.hasSum_iff ?_).2 hf
  intro n hn
  obtain ⟨k,hk|hk⟩ := Nat.even_or_odd' n
  · exact False.elim (hn ⟨k,hk.symm⟩)
  · rw [hk, ho]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [InnerProductSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

noncomputable def evenPhotons (F : E → ℂ) (k : ℕ) : ℝ :=
  photonWeight (splitPair (beamScale : ℂ) F) (2*k)

omit [IsScalarTower ℝ ℂ E] in
theorem pure_odd_photons (F : E → ℂ) (k : ℕ) : photonWeight (splitPair (beamScale : ℂ) F) (2*k+1) = 0 := by
  let G := splitPair (beamScale : ℂ) F
  have he (p : E × E) (z : ℂ) : rayFunction G p (-z) = rayFunction G p z := by
    simp only [rayFunction, G, splitPair, neg_smul, smul_neg, sub_neg_eq_add, ← sub_eq_add_neg, mul_comm]
  have hz (p : E × E) : localNumberMass G (2*k+1) p = 0 := by
    rw [localNumberMass, angular_even_odd_vanish _ (he p) k]
    norm_num
  change (∫ p, localNumberMass G (2*k+1) p ∂(bargmannMeasure E).prod (bargmannMeasure E)) = 0
  simp only [hz, integral_zero]

theorem normalized_even_photons {F : E → ℂ} (hF : Differentiable ℂ F)
    (hunit : (∫ x, ‖F x‖^2 ∂bargmannMeasure E) = 1) :
    HasSum (evenPhotons F) 1 := by
  let G := splitPair (beamScale : ℂ) F
  have hc : Continuous G := by unfold G splitPair; fun_prop (disch := exact hF.continuous)
  have hd (u : E) : Differentiable ℂ (fun v : E => G (u,v)) := by unfold G splitPair; fun_prop (disch := exact hF)
  obtain ⟨hL,hn⟩ := normalized_split_pair hF.continuous hunit
  have hi := (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).1 hL
  have h := photon_weights_total hc hd hi
  rw [← squared_norm_toLp hL, hn, one_pow] at h
  exact even_reindex h (pure_odd_photons F)

/-- The quantity on the left is the integral of the physically defined Weyl
characteristic. The weights on the right are calculated from the same input. -/
theorem physical_photon_spectrum {s : ℝ} (hs : 0 < s) (d : ℕ)
    (hdim : Module.finrank ℝ E = 2*d) {F : E → ℂ} (hF : Differentiable ℂ F)
    (hunit : (∫ x, ‖F x‖^2 ∂bargmannMeasure E) = 1) :
    physicalDiffusion F s = diffusionOverlap (evenPhotons F) s d := by
  let G := splitPair (beamScale : ℂ) F
  let q := (s-1)/(s+1)
  have hc : Continuous G := by unfold G splitPair; fun_prop (disch := exact hF.continuous)
  have hd (u : E) : Differentiable ℂ (fun v : E => G (u,v)) := by unfold G splitPair; fun_prop (disch := exact hF)
  have hi := (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).1
    (normalized_split_pair hF.continuous hunit).choose
  have hq : |q| < 1 := by
    rw [abs_lt]
    constructor
    · apply (lt_div_iff₀ (by positivity : 0 < s+1)).2
      linarith
    · apply (div_lt_iff₀ (by positivity : 0 < s+1)).2
      linarith
  have h := photon_dilation_series hc hd hi hq
  have he := even_reindex h (fun k => by rw [pure_odd_photons F k]; simp)
  have e (k : ℕ) : (q : ℂ)^(2*k) * (photonWeight G (2*k) : ℂ) =
      ((evenPhotons F k * decay s^k : ℝ) : ℂ) := by
    rw [pow_mul, Complex.ofReal_mul, Complex.ofReal_pow, mul_comm]
    rw [← Complex.ofReal_pow]
    rfl
  have hx : HasSum (fun k => ((evenPhotons F k * decay s^k : ℝ) : ℂ)) (dilationPairing G q) := by
    simpa only [e] using he
  have hsum : ((∑' k, evenPhotons F k * decay s^k : ℝ) : ℂ) = dilationPairing G q := by
    rw [Complex.ofReal_tsum, hx.tsum_eq]
  apply Complex.ofReal_inj.mp
  rw [physical_diffusion_as_dilation hs d hdim hF hunit, diffusionOverlap,
    Complex.ofReal_div, hsum]
  exact (div_eq_inv_mul _ _).symm

#print axioms normalized_even_photons
#print axioms physical_photon_spectrum

end OpticalRoughness
