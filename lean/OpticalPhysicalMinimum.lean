import OpticalEnergy
import OpticalPhysicalSpectrum
import OpticalZeroSector
import OpticalNormLimit

/-! The first main theorem for the original integrated optical roughness.
The state is an entire normalized Bargmann wave function. No spectral
representation, equality criterion, or finite moments are assumed. -/

open MeasureTheory Filter
open scoped Topology

namespace OpticalRoughness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [InnerProductSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

noncomputable def physicalRoughnessSq (F : E → ℂ) (t : ℝ) : ℝ :=
  ∫ z, characteristicEnergy F z * (1-Real.exp (-t*‖z‖^2))^2

theorem pure_characteristic_unit (d : ℕ) (hdim : Module.finrank ℝ E = 2*d) {F : E → ℂ}
    (hF : Differentiable ℂ F) (hunit : (∫ x, ‖F x‖^2 ∂bargmannMeasure E) = 1) :
    Integrable (characteristicEnergy F) ∧ (∫ z, characteristicEnergy F z) = 1 := by
  have hs := normalized_even_photons hF hunit
  have ht := diffusion_overlap_limit (p := evenPhotons F) (fun k => photon_weight_nonneg _ _) hs d
  have hc : StronglyMeasurable (characteristicEnergy F) :=
    stronglyMeasurable_const.mul ((characteristic_measurable hF.continuous).norm.pow 2)
  have hp (z : E) : 0 ≤ characteristicEnergy F z := by unfold characteristicEnergy gaussianMass; positivity
  apply normalized_integral_of_damped (characteristicEnergy F) (fun z => ‖z‖^2) hc.aestronglyMeasurable hp
    (fun z => sq_nonneg ‖z‖) (fun n => energy_damped_integrable hF.continuous hunit (dampingScale_pos n))
  have he (n : ℕ) : (∫ z, characteristicEnergy F z * Real.exp (-dampingScale n*‖z‖^2)) =
      diffusionOverlap (evenPhotons F) (dampingScale n) d := (damped_energy_eq_diffusion F _).trans
        (physical_photon_spectrum (dampingScale_pos n) d hdim hF hunit)
  simpa only [he] using ht

theorem pure_roughness_as_overlaps {t : ℝ} (ht : 0 < t) (d : ℕ) (hdim : Module.finrank ℝ E = 2*d)
    {F : E → ℂ} (hF : Differentiable ℂ F) (hunit : (∫ x, ‖F x‖^2 ∂bargmannMeasure E) = 1) :
    physicalRoughnessSq F t = overlapRoughnessSq (evenPhotons F) t d := by
  let A := characteristicEnergy F
  let B (s : ℝ) (z : E) := A z * Real.exp (-s*‖z‖^2)
  have hA := pure_characteristic_unit d hdim hF hunit
  have hB (s : ℝ) (hs : 0 < s) : Integrable (B s) := energy_damped_integrable hF.continuous hunit hs
  have he (z : E) : A z * (1-Real.exp (-t*‖z‖^2))^2 = A z - 2*B t z + B (2*t) z := by
    have exp2 : Real.exp (-(2*t)*‖z‖^2) = Real.exp (-t*‖z‖^2)^2 := by
      rw [pow_two (Real.exp _), ← Real.exp_add]
      congr 1
      ring
    unfold B
    rw [exp2]
    ring
  have h₂ : 0 < 2*t := by positivity
  have hsub : Integrable (fun z => A z - 2*B t z) :=
    hA.1.sub ((hB t ht).const_mul 2)
  have hS (s : ℝ) (hs : 0 < s) : (∫ z, B s z) = diffusionOverlap (evenPhotons F) s d :=
    (damped_energy_eq_diffusion F s).trans (physical_photon_spectrum hs d hdim hF hunit)
  calc
    _ = ∫ z, A z - 2*B t z + B (2*t) z := integral_congr_ae (Eventually.of_forall he)
    _ = _ := by
      rw [integral_add hsub (hB _ h₂),
        integral_sub (f := A) (g := fun z => 2*B t z) hA.1 ((hB t ht).const_mul 2),
        integral_const_mul (2:ℝ) (B t), show (∫ z, A z) = 1 from hA.2, hS t ht, hS (2*t) h₂]
      rfl

theorem pure_zero_photons {F : E → ℂ} (hF : Differentiable ℂ F)
    (hunit : (∫ x, ‖F x‖^2 ∂bargmannMeasure E) = 1) :
    evenPhotons F 0 = vacuumProbability (bargmannMeasure E) (balancedOutput F hF.continuous hunit) := by
  let G := splitPair (beamScale : ℂ) F
  have hc : Continuous G := by unfold G splitPair; fun_prop (disch := exact hF.continuous)
  have hd (u : E) : Differentiable ℂ (fun v : E => G (u,v)) := by unfold G splitPair; fun_prop (disch := exact hF)
  exact zero_sector_is_vacuum hc hd (normalized_split_pair hF.continuous hunit).choose

/-- The full lower bound and its exact coherent equality class. -/
theorem physical_roughness_minimum {t : ℝ} (ht : 0 < t) (d : ℕ) (hdim : Module.finrank ℝ E = 2*d)
    {F : E → ℂ} (hF : Differentiable ℂ F) (hunit : (∫ x, ‖F x‖^2 ∂bargmannMeasure E) = 1) :
    vacuumValue t d ≤ physicalRoughnessSq F t ∧
    (physicalRoughnessSq F t = vacuumValue t d ↔
      ∃ L : E →L[ℂ] ℂ, F 0 ≠ 0 ∧ ∀ z, F z = F 0 * Complex.exp (L z)) := by
  have hs := overlap_minimum_iff (p := evenPhotons F) (fun _ => photon_weight_nonneg _ _)
    (normalized_even_photons hF hunit) ht d
  rw [← pure_roughness_as_overlaps ht d hdim hF hunit, pure_zero_photons hF hunit] at hs
  exact ⟨hs.1, hs.2.trans (pure_vacuum_iff_coherent hF hunit)⟩

theorem physical_one_mode_stability (hdim : Module.finrank ℝ E = 2) {F : E → ℂ}
    (hF : Differentiable ℂ F) (hunit : (∫ x, ‖F x‖^2 ∂bargmannMeasure E) = 1) :
    1/6 + (37/54 : ℝ) * (1 - vacuumProbability (bargmannMeasure E) (balancedOutput F hF.continuous hunit)) ≤
      physicalRoughnessSq F (1/2) := by
  rw [pure_roughness_as_overlaps (by norm_num : (0 : ℝ) < 1/2) 1 (by simpa using hdim) hF hunit,
    ← pure_zero_photons hF hunit]
  exact one_mode_overlap_stability (fun _ => photon_weight_nonneg _ _) (normalized_even_photons hF hunit)

#print axioms pure_characteristic_unit
#print axioms physical_roughness_minimum
#print axioms physical_one_mode_stability

end OpticalRoughness
