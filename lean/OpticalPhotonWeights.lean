import OpticalRays
import OpticalRotation

/-! The relative total-number weights of a two-port Bargmann wave function.
Each weight integrates the squared norm of its homogeneous angular component
in the difference coordinate. Parseval and Tonelli supply the entire mass. -/

open MeasureTheory Filter
open scoped ComplexConjugate

namespace OpticalRoughness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [InnerProductSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def rayFunction (G : E × E → ℂ) (p : E × E) (z : ℂ) : ℂ := G (p.1,z • p.2)

noncomputable def localNumberMass (G : E × E → ℂ) (n : ℕ) (p : E × E) : ℝ :=
  ‖angularCoeff (rayFunction G p) n‖^2

noncomputable def photonWeight (G : E × E → ℂ) (n : ℕ) : ℝ :=
  ∫ p, localNumberMass G n p ∂(bargmannMeasure E).prod (bargmannMeasure E)

omit [InnerProductSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
theorem ray_differentiable {G : E × E → ℂ}
    (hd : ∀ u : E, Differentiable ℂ (fun v : E => G (u,v))) (p : E × E) :
    Differentiable ℂ (rayFunction G p) := (hd p.1).comp (differentiable_id.smul_const p.2)

omit [IsScalarTower ℝ ℂ E] in
theorem local_number_measurable {G : E × E → ℂ} (hc : Continuous G) (n : ℕ) :
    StronglyMeasurable (localNumberMass G n) := by
  have hr : Continuous (fun a : ℝ × (E × E) => relativeRotation a.1 a.2) :=
    (continuous_fst.comp continuous_snd).prodMk
      (((continuous_circleMap 0 1).comp continuous_fst).smul (continuous_snd.comp continuous_snd))
  have h : Continuous (fun a : ℝ × (E × E) =>
      conj (circleMap 0 1 a.1)^n * G (relativeRotation a.1 a.2)) :=
    ((Complex.continuous_conj.comp ((continuous_circleMap 0 1).comp continuous_fst)).pow n).mul (hc.comp hr)
  exact ((h.stronglyMeasurable.integral_prod_left' (μ := angleMeasure)).norm).pow 2

theorem photon_weights_total {G : E × E → ℂ} (hc : Continuous G)
    (hd : ∀ u : E, Differentiable ℂ (fun v : E => G (u,v)))
    (hi : Integrable (fun p => ‖G p‖^2) ((bargmannMeasure E).prod (bargmannMeasure E))) :
    HasSum (photonWeight G) (∫ p, ‖G p‖^2 ∂(bargmannMeasure E).prod (bargmannMeasure E)) := by
  let μ := (bargmannMeasure E).prod (bargmannMeasure E)
  let M (p : E × E) := angularMass (rayFunction G p)
  have h (p : E × E) : HasSum (fun n => localNumberMass G n p) (M p) :=
    angular_mass_series _ (ray_differentiable hd p)
  have ha := relative_rotation_average (hc.norm.pow 2) hi
  have hI : Integrable M μ := ha.1
  have hT : Integrable (fun p => ∑' n, localNumberMass G n p) μ :=
    hI.congr (Eventually.of_forall fun p => (h p).tsum_eq.symm)
  have hs := hasSum_integral_of_dominated_convergence (localNumberMass G)
    (fun n => (local_number_measurable hc n).aestronglyMeasurable (μ := μ))
    (fun n => Eventually.of_forall fun p => (Real.norm_of_nonneg (sq_nonneg _)).le)
    (Eventually.of_forall fun p => (h p).summable) hT (Eventually.of_forall h)
  change HasSum (photonWeight G) (∫ p, M p ∂μ) at hs
  exact (show (∫ p, M p ∂μ) = _ from ha.2) ▸ hs

omit [IsScalarTower ℝ ℂ E] in
theorem photon_weight_nonneg (G : E × E → ℂ) (n : ℕ) : 0 ≤ photonWeight G n :=
  integral_nonneg fun _ => sq_nonneg _

theorem photon_dilation_series {G : E × E → ℂ} (hc : Continuous G)
    (hd : ∀ u : E, Differentiable ℂ (fun v : E => G (u,v)))
    (hi : Integrable (fun p => ‖G p‖^2) ((bargmannMeasure E).prod (bargmannMeasure E)))
    {q : ℝ} (hq : |q| < 1) :
    HasSum (fun n => (q : ℂ)^n * (photonWeight G n : ℂ))
      (∫ p, conj (G p) * G (p.1,q • p.2) ∂(bargmannMeasure E).prod (bargmannMeasure E)) := by
  let μ := (bargmannMeasure E).prod (bargmannMeasure E)
  let M (p : E × E) := angularMass (rayFunction G p)
  let J (p : E × E) := conj (G p) * G (p.1,q • p.2)
  have hJc : Continuous J := (Complex.continuous_conj.comp hc).mul
    (hc.comp (continuous_fst.prodMk (continuous_snd.const_smul q)))
  have h (p : E × E) : HasSum (fun n => localNumberMass G n p) (M p) :=
    angular_mass_series _ (ray_differentiable hd p)
  have hM : Integrable M μ := (relative_rotation_average (hc.norm.pow 2) hi).1
  have hT : Integrable (fun p => ∑' n, localNumberMass G n p) μ :=
    hM.congr (Eventually.of_forall fun p => (h p).tsum_eq.symm)
  have hqN : ‖(q : ℂ)‖ < 1 := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hq
  have sm (v : E) : (q : ℂ) • v = q • v := IsScalarTower.algebraMap_smul ℂ (q : ℝ) v
  have hqI : Integrable (fun p : E × E => ‖G (p.1,q • p.2)‖^2) μ := by
    apply (hM.const_mul (((1-‖(q : ℂ)‖)⁻¹)^2)).mono'
      ((hc.comp (continuous_fst.prodMk (continuous_snd.const_smul q))).norm.pow 2).aestronglyMeasurable
    filter_upwards with p
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simpa only [rayFunction, sm] using angular_evaluation_bound _ (ray_differentiable hd p) hqN
  have hJI : Integrable J μ := by
    apply (hi.add hqI).mono' hJc.aestronglyMeasurable
    filter_upwards with p
    change ‖conj (G p) * G (p.1,q • p.2)‖ ≤ ‖G p‖^2 + ‖G (p.1,q • p.2)‖^2
    rw [norm_mul, RCLike.norm_conj]
    nlinarith [sq_nonneg (‖G p‖ - ‖G (p.1,q • p.2)‖), sq_nonneg ‖G p‖, sq_nonneg ‖G (p.1,q • p.2)‖]
  let V (n : ℕ) (p : E × E) := (q : ℂ)^n * (localNumberMass G n p : ℂ)
  have hV (n : ℕ) : StronglyMeasurable (V n) :=
    stronglyMeasurable_const.mul (Complex.continuous_ofReal.comp_stronglyMeasurable (local_number_measurable hc n))
  have hv (n : ℕ) (p : E × E) : ‖V n p‖ ≤ localNumberMass G n p := by
    simp only [V, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ localNumberMass G n p from sq_nonneg _)]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (abs_nonneg q) hq.le)
  have hl (p : E × E) : HasSum (fun n => V n p) (∫ θ, J (relativeRotation θ p) ∂angleMeasure) := by
    have hS := angular_parseval_dilation _ (ray_differentiable hd p) hq.le
    simpa only [V, localNumberMass, J, relativeRotation, rayFunction, mul_smul, sm] using hS
  have hs := hasSum_integral_of_dominated_convergence (localNumberMass G)
    (fun n => (hV n).aestronglyMeasurable (μ := μ)) (fun n => Eventually.of_forall (hv n))
    (Eventually.of_forall fun p => (h p).summable) hT (Eventually.of_forall hl)
  have hw (n : ℕ) : (∫ p, V n p ∂μ) = (q : ℂ)^n * (photonWeight G n : ℂ) := by
    unfold V photonWeight
    rw [integral_const_mul, integral_complex_ofReal]
  have he : (∫ p, (∫ θ, J (relativeRotation θ p) ∂angleMeasure) ∂μ) = ∫ p, J p ∂μ :=
    (relative_rotation_average hJc hJI).2
  simpa only [hw, he] using hs

#print axioms photon_weights_total
#print axioms photon_dilation_series

end OpticalRoughness
