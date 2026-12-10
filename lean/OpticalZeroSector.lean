import OpticalPhotonWeights
import OpticalPureState

/-! The zeroth angular sector is exactly the orthogonal projection onto the
relative vacuum. Fiberwise Gaussian reproduction identifies the projection
with evaluation at the zero difference coordinate. -/

open MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate

namespace OpticalRoughness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [InnerProductSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem zero_sector_is_vacuum {G : E × E → ℂ} (hc : Continuous G)
    (hd : ∀ u : E, Differentiable ℂ (fun v : E => G (u,v)))
    (hG : MemLp G 2 ((bargmannMeasure E).prod (bargmannMeasure E))) :
    photonWeight G 0 = vacuumProbability (bargmannMeasure E) (hG.toLp G) := by
  let μ := bargmannMeasure E
  let g (u : E) := G (u,0)
  let U (p : E × E) := g p.1
  let M (p : E × E) := angularMass (rayFunction G p)
  have hgC : Continuous g := hc.comp (continuous_id.prodMk continuous_const)
  have hUC : Continuous U := hgC.comp continuous_fst
  have hI := (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).1 hG
  have hM : Integrable M (μ.prod μ) := (relative_rotation_average (hc.norm.pow 2) hI).1
  have h0 (p : E × E) : localNumberMass G 0 p = ‖U p‖^2 := by
    rw [localNumberMass, angular_zero _ (ray_differentiable hd p)]
    simp only [rayFunction, zero_smul, U, g]
  have hbounded (p : E × E) : ‖U p‖^2 ≤ M p := by
    have h := angular_mass_series _ (ray_differentiable hd p)
    rw [← h0]
    exact (h.summable.le_tsum 0 (fun i _ => sq_nonneg _)).trans_eq h.tsum_eq
  have hU : MemLp U 2 (μ.prod μ) := by
    apply (memLp_two_iff_integrable_sq_norm hUC.aestronglyMeasurable).2
    apply hM.mono' (hUC.norm.pow 2).aestronglyMeasurable
    exact Eventually.of_forall fun p => by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hbounded p
  have hfst : MeasurePreserving (Prod.fst : E × E → E) (μ.prod μ) μ := ⟨measurable_fst, by simp⟩
  have hg : MemLp g 2 μ := by
    have hiff := memLp_map_measure_iff (μ := μ.prod μ) (p := 2) (f := Prod.fst)
      (g := g) hgC.aestronglyMeasurable measurable_fst.aemeasurable
    rw [hfst.map_eq] at hiff
    exact hiff.mpr hU
  let A := hG.toLp G
  let B := hU.toLp U
  let K := vacuumSpace μ
  have hmem : B ∈ K := by
    refine ⟨hg.toLp g, ?_⟩
    change Lp.compMeasurePreserving Prod.fst hfst (hg.toLp g) = B
    rw [Lp.toLp_compMeasurePreserving]
    rfl
  have hslices : ∀ᵐ u ∂μ, Integrable (fun v => G (u,v)) μ :=
    (hG.integrable (by norm_num)).prod_right_ae
  have hp : (K.orthogonalProjection A : Lp ℂ 2 (μ.prod μ)) = B := by
    apply Submodule.eq_orthogonalProjection_of_mem_of_inner_eq_zero hmem
    intro w hw
    obtain ⟨k,hk⟩ := hw
    change Lp.compMeasurePreserving Prod.fst hfst k = w at hk
    have hw' : (fun p => w p) =ᵐ[μ.prod μ] (fun p => k p.1) := hk ▸ Lp.coeFn_compMeasurePreserving k hfst
    let C (p : E × E) := k p.1 * conj (G p - U p)
    have he : (fun p => ⟪(A-B) p,w p⟫_ℂ) =ᵐ[μ.prod μ] C := by
      filter_upwards [Lp.coeFn_sub A B, hG.coeFn_toLp, hU.coeFn_toLp, hw'] with p hsub ha hb hw
      change (A-B) p = A p - B p at hsub
      change A p = G p at ha
      change B p = U p at hb
      rw [hsub, ha, hb, hw]
      rfl
    have hCI : Integrable C (μ.prod μ) := (L2.integrable_inner (𝕜 := ℂ) (A-B) w).congr he
    rw [L2.inner_def, integral_congr_ae he, integral_prod C hCI]
    apply integral_eq_zero_of_ae
    filter_upwards [hslices] with u hu
    change (∫ v, k u * conj (G (u,v)-g u) ∂μ) = 0
    rw [integral_const_mul, integral_conj, integral_sub hu (integrable_const _)]
    have hav : (∫ v, G (u,v) ∂μ) = g u := gaussian_mean_entire _ (hd u) hu
    simp [hav]
  change photonWeight G 0 = ‖(K.orthogonalProjection A : Lp ℂ 2 (μ.prod μ))‖^2
  rw [hp, squared_norm_toLp hU]
  exact integral_congr_ae (Eventually.of_forall h0)

#print axioms zero_sector_is_vacuum

end OpticalRoughness
