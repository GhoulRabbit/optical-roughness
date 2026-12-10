import OpticalBargmann
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Prod

/-! Vacuum probability in the Bargmann representation.  The vacuum in the
difference port is the constant function there, so its full subspace consists
of pullbacks from the first port.  Full support upgrades almost-everywhere
equality to pointwise equality for continuous wave functions. -/

open MeasureTheory Filter

namespace OpticalRoughness

variable {E : Type*} [MeasurableSpace E]

private theorem fst_preserving (μ : Measure E) [IsProbabilityMeasure μ] :
    MeasurePreserving Prod.fst (μ.prod μ) μ :=
  ⟨measurable_fst, by simp⟩

noncomputable def vacuumSpace (μ : Measure E) [IsProbabilityMeasure μ] :
    Submodule ℂ (Lp ℂ 2 (μ.prod μ)) :=
  LinearMap.range (Lp.compMeasurePreservingₗᵢ ℂ (E := ℂ) (p := 2) Prod.fst (fst_preserving μ)).toLinearMap

instance vacuumSpaceComplete (μ : Measure E) [IsProbabilityMeasure μ] :
    CompleteSpace (vacuumSpace μ) := by
  apply IsClosed.completeSpace_coe
  exact (Lp.compMeasurePreservingₗᵢ ℂ (E := ℂ) (p := 2) Prod.fst
    (fst_preserving μ)).isometry.isClosedEmbedding.isClosed_range

noncomputable def vacuumProbability (μ : Measure E) [IsProbabilityMeasure μ]
    (ψ : Lp ℂ 2 (μ.prod μ)) : ℝ :=
  ‖(vacuumSpace μ).orthogonalProjection ψ‖ ^ 2

private theorem vacuum_probability_one_iff_mem (μ : Measure E) [IsProbabilityMeasure μ]
    (ψ : Lp ℂ 2 (μ.prod μ)) (hψ : ‖ψ‖ = 1) :
    vacuumProbability μ ψ = 1 ↔ ψ ∈ vacuumSpace μ := by
  let K := vacuumSpace μ
  change ‖K.orthogonalProjection ψ‖^2 = 1 ↔ ψ ∈ K
  constructor
  · intro h
    have pyth := K.orthogonalProjectionFn_norm_sq ψ
    change ‖ψ‖ * ‖ψ‖ =
      ‖ψ - (K.orthogonalProjection ψ : Lp ℂ 2 (μ.prod μ))‖ *
      ‖ψ - (K.orthogonalProjection ψ : Lp ℂ 2 (μ.prod μ))‖ +
      ‖K.orthogonalProjection ψ‖ * ‖K.orthogonalProjection ψ‖ at pyth
    rw [hψ] at pyth
    have hz : ‖ψ - (K.orthogonalProjection ψ : Lp ℂ 2 (μ.prod μ))‖ = 0 := by nlinarith
    exact Submodule.orthogonalProjection_eq_self_iff.mp (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm
  · intro h
    have he := Submodule.orthogonalProjection_eq_self_iff.mpr h
    change ‖(K.orthogonalProjection ψ : Lp ℂ 2 (μ.prod μ))‖ ^ 2 = 1
    simp [he, hψ]

variable [NormedAddCommGroup E] [BorelSpace E]

/-- A continuous wave function lies wholly in the relative vacuum exactly when
it is pointwise independent of the difference coordinate. -/
theorem vacuum_iff_independent (μ : Measure E) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    {G : E × E → ℂ} (hC : Continuous G) (hG : MemLp G 2 (μ.prod μ))
    (hunit : ‖hG.toLp G‖ = 1) :
    vacuumProbability μ (hG.toLp G) = 1 ↔ ∀ u v, G (u,v) = G (u,0) := by
  rw [vacuum_probability_one_iff_mem μ _ hunit]
  constructor
  · rintro ⟨g, hg⟩
    change Lp.compMeasurePreserving Prod.fst (fst_preserving μ) g = hG.toLp G at hg
    have hae : G =ᵐ[μ.prod μ] (fun z => g z.1) := by
      exact hG.coeFn_toLp.symm.trans (hg ▸ Lp.coeFn_compMeasurePreserving g (fst_preserving μ))
    have hslices : ∀ᵐ u ∂μ, ∀ v, G (u,v) = G (u,0) := by
      filter_upwards [Measure.ae_ae_of_ae_prod hae] with u hu
      have h : (fun v => G (u,v)) = fun _ => g u :=
        Measure.eq_of_ae_eq hu (hC.comp (continuous_const.prodMk continuous_id)) continuous_const
      exact fun v => (congrFun h v).trans (congrFun h 0).symm
    intro u v
    have h : (fun x => G (x,v)) = fun x => G (x,0) :=
      Measure.eq_of_ae_eq (hslices.mono fun x hx => hx v)
        (hC.comp (continuous_id.prodMk continuous_const)) (hC.comp (continuous_id.prodMk continuous_const))
    exact congrFun h u
  · intro h
    let g : E → ℂ := fun u => G (u,0)
    have hcomp : g ∘ Prod.fst = G := funext fun z => (h z.1 z.2).symm
    have hgc : Continuous g := hC.comp (continuous_id.prodMk continuous_const)
    have hg : MemLp g 2 μ := by
      have hiff := memLp_map_measure_iff (μ := μ.prod μ) (p := 2) (f := Prod.fst)
        (g := g) hgc.aestronglyMeasurable measurable_fst.aemeasurable
      rw [(fst_preserving μ).map_eq, hcomp] at hiff
      exact hiff.mpr hG
    refine ⟨hg.toLp g, ?_⟩
    change Lp.compMeasurePreserving Prod.fst (fst_preserving μ) (hg.toLp g) = hG.toLp G
    rw [Lp.toLp_compMeasurePreserving]
    apply Lp.ext
    exact (hg.comp_measurePreserving (fst_preserving μ)).coeFn_toLp.trans
      ((Filter.EventuallyEq.of_eq hcomp).trans hG.coeFn_toLp.symm)

variable [NormedSpace ℂ E]

def splitPair (c : ℂ) (F : E → ℂ) (z : E × E) : ℂ :=
  F (c • z.1 + c • z.2) * F (c • z.1 - c • z.2)

/-- For a normalized two-copy output the actual orthogonal vacuum projection has
probability one precisely for exponential inputs. The balanced beam splitter
uses c = 1/√2; rescaling both holomorphic coordinates works for any c ≠ 0. -/
theorem split_vacuum_iff_exponential (μ : Measure E) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    {c : ℂ} (hc : c ≠ 0) {F : E → ℂ}
    (hF : Differentiable ℂ F) (hnon : ∃ z, F z ≠ 0)
    (hpair : MemLp (splitPair c F) 2 (μ.prod μ)) (hnorm : ‖hpair.toLp (splitPair c F)‖ = 1) :
    vacuumProbability μ (hpair.toLp (splitPair c F)) = 1 ↔
      ∃ L : E →L[ℂ] ℂ, F 0 ≠ 0 ∧ ∀ z, F z = F 0 * Complex.exp (L z) := by
  have hC : Continuous (splitPair c F) := by
    unfold splitPair
    exact (hF.continuous.comp ((continuous_fst.const_smul c).add (continuous_snd.const_smul c))).mul
      (hF.continuous.comp ((continuous_fst.const_smul c).sub (continuous_snd.const_smul c)))
  rw [vacuum_iff_independent μ hC hpair hnorm, ← difference_port_iff_exponential hF hnon]
  constructor
  · intro h u v
    simpa [splitPair, hc, pow_two] using h (c⁻¹ • u) (c⁻¹ • v)
  · intro h u v
    simpa [splitPair, pow_two] using h (c • u) (c • v)

#print axioms vacuum_iff_independent
#print axioms split_vacuum_iff_exponential

end OpticalRoughness
