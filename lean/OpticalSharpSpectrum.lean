import OpticalOverlaps
import Mathlib.Analysis.SpecificLimits.Basic

/-! The optimal lower bound on the positive even spectrum at an arbitrary
diffusion scale. The two candidates are the first level and the limit at
infinite occupation. -/

open Filter Set
open scoped Topology

namespace OpticalRoughness

private noncomputable def level (P Q x y : ℝ) (k : ℕ) : ℝ := P*(1-x^k)-Q*(1-y^k)

private theorem level_step (P Q x y : ℝ) (k : ℕ) :
    level P Q x y (k+1) - level P Q x y k = P*(1-x)*x^k-Q*(1-y)*y^k := by
  unfold level
  rw [pow_succ, pow_succ]
  ring

private theorem min_endpoints_le_level {P Q x y : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hfirst : Q*(1-y) ≤ P*(1-x)) (n : ℕ) :
    min (level P Q x y 1) (P-Q) ≤ level P Q x y (n+1) := by
  induction n with
  | zero => exact min_le_left _ _
  | succ n ih =>
    let j := n+1
    have hjx : 0 ≤ x^j := pow_nonneg hx j
    have hjy : 0 ≤ y^j := pow_nonneg hy j
    have hstep := level_step P Q x y j
    change min _ _ ≤ level P Q x y (j+1)
    by_cases hyx : y ≤ x
    · have hmul := mul_le_mul hfirst (pow_le_pow_left₀ hy hyx j) hjy (mul_nonneg hP (sub_nonneg.mpr hx'))
      exact ih.trans (by linarith only [hstep, hmul])
    · have hxy := le_of_lt (lt_of_not_ge hyx)
      by_cases hbelow : P*x^j ≤ Q*y^j
      · have hm := mul_le_mul hbelow hxy hx (mul_nonneg hQ hjy)
        apply (min_le_right _ _).trans
        unfold level
        rw [pow_succ x j, pow_succ y j]
        linarith only [hm]
      · have hmul := mul_le_mul (show Q*y^j ≤ P*x^j from le_of_lt (lt_of_not_ge hbelow))
          (show 1-y ≤ 1-x by linarith) (sub_nonneg.mpr hy') (mul_nonneg hP hjx)
        exact ih.trans (by linarith only [hstep, hmul])

private theorem dec_lt {s : ℝ} (hs : 0 < s) : decay s < 1 := by
  unfold decay
  rw [div_pow, div_lt_one (by positivity)]
  nlinarith

/-- Both endpoints are forced by the spectrum. This statement concerns the
spectrum; existence of pure-state witnesses is a separate requirement. -/
theorem sharp_even_spectrum {t : ℝ} (ht : 0 < t) (d : ℕ) :
    IsGLB (Set.range (evenGap t d))
      (min (evenGap t d 0) (2/(1+t)^d - 1/(1+2*t)^d)) := by
  let P := 2/(1+t)^d
  let Q := 1/(1+2*t)^d
  let x := decay t
  let y := decay (2*t)
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hx : 0 ≤ x := sq_nonneg _
  have hy : 0 ≤ y := sq_nonneg _
  have hx' : x < 1 := dec_lt ht
  have hy' : y < 1 := dec_lt (by positivity : 0 < 2*t)
  have he (k : ℕ) : evenGap t d k = level P Q x y (k+1) := by
    unfold evenGap level P Q x y
    ring
  have hf : Q*(1-y) ≤ P*(1-x) := by
    have h : 0 < evenGap t d 0 := spectral_gap_pos ht d 0
    rw [he] at h
    simpa [level, sub_pos] using h.le
  have hlim : Tendsto (evenGap t d) atTop (𝓝 (P-Q)) := by
    have h₁ := (tendsto_pow_atTop_nhds_zero_of_lt_one hx hx').comp (tendsto_add_atTop_nat 1)
    have h₂ := (tendsto_pow_atTop_nhds_zero_of_lt_one hy hy').comp (tendsto_add_atTop_nat 1)
    have h := ((tendsto_const_nhds (x := P)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h₁)).sub
      ((tendsto_const_nhds (x := Q)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h₂))
    change Tendsto (fun k => evenGap t d k) atTop (𝓝 (P-Q))
    simp_rw [he]
    simpa only [Function.comp_apply, sub_zero, mul_one, level] using h
  constructor
  · rintro _ ⟨k, rfl⟩
    rw [he, he]
    exact min_endpoints_le_level hP hQ hx hx'.le hy hy'.le hf k
  · intro c hc
    apply le_min (hc (Set.mem_range_self 0))
    exact ge_of_tendsto hlim (Eventually.of_forall fun k => hc (Set.mem_range_self k))

#print axioms sharp_even_spectrum

end OpticalRoughness
