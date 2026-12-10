import OpticalNormLimit
import Mathlib.Data.Nat.Choose.Central

/-! Elementary escape of the relative weights of highly occupied number
states. The recurrence for the central binomial coefficient suffices; no
Stirling asymptotic is needed. -/

open Filter
open scoped Topology

namespace OpticalRoughness

noncomputable def centralWeight (n : ℕ) : ℝ := (n.centralBinom : ℝ)/4^n

theorem central_weight_nonneg (n : ℕ) : 0 ≤ centralWeight n := by unfold centralWeight; positivity

private theorem central_ratio (n : ℕ) :
    centralWeight (n+1) = centralWeight n * ((2*(n:ℝ)+1)/(2*((n:ℝ)+1))) := by
  have he : ((n:ℝ)+1) * ((n+1).centralBinom : ℝ) = 2*(2*(n:ℝ)+1)*(n.centralBinom : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  unfold centralWeight
  rw [pow_succ]
  field_simp
  nlinarith [congrArg (fun b : ℝ => b * (4:ℝ)^n) he]

theorem central_weight_square_bound (n : ℕ) : ((n:ℝ)+1) * centralWeight n^2 ≤ 1 := by
  induction n with
  | zero => norm_num [centralWeight, Nat.centralBinom_zero]
  | succ n ih =>
    rw [central_ratio, Nat.cast_succ, mul_pow, div_pow]
    calc
      _ ≤ ((n:ℝ)+1) * centralWeight n^2 := by
        have hp : 0 < (2*((n:ℝ)+1))^2 := by positivity
        have hr : (((n:ℝ)+1)+1) * (2*(n:ℝ)+1)^2 ≤ ((n:ℝ)+1)*(2*((n:ℝ)+1))^2 := by
          nlinarith [show 0 ≤ (n:ℝ) by positivity]
        have bound := mul_le_mul_of_nonneg_right hr (sq_nonneg (centralWeight n))
        rw [← mul_div_assoc, ← mul_div_assoc]
        apply (div_le_iff₀ hp).2
        nlinarith only [bound]
      _ ≤ _ := ih

theorem central_weight_tends_zero : Tendsto centralWeight atTop (𝓝 0) := by
  have hu : Tendsto (fun n : ℕ => Real.sqrt (1/((n:ℝ)+1))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
  apply squeeze_zero central_weight_nonneg (fun n => ?_) hu
  apply Real.le_sqrt_of_sq_le
  apply (le_div_iff₀ (by positivity : 0 < (n:ℝ)+1)).2
  simpa only [mul_comm] using central_weight_square_bound n

noncomputable def numberProb (n k : ℕ) : ℝ := if k ≤ n then centralWeight k * centralWeight (n-k) else 0

theorem number_prob_escape (k : ℕ) : Tendsto (fun n => numberProb n k) atTop (𝓝 0) := by
  have h := (central_weight_tends_zero.comp (tendsto_sub_atTop_nat k)).const_mul (centralWeight k)
  have hh : Tendsto (fun n => centralWeight k * centralWeight (n-k)) atTop (𝓝 0) := by simpa using h
  apply hh.congr'
  filter_upwards [eventually_ge_atTop k] with n hn
  simp [numberProb, hn]

/-- Escape of every fixed occupation forces the Gaussian overlap to tend to
zero. The geometric factor supplies a single summable majorant in k. -/
theorem escaping_overlap {p : ℕ → ℕ → ℝ} (hp : ∀ n k, 0 ≤ p n k)
    (hs : ∀ n, HasSum (p n) 1) (he : ∀ k, Tendsto (fun n => p n k) atTop (𝓝 0))
    {s : ℝ} (h : 0 < s) (d : ℕ) :
    Tendsto (fun n => diffusionOverlap (p n) s d) atTop (𝓝 0) := by
  have hx : 0 ≤ decay s := sq_nonneg _
  have hx' : decay s < 1 := by unfold decay; rw [div_pow, div_lt_one (by positivity)]; nlinarith
  have hb (n k : ℕ) : p n k ≤ 1 := ((hs n).summable.le_tsum k (fun j _ => hp n j)).trans_eq (hs n).tsum_eq
  have ht : Tendsto (fun n => ∑' k, p n k * decay s^k) atTop (𝓝 (∑' _ : ℕ, (0:ℝ))) := by
    apply tendsto_tsum_of_dominated_convergence (summable_geometric_of_lt_one hx hx')
    · intro k
      simpa using (he k).mul_const (decay s^k)
    · refine Eventually.of_forall fun n k => ?_
      rw [Real.norm_of_nonneg (mul_nonneg (hp n k) (pow_nonneg hx k))]
      exact mul_le_of_le_one_left (pow_nonneg hx _) (hb n k)
  simpa [diffusionOverlap] using ht.div_const ((1+s)^d)

#print axioms central_weight_tends_zero
#print axioms number_prob_escape
#print axioms escaping_overlap

end OpticalRoughness
