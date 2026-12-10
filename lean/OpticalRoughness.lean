import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Spectral comparison for the two Gaussian diffusion overlaps in optical roughness. -/

namespace OpticalRoughness

/-- Ratio of successive even levels in the relative-mode diffusion overlap. -/
noncomputable def decay (s : ℝ) : ℝ := ((s - 1) / (s + 1)) ^ 2

private theorem one_sub_decay {s : ℝ} (hs : 0 < s) :
    1 - decay s = 4 * s / (s + 1) ^ 2 := by
  unfold decay
  have hd : s + 1 ≠ 0 := by linarith
  field_simp [hd]
  ring

private theorem decay_lt_one {s : ℝ} (hs : 0 < s) : decay s < 1 := by
  have h : 0 < 1 - decay s := by rw [one_sub_decay hs]; positivity
  linarith

private theorem power_loss_lt_double {x y : ℝ} (hx : 0 ≤ x) (hx' : x < 1)
    (hy : 0 ≤ y) (hstep : 1 - y < 2 * (1 - x)) (k : ℕ) :
    1 - y ^ (k + 1) < 2 * (1 - x ^ (k + 1)) := by
  by_cases hxy : x ≤ y
  · have hp := pow_le_pow_left₀ hx hxy (k + 1)
    have hlt : x ^ (k + 1) < 1 := pow_lt_one₀ hx hx' (Nat.succ_ne_zero k)
    linarith
  · have hyx : y ≤ x := le_of_lt (lt_of_not_ge hxy)
    induction k with
    | zero => simpa using hstep
    | succ k ih =>
      have h₁ := mul_le_mul_of_nonneg_left ih.le hy
      have hp : x ^ (k + 1) < 1 := pow_lt_one₀ hx hx' (Nat.succ_ne_zero k)
      have h₂ := mul_le_mul_of_nonneg_right hyx (show 0 ≤ 2 * (1 - x ^ (k + 1)) by linarith)
      rw [pow_succ' y (k + 1), pow_succ' x (k + 1)]
      linarith only [h₁, h₂, hstep]

/-- The coefficient of each positive even occupation in the excess over vacuum
is positive at every diffusion scale and in every mode dimension. The photon
number represented by `k` is `2 * (k + 1)`. -/
theorem spectral_gap_pos {t : ℝ} (ht : 0 < t) (d k : ℕ) :
    0 < 2 * (1 - decay t ^ (k + 1)) / (1 + t) ^ d -
      (1 - decay (2 * t) ^ (k + 1)) / (1 + 2 * t) ^ d := by
  have ht₂ : 0 < 2 * t := by positivity
  have hstep : 1 - decay (2 * t) < 2 * (1 - decay t) := by
    calc
      1 - decay (2 * t) = 8 * t / (2 * t + 1) ^ 2 := by rw [one_sub_decay ht₂]; ring
      _ < 8 * t / (t + 1) ^ 2 := by
        apply div_lt_div_of_pos_left (by positivity) (by positivity)
        nlinarith [sq_nonneg t]
      _ = 2 * (1 - decay t) := by rw [one_sub_decay ht]; ring
  have hloss := power_loss_lt_double (sq_nonneg _) (decay_lt_one ht)
    (show 0 ≤ decay (2 * t) from sq_nonneg _) hstep k
  have hnum : 0 ≤ 1 - decay (2 * t) ^ (k + 1) := sub_nonneg.mpr
    (pow_lt_one₀ (show 0 ≤ decay (2 * t) from sq_nonneg _)
      (decay_lt_one ht₂) (Nat.succ_ne_zero k)).le
  have hden : (1 + t) ^ d ≤ (1 + 2 * t) ^ d :=
    pow_le_pow_left₀ (by positivity) (by linarith) d
  have hscale := div_le_div_of_nonneg_left hnum (show 0 < (1 + t) ^ d by positivity) hden
  exact sub_pos.mpr (hscale.trans_lt ((div_lt_div_iff_of_pos_right (by positivity)).2 hloss))

/-- At the optical scale in one mode the least positive-level coefficient is 37/54. -/
theorem optical_gap_lower_bound (k : ℕ) :
    (37 : ℝ) / 54 ≤ 2 * (2 / 3) * (1 - (1 / 9 : ℝ) ^ (k + 1)) - 1 / 2 := by
  have hp : (1 / 9 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [pow_succ]
  linarith

theorem optical_gap_at_two_photons :
    2 * (2 / 3) * (1 - (1 / 9 : ℝ) ^ 1) - 1 / 2 = 37 / 54 := by norm_num

end OpticalRoughness

#print axioms OpticalRoughness.spectral_gap_pos
#print axioms OpticalRoughness.optical_gap_lower_bound
#print axioms OpticalRoughness.optical_gap_at_two_photons
