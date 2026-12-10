import OpticalRoughness
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! The probability-measure step of the pure-state roughness proof.
Index k represents the relative output occupation 2k. The Fourier/beam-splitter
identification of the physical observable with this spectral sum is separate. -/

namespace OpticalRoughness

noncomputable def evenGap (t : ℝ) (d k : ℕ) : ℝ :=
  2 * (1 - decay t ^ (k + 1)) / (1 + t) ^ d -
    (1 - decay (2 * t) ^ (k + 1)) / (1 + 2 * t) ^ d

private theorem evenGap_le_two {t : ℝ} (ht : 0 < t) (d k : ℕ) : evenGap t d k ≤ 2 := by
  have hy : decay (2 * t) ≤ 1 := by
    unfold decay
    rw [div_pow, div_le_one (by positivity)]
    nlinarith
  have hy' := pow_le_one₀ (show 0 ≤ decay (2*t) from sq_nonneg _) hy (n := k+1)
  have hx : 0 ≤ decay t ^ (k+1) := pow_nonneg (sq_nonneg _) _
  have hd : 1 ≤ (1+t)^d := one_le_pow₀ (by linarith)
  unfold evenGap
  refine (sub_le_self _ (div_nonneg (sub_nonneg.mpr hy') (by positivity))).trans ?_
  apply (div_le_iff₀ (by positivity)).2
  linarith

private theorem weighted_summable {p g : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) (hs : Summable p)
    (hg : ∀ k, 0 ≤ g k) (hub : ∀ k, g k ≤ 2) :
    Summable fun k => p (k + 1) * g k := by
  have ht : Summable (fun k => p (k+1)) := (summable_nat_add_iff 1).2 hs
  exact .of_nonneg_of_le (fun k => mul_nonneg (hp _) (hg _))
    (fun k => mul_le_mul_of_nonneg_left (hub k) (hp _)) (ht.mul_right 2)

theorem weighted_even_gap_summable {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) (hs : Summable p)
    {t : ℝ} (ht : 0 < t) (d : ℕ) : Summable fun k => p (k+1) * evenGap t d k :=
  weighted_summable hp hs (fun k => (spectral_gap_pos ht d k).le) (evenGap_le_two ht d)

/-- For normalized even-occupation weights, the spectral excess is nonnegative
and vanishes exactly when the entire mass is at the relative vacuum. -/
theorem spectral_minimum_iff_vacuum {t : ℝ} (ht : 0 < t) (d : ℕ)
    {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) (hs : HasSum p 1) :
    0 ≤ (∑' k, p (k+1) * evenGap t d k) ∧
      ((∑' k, p (k+1) * evenGap t d k) = 0 ↔ p 0 = 1) := by
  have hgap k : 0 < evenGap t d k := spectral_gap_pos ht d k
  have hn k : 0 ≤ p (k+1) * evenGap t d k := mul_nonneg (hp _) (hgap k).le
  have htail : Summable (fun k => p (k+1)) := (summable_nat_add_iff 1).2 hs.summable
  have mass : p 0 + (∑' k, p (k+1)) = 1 := hs.summable.tsum_eq_zero_add.symm.trans hs.tsum_eq
  have hw := weighted_even_gap_summable hp hs.summable ht d
  refine ⟨tsum_nonneg hn, ?_⟩
  constructor
  · intro hz
    have hzero (k : ℕ) : p (k+1) = 0 := by
      have hle := hw.le_tsum k (fun j _ => hn j)
      rw [hz] at hle
      exact (mul_eq_zero.mp (le_antisymm hle (hn k))).resolve_right (hgap k).ne'
    simpa [hzero] using mass
  · intro hv
    have hz : (∑' k, p (k+1)) = 0 := by linarith
    have hzero (k : ℕ) : p (k+1) = 0 := by
      have hle := htail.le_tsum k (fun j _ => hp _)
      rw [hz] at hle
      exact le_antisymm hle (hp _)
    simp [hzero]

/-- The published sharp one-mode coefficient survives summing over the entire
spectrum, including arbitrary infinite photon support. -/
theorem optical_probability_gap {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) (hs : HasSum p 1) :
    (37/54 : ℝ) * (1 - p 0) ≤ ∑' k, p (k+1) * evenGap (1/2) 1 k := by
  have hbound (k : ℕ) : (37/54 : ℝ) ≤ evenGap (1/2) 1 k := by
    have h := optical_gap_lower_bound k
    norm_num [evenGap, decay] at h ⊢
    linarith
  have ht : Summable (fun k => p (k+1)) := (summable_nat_add_iff 1).2 hs.summable
  have mass : p 0 + (∑' k, p (k+1)) = 1 := hs.summable.tsum_eq_zero_add.symm.trans hs.tsum_eq
  have hdiff : 1 - p 0 = ∑' k, p (k+1) := by linarith
  have hw := weighted_even_gap_summable hp hs.summable (by norm_num : (0:ℝ) < 1/2) 1
  rw [hdiff, mul_comm, ← ht.tsum_mul_right]
  exact (ht.mul_right _).tsum_le_tsum (fun k => mul_le_mul_of_nonneg_left (hbound k) (hp _)) hw

#print axioms spectral_minimum_iff_vacuum
#print axioms optical_probability_gap

end OpticalRoughness
