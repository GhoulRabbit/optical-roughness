import OpticalSpectrum

/-! From the two diffusion overlaps to the roughness gap, with no finite-support
hypothesis. The even number-sector weights p k correspond to 2k photons. -/

namespace OpticalRoughness

noncomputable def diffusionOverlap (p : ℕ → ℝ) (s : ℝ) (d : ℕ) : ℝ :=
  (∑' k, p k * decay s ^ k) / (1+s)^d

noncomputable def vacuumValue (t : ℝ) (d : ℕ) : ℝ :=
  1 - 2/(1+t)^d + 1/(1+2*t)^d

noncomputable def overlapRoughnessSq (p : ℕ → ℝ) (t : ℝ) (d : ℕ) : ℝ :=
  1 - 2 * diffusionOverlap p t d + diffusionOverlap p (2*t) d

private theorem decay_le_one {s : ℝ} (hs : 0 < s) : decay s ≤ 1 := by
  unfold decay
  rw [div_pow, div_le_one (by positivity)]
  nlinarith

private theorem loss_sum {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) (hs : HasSum p 1)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    Summable (fun k => p (k+1) * (1-x^(k+1))) ∧
    (∑' k, p (k+1) * (1-x^(k+1))) = 1 - ∑' k, p k * x^k := by
  have hw : Summable (fun k => p k * x^k) :=
    .of_nonneg_of_le (fun k => mul_nonneg (hp k) (pow_nonneg hx k))
      (fun k => mul_le_of_le_one_right (hp k) (pow_le_one₀ hx hx')) hs.summable
  have hl : Summable (fun k => p k * (1-x^k)) :=
    (hs.summable.sub hw).congr fun k => by ring
  have hsum : (∑' k, p k * (1-x^k)) = 1 - ∑' k, p k * x^k := calc
    _ = ∑' k, (p k - p k * x^k) := tsum_congr fun k => by ring
    _ = _ := by rw [hs.summable.tsum_sub hw, hs.tsum_eq]
  refine ⟨(summable_nat_add_iff 1).2 hl, ?_⟩
  simpa using hl.tsum_eq_zero_add.symm.trans hsum

/-- The physical overlap combination has exactly the previously verified
weighted spectral excess once the number-sector overlap formula is known. -/
theorem overlap_excess {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) (hs : HasSum p 1)
    {t : ℝ} (ht : 0 < t) (d : ℕ) :
    overlapRoughnessSq p t d - vacuumValue t d = ∑' k, p (k+1) * evenGap t d k := by
  have h₁ := loss_sum (x := decay t) hp hs (sq_nonneg _) (decay_le_one ht)
  have h₂ := loss_sum (x := decay (2*t)) hp hs (sq_nonneg _) (decay_le_one (by positivity : 0 < 2*t))
  symm
  calc
    _ = ∑' k, ((2/(1+t)^d) * (p (k+1) * (1-decay t^(k+1))) -
              (1/(1+2*t)^d) * (p (k+1) * (1-decay (2*t)^(k+1)))) :=
      tsum_congr fun k => by unfold evenGap; ring
    _ = _ := by
      rw [(h₁.1.mul_left (2/(1+t)^d)).tsum_sub (h₂.1.mul_left (1/(1+2*t)^d)), h₁.1.tsum_mul_left,
        h₂.1.tsum_mul_left, h₁.2, h₂.2]
      unfold overlapRoughnessSq diffusionOverlap vacuumValue
      ring

/-- Sharp minimum and equality criterion for normalized diffusion overlaps. -/
theorem overlap_minimum_iff {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) (hs : HasSum p 1)
    {t : ℝ} (ht : 0 < t) (d : ℕ) :
    vacuumValue t d ≤ overlapRoughnessSq p t d ∧
      (overlapRoughnessSq p t d = vacuumValue t d ↔ p 0 = 1) := by
  have h := spectral_minimum_iff_vacuum ht d hp hs
  rw [← overlap_excess hp hs ht d] at h
  exact ⟨sub_nonneg.mp h.1, sub_eq_zero.symm.trans h.2⟩

theorem one_mode_overlap_stability {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) (hs : HasSum p 1) :
    1/6 + (37/54 : ℝ) * (1-p 0) ≤ overlapRoughnessSq p (1/2) 1 := by
  have h := optical_probability_gap hp hs
  rw [← overlap_excess hp hs (by norm_num : (0 : ℝ) < 1/2) 1] at h
  norm_num [vacuumValue] at h
  linarith

#print axioms overlap_excess
#print axioms overlap_minimum_iff
#print axioms one_mode_overlap_stability

end OpticalRoughness
