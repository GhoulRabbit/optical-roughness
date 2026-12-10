import OpticalRays

/-! Evaluation of the relative homogeneous components for a finite
polynomial on a complex ray. -/

open MeasureTheory Filter Finset
open scoped ComplexConjugate

namespace OpticalRoughness

private theorem phase_power_mean (k : ℕ) :
    (∫ θ, circleMap 0 1 θ ^ k ∂angleMeasure) = (0 : ℂ)^k := by
  have h := phase_circle_mean (fun z : ℂ => z^k) (differentiable_id.pow k)
  rw [angle_integral, h, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne')]

private theorem phase_cancel (m j : ℕ) (θ : ℝ) :
    conj (circleMap 0 1 θ)^m * (circleMap 0 1 θ)^(m+j) = (circleMap 0 1 θ)^j := by
  rw [pow_add, ← mul_assoc, ← mul_pow, Complex.conj_mul']
  simp only [norm_circleMap_zero, abs_one, Complex.ofReal_one, one_pow, one_mul]

theorem angular_monomial (m n : ℕ) : angularCoeff (fun z => z^n) m = if n=m then 1 else 0 := by
  let z := circleMap 0 1
  by_cases hmn : m ≤ n
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hmn
    simp only [angularCoeff, phase_cancel, phase_power_mean]
    by_cases hj : j=0 <;> simp [hj]
  · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt (lt_of_not_ge hmn))
    have hp (θ : ℝ) : conj (z θ)^m * z θ^n = conj (z θ^j) := by
      have h := congrArg (starRingEnd ℂ) (phase_cancel n j θ)
      rw [hj]
      simpa only [map_mul, map_pow, starRingEnd_self_apply, mul_comm, z] using h
    have hne : j ≠ 0 := by omega
    change (∫ θ, conj (z θ)^m * z θ^n ∂angleMeasure) = _
    simp only [hp, integral_conj]
    rw [show (∫ θ, z θ^j ∂angleMeasure) = (0:ℂ)^j from phase_power_mean j]
    simp [hne, show n ≠ m by omega]

theorem angular_even_polynomial (N k : ℕ) (c : ℕ → ℂ) :
    angularCoeff (fun z => ∑ j ∈ range (N+1), c j * z^(2*j)) (2*k) =
      if k ≤ N then c k else 0 := by
  let z := circleMap 0 1
  let V (j : ℕ) (θ : ℝ) := c j * (conj (z θ)^(2*k) * z θ^(2*j))
  have hz (θ : ℝ) : ‖z θ‖ = 1 := by simp [z]
  have hv (j : ℕ) : Integrable (V j) angleMeasure := by
    have hC : Continuous (V j) := continuous_const.mul
      (((Complex.continuous_conj.comp (continuous_circleMap 0 1)).pow _).mul ((continuous_circleMap 0 1).pow _))
    apply (integrable_const ‖c j‖).mono' hC.aestronglyMeasurable
    exact Eventually.of_forall fun θ => by simp [V, norm_mul, norm_pow, RCLike.norm_conj, hz]
  have hp (θ : ℝ) : conj (z θ)^(2*k) * (∑ j ∈ range (N+1), c j * z θ^(2*j)) =
      ∑ j ∈ range (N+1), V j θ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by unfold V; ring
  have hterm (j : ℕ) : (∫ θ, V j θ ∂angleMeasure) = if j = k then c k else 0 := by
    rw [show (∫ θ, V j θ ∂angleMeasure) = c j * angularCoeff (fun w => w^(2*j)) (2*k) from integral_const_mul _ _,
      angular_monomial]
    by_cases h : j=k
    · simp [h]
    · simp [h]
  change (∫ θ, conj (z θ)^(2*k) * (∑ j ∈ range (N+1), c j * z θ^(2*j)) ∂angleMeasure) = _
  simp_rw [hp]
  rw [integral_finset_sum _ (fun j _ => hv j)]
  simp only [hterm, Finset.sum_ite_eq', mem_range, Nat.lt_succ_iff]

#print axioms angular_even_polynomial

end OpticalRoughness
