import Hansen_PSE.Ch09.Edgeworth.BoundaryCoefficientGrowth

noncomputable section

open Polynomial MeasureTheory

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. A family of uniformly bounded degree has one envelope for all its
coefficients whenever each coefficient has polynomial growth. -/
theorem edgeworth_bounded_degree_coefficients_uniform_growth
    {d N : ℕ} {P : (Fin d → ℝ) → Polynomial ℝ}
    (hD : ∀ y, (P y).natDegree ≤ N)
    (hCo : ∀ j, edgeworthCoefficientGrowth (fun y => (P y).coeff j)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ p : ℕ, ∀ (y : Fin d → ℝ) (j : ℕ),
      |(P y).coeff j| ≤ C*(1+‖y‖)^p := by
  classical
  choose c hc p hp using fun j : Fin (N+1) => (hCo j).2
  let C := 1+∑ j, c j
  let q := ∑ j, p j
  have hC : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => hc _)
  refine ⟨C,hC,q,fun y j => ?_⟩
  by_cases hj : j < N+1
  · let j' : Fin (N+1) := ⟨j,hj⟩
    have hC' : c j' ≤ C := (Finset.single_le_sum (f := c) (fun _ _ => hc _)
      (Finset.mem_univ j')).trans (le_add_of_nonneg_left zero_le_one)
    have hq : p j' ≤ q := Finset.single_le_sum (f := p)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j')
    exact (hp j' y).trans (mul_le_mul hC'
      (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg y)) hq)
      (by positivity) (by linarith))
  · have hd := hD y
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (P y).natDegree < j),abs_zero]
    positivity

/-- PSE Theorem 9.11. Uniform polynomial growth of a bounded-degree family in its
orthogonal parameters and its scalar argument. -/
theorem edgeworth_bounded_degree_eval_uniform_growth
    {d N : ℕ} {P : (Fin d → ℝ) → Polynomial ℝ}
    (hD : ∀ y, (P y).natDegree ≤ N)
    (hCo : ∀ j, edgeworthCoefficientGrowth (fun y => (P y).coeff j)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ p : ℕ, ∀ (y : Fin d → ℝ) (x : ℝ),
      |(P y).eval x| ≤ C*(1+‖y‖)^p*(1+|x|)^N := by
  obtain ⟨C,hC,p,hB⟩ := edgeworth_bounded_degree_coefficients_uniform_growth hD hCo
  have hCN : 1 ≤ ((N : ℝ)+1)*C := by
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  refine ⟨((N : ℝ)+1)*C,hCN,p,fun y x => ?_⟩
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_iff.2 (hD y))]
  calc
    _ ≤ ∑ j ∈ Finset.range (N+1), |(P y).coeff j*x^j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Finset.range (N+1), C*(1+‖y‖)^p*(1+|x|)^N := by
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul,abs_pow]
      have hN : j ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      exact mul_le_mul (hB y j)
        ((pow_le_pow_left₀ (abs_nonneg x) (le_add_of_nonneg_left zero_le_one) j).trans
          (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg x)) hN))
        (by positivity) (by positivity)
    _ = _ := by simp [mul_assoc, Nat.cast_add]

end Hansen_PSE.Ch09.SmoothEdgeworth
