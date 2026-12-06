import Hansen_PSE.Ch09.Edgeworth.DiagonalLinePolynomial

noncomputable section

open Polynomial

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. The coefficients of the scalar line restriction of a fixed
multilinear form have polynomial growth in the offset and direction. -/
theorem edgeworth_diagonal_line_coeff_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (D : ContinuousMultilinearMap ℝ (fun _ : Fin m => E) ℝ) (v w : E) (j : ℕ) :
    |(edgeworthDiagonalLinePolynomial D v w).coeff j| ≤
      (2 : ℝ)^m*‖D‖*(1+‖v‖+‖w‖)^m := by
  let T := 1+‖v‖+‖w‖
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hPoint (s : Finset (Fin m)) : |D (s.piecewise (fun _ => w) (fun _ => v))| ≤ ‖D‖*T^m := by
    have h := D.le_opNorm (s.piecewise (fun _ => w) (fun _ => v))
    rw [Real.norm_eq_abs] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have hProd : (∏ i : Fin m, ‖s.piecewise (fun _ => w) (fun _ => v) i‖) ≤
        ∏ _ : Fin m, T := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro i _
      by_cases hi : i ∈ s
      · simp only [Finset.piecewise_eq_of_mem _ _ _ hi]
        dsimp [T]
        linarith [norm_nonneg v]
      · simp only [Finset.piecewise_eq_of_notMem _ _ _ hi]
        dsimp [T]
        linarith [norm_nonneg w]
    simpa using hProd
  simp only [edgeworthDiagonalLinePolynomial,Polynomial.finsetSum_coeff]
  calc
    _ ≤ ∑ s : Finset (Fin m), |(Polynomial.monomial s.card
        (D (s.piecewise (fun _ => w) (fun _ => v)))).coeff j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Finset (Fin m), ‖D‖*T^m := by
      apply Finset.sum_le_sum
      intro s _
      by_cases hs : s.card = j
      · simpa [Polynomial.coeff_monomial,hs] using hPoint s
      · simp [Polynomial.coeff_monomial,hs]
        positivity
    _ = _ := by simp [Fintype.card_finset,T,mul_assoc]

/-- PSE Theorem 9.11. The scalar line Taylor coefficients depend continuously on the
offset. -/
theorem edgeworth_diagonal_line_coeff_continuous
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (D : ContinuousMultilinearMap ℝ (fun _ : Fin m => E) ℝ) (w : E) (j : ℕ) :
    Continuous (fun v : E => (edgeworthDiagonalLinePolynomial D v w).coeff j) := by
  simp only [edgeworthDiagonalLinePolynomial,Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial]
  apply continuous_finsetSum
  intro s _
  by_cases hs : s.card = j
  · simp only [hs,ite_true]
    apply D.cont.comp
    apply continuous_pi
    intro i
    by_cases hi : i ∈ s
    · simpa [hi] using (continuous_const : Continuous (fun _ : E => w))
    · have hEq : (fun v : E => s.piecewise (fun _ => w) (fun _ => v) i) = id := by
        funext v
        simp [hi]
      rw [hEq]
      exact continuous_id
  · simp only [hs,ite_false]
    exact continuous_const

end Hansen_PSE.Ch09.SmoothEdgeworth
