import Hansen_METRICS.Ch29.Ridge
import Hansen_METRICS.Ch04.FiniteSampleAndGaussMarkov

noncomputable section

open Matrix Set MeasureTheory ProbabilityTheory

namespace Hansen_METRICS.Ch29

/-- ECON Result (29.6 conditional bias and variance of ridge). With design held fixed,
the normal-equations estimator has the ridge shrinkage bias and the transformed error covariance. -/
theorem result_29_6_conditional_bias_variance_ridge {n k : ℕ}
    (X : Matrix (Fin n) (Fin k) ℝ) (β : Fin k → ℝ) {lam : ℝ} (hlam : 0 < lam)
    {P : Measure (Fin n → ℝ)} [IsProbabilityMeasure P] (D : Matrix (Fin n) (Fin n) ℝ)
    (hL2 : ∀ i : Fin n, MemLp (fun e => e i) 2 P)
    (hmean : ∀ i : Fin n, (∫ e, e i ∂P) = 0)
    (hcov : ∀ i j : Fin n, cov[fun e => e i, fun e => e j; P] = D i j) :
    let B := ridgeGram X lam
    let b := fun e => ridgeCoef X (X *ᵥ β + e) lam
    (∀ j : Fin k, (∫ e, b e j ∂P) - β j = -lam * (B⁻¹ *ᵥ β) j) ∧
    (∀ i j : Fin k, cov[fun e => b e i, fun e => b e j; P] =
      (B⁻¹ * Xᵀ * D * X * B⁻¹) i j) := by
  let B := ridgeGram X lam
  let A := B⁻¹ * Xᵀ
  let w := A *ᵥ (X *ᵥ β)
  have hBunit := (result_29_5_full_rank_ridge_inverse X hlam).2.1
  have hBdet := (Matrix.isUnit_iff_isUnit_det B).mp hBunit
  have hb (e : Fin n → ℝ) : ridgeCoef X (X *ᵥ β + e) lam = w + A *ᵥ e := by
    change B⁻¹ *ᵥ (Xᵀ *ᵥ (X *ᵥ β + e)) = _
    rw [mulVec_mulVec, mulVec_add]
  have hRow (j : Fin k) :
      (fun e : Fin n → ℝ => (A *ᵥ e) j) = fun e => ∑ i : Fin n, A j i * e i := by
    funext e
    rfl
  have hInt (j : Fin k) : Integrable (fun e => (A *ᵥ e) j) P := by
    rw [hRow]
    exact integrable_finsetSum _ fun i _ => ((hL2 i).integrable one_le_two).const_mul _
  have hMeanA (j : Fin k) : (∫ e, (A *ᵥ e) j ∂P) = 0 := by
    rw [hRow, integral_finsetSum _ (fun i _ => ((hL2 i).integrable one_le_two).const_mul _)]
    simp [integral_const_mul, hmean]
  have hBias : w - β = (-lam) • (B⁻¹ *ᵥ β) := by
    have hG : Xᵀ * X = B - lam • 1 := by simp [B, ridgeGram]
    change (B⁻¹ * Xᵀ) *ᵥ (X *ᵥ β) - β = _
    rw [mulVec_mulVec, Matrix.mul_assoc, ← mulVec_mulVec, hG, sub_mulVec, smul_mulVec,
      one_mulVec, mulVec_sub, mulVec_mulVec, nonsing_inv_mul _ hBdet, one_mulVec,
      mulVec_smul, sub_sub_cancel_left]
    rw [neg_smul]
  have hSymm : B⁻¹ᵀ = B⁻¹ := by
    rw [transpose_nonsing_inv]
    simp [B, ridgeGram, transpose_mul]
  refine ⟨?_, ?_⟩
  · intro j
    simp_rw [hb, Pi.add_apply]
    rw [integral_add (integrable_const _) (hInt j), hMeanA, integral_const, probReal_univ,
      one_smul, add_zero]
    exact congrFun hBias j
  · intro i j
    simp_rw [hb, Pi.add_apply]
    rw [covariance_const_add_left (hInt i), covariance_const_add_right (hInt j),
      Ch04.result_4_6_covariance_linear_transformation A hL2 hcov]
    simp [A, transpose_mul, hSymm, Matrix.mul_assoc]
    rfl

end Hansen_METRICS.Ch29

