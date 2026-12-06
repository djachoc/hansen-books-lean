import Hansen_METRICS.Ch16.JohansenTrailingDeterministic
import Hansen_METRICS.Ch16.GrangerComplements
import Hansen_METRICS.Ch16.VARInnovationLinear

/-! Full innovation coordinates with a standardized integrated tail. -/

noncomputable section

open Matrix
open scoped Matrix MatrixOrder

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. An invertible transform of the cointegrating complement embeds into
an invertible transformation of all innovation coordinates. Its trailing
rows are the requested standardized integrated innovations. -/
theorem johansen_trailing_innovation_recode {m r : ℕ} (hr : r ≤ m)
    (A : Matrix (Fin m) (Fin r) ℝ) (Ap : Matrix (Fin m) (Fin (m-r)) ℝ)
    (hA : A.rank = r) (hAp : Ap.rank = m-r) (hOrth : Apᵀ*A = 0)
    (F : Matrix (Fin (m-r)) (Fin (m-r)) ℝ) (hF : IsUnit F)
    (Sigma : Matrix (Fin m) (Fin m) ℝ) (hSigma : Sigma.PosDef)
    (hCov : F*(Apᵀ*Sigma*Ap)*Fᵀ = 1) :
    ∃ H : Matrix (Fin m) (Fin m) ℝ, IsUnit H ∧
      let f := johansenTrailingIndex hr 0
      H.submatrix f id = F*Apᵀ ∧
      (H*Sigma*Hᵀ).PosDef ∧
      (H*Sigma*Hᵀ).submatrix f f = 1 ∧
      (H*A).submatrix f id = 0 ∧
      (H*A).rank = r := by
  let D := Ap*Fᵀ
  let H := grangerRowStack hr A D
  let f : Fin (m-r) → Fin m := johansenTrailingIndex hr 0
  have hFt : IsUnit Fᵀ := (Matrix.isUnit_iff_isUnit_det _).mpr (by
    rw [Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hF)
  have hD : D.rank = m-r := by
    apply (Ch07.matrix_rank_eq_iff_injective_mulVec _).mpr
    have h₁ := (Ch07.matrix_rank_eq_iff_injective_mulVec _).mp hAp
    have h₂ := Matrix.mulVec_injective_iff_isUnit.mpr hFt
    exact fun x y h => h₂ (h₁ (by simpa only [D,Matrix.mulVec_mulVec] using h))
  have hAD : Aᵀ*D = 0 := by
    have h := congrArg Matrix.transpose hOrth
    have hA' : Aᵀ*Ap = 0 := by
      simpa only [Matrix.transpose_mul,Matrix.transpose_zero,Matrix.transpose_transpose] using h
    dsimp only [D]
    rw [← Matrix.mul_assoc,hA',Matrix.zero_mul]
  have hH : IsUnit H := granger_rowStack_isUnit hr A D hA hD hAD
  have hTail : H.submatrix f id = F*Apᵀ := by
    have h₁ : H.submatrix f id = Dᵀ := by
      funext i j
      have hf : (f i).val = r+i.val := rfl
      have hi : ¬(f i).val < r := by omega
      simp only [H,Matrix.submatrix_apply,grangerRowStack,Matrix.of_apply,dite_eq_right hi,id_eq,
        Matrix.transpose_apply]
      congr 1
      apply Fin.ext
      change (f i).val-r=i.val
      rw [hf]
      omega
    rw [h₁,show D = Ap*Fᵀ from rfl,Matrix.transpose_mul,Matrix.transpose_transpose]
  have hFac {k : ℕ} (C : Matrix (Fin m) (Fin k) ℝ) :
      (H*C).submatrix f id = (H.submatrix f id)*C := by
    funext i j
    rfl
  have hSigmaH : (H*Sigma*Hᵀ).PosDef := by
    have hHt : IsUnit Hᵀ := (Matrix.isUnit_iff_isUnit_det _).mpr (by
      rw [Matrix.det_transpose]
      exact (Matrix.isUnit_iff_isUnit_det _).mp hH)
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.transpose_transpose] using
      hSigma.conjTranspose_mul_mul_same (Matrix.mulVec_injective_iff_isUnit.mpr hHt)
  have hCovH : (H*Sigma*Hᵀ).submatrix f f = 1 := by
    have hEq : (H*Sigma*Hᵀ).submatrix f f = (H.submatrix f id)*Sigma*(H.submatrix f id)ᵀ := by
      funext i j
      rfl
    rw [hEq,hTail,Matrix.transpose_mul,Matrix.transpose_transpose]
    simpa only [Matrix.mul_assoc] using hCov
  have hHA : (H*A).rank = r := by
    apply (Ch07.matrix_rank_eq_iff_injective_mulVec _).mpr
    have h₁ := (Ch07.matrix_rank_eq_iff_injective_mulVec _).mp hA
    have h₂ := Matrix.mulVec_injective_iff_isUnit.mpr hH
    exact fun x y h => h₁ (h₂ (by simpa only [Matrix.mulVec_mulVec] using h))
  refine ⟨H,hH,hTail,hSigmaH,hCovH,?_,hHA⟩
  rw [hFac,hTail,Matrix.mul_assoc,hOrth,Matrix.mul_zero]

/-- ECON Theorem 16.22. Whitening the complement covariance gives the full response recoding
of the preceding theorem without any extra population hypothesis. -/
theorem johansen_exists_trailing_innovation_whitener {m r : ℕ}
    (Ap : Matrix (Fin m) (Fin (m-r)) ℝ) (hAp : Ap.rank = m-r)
    (Sigma : Matrix (Fin m) (Fin m) ℝ) (hSigma : Sigma.PosDef) :
    ∃ F : Matrix (Fin (m-r)) (Fin (m-r)) ℝ, IsUnit F ∧ F*(Apᵀ*Sigma*Ap)*Fᵀ = 1 := by
  have h : (Apᵀ*Sigma*Ap).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hSigma.conjTranspose_mul_mul_same ((Ch07.matrix_rank_eq_iff_injective_mulVec _).mp hAp)
  obtain ⟨hU,_,_,hCov⟩ := vectorVAR_covariance_whiten h
  exact ⟨_,Matrix.isUnit_nonsing_inv_iff.mpr hU,hCov⟩

end Hansen_METRICS.Ch16
