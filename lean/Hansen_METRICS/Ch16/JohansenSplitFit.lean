import Hansen_METRICS.Ch16.JohansenNormalizedPencil
import Hansen_METRICS.Ch16.JohansenSampleRootAssembly

/-! Transport from the observed level design to split Johansen coordinates. -/

noncomputable section

open Matrix
open scoped Matrix

namespace Hansen_METRICS.Ch16

private theorem johansen_reindex_gram_pencil {n m : ℕ} {κ τ : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
    (U : Matrix (Fin n) (Fin m) ℝ) (L : Matrix (Fin n) κ ℝ) (e : τ ≃ κ) :
    johansenGramPencil U (L.submatrix id e) =
      (((johansenGramPencil U L).1).submatrix e e,((johansenGramPencil U L).2).submatrix e e) := by
  have h (A : Matrix (Fin n) (Fin n) ℝ) :
      (L.submatrix id e)ᵀ*A*(L.submatrix id e) = (Lᵀ*A*L).submatrix e e := by
    have h₁ : (L.submatrix id e)ᵀ = Lᵀ.submatrix e id := rfl
    have h₂ : A.submatrix (Equiv.refl (Fin n)) (Equiv.refl (Fin n)) = A := rfl
    rw [h₁,← h₂]
    change Lᵀ.submatrix e (Equiv.refl (Fin n))*A.submatrix (Equiv.refl (Fin n))
      (Equiv.refl (Fin n))*L.submatrix (Equiv.refl (Fin n)) e = _
    rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,h₂]
  apply Prod.ext
  · dsimp only [johansenGramPencil]
    simpa only [Matrix.mul_assoc] using h (U*(Uᵀ*U)⁻¹*Uᵀ)
  · dsimp only [johansenGramPencil]
    simpa only [Matrix.mul_one] using h (1 : Matrix (Fin n) (Fin n) ℝ)

/-- ECON Theorem 16.22. An invertible recoding and relabeling of the observed long regressors
transports the generalized fit to the stationary/integrated split with
the same eigenvalue ordering. -/
theorem johansen_gram_pencil_split_fit {n m r d : ℕ} {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Z : Matrix (Fin n) ι ℝ) (U : Matrix (Fin n) (Fin m) ℝ) (L : Matrix (Fin n) κ ℝ)
    (C : Matrix κ κ ℝ) (hC : IsUnit C) (e : (Fin r ⊕ Fin d) ≃ κ)
    (S : Matrix (Fin n) (Fin r) ℝ) (X : Matrix (Fin n) (Fin d) ℝ)
    (hSplit : (L*C).submatrix id e = Matrix.fromCols S X)
    (V : Matrix κ κ ℝ) (lam : κ → ℝ)
    (hV : let Q := johansenGramPencil (johansenResidualizer Z*U) (johansenResidualizer Z*L)
      Vᵀ*Q.2*V = 1 ∧ Q.1*V = Q.2*V*Matrix.diagonal lam) :
    let M := johansenResidualizer Z
    let Q := johansenGramPencil (M*U) (Matrix.fromCols (M*S) (M*X))
    ∃ W : Matrix (Fin r ⊕ Fin d) (Fin r ⊕ Fin d) ℝ,
      Wᵀ*Q.2*W = 1 ∧ Q.1*W = Q.2*W*Matrix.diagonal (lam ∘ e) := by
  intro M Q
  let Q' := johansenGramPencil (M*U) ((M*L)*C)
  let W' := C⁻¹*V
  have hFit' : W'ᵀ*Q'.2*W' = 1 ∧ Q'.1*W' = Q'.2*W'*Matrix.diagonal lam :=
    johansen_gram_pencil_recoded_fit (M*U) (M*L) C V hC lam hV.1 hV.2
  have hL : ((M*L)*C).submatrix id e = Matrix.fromCols (M*S) (M*X) := by
    rw [Matrix.mul_assoc]
    have hProd :
        (M*(L*C)).submatrix id e = M*((L*C).submatrix id e) := by
      symm
      have he := Matrix.submatrix_mul_equiv M (L*C) id (Equiv.refl (Fin n)) e
      change M.submatrix id id * (L*C).submatrix id e = _ at he
      rw [Matrix.submatrix_id_id] at he
      exact he
    rw [hProd,hSplit,Matrix.mul_fromCols]
  have hQ : Q = (Q'.1.submatrix e e,Q'.2.submatrix e e) := by
    change johansenGramPencil (M*U) (Matrix.fromCols (M*S) (M*X)) = _
    rw [← hL]
    exact johansen_reindex_gram_pencil (M*U) ((M*L)*C) e
  let W := W'.submatrix e e
  refine ⟨W,?_⟩
  rw [hQ]
  dsimp only [W,Prod.fst,Prod.snd]
  have ht : (W'.submatrix e e)ᵀ = (W'ᵀ).submatrix e e := rfl
  rw [ht]
  simp only [Matrix.submatrix_mul_equiv,← Matrix.submatrix_diagonal_equiv,hFit'.1,hFit'.2,
    Matrix.submatrix_one_equiv,and_self]

end Hansen_METRICS.Ch16
