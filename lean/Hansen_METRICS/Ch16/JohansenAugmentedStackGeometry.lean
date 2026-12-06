import Hansen_METRICS.Ch16.JohansenCorrectionInLags
import Hansen_METRICS.Ch16.JohansenObservedSplitFit

/-! An unrestricted intercept extends the stationary stack by one column. -/

noncomputable section

open Matrix Finset
open scoped Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. Append the unrestricted intercept to the observed stationary stack. -/
def johansenStationaryStackWithIntercept {n s : ℕ} (W : Matrix (Fin n) (Fin s) ℝ) :
    Matrix (Fin n) (Fin (s+1)) ℝ :=
  (Matrix.fromCols W (fun _ _ => 1 : Matrix (Fin n) (Fin 1) ℝ)).submatrix id finSumFinEquiv.symm

/-- ECON Theorem 16.22. The augmented lag selector retains the unrestricted intercept. -/
def johansenLagSelectorWithIntercept {s q : ℕ} (R : Matrix (Fin s) (Fin q) ℝ) :
    Matrix (Fin (s+1)) (Fin (q+1)) ℝ :=
  (Matrix.fromBlocks R 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm

/-- ECON Theorem 16.22. The cointegrating columns exclude the unrestricted intercept. -/
def johansenCointegrationSelectorWithIntercept {s r : ℕ} (L : Matrix (Fin s) (Fin r) ℝ) :
    Matrix (Fin (s+1)) (Fin r) ℝ :=
  (Matrix.fromRows L (0 : Matrix (Fin 1) (Fin r) ℝ)).submatrix finSumFinEquiv.symm id

/-- ECON Theorem 16.22. The two selectors give the exact observed nuisance and cointegrating
columns after augmenting the stationary stack. -/
theorem johansen_intercept_stack_selectors {n s q r : ℕ} (W : Matrix (Fin n) (Fin s) ℝ)
    (R : Matrix (Fin s) (Fin q) ℝ) (L : Matrix (Fin s) (Fin r) ℝ) :
    johansenStationaryStackWithIntercept W*johansenLagSelectorWithIntercept R =
      johansenStationaryStackWithIntercept (W*R) ∧
    johansenStationaryStackWithIntercept W*johansenCointegrationSelectorWithIntercept L = W*L := by
  let e : Fin (s+1) ≃ (Fin s ⊕ Fin 1) := finSumFinEquiv.symm
  let f : Fin (q+1) ≃ (Fin q ⊕ Fin 1) := finSumFinEquiv.symm
  let O : Matrix (Fin n) (Fin 1) ℝ := fun _ _ => 1
  let B := Matrix.fromCols W O
  let C := Matrix.fromBlocks R 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let D := Matrix.fromRows L (0 : Matrix (Fin 1) (Fin r) ℝ)
  constructor
  · change B.submatrix id e*C.submatrix e f = (Matrix.fromCols (W*R) O).submatrix id f
    rw [Matrix.submatrix_mul_equiv,Matrix.fromCols_mul_fromBlocks]
    simp only [Matrix.mul_zero,Matrix.mul_one,add_zero,zero_add]
  · change B.submatrix id e*D.submatrix e id = W*L
    rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_id_id,Matrix.fromCols_mul_fromRows,Matrix.mul_zero,add_zero]

/-- ECON Theorem 16.22. Observed short-run columns are the vectorized difference lags and
the appended intercept, in a fixed index order. -/
theorem johansen_intercept_short_design_reindex {m p n : ℕ}
    (model : JohansenDeterministic) (hModel : model.shortColumns = 1)
    (Y : ℤ → EuclideanSpace ℝ (Fin m)) :
    let L := johansenLagDesign n p Y
    let e : Fin (p*m+1) ≃ ((Fin p × Fin m) ⊕ Fin model.shortColumns) :=
      finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm (finCongr hModel.symm))
    (johansenShortDesign n p model Y).submatrix id e =
      johansenStationaryStackWithIntercept
        (L.submatrix id (finProdFinEquiv.symm : Fin (p*m) ≃ Fin p × Fin m)) := by
  intro L e
  funext i j
  let f : (Fin (p*m) ⊕ Fin 1) ≃ Fin (p*m+1) := finSumFinEquiv
  obtain ⟨j,rfl⟩ := f.surjective j
  cases j with
  | inl j =>
    have hj : e (f (Sum.inl j)) = Sum.inl (finProdFinEquiv.symm j) := by
      simp [e,f]
    simp only [Matrix.submatrix_apply,id_eq,hj,johansenStationaryStackWithIntercept,f,
      Equiv.symm_apply_apply,L,johansenShortDesign,Sum.elim_inl]
    let k : Fin p × Fin m := finProdFinEquiv.symm j
    change (Y ((i.val:ℤ)+p+1-k.1.val-1)-Y ((i.val:ℤ)+p+1-k.1.val-2)).ofLp k.2 =
      (Y ((i.val:ℤ)+p-k.1.val)-Y ((i.val:ℤ)+p-k.1.val-1)).ofLp k.2
    rw [show (i.val:ℤ)+p+1-k.1.val-1 = (i.val:ℤ)+p-k.1.val by omega,
      show (i.val:ℤ)+p+1-k.1.val-2 = (i.val:ℤ)+p-k.1.val-1 by omega]
  | inr j =>
    have hj : e (f (Sum.inr j)) = Sum.inr (finCongr hModel.symm j) := by
      simp [e,f]
    simp only [Matrix.submatrix_apply,id_eq,hj,johansenStationaryStackWithIntercept,f,
      Equiv.symm_apply_apply,johansenShortDesign,Sum.elim_inr]
    rfl

/-- ECON Theorem 16.22. Reindex the actual short-run sample design as its vectorized lag
columns followed by the unrestricted intercept. -/
theorem johansen_intercept_short_residualizer {m p n : ℕ}
    (model : JohansenDeterministic) (hModel : model.shortColumns = 1)
    (Y : ℤ → EuclideanSpace ℝ (Fin m)) :
    let L := johansenLagDesign n p Y
    johansenResidualizer (johansenShortDesign n p model Y) =
      johansenResidualizer (johansenStationaryStackWithIntercept
        (L.submatrix id (finProdFinEquiv.symm : Fin (p*m) ≃ Fin p × Fin m))) := by
  intro L
  rw [← johansen_intercept_short_design_reindex model hModel Y,
    johansen_short_reindex_residualizer]
end Hansen_METRICS.Ch16
