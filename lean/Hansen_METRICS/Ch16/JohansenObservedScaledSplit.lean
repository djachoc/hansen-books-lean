import Hansen_METRICS.Ch16.JohansenScaledLongRecoding
import Hansen_METRICS.Ch16.JohansenPermanentLevels

/-! The observed stationary/permanent split with deterministic columns. -/

noncomputable section

open Matrix Finset
open scoped Matrix

namespace Hansen_METRICS.Ch16

set_option maxHeartbeats 900000 in
/-- ECON Theorem 16.22. The non-I(2) recoding splits the observed level columns into the
stationary block and an arbitrarily invertibly recoded permanent block.
An optional deterministic column can be rescaled at the same time. -/
theorem johansen_observed_scaled_split_recode {n m r p : ℕ} (hr : r ≤ m)
    (model : JohansenDeterministic) (Y : ℤ → EuclideanSpace ℝ (Fin m))
    (B : Matrix (Fin m) (Fin r) ℝ) (Ap Bp : Matrix (Fin m) (Fin (m-r)) ℝ)
    (D : Matrix (Fin m) (Fin m) ℝ)
    (hB : B.rank = r) (hOrth : Bᵀ*Bp = 0) (hD : IsUnit (Apᵀ*D*Bp))
    (V : Matrix (Fin (m-r)) (Fin (m-r)) ℝ) (hV : IsUnit V)
    (a : ℝ) (ha : a ≠ 0) :
    let L := johansenLongDesign n p model Y
    let S : Matrix (Fin n) (Fin r) ℝ := fun t i => (Bᵀ *ᵥ (Y ((t.val:ℤ)+p)).ofLp) i
    let X : Matrix (Fin n) (Fin (m-r)) ℝ := fun t i => ((V*(Apᵀ*D)) *ᵥ (Y ((t.val:ℤ)+p)).ofLp) i
    let U : Matrix (Fin n) (Fin (m-r+model.longColumns)) ℝ :=
      (Matrix.fromCols X (a • L.submatrix id (Fin.natAdd m))).submatrix id finSumFinEquiv.symm
    let I : (Fin r ⊕ Fin (m-r+model.longColumns)) ≃ Fin (m+model.longColumns) :=
      finSumFinEquiv.trans (finCongr (by omega))
    ∃ C : Matrix (Fin (m+model.longColumns)) (Fin (m+model.longColumns)) ℝ, IsUnit C ∧
      (L*C).submatrix id I = Matrix.fromCols S U := by
  intro L S X U I
  let d := m-r
  let k := model.longColumns
  let Ap' := Ap*Vᵀ
  let e : (Fin r ⊕ Fin d) ≃ Fin m := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))
  let T : Matrix (Fin r ⊕ Fin d) (Fin m) ℝ := Matrix.fromRows Bᵀ (V*(Apᵀ*D))
  let C₀ := (T.submatrix e.symm id)ᵀ
  have hAp' : (Ap')ᵀ*D = V*(Apᵀ*D) := by
    simp only [Ap',Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]
  have hD' : IsUnit ((Ap')ᵀ*D*Bp) := by
    rw [hAp',Matrix.mul_assoc]
    exact hV.mul hD
  have hC₀ : IsUnit C₀ := by
    have hT : IsUnit (T.submatrix e.symm id) := by
      rw [show T = Matrix.fromRows Bᵀ ((Ap')ᵀ*D) by rw [hAp']]
      exact johansen_permanent_recoding_isUnit hr B Ap' Bp D hB hOrth hD'
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    rw [show C₀.det = (T.submatrix e.symm id).det from Matrix.det_transpose _]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hT
  let Y₀ : Matrix (Fin n) (Fin m) ℝ := fun t j => (Y ((t.val:ℤ)+p)).ofLp j
  let Z := a • L.submatrix id (Fin.natAdd m)
  obtain ⟨C,hC,hRec⟩ := johansen_scaled_long_recode (n:=n) (p:=p) model Y C₀ hC₀ a ha
  have hLC : (L*C).submatrix id finSumFinEquiv = Matrix.fromCols (Y₀*C₀) Z := hRec
  have hSplit : (Y₀*C₀).submatrix id e = Matrix.fromCols S X := by
    funext t j
    have hCol (i : Fin m) : C₀ i (e j) = T j i := by
      simp only [C₀,Matrix.transpose_apply,Matrix.submatrix_apply,e.symm_apply_apply,id_eq]
    cases j with
    | inl j =>
      change (∑ i : Fin m, Y₀ t i*C₀ i (e (Sum.inl j))) = (Bᵀ *ᵥ (Y ((t.val:ℤ)+p)).ofLp) j
      simp only [hCol,T,Matrix.fromRows_apply_inl,Y₀,Matrix.mulVec,dotProduct]
      exact sum_congr rfl fun i _ => mul_comm _ _
    | inr j =>
      change (∑ i : Fin m, Y₀ t i*C₀ i (e (Sum.inr j))) =
        ((V*(Apᵀ*D)) *ᵥ (Y ((t.val:ℤ)+p)).ofLp) j
      simp only [hCol,T,Matrix.fromRows_apply_inr,Y₀,Matrix.mulVec,dotProduct]
      exact sum_congr rfl fun i _ => mul_comm _ _
  let f : (Fin m ⊕ Fin k) ≃ Fin (m+k) := finSumFinEquiv
  let g : (Fin d ⊕ Fin k) ≃ Fin (d+k) := finSumFinEquiv
  refine ⟨C,hC,?_⟩
  funext t j
  have hEntry (i : Fin m ⊕ Fin k) : (L*C) t (f i) = (Matrix.fromCols (Y₀*C₀) Z) t i :=
    congrFun (congrFun hLC t) i
  have hEntry' (i : Fin r ⊕ Fin d) : (Y₀*C₀) t (e i) = (Matrix.fromCols S X) t i :=
    congrFun (congrFun hSplit t) i
  cases j with
  | inl j =>
    have he : I (Sum.inl j) = f (Sum.inl (e (Sum.inl j))) := Fin.ext rfl
    change (L*C) t (I (Sum.inl j)) = S t j
    rw [he,hEntry]
    exact hEntry' (Sum.inl j)
  | inr j =>
    obtain ⟨l,rfl⟩ := g.surjective j
    cases l with
    | inl l =>
      have he : I (Sum.inr (g (Sum.inl l))) = f (Sum.inl (e (Sum.inr l))) := Fin.ext rfl
      change (L*C) t (I (Sum.inr (g (Sum.inl l)))) = U t (g (Sum.inl l))
      rw [he,hEntry]
      change (Y₀*C₀) t (e (Sum.inr l)) = (Matrix.fromCols X Z) t (g.symm (g (Sum.inl l)))
      rw [g.symm_apply_apply]
      exact hEntry' (Sum.inr l)
    | inr l =>
      have he : I (Sum.inr (g (Sum.inr l))) = f (Sum.inr l) := by
        apply Fin.ext
        change r+(d+l.val) = m+l.val
        dsimp only [d]
        omega
      change (L*C) t (I (Sum.inr (g (Sum.inr l)))) = U t (g (Sum.inr l))
      rw [he,hEntry]
      change Z t l = (Matrix.fromCols X Z) t (g.symm (g (Sum.inr l)))
      rw [g.symm_apply_apply]
      rfl

end Hansen_METRICS.Ch16
