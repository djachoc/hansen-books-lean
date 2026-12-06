import Hansen_METRICS.Ch16.JohansenSampleMomentBridge
import Hansen_METRICS.Ch16.JohansenSplitFit
import Hansen_METRICS.Ch16.JohansenPermanentLevels

/-! Exact observed-level recoding for the Johansen model without deterministic terms. -/

noncomputable section

open Matrix Finset
open scoped Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. A simultaneous relabeling of short-run coordinates preserves the
finite-sample residualizer, including when the short Gram is singular. -/
theorem johansen_short_reindex_residualizer {n : ℕ} {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Z : Matrix (Fin n) ι ℝ) (e : κ ≃ ι) :
    johansenResidualizer (Z.submatrix id e) = johansenResidualizer Z := by
  let i := Equiv.refl (Fin n)
  have ht : (Z.submatrix i e)ᵀ = Zᵀ.submatrix e i := rfl
  have hGram : (Z.submatrix i e)ᵀ * Z.submatrix i e = (Zᵀ*Z).submatrix e e := by
    rw [ht,Matrix.submatrix_mul_equiv]
  change 1-Z.submatrix i e*((Z.submatrix i e)ᵀ*Z.submatrix i e)⁻¹*(Z.submatrix i e)ᵀ =
    1-Z*(Zᵀ*Z)⁻¹*Zᵀ
  rw [hGram,ht,Matrix.inv_submatrix_equiv,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
  rfl

/-- ECON Theorem 16.22. The Model 1 pencil indexed directly by its stochastic coordinates. -/
def johansenNonePencil {m : ℕ} (n p : ℕ) (Y : ℤ → EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin m) (Fin m) ℝ × Matrix (Fin m) (Fin m) ℝ :=
  johansenSamplePencil n p .none Y

/-- ECON Theorem 16.22. The ordered generalized fit of the observed Model 1 pencil transfers
to its stationary and permanent coordinates without any nonsingularity
condition on the short sample Gram. -/
theorem johansen_observed_none_split_fit {n m r p : ℕ} (hr : r ≤ m)
    (Y : ℤ → EuclideanSpace ℝ (Fin m))
    (B : Matrix (Fin m) (Fin r) ℝ) (Ap Bp : Matrix (Fin m) (Fin (m-r)) ℝ)
    (D : Matrix (Fin m) (Fin m) ℝ)
    (hB : B.rank = r) (hOrth : Bᵀ*Bp = 0) (hD : IsUnit (Apᵀ*D*Bp))
    (lam : Fin m → ℝ) (V : Matrix (Fin m) (Fin m) ℝ)
    (hFit : Antitone lam)
    (hV : Vᵀ*(johansenNonePencil n p Y).2*V = 1)
    (hP : (johansenNonePencil n p Y).1*V =
      (johansenNonePencil n p Y).2*V*Matrix.diagonal lam) :
    let U := johansenResponse n p Y
    let Z := johansenShortDesign n p .none Y
    let M := johansenResidualizer Z
    let S : Matrix (Fin n) (Fin r) ℝ := fun t j => (Bᵀ *ᵥ (Y ((t.val:ℤ)+p)).ofLp) j
    let X : Matrix (Fin n) (Fin (m-r)) ℝ := fun t j => ((Apᵀ*D) *ᵥ (Y ((t.val:ℤ)+p)).ofLp) j
    let F := johansenGramPencil (M*U) (Matrix.fromCols (M*S) (M*X))
    let i := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))
    (∀ j, 0 ≤ lam j ∧ lam j ≤ 1) ∧
      ∃ W : Matrix (Fin r ⊕ Fin (m-r)) (Fin r ⊕ Fin (m-r)) ℝ,
        Wᵀ*F.2*W = 1 ∧ F.1*W = F.2*W*Matrix.diagonal (lam ∘ i) := by
  intro U Z M S X F i
  have hRange := (johansen_sample_deterministic_root_zero n p .none Y lam hFit V hV hP).1
  refine ⟨hRange,?_⟩
  let L : Matrix (Fin n) (Fin m) ℝ := johansenLongDesign n p .none Y
  let T : Matrix (Fin r ⊕ Fin (m-r)) (Fin m) ℝ := Matrix.fromRows Bᵀ (Apᵀ*D)
  let C := (T.submatrix i.symm id)ᵀ
  have hC : IsUnit C := by
    have hT : IsUnit (T.submatrix i.symm id) :=
      johansen_permanent_recoding_isUnit hr B Ap Bp D hB hOrth hD
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    rw [show C.det = (T.submatrix i.symm id).det from Matrix.det_transpose _]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hT
  have hL : ∀ t j, L t j = (Y ((t.val:ℤ)+p)).ofLp j := by
    intro t j
    have h : j.val < m := j.isLt
    simp only [L,johansenLongDesign,h,dite_eq_left,add_sub_cancel_right]
  have hG : (L*C).submatrix id i = Matrix.fromCols S X := by
    funext t j
    have hCol (k : Fin m) : C k (i j) = T j k := by
      simp only [C,Matrix.transpose_apply,Matrix.submatrix_apply,i.symm_apply_apply,id_eq]
    cases j with
    | inl j =>
      change (∑ k : Fin m, L t k*C k (i (Sum.inl j))) = (Bᵀ *ᵥ (Y ((t.val:ℤ)+p)).ofLp) j
      simp only [hL,hCol,T,Matrix.fromRows_apply_inl,Matrix.mulVec,dotProduct]
      exact sum_congr rfl fun k _ => mul_comm _ _
    | inr j =>
      change (∑ k : Fin m, L t k*C k (i (Sum.inr j))) = ((Apᵀ*D) *ᵥ (Y ((t.val:ℤ)+p)).ofLp) j
      simp only [hL,hCol,T,Matrix.fromRows_apply_inr,Matrix.mulVec,dotProduct]
      exact sum_congr rfl fun k _ => mul_comm _ _
  have hBlocks : let Q := johansenGramPencil (M*U) (M*L)
      Vᵀ*Q.2*V = 1 ∧ Q.1*V = Q.2*V*Matrix.diagonal lam := by
    simp only [johansenNonePencil,johansenSamplePencil_blocks] at hV hP
    exact ⟨hV,hP⟩
  exact johansen_gram_pencil_split_fit Z U L C hC i S X hG V lam hBlocks

/-- ECON Theorem 16.22. The selected Model 1 roots are precisely the complementary block of
the ordered generalized eigenvalue vector. -/
theorem johansen_none_trace_sum {m r : ℕ} (hr : r ≤ m)
    (f : Fin m → ℝ) :
    (∑ j : Fin m, if r ≤ j.val ∧ j.val < m then f j else 0) =
      ∑ j : Fin (m-r), f ((finCongr (Nat.add_sub_of_le hr)) (Fin.natAdd r j)) := by
  let I : Fin r ⊕ Fin (m-r) ≃ Fin m := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))
  rw [← Equiv.sum_comp I, Fintype.sum_sum_type]
  have hl (j : Fin r) : ¬ r ≤ (I (Sum.inl j)).val := by
    exact not_le.mpr j.isLt
  have hr' (j : Fin (m-r)) : r ≤ (I (Sum.inr j)).val := by
    change r ≤ r+j.val
    omega
  simp only [hl,hr',ite_false,sum_const_zero,zero_add,Fin.isLt,and_true,ite_true]
  rfl


/-- ECON Theorem 16.22. A normalized fit on the combined stationary and integrated columns
forces the stationary Gram to be nonsingular. -/
theorem johansen_unit_stationary_gram_of_split_fit {n m r d : ℕ}
    (U : Matrix (Fin n) (Fin m) ℝ)
    (S : Matrix (Fin n) (Fin r) ℝ) (X : Matrix (Fin n) (Fin d) ℝ)
    (V : Matrix (Fin r ⊕ Fin d) (Fin r ⊕ Fin d) ℝ)
    (hV : Vᵀ*(johansenGramPencil U (Matrix.fromCols S X)).2*V = 1) :
    IsUnit (Sᵀ*S) := by
  let L := Matrix.fromCols S X
  let G := Lᵀ*L
  have hUnit : IsUnit (Vᵀ*G*V) := hV ▸ isUnit_one
  have hG : IsUnit G := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hUnit)
  have hPSD : G.PosSemidef := by
    simpa only [G,Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self L
  have hPD := hPSD.posDef_iff_isUnit.mpr hG
  have hS := hPD.submatrix (Sum.inl_injective : Function.Injective (Sum.inl : Fin r → Fin r ⊕ Fin d))
  have he : G.submatrix Sum.inl Sum.inl = Sᵀ*S := by
    dsimp only [G,L]
    rw [Matrix.transpose_fromCols,Matrix.fromRows_mul_fromCols]
    rfl
  exact (he ▸ hS).isUnit

end Hansen_METRICS.Ch16
