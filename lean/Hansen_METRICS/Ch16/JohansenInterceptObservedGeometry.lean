import Hansen_METRICS.Ch16.JohansenObservedSampleGeometry
import Hansen_METRICS.Ch16.JohansenShortProjectionInclusion
import Hansen_METRICS.Ch16.JohansenAffineInterceptGeometry

/-! Actual projected observations after adding the unrestricted intercept. -/

noncomputable section

open Matrix Finset
open scoped Matrix

namespace Hansen_METRICS.Ch16

set_option maxHeartbeats 850000 in
/-- ECON Theorem 16.22. The observed permanent coordinate after short projection equals its
demeaned innovation walk. The same projection sends the observed response
to the structural response and innovations. -/
theorem johansen_intercept_observed_geometry {Ω : Type*} {m r p n : ℕ}
    (Y e : VectorSeries Ω m) (A B : Matrix (Fin m) (Fin r) ℝ)
    (Ap : Matrix (Fin m) (Fin (m-r)) ℝ) (Gp : Fin p → Matrix (Fin m) (Fin m) ℝ)
    (V : Matrix (Fin (m-r)) (Fin (m-r)) ℝ)
    (model : JohansenDeterministic) (hModel : 0 < model.shortColumns)
    (hA : Apᵀ*A = 0) (ω : Ω)
    (hRec : ∀ t : ℤ, Y t ω-Y (t-1) ω =
      Matrix.toEuclideanCLM (𝕜:=ℝ) (A*Bᵀ) (Y (t-1) ω) + e t ω +
        ∑ i : Fin p, Matrix.toEuclideanCLM (𝕜:=ℝ) (Gp i)
          (Y (t-i.val-1) ω-Y (t-i.val-2) ω))
    (hZ : let Z := johansenShortDesign n p model (fun t => Y t ω)
      IsUnit (Zᵀ*Z)) :
    let d := m-r
    let D := Apᵀ*(1-∑ j,Gp j)
    let S : Matrix (Fin n) (Fin r) ℝ := fun t j => (Bᵀ *ᵥ (Y ((t.val:ℤ)+p) ω).ofLp) j
    let U := johansenResponse n p (fun t => Y t ω)
    let E : Matrix (Fin n) (Fin m) ℝ := fun t j => (e ((t.val:ℤ)+1+p) ω).ofLp j
    let M := johansenResidualizer (johansenShortDesign n p model (fun t => Y t ω))
    let X : Matrix (Fin n) (Fin d) ℝ := fun t j => ((V*D) *ᵥ (Y ((t.val:ℤ)+p) ω).ofLp) j
    let W : Matrix (Fin n) (Fin d) ℝ := fun t j =>
      ((V*Apᵀ) *ᵥ (vectorPartialSum (fun k => e (k+p)) t.val ω).ofLp) j
    let X' : Matrix (Fin n) (Fin d) ℝ := fun t j => W t j-(n:ℝ)⁻¹*∑ i : Fin n,W i j
    M*X=M*X' ∧ M*U=(M*S)*Aᵀ+M*E := by
  intro d D S U E M X W X'
  let Y₀ (t : ℤ) := Y t ω
  let Z := johansenShortDesign n p model Y₀
  let L := johansenLagDesign n p Y₀
  let I := Fin p × Fin m
  let J := Fin model.shortColumns
  let g : Fin (p*m) ≃ I := finProdFinEquiv.symm
  let O : Matrix (Fin n) J ℝ := fun _ _ => 1
  let R := (Matrix.fromRows (1 : Matrix I I ℝ) (0 : Matrix J I ℝ)).submatrix id g
  have hZeq : Z = Matrix.fromCols L O := by
    funext t j
    cases j with
    | inl j =>
      change (Y₀ ((t.val:ℤ)+p+1-j.1.val-1)-Y₀ ((t.val:ℤ)+p+1-j.1.val-2)).ofLp j.2 =
        (Y₀ ((t.val:ℤ)+p-j.1.val)-Y₀ ((t.val:ℤ)+p-j.1.val-1)).ofLp j.2
      rw [show (t.val:ℤ)+p+1-j.1.val-1 = (t.val:ℤ)+p-j.1.val by omega,
        show (t.val:ℤ)+p+1-j.1.val-2 = (t.val:ℤ)+p-j.1.val-1 by omega]
    | inr j => rfl
  have hR : Function.Injective R.mulVec := by
    intro x y h
    have he (i : I) (x : Fin (p*m) → ℝ) : (R *ᵥ x) (Sum.inl i) = x (g.symm i) := by
      change (∑ j, (1 : Matrix I I ℝ) i (g j)*x j) = x (g.symm i)
      have hh (j : Fin (p*m)) : i = g j ↔ g.symm i = j := ⟨fun h => by rw [h,g.symm_apply_apply],
        fun h => by rw [← h,g.apply_symm_apply]⟩
      simp only [Matrix.one_apply,hh,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
    funext i
    simpa only [he,g.symm_apply_apply] using congrFun h (Sum.inl (g i))
  have hZR : Z*R = L.submatrix id g := by
    rw [hZeq]
    change Matrix.fromCols L O*((Matrix.fromRows (1 : Matrix I I ℝ) (0 : Matrix J I ℝ)).submatrix id g) =
      L.submatrix id g
    have h := Matrix.submatrix_mul_equiv (Matrix.fromCols L O)
      (Matrix.fromRows (1 : Matrix I I ℝ) (0 : Matrix J I ℝ)) id (Equiv.refl _) g
    change Matrix.fromCols L O*((Matrix.fromRows (1 : Matrix I I ℝ) (0 : Matrix J I ℝ)).submatrix id g) =
      (Matrix.fromCols L O*Matrix.fromRows (1 : Matrix I I ℝ) (0 : Matrix J I ℝ)).submatrix id g at h
    rw [h,Matrix.fromCols_mul_fromRows,Matrix.mul_one,Matrix.mul_zero,add_zero]
  have hTr : ((Z*R)ᵀ*(Z*R)) = (Lᵀ*L).submatrix g g := by
    rw [hZR,show (L.submatrix id g)ᵀ = Lᵀ.submatrix g id from rfl]
    exact Matrix.submatrix_mul_equiv _ _ _ (Equiv.refl _) _
  have hLag : IsUnit (Lᵀ*L) := by
    apply (Matrix.isUnit_submatrix_equiv (A:=Lᵀ*L) g g).mp
    rw [← hTr]
    exact johansen_unit_selected_short_gram Z R hZ hR
  have hMN : M*johansenResidualizer L = M := by
    rw [← johansen_short_reindex_residualizer L g,← hZR]
    exact johansen_short_subprojection_absorbed Z R hZ
  let Yp (t : ℤ) := Y (t+p)
  let ep (t : ℤ) := e (t+p)
  let u := D *ᵥ (Yp 0 ω).ofLp + Apᵀ *ᵥ (vectorVARLevelCorrection Yp Gp 0 ω).ofLp
  let X₀ : Matrix (Fin n) (Fin d) ℝ := fun t j => (D *ᵥ (Y ((t.val:ℤ)+p) ω).ofLp) j
  let X₁ : Matrix (Fin n) (Fin d) ℝ := fun t j => (Apᵀ *ᵥ (vectorPartialSum ep t.val ω).ofLp) j+u j
  obtain ⟨hObs,hResp⟩ := johansen_none_observed_sample_geometry (n:=n) Y e A B Ap Gp hA ω hRec hLag
  have hNone := johansen_none_lag_residualizer (n:=n) (p:=p) Y₀
  change johansenResidualizer (johansenShortDesign n p .none Y₀)*X₀ =
    johansenResidualizer (johansenShortDesign n p .none Y₀)*X₁ at hObs
  change johansenResidualizer (johansenShortDesign n p .none Y₀)*U =
    (johansenResidualizer (johansenShortDesign n p .none Y₀)*S)*Aᵀ+
      johansenResidualizer (johansenShortDesign n p .none Y₀)*E at hResp
  rw [hNone] at hObs hResp
  change M*johansenResidualizer (johansenLagDesign n p Y₀) = M at hMN
  have hX : X = X₀*Vᵀ := by
    funext i j
    change ((V*D) *ᵥ (Y ((i.val:ℤ)+p) ω).ofLp) j = ∑ k,X₀ i k*V j k
    rw [← Matrix.mulVec_mulVec]
    change (∑ k : Fin d,V j k*X₀ i k) = ∑ k : Fin d,X₀ i k*V j k
    exact sum_congr rfl fun k _ => mul_comm (V j k) (X₀ i k)
  have hWalk : X₁*Vᵀ = W+Matrix.vecMulVec (1 : Fin n → ℝ) (V *ᵥ u) := by
    funext t j
    let z (k : Fin d) := (Apᵀ *ᵥ (vectorPartialSum ep t.val ω).ofLp) k
    change (∑ k,(z k+u k)*V j k) = ((V*Apᵀ) *ᵥ (vectorPartialSum ep t.val ω).ofLp) j+
      1*(V *ᵥ u) j
    rw [← Matrix.mulVec_mulVec,one_mul]
    simp only [Matrix.mulVec,dotProduct,add_mul,Finset.sum_add_distrib]
    congr 1
    · exact sum_congr rfl fun k _ => mul_comm _ _
    · exact sum_congr rfl fun k _ => mul_comm _ _
  have hCenter : X' = W-Matrix.vecMulVec (1 : Fin n → ℝ) (fun j => (n:ℝ)⁻¹*∑ i : Fin n,W i j) := by
    funext i j
    change W i j-(n:ℝ)⁻¹*∑ i : Fin n,W i j = W i j-1*((n:ℝ)⁻¹*∑ i : Fin n,W i j)
    rw [one_mul]
  have hConst (a : Fin d → ℝ) : M*Matrix.vecMulVec (1 : Fin n → ℝ) a = 0 :=
    johansen_short_intercept_annihilates hModel Y₀ hZ a
  have hL : M*X₀=M*X₁ := by
    have h := congrArg (fun J : Matrix (Fin n) (Fin d) ℝ => M*J) hObs
    simpa only [← Matrix.mul_assoc,hMN] using h
  refine ⟨?_,?_⟩
  · rw [hX,← Matrix.mul_assoc,hL,Matrix.mul_assoc,hWalk,hCenter,
      Matrix.mul_add,Matrix.mul_sub,hConst,hConst,add_zero,sub_zero]
  · have h := congrArg (fun J : Matrix (Fin n) (Fin m) ℝ => M*J) hResp
    simpa only [Matrix.mul_add,← Matrix.mul_assoc,hMN] using h

end Hansen_METRICS.Ch16
