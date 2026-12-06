import Hansen_METRICS.Ch16.JohansenObservedSampleGeometry

/-! Observed restricted-intercept geometry after recoding the innovations. -/

noncomputable section

open Matrix Finset
open scoped Matrix

namespace Hansen_METRICS.Ch16

set_option maxHeartbeats 900000 in
/-- ECON Theorem 16.22. After short-run projection the recoded levels are the projected
innovation walk with its initial level, plus the retained restricted
intercept. The response is the same structural loading plus innovations
in the chosen response coordinates. -/
theorem johansen_restricted_intercept_observed_geometry {Ω : Type*} {m r p n : ℕ}
    (Y e : VectorSeries Ω m) (A B : Matrix (Fin m) (Fin r) ℝ)
    (Ap : Matrix (Fin m) (Fin (m-r)) ℝ) (Gp : Fin p → Matrix (Fin m) (Fin m) ℝ)
    (V : Matrix (Fin (m-r)) (Fin (m-r)) ℝ) (H : Matrix (Fin m) (Fin m) ℝ)
    (hA : Apᵀ*A = 0) (ω : Ω)
    (hRec : ∀ t : ℤ, Y t ω-Y (t-1) ω =
      Matrix.toEuclideanCLM (𝕜:=ℝ) (A*Bᵀ) (Y (t-1) ω) + e t ω +
        ∑ i : Fin p, Matrix.toEuclideanCLM (𝕜:=ℝ) (Gp i)
          (Y (t-i.val-1) ω-Y (t-i.val-2) ω))
    (hZ : let Z := johansenLagDesign n p (fun t => Y t ω)
      IsUnit (Zᵀ*Z)) :
    let d := m-r
    let Y₀ (t : ℤ) := Y (t+p)
    let e₀ (t : ℤ) := e (t+p)
    let D := Apᵀ*(1-∑ j, Gp j)
    let u := D *ᵥ (Y₀ 0 ω).ofLp +
      Apᵀ *ᵥ (vectorVARLevelCorrection Y₀ Gp 0 ω).ofLp
    let u' (j : Fin (d+1)) := Sum.elim (V *ᵥ u) (fun _ : Fin 1 => 0) (finSumFinEquiv.symm j)
    let S : Matrix (Fin n) (Fin r) ℝ := fun t j => (Bᵀ *ᵥ (Y ((t.val:ℤ)+p) ω).ofLp) j
    let U := johansenResponse n p (fun t => Y t ω)
    let E : Matrix (Fin n) (Fin m) ℝ := fun t j => (e₀ ((t.val:ℤ)+1) ω).ofLp j
    let M := johansenResidualizer (johansenShortDesign n p .restrictedIntercept (fun t => Y t ω))
    let Z : Matrix (Fin n) (Fin 1) ℝ := fun _ _ => Real.sqrt (n:ℝ)
    let X : Matrix (Fin n) (Fin d) ℝ := fun t j => ((V*D) *ᵥ (Y ((t.val:ℤ)+p) ω).ofLp) j
    let Walk : Matrix (Fin n) (Fin d) ℝ := fun t j =>
      ((V*Apᵀ) *ᵥ (vectorPartialSum e₀ t.val ω).ofLp) j
    let Obs := (Matrix.fromCols X Z).submatrix id finSumFinEquiv.symm
    let Shift : Matrix (Fin n) (Fin (d+1)) ℝ := fun t j =>
      ((Matrix.fromCols Walk Z).submatrix id finSumFinEquiv.symm) t j+u' j
    M*Obs = M*Shift ∧ M*(U*Hᵀ) = (M*S)*(H*A)ᵀ+M*(E*Hᵀ) := by
  intro d Y₀ e₀ D u u' S U E M Z X Walk Obs Shift
  let X₀ : Matrix (Fin n) (Fin d) ℝ := fun t j => (D *ᵥ (Y ((t.val:ℤ)+p) ω).ofLp) j
  let X₁ : Matrix (Fin n) (Fin d) ℝ := fun t j =>
    (Apᵀ *ᵥ (vectorPartialSum e₀ t.val ω).ofLp) j+u j
  obtain ⟨hx,hu⟩ := johansen_none_observed_sample_geometry (n:=n) Y e A B Ap Gp hA ω hRec hZ
  change M*X₀ = M*X₁ at hx
  change M*U = (M*S)*Aᵀ+M*E at hu
  have hX : X = X₀*Vᵀ := by
    funext i j
    change ((V*D) *ᵥ (Y ((i.val:ℤ)+p) ω).ofLp) j =
      ∑ k, X₀ i k*V j k
    rw [← Matrix.mulVec_mulVec]
    change (∑ k, V j k*X₀ i k) = ∑ k, X₀ i k*V j k
    exact sum_congr rfl fun k _ => mul_comm (V j k) (X₀ i k)
  have hWalk : X₁*Vᵀ =
      (fun t j => Walk t j+(V *ᵥ u) j : Matrix (Fin n) (Fin d) ℝ) := by
    funext i j
    change (∑ k, ((Apᵀ *ᵥ (vectorPartialSum e₀ i.val ω).ofLp) k+u k)*V j k) =
      ((V*Apᵀ) *ᵥ (vectorPartialSum e₀ i.val ω).ofLp) j+(V *ᵥ u) j
    rw [← Matrix.mulVec_mulVec]
    let x (k : Fin d) := (Apᵀ *ᵥ (vectorPartialSum e₀ i.val ω).ofLp) k
    change (∑ k, (x k+u k)*V j k) = (∑ k,V j k*x k)+(∑ k,V j k*u k)
    simp only [add_mul,sum_add_distrib]
    congr 1
    · exact sum_congr rfl fun k _ => mul_comm (x k) (V j k)
    · exact sum_congr rfl fun k _ => mul_comm (u k) (V j k)
  let f : (Fin d ⊕ Fin 1) ≃ Fin (d+1) := finSumFinEquiv
  have hShift : Shift = (Matrix.fromCols (X₁*Vᵀ) Z).submatrix id f.symm := by
    funext i j
    obtain ⟨j,rfl⟩ := f.surjective j
    cases j with
    | inl j =>
      change ((Matrix.fromCols Walk Z).submatrix id f.symm) i (f (Sum.inl j))+u' (f (Sum.inl j)) =
        ((Matrix.fromCols (X₁*Vᵀ) Z).submatrix id f.symm) i (f (Sum.inl j))
      simp only [u',f,Equiv.symm_apply_apply,Sum.elim_inl,Matrix.submatrix_apply,id_eq,
        Matrix.fromCols_apply_inl,hWalk]
      rfl
    | inr j =>
      simp only [Shift,u',f,Equiv.symm_apply_apply,Sum.elim_inr,add_zero,
        Matrix.submatrix_apply,id_eq,Matrix.fromCols_apply_inr]
  constructor
  · rw [hShift]
    change M*((Matrix.fromCols X Z).submatrix id f.symm) =
      M*((Matrix.fromCols (X₁*Vᵀ) Z).submatrix id f.symm)
    have hm (C : Matrix (Fin n) (Fin d ⊕ Fin 1) ℝ) :
        M*(C.submatrix id f.symm) = (M*C).submatrix id f.symm := by
      funext i j
      rfl
    rw [hm,hm,Matrix.mul_fromCols,Matrix.mul_fromCols,hX,← Matrix.mul_assoc,← Matrix.mul_assoc,hx]
  · rw [← Matrix.mul_assoc,hu,Matrix.add_mul,Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]

end Hansen_METRICS.Ch16
