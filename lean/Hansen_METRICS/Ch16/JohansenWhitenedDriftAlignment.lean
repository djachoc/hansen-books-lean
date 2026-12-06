import Hansen_METRICS.Ch16.JohansenInnovationRecoding
import Hansen_METRICS.Ch16.JohansenDriftAlignment

/-! Whitening and alignment of the same permanent coordinates. -/

noncomputable section

open Matrix
open scoped Matrix MatrixOrder

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. One can whiten the permanent innovations and align the resulting
nonzero drift with the last coordinate using the same fixed recoding. -/
theorem johansen_align_whitened_innovation_drift {m r : ℕ} (hr : r < m)
    (Ap : Matrix (Fin m) (Fin (m-r)) ℝ) (hAp : Ap.rank = m-r)
    (Sigma : Matrix (Fin m) (Fin m) ℝ) (hSigma : Sigma.PosDef)
    (c : Fin (m-r) → ℝ) :
    let d := m-r
    let a (i : Fin d) : Bool := (if c=0 then false else true) && decide (i.val+1=d)
    ∃ V : Matrix (Fin d) (Fin d) ℝ, IsUnit V ∧ V*(Apᵀ*Sigma*Ap)*Vᵀ = 1 ∧
      ∃ rho : ℝ, 0 < rho ∧ V *ᵥ c = (fun i => if a i then rho else 0) := by
  intro d a
  obtain ⟨V,hV,hCov⟩ := johansen_exists_trailing_innovation_whitener Ap hAp Sigma hSigma
  by_cases h : c=0
  · refine ⟨V,hV,hCov,1,zero_lt_one,?_⟩
    funext i
    simp [a,h]
  let d₀ : Fin d := ⟨d-1,by dsimp only [d]; omega⟩
  have hc : V *ᵥ c ≠ 0 := by
    intro hzero
    apply h
    have hs := congrArg (fun x => V⁻¹ *ᵥ x) hzero
    simpa only [Matrix.mulVec_mulVec,Matrix.mulVec_zero,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hV),Matrix.one_mulVec] using hs
  obtain ⟨R,hR,hRR,rho,hrho,hRc⟩ := johansen_exists_orthogonal_drift_alignment (V *ᵥ c) hc d₀
  refine ⟨R*V,hR.mul hV,?_,rho,hrho,?_⟩
  · have hh : (R*V)*(Apᵀ*Sigma*Ap)*(R*V)ᵀ = R*(V*(Apᵀ*Sigma*Ap)*Vᵀ)*Rᵀ := by
      simp only [Matrix.transpose_mul,Matrix.mul_assoc]
    rw [hh,hCov,Matrix.mul_one,hRR]
  · rw [← Matrix.mulVec_mulVec,hRc]
    funext i
    have hi : i=d₀ ↔ i.val+1=d := by
      constructor
      · rintro rfl
        change d-1+1=d
        dsimp only [d]
        omega
      · intro hi
        apply Fin.ext
        change i.val=d-1
        omega
    simp only [a,h,ite_false,Bool.true_and,decide_eq_true_eq,hi]

end Hansen_METRICS.Ch16
