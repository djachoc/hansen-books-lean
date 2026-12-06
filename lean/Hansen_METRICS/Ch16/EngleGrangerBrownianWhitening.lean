import Hansen_METRICS.Ch16.VARInnovationLinear
import Hansen_METRICS.Ch16.BrownianSpatialTransform

noncomputable section

open Matrix MeasureTheory
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

/-- A dependent-coordinate recoding that sends regressors to an invertible
linear combination of regressors and mixes the old dependent coordinate
only into the new dependent coordinate, with positive coefficient. -/
def engleGrangerWhiteningMatrix {m : ℕ} (h : ℝ) (b : Fin m → ℝ) (T : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin (m+1)) (Fin (m+1)) ℝ :=
  Fin.cases (Fin.cases h (fun j => -(h*b j))) (fun i => Fin.cases 0 (fun j => T i j))

set_option maxHeartbeats 1100000 in
/-- ECON Theorem 16.20. A positive definite covariance can be whitened
without mixing the old dependent coordinate into any regressor. -/
theorem engleGranger_exists_design_preserving_whitener {m : ℕ}
    {S : Matrix (Fin (m+1)) (Fin (m+1)) ℝ} (hS : S.PosDef) :
    ∃ h : ℝ, 0 < h ∧ ∃ b : Fin m → ℝ, ∃ T : Matrix (Fin m) (Fin m) ℝ, IsUnit T ∧
      let H := engleGrangerWhiteningMatrix h b T
      H*S*Hᵀ = 1 := by
  let B := S.submatrix Fin.succ Fin.succ
  have hB : B.PosDef := hS.submatrix (Fin.succ_injective m)
  let v (i : Fin m) := S i.succ 0
  let b := B⁻¹ *ᵥ v
  let c : Fin (m+1) → ℝ := Fin.cases 1 (fun i => -b i)
  have hc : c ≠ 0 := by
    intro he
    have h := congrFun he 0
    change (1:ℝ) = 0 at h
    norm_num at h
  have hBb : B *ᵥ b = v := by
    unfold b
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hB.isUnit),
      Matrix.one_mulVec]
  have hZ (i : Fin m) : (S *ᵥ c) i.succ = 0 := by
    rw [Matrix.mulVec, dotProduct,Fin.sum_univ_succ]
    simp only [c,Fin.cases_zero,Fin.cases_succ,mul_one,mul_neg,Finset.sum_neg_distrib]
    change v i - (B *ᵥ b) i = 0
    rw [hBb,sub_self]
  let d := c ⬝ᵥ (S *ᵥ c)
  have hd : 0 < d := by simpa only [d,star_trivial] using hS.dotProduct_mulVec_pos hc
  have hD : (S *ᵥ c) 0 = d := by
    unfold d
    rw [dotProduct,Fin.sum_univ_succ]
    simp only [c,Fin.cases_zero,one_mul,hZ,mul_zero,Finset.sum_const_zero,add_zero]
  obtain ⟨hT,_,_,hWhiten⟩ := vectorVAR_covariance_whiten hB
  let T := (CFC.sqrt B)⁻¹
  have hTI : IsUnit T := Matrix.isUnit_nonsing_inv_iff.mpr hT
  let h := (Real.sqrt d)⁻¹
  have hPos : 0 < h := inv_pos.mpr (Real.sqrt_pos.2 hd)
  let H := engleGrangerWhiteningMatrix h b T
  have hHrow : (fun j => H 0 j) = h • c := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [H,engleGrangerWhiteningMatrix,c]
    · simp [H,engleGrangerWhiteningMatrix,c,mul_neg]
  have hHtail (i : Fin m) : H i.succ 0 = 0 := rfl
  have hHtail' (i j : Fin m) : H i.succ j.succ = T i j := rfl
  have hH00 : H 0 0 = h := rfl
  have hRead (i j : Fin (m+1)) :
      (H*S*Hᵀ) i j = (fun k => H i k) ⬝ᵥ (S *ᵥ fun k => H j k) := by
    rw [Matrix.mul_assoc]
    rfl
  have hCol (i : Fin (m+1)) :
      (H*S*Hᵀ) i 0 = H i 0*(h*d) := by
    rw [hRead,hHrow,Matrix.mulVec_smul,dotProduct,Fin.sum_univ_succ]
    simp only [Pi.smul_apply,smul_eq_mul,hD,hZ,mul_zero,Finset.sum_const_zero,add_zero]
  have h00 : (H*S*Hᵀ) 0 0 = 1 := by
    rw [hCol,hH00,← mul_assoc,← pow_two]
    dsimp only [h]
    rw [inv_pow,Real.sq_sqrt hd.le,inv_mul_cancel₀ hd.ne']
  have hSym : (H*S*Hᵀ)ᵀ = H*S*Hᵀ := by
    have hSymS : Sᵀ = S := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.isHermitian.eq
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,hSymS,Matrix.mul_assoc]
  have hTail (i j : Fin m) : (H*S*Hᵀ) i.succ j.succ = (T*B*Tᵀ) i j := by
    rw [hRead,Matrix.mul_assoc]
    change (∑ k, H i.succ k*(∑ l, S k l*H j.succ l)) = ∑ k, T i k*(∑ l, B k l*T j l)
    rw [Fin.sum_univ_succ]
    simp only [hHtail,hHtail',zero_mul,zero_add]
    apply Finset.sum_congr rfl
    intro k _
    rw [Fin.sum_univ_succ]
    simp only [hHtail,hHtail',mul_zero,zero_add,B,Matrix.submatrix_apply]
  refine ⟨h,hPos,b,T,hTI,?_⟩
  change H*S*Hᵀ = 1
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · simpa only [Matrix.one_apply_eq] using h00
  · have hz := congrFun (congrFun hSym 0) j.succ
    change (H*S*Hᵀ) j.succ 0 = (H*S*Hᵀ) 0 j.succ at hz
    rw [← hz,hCol,hHtail,zero_mul,Matrix.one_apply_ne (Fin.succ_ne_zero _).symm]
  · rw [hCol,hHtail,zero_mul,Matrix.one_apply_ne (Fin.succ_ne_zero _)]
  · have hz := hTail i j
    have hTW : T*B*Tᵀ = 1 := hWhiten
    rw [hz,hTW]
    simp only [Matrix.one_apply,Fin.succ_inj]

end Hansen_METRICS.Ch16
