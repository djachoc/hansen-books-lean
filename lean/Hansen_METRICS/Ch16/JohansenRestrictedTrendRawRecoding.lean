import Hansen_METRICS.Ch16.JohansenAffineInterceptGeometry
import Hansen_METRICS.Ch16.JohansenStationaryFWL

/-! Exact raw affine recoding of restricted-trend columns. -/

noncomputable section

open Matrix Finset
open scoped Matrix

namespace Hansen_METRICS.Ch16

set_option maxHeartbeats 850000 in
/-- ECON Theorem 16.22. A deterministic affine shift is an exact triangular recoding of
restricted-trend columns, up to the shared intercept. -/
theorem johansen_restricted_trend_raw_affine_recode {n m p : ℕ}
    (Y : ℤ → EuclideanSpace ℝ (Fin m)) (v w : EuclideanSpace ℝ (Fin m)) :
    let L : Matrix (Fin n) (Fin (m+1)) ℝ := johansenLongDesign n p .restrictedTrend Y
    let L' : Matrix (Fin n) (Fin (m+1)) ℝ := johansenLongDesign n p .restrictedTrend (fun t => Y t+v+(t:ℝ) • w)
    ∃ C : Matrix (Fin (m+1)) (Fin (m+1)) ℝ, IsUnit C ∧
      ∃ u : Fin (m+1) → ℝ, L'*C = L+Matrix.vecMulVec (1 : Fin n → ℝ) u ∧ (v = 0 → u = 0) := by
  intro L L'
  let Y' (t : ℤ) := Y t+v+(t:ℝ) • w
  let j₀ : Fin (m+1) := Fin.last m
  let u (i : Fin (m+1)) : ℝ := if i=j₀ then 1 else 0
  let w₀ (j : Fin (m+1)) : ℝ := if h : j.val < m then w.ofLp ⟨j.val,h⟩ else 0
  let v₀ (j : Fin (m+1)) : ℝ := if h : j.val < m then v.ofLp ⟨j.val,h⟩ else 0
  let R := Matrix.vecMulVec u w₀
  let C := 1+R
  have hw : w₀ j₀ = 0 := by simp [w₀,j₀]
  have hu : w₀ ⬝ᵥ u = 0 := by
    simpa only [u,dotProduct,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true] using hw
  have hR : R*R = 0 := by
    rw [show R = Matrix.vecMulVec u w₀ from rfl,Matrix.vecMulVec_mul_vecMulVec,hu,zero_smul]
    funext i j
    simp only [Matrix.vecMulVec_apply,Pi.zero_apply,mul_zero,Matrix.zero_apply]
  have hC : IsUnit C := by
    refine isUnit_iff_exists_inv.mpr ⟨1-R,?_⟩
    simp only [C,Matrix.mul_sub,Matrix.add_mul,Matrix.one_mul,Matrix.mul_one,hR,add_zero,add_sub_cancel_right]
  let clock (i : Fin n) : ℝ := (((i.val:ℤ)+p+1-1:ℤ):ℝ)
  have hL : L *ᵥ u = clock := by
    funext i
    simp only [Matrix.mulVec,dotProduct,u,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
    simp [L,johansenLongDesign,j₀,clock]
  have hShift : L' = L*C+Matrix.vecMulVec (1 : Fin n → ℝ) v₀ := by
    rw [show C = 1+Matrix.vecMulVec u w₀ from rfl,Matrix.mul_add,Matrix.mul_one,Matrix.mul_vecMulVec,hL]
    funext i j
    change L' i j = L i j+clock i*w₀ j+1*v₀ j
    by_cases h : j.val < m
    · simp only [L',L,johansenLongDesign,w₀,v₀,h,dite_eq_left,one_mul,
        WithLp.ofLp_add,WithLp.ofLp_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,clock]
      ring
    · simp only [L',L,johansenLongDesign,w₀,v₀,h,dite_false,mul_zero,add_zero]
  refine ⟨C⁻¹,Matrix.isUnit_nonsing_inv_iff.mpr hC,(v₀ ᵥ* C⁻¹),?_,?_⟩
  · rw [hShift,Matrix.add_mul,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hC),
      Matrix.mul_one,Matrix.vecMulVec_mul]
  · intro hv
    have h : v₀ = 0 := by
      funext i
      simp [v₀,hv]
    rw [h,Matrix.zero_vecMul]
end Hansen_METRICS.Ch16
