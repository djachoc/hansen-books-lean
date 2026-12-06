import Hansen_METRICS.Ch16.JohansenNormalizedPencil

/-! Exact constant-translation congruence for the restricted-intercept design. -/

noncomputable section

open Matrix Finset
open scoped Matrix

namespace Hansen_METRICS.Ch16

set_option maxHeartbeats 650000 in
/-- ECON Theorem 16.22. A constant translation of the levels in the restricted-intercept
model acts by an invertible congruence on the complete observed pencil. -/
theorem johansen_restricted_intercept_translation {n m p : ℕ}
    (Y : ℤ → EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin m)) :
    let Q : Matrix (Fin (m+1)) (Fin (m+1)) ℝ × Matrix (Fin (m+1)) (Fin (m+1)) ℝ :=
      johansenSamplePencil n p .restrictedIntercept Y
    ∃ C : Matrix (Fin (m+1)) (Fin (m+1)) ℝ, IsUnit C ∧
      johansenSamplePencil n p .restrictedIntercept (fun t => Y t+v) =
        (Cᵀ*Q.1*C,Cᵀ*Q.2*C) := by
  intro Q
  let Y' (t : ℤ) := Y t+v
  let j₀ : Fin (m+1) := Fin.last m
  let u (i : Fin (m+1)) : ℝ := if i=j₀ then 1 else 0
  let w (j : Fin (m+1)) : ℝ := if h : j.val < m then v.ofLp ⟨j.val,h⟩ else 0
  let R := Matrix.vecMulVec u w
  let C := 1+R
  have hw : w j₀ = 0 := by
    simp [w,j₀]
  have hu : w ⬝ᵥ u = 0 := by
    simpa only [u,dotProduct,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true] using hw
  have hR : R*R = 0 := by
    rw [show R = Matrix.vecMulVec u w from rfl,Matrix.vecMulVec_mul_vecMulVec,hu,zero_smul]
    funext i j
    simp only [Matrix.vecMulVec_apply,Pi.zero_apply,mul_zero,Matrix.zero_apply]
  have hC : IsUnit C := by
    refine isUnit_iff_exists_inv.mpr ⟨1-R,?_⟩
    simp only [C,Matrix.mul_sub,Matrix.add_mul,Matrix.one_mul,Matrix.mul_one,hR,add_zero,add_sub_cancel_right]
  let L : Matrix (Fin n) (Fin (m+1)) ℝ := johansenLongDesign n p .restrictedIntercept Y
  let L' : Matrix (Fin n) (Fin (m+1)) ℝ := johansenLongDesign n p .restrictedIntercept Y'
  have hL : L *ᵥ u = 1 := by
    funext i
    simp only [Matrix.mulVec,dotProduct,u,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
    simp [L,johansenLongDesign,j₀]
  have hShift : L' = L*C := by
    rw [show C = 1+Matrix.vecMulVec u w from rfl,Matrix.mul_add,Matrix.mul_one,Matrix.mul_vecMulVec,hL]
    funext i j
    change L' i j = L i j+1*w j
    by_cases h : j.val < m
    · simp only [L',L,johansenLongDesign,w,h,dite_eq_left,one_mul,Y',WithLp.ofLp_add,Pi.add_apply]
    · simp only [L',L,johansenLongDesign,w,h,dite_false,one_mul,add_zero]
  have hd (t s : ℤ) : Y' t-Y' s = Y t-Y s := by
    dsimp only [Y']
    abel_nf
  have hShort : johansenShortDesign n p .restrictedIntercept Y' =
      johansenShortDesign n p .restrictedIntercept Y := by
    funext i j
    cases j <;> simp only [johansenShortDesign,Sum.elim_inl,Sum.elim_inr,hd]
  have hResp : johansenResponse n p Y' = johansenResponse n p Y := by
    funext i j
    simp only [johansenResponse,hd]
  refine ⟨C,hC,?_⟩
  let M := johansenResidualizer (johansenShortDesign n p .restrictedIntercept Y)
  let U := johansenResponse n p Y
  have hQ : Q = johansenGramPencil (M*U) (M*L) :=
    johansenSamplePencil_blocks n p .restrictedIntercept Y
  have hQ' : johansenSamplePencil n p .restrictedIntercept Y' =
      johansenGramPencil (M*U) (M*L') := by
    rw [johansenSamplePencil_blocks,hShort,hResp]
    rfl
  change johansenSamplePencil n p .restrictedIntercept Y' = _
  rw [hQ',hQ,hShift,← Matrix.mul_assoc M L C]
  exact johansen_gram_pencil_recoding (M*U) (M*L) C

end Hansen_METRICS.Ch16
