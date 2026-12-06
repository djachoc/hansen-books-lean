import Hansen_METRICS.Ch16.JohansenUnrestrictedInterceptTransport
import Hansen_METRICS.Ch16.JohansenStationaryFWL

/-! Exact affine response and lagged-level projections with an intercept. -/

noncomputable section

open Matrix Finset
open scoped Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. The short-run residualizer removes the intercept column. -/
theorem johansen_short_intercept_annihilates {n m p : ℕ} {model : JohansenDeterministic}
    (hModel : 0 < model.shortColumns) (Y : ℤ → EuclideanSpace ℝ (Fin m))
    (hZ : IsUnit ((johansenShortDesign n p model Y)ᵀ*johansenShortDesign n p model Y))
    {I : Type*} (a : I → ℝ) :
    johansenResidualizer (johansenShortDesign n p model Y) *
      Matrix.vecMulVec (1 : Fin n → ℝ) a = 0 := by
  let Z := johansenShortDesign n p model Y
  let j₀ : (Fin p × Fin m) ⊕ Fin model.shortColumns := Sum.inr ⟨0,hModel⟩
  let u (i : (Fin p × Fin m) ⊕ Fin model.shortColumns) : ℝ := if i=j₀ then 1 else 0
  have hZu : Z *ᵥ u = 1 := by
    funext i
    simp only [Matrix.mulVec,dotProduct,u,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true,Pi.one_apply]
    rfl
  change johansenResidualizer Z * Matrix.vecMulVec (1 : Fin n → ℝ) a = 0
  have hM : johansenResidualizer Z * Z = 0 := by
    rw [johansenResidualizer,Matrix.sub_mul,Matrix.one_mul]
    simp only [Matrix.mul_assoc]
    rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hZ),Matrix.mul_one,sub_self]
  rw [← hZu,← Matrix.mul_vecMulVec,← Matrix.mul_assoc,hM,Matrix.zero_mul]

/-- ECON Theorem 16.22. A deterministic affine trend changes each response by a constant and
leaves its projection off the short-run design unchanged. -/
theorem johansen_affine_short_projected_response {n m p : ℕ} (model : JohansenDeterministic)
    (hModel : 0 < model.shortColumns) (Y : ℤ → EuclideanSpace ℝ (Fin m))
    (v w : EuclideanSpace ℝ (Fin m))
    (hZ : IsUnit ((johansenShortDesign n p model Y)ᵀ*johansenShortDesign n p model Y)) :
    let Y' (t : ℤ) := Y t+v+(t:ℝ) • w
    johansenResidualizer (johansenShortDesign n p model Y') * johansenResponse n p Y' =
      johansenResidualizer (johansenShortDesign n p model Y) * johansenResponse n p Y := by
  intro Y'
  have hd (t : ℤ) : Y' t-Y' (t-1) = Y t-Y (t-1)+w := by
    simp only [Y',Int.cast_sub,Int.cast_one,sub_smul,one_smul]
    abel_nf
  have hU : johansenResponse n p Y' =
      johansenResponse n p Y+Matrix.vecMulVec (1 : Fin n → ℝ) w.ofLp := by
    funext i j
    simp only [johansenResponse,hd,WithLp.ofLp_add,Pi.add_apply,
      Matrix.add_apply,Matrix.vecMulVec_apply,Pi.one_apply,one_mul]
  rw [johansen_affine_short_residualizer model hModel Y v w,hU,Matrix.mul_add,
    johansen_short_intercept_annihilates hModel Y hZ,add_zero]

/-- ECON Theorem 16.22. With an unrestricted intercept alone, projection absorbs the level
offset and leaves the linear drift as an observed time-weighted column. -/
theorem johansen_intercept_projected_long_affine {n m p : ℕ}
    (Y : ℤ → EuclideanSpace ℝ (Fin m)) (v w : EuclideanSpace ℝ (Fin m))
    (hZ : IsUnit ((johansenShortDesign n p .intercept Y)ᵀ*johansenShortDesign n p .intercept Y)) :
    let Y' (t : ℤ) := Y t+v+(t:ℝ) • w
    let M := johansenResidualizer (johansenShortDesign n p .intercept Y)
    let c (i : Fin n) := (((i.val:ℤ)+p+1-1:ℤ):ℝ)
    johansenResidualizer (johansenShortDesign n p .intercept Y') * johansenLongDesign n p .intercept Y' =
      M*(johansenLongDesign n p .intercept Y+
        Matrix.vecMulVec c (fun j : Fin (m+JohansenDeterministic.intercept.longColumns) =>
          w.ofLp ⟨j.val,j.isLt⟩)) := by
  intro Y' M c
  let w₀ (j : Fin (m+JohansenDeterministic.intercept.longColumns)) := w.ofLp ⟨j.val,j.isLt⟩
  let v₀ (j : Fin (m+JohansenDeterministic.intercept.longColumns)) := v.ofLp ⟨j.val,j.isLt⟩
  have hL : johansenLongDesign n p .intercept Y' =
      (johansenLongDesign n p .intercept Y+Matrix.vecMulVec c w₀)+
        Matrix.vecMulVec (1 : Fin n → ℝ) v₀ := by
    funext i j
    have hj : j.val < m := j.isLt
    simp only [johansenLongDesign,hj,dite_eq_left,Y',WithLp.ofLp_add,WithLp.ofLp_smul,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.vecMulVec_apply,
      Pi.one_apply,one_mul,c,w₀,v₀]
    ring
  change johansenResidualizer (johansenShortDesign n p .intercept Y') * _ =
    M*(johansenLongDesign n p .intercept Y+Matrix.vecMulVec c w₀)
  rw [johansen_affine_short_residualizer .intercept (by decide) Y v w,hL,
    Matrix.mul_add,johansen_short_intercept_annihilates (by decide) Y hZ,add_zero]

end Hansen_METRICS.Ch16
