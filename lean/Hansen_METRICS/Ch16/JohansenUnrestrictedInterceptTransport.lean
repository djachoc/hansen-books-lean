import Hansen_METRICS.Ch16.JohansenDeterministicColumns

/-! Short-run residualization is invariant under an affine level shift
when the short design contains an unrestricted intercept. -/

noncomputable section

open Matrix Finset
open scoped Matrix

namespace Hansen_METRICS.Ch16

set_option maxHeartbeats 700000 in
/-- ECON Theorem 16.22. An unrestricted-intercept short design absorbs the constant change in
every lagged difference induced by an affine level shift. The sample
residualizer is identical for the two designs, including singular samples. -/
theorem johansen_affine_short_residualizer {n m p : ℕ} (model : JohansenDeterministic)
    (hModel : 0 < model.shortColumns)
    (Y : ℤ → EuclideanSpace ℝ (Fin m)) (v w : EuclideanSpace ℝ (Fin m)) :
    johansenResidualizer
        (johansenShortDesign n p model (fun t => Y t+v+(t:ℝ) • w)) =
      johansenResidualizer (johansenShortDesign n p model Y) := by
  let Y' (t : ℤ) := Y t+v+(t:ℝ) • w
  let k := (Fin p × Fin m) ⊕ Fin model.shortColumns
  let j₀ : k := Sum.inr ⟨0,hModel⟩
  let u (i : k) : ℝ := if i=j₀ then 1 else 0
  let v₀ (i : k) := Sum.elim (fun j => w.ofLp j.2) (fun _ => 0) i
  let R := Matrix.vecMulVec u v₀
  let C := 1+R
  have h0 : v₀ ⬝ᵥ u = 0 := by
    simpa only [u,dotProduct,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true] using
      (show v₀ j₀ = 0 from rfl)
  have hR : R*R = 0 := by
    rw [show R = Matrix.vecMulVec u v₀ from rfl,Matrix.vecMulVec_mul_vecMulVec,h0,zero_smul]
    funext i j
    simp only [Matrix.vecMulVec_apply,Pi.zero_apply,mul_zero,Matrix.zero_apply]
  have hC : IsUnit C := by
    refine isUnit_iff_exists_inv.mpr ⟨1-R,?_⟩
    simp only [C,Matrix.mul_sub,Matrix.add_mul,Matrix.one_mul,Matrix.mul_one,hR,add_zero,add_sub_cancel_right]
  let Z := johansenShortDesign n p model Y
  have hZ1 : Z *ᵥ u = 1 := by
    funext i
    simpa only [Matrix.mulVec,dotProduct,u,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true,Pi.one_apply] using
      (show Z i j₀ = 1 from rfl)
  have hd (t : ℤ) : Y' t-Y' (t-1) = Y t-Y (t-1)+w := by
    simp only [Y',Int.cast_sub,Int.cast_one,sub_smul,one_smul]
    abel_nf
  have hD : johansenShortDesign n p model Y' = Z*C := by
    rw [show C = 1+Matrix.vecMulVec u v₀ from rfl,
      Matrix.mul_add,Matrix.mul_one,Matrix.mul_vecMulVec,hZ1]
    funext t i
    change johansenShortDesign n p model Y' t i = Z t i+1*v₀ i
    rcases i with i|i
    · have hidx : (t.val:ℤ)+p+1-i.1.val-2 = ((t.val:ℤ)+p+1-i.1.val-1)-1 := by omega
      simp only [Z,johansenShortDesign,Sum.elim_inl,hidx,hd,WithLp.ofLp_add,Pi.add_apply,one_mul,v₀]
    · simp only [Z,johansenShortDesign,Sum.elim_inr,v₀,one_mul,add_zero]
  change johansenResidualizer (johansenShortDesign n p model Y') = johansenResidualizer Z
  rw [hD]
  exact johansen_residualizer_recode Z C hC

end Hansen_METRICS.Ch16
