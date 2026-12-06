import Hansen_METRICS.Ch16.JohansenSampleBlocks
import Hansen_METRICS.Ch16.JohansenCorrectionInLags

/-! The finite sample response equation in Model 1 coordinates. -/

noncomputable section

open Matrix Finset
open scoped Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. The observed response is the structural loading on the stationary
cointegrating columns plus the lag regression and the innovations. -/
theorem johansen_observed_none_response {m r p n : ℕ}
    (Y e : ℤ → EuclideanSpace ℝ (Fin m))
    (A B : Matrix (Fin m) (Fin r) ℝ) (Gp : Fin p → Matrix (Fin m) (Fin m) ℝ)
    (hRec : ∀ t : ℤ, Y t-Y (t-1) =
      Matrix.toEuclideanCLM (𝕜:=ℝ) (A*Bᵀ) (Y (t-1)) + e t +
        ∑ i : Fin p, Matrix.toEuclideanCLM (𝕜:=ℝ) (Gp i) (Y (t-i.val-1)-Y (t-i.val-2))) :
    let S : Matrix (Fin n) (Fin r) ℝ := fun t j => (Bᵀ *ᵥ (Y ((t.val:ℤ)+p)).ofLp) j
    let Z := johansenLagDesign n p Y
    let C : Matrix (Fin p × Fin m) (Fin m) ℝ := fun j i => Gp j.1 i j.2
    let E : Matrix (Fin n) (Fin m) ℝ := fun t j => (e ((t.val:ℤ)+p+1)).ofLp j
    johansenResponse n p Y = S*Aᵀ+Z*C+E := by
  intro S Z C E
  funext t j
  let s : ℤ := (t.val:ℤ)+p+1
  have hs : s-1 = (t.val:ℤ)+p := by dsimp [s]; omega
  have ho (i : Fin p) : s-i.val-1 = (t.val:ℤ)+p-i.val := by dsimp [s]; omega
  have hp (i : Fin p) : s-i.val-2 = (t.val:ℤ)+p-i.val-1 := by dsimp [s]; omega
  change (Y s-Y (s-1)).ofLp j =
    (∑ k : Fin r, (Bᵀ *ᵥ (Y ((t.val:ℤ)+p)).ofLp) k * A j k) +
    (∑ k : Fin p × Fin m, (Y ((t.val:ℤ)+p-k.1.val)-Y ((t.val:ℤ)+p-k.1.val-1)).ofLp k.2 *
      Gp k.1 j k.2) + (e s).ofLp j
  rw [hRec s]
  simp only [WithLp.ofLp_add,Pi.add_apply,WithLp.ofLp_sum,Finset.sum_apply,Matrix.ofLp_toEuclideanCLM,
    Fintype.sum_prod_type,hs,ho,hp]
  rw [← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec,dotProduct]
  ac_rfl

end Hansen_METRICS.Ch16
