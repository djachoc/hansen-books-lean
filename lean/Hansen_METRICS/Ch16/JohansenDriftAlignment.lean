import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Orthogonal alignment of the deterministic drift with its last coordinate. -/

noncomputable section

open Matrix Finset
open scoped Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. A nonzero real vector can be sent to any chosen coordinate by an
orthogonal matrix, with positive coordinate equal to its Euclidean norm. -/
theorem johansen_exists_orthogonal_drift_alignment {d : ℕ}
    (c : Fin d → ℝ) (hc : c ≠ 0) (j₀ : Fin d) :
    ∃ R : Matrix (Fin d) (Fin d) ℝ, IsUnit R ∧ R*Rᵀ = 1 ∧
      ∃ rho : ℝ, 0 < rho ∧ R *ᵥ c = fun i => if i=j₀ then rho else 0 := by
  let b (i : Fin d) : ℝ := if i=j₀ then 1 else 0
  let rho := Real.sqrt (c ⬝ᵥ c)
  have hcc : 0 ≤ c ⬝ᵥ c := sum_nonneg fun j _ => mul_self_nonneg (c j)
  have hrho : 0 < rho := Real.sqrt_pos.mpr (lt_of_le_of_ne hcc (Ne.symm (dotProduct_self_eq_zero.not.mpr hc)))
  have hrhoSq : rho^2 = c ⬝ᵥ c := Real.sq_sqrt hcc
  have hbb : b ⬝ᵥ b = 1 := by simp [b,dotProduct]
  have hBasis : rho • b = (fun i => if i=j₀ then rho else 0) := by
    funext i
    by_cases hi : i=j₀ <;> simp [b,hi]
  let w := c-rho • b
  by_cases hw : w=0
  · refine ⟨1,isUnit_one,by simp,rho,hrho,?_⟩
    rw [Matrix.one_mulVec,← hBasis]
    exact sub_eq_zero.mp hw
  let q := w ⬝ᵥ w
  let z := 2/q
  let P := Matrix.vecMulVec w w
  let R := 1-z • P
  have hq : q ≠ 0 := dotProduct_self_eq_zero.not.mpr hw
  have hq' : q = 2*(w ⬝ᵥ c) := by
    have hbc : c ⬝ᵥ b = b ⬝ᵥ c := dotProduct_comm _ _
    dsimp only [q,w]
    simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,hbb,hbc,mul_one]
    nlinarith [hrhoSq]
  have hP : Pᵀ = P := Matrix.transpose_vecMulVec w w
  have hPP : P*P = q • P :=
    (Matrix.vecMulVec_mul_vecMulVec w w w w).trans (Matrix.vecMulVec_smul q w w)
  have hR : Rᵀ = R := by
    simp only [R,Matrix.transpose_sub,Matrix.transpose_one,Matrix.transpose_smul,hP]
  have hz : z*(z*q)=z+z := by
    dsimp only [z]
    field_simp [hq]
    ring
  have hRR : R*R=1 := by
    change (1-z • P)*(1-z • P) = 1
    calc
      _ = 1-z • P-(z • P-(z*(z*q)) • P) := by
        simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,
          Matrix.smul_mul,Matrix.mul_smul,hPP,smul_sub,smul_smul]
      _ = _ := by rw [hz,add_smul]; abel
  have hPvec : P *ᵥ c = (w ⬝ᵥ c) • w := by
    funext i
    change (∑ j : Fin d,(w i*w j)*c j) = (∑ j : Fin d,w j*c j)*w i
    rw [sum_mul]
    exact sum_congr rfl fun j _ => by ring
  have hZc : z*(w ⬝ᵥ c)=1 := by
    dsimp only [z]
    rw [div_mul_eq_mul_div,← hq',div_self hq]
  refine ⟨R,isUnit_iff_exists_inv.mpr ⟨R,hRR⟩,(by rw [hR,hRR]),rho,hrho,?_⟩
  change (1-z • P) *ᵥ c = _
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,hPvec,smul_smul,hZc,one_smul,← hBasis]
  dsimp only [w]
  abel

end Hansen_METRICS.Ch16
