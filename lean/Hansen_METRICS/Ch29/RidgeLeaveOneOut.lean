import Hansen_METRICS.Ch03.LeastSquaresAlgebra
import Mathlib.Tactic

noncomputable section

open Matrix

namespace Hansen_METRICS.Ch29

private theorem outer_mulVec {κ : Type*} [Fintype κ] (v w : κ → ℝ) :
    vecMulVec v v *ᵥ w = (v ⬝ᵥ w) • v := by
  ext j
  simp [vecMulVec_mulVec, Pi.smul_apply, mul_comm]

private theorem rankOneResidual {κ : Type*} [Fintype κ] [DecidableEq κ]
    {B : Matrix κ κ ℝ} (hB : B.PosDef) (v d : κ → ℝ) (y : ℝ) :
    let A := B + vecMulVec v v
    let h := v ⬝ᵥ (A⁻¹ *ᵥ v)
    h < 1 ∧
      y - v ⬝ᵥ (B⁻¹ *ᵥ (d - y • v)) = (y - v ⬝ᵥ (A⁻¹ *ᵥ d)) / (1 - h) := by
  let A := B + vecMulVec v v
  let u := A⁻¹ *ᵥ v
  let h := v ⬝ᵥ u
  let b := A⁻¹ *ᵥ d
  let bdel := B⁻¹ *ᵥ (d - y • v)
  have houter : (vecMulVec v v).PosSemidef := by
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star v
  have hA : A.PosDef := hB.add_posSemidef houter
  have hAdet := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hBdet := (Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit
  have hAu : A *ᵥ u = v := by
    dsimp [u]; rw [mulVec_mulVec, mul_nonsing_inv _ hAdet, one_mulVec]
  have hAb : A *ᵥ b = d := by
    dsimp [b]; rw [mulVec_mulVec, mul_nonsing_inv _ hAdet, one_mulVec]
  have hBbdel : B *ᵥ bdel = d - y • v := by
    dsimp [bdel]; rw [mulVec_mulVec, mul_nonsing_inv _ hBdet, one_mulVec]
  have hBu : B *ᵥ u = (1 - h) • v := by
    have hv : B *ᵥ u + h • v = v := by
      simpa only [A, add_mulVec, outer_mulVec, h] using hAu
    rw [sub_smul, one_smul]
    exact eq_sub_of_add_eq hv
  have hh : h < 1 := by
    by_cases hv : v = 0
    · simp [h, hv]
    · have hu : u ≠ 0 := by
        intro hz
        exact hv (by simpa only [hz, mulVec_zero] using hAu.symm)
      have hhpos := hB.dotProduct_mulVec_pos hu
      rw [star_trivial, hBu, dotProduct_smul, smul_eq_mul, dotProduct_comm u v] at hhpos
      change 0 < (1 - h) * h at hhpos
      by_contra! hlt
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlt)
        (zero_le_one.trans hlt))) hhpos
  have hBb : B *ᵥ b = d - (v ⬝ᵥ b) • v := by
    have hb : B *ᵥ b + (v ⬝ᵥ b) • v = d := by
      simpa only [A, add_mulVec, outer_mulVec] using hAb
    exact eq_sub_of_add_eq hb
  have hdiff : B *ᵥ (b - bdel) = (y - v ⬝ᵥ b) • v := by
    rw [mulVec_sub, hBb, hBbdel]
    funext j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hBinj : Function.Injective B.mulVec := (Matrix.mulVec_injective_iff_isUnit).mpr hB.isUnit
  have hscale : (1 - h) • (b - bdel) = (y - v ⬝ᵥ b) • u := by
    apply hBinj
    rw [mulVec_smul, mulVec_smul, hdiff, hBu, smul_smul, smul_smul]
    ring_nf
  have hz := congrArg (fun w => v ⬝ᵥ w) hscale
  simp only [dotProduct_smul, dotProduct_sub, smul_eq_mul] at hz
  change (1 - h) * (v ⬝ᵥ b - v ⬝ᵥ bdel) = (y - v ⬝ᵥ b) * h at hz
  refine ⟨hh, ?_⟩
  change y - v ⬝ᵥ bdel = (y - v ⬝ᵥ b) / (1 - h)
  apply (eq_div_iff (sub_ne_zero.mpr hh.ne')).mpr
  nlinarith only [hz]

/-- ECON Theorem 29.1. With a positive-definite penalty, deleting one
observation gives the usual residual divided by one minus its ridge leverage. -/
theorem theorem_29_1 {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (Y : ι → ℝ) (Λ : Matrix κ κ ℝ) (hΛ : Λ.PosDef) (i : ι) :
    let A := Xᵀ * X + Λ
    let v := X i
    let h := v ⬝ᵥ (A⁻¹ *ᵥ v)
    h < 1 ∧
      Y i - v ⬝ᵥ ((A - vecMulVec v v)⁻¹ *ᵥ (Xᵀ *ᵥ Y - Y i • v)) =
        (Y i - v ⬝ᵥ (A⁻¹ *ᵥ (Xᵀ *ᵥ Y))) / (1 - h) := by
  let Xdel : Matrix {j : ι // j ≠ i} κ ℝ := X.submatrix Subtype.val id
  let B := Xdelᵀ * Xdel + Λ
  have hXdel : (Xdelᵀ * Xdel).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self Xdel
  have hB : B.PosDef := Matrix.PosDef.posSemidef_add hXdel hΛ
  let f := fun j : ι => vecMulVec (X j) (X j)
  have hs : (∑ j : {j : ι // j ≠ i}, f j) = ∑ j ∈ Finset.univ.erase i, f j :=
    (Finset.sum_subtype (Finset.univ.erase i) (fun j => by simp) f).symm
  have hGram : Xᵀ * X = Xdelᵀ * Xdel + vecMulVec (X i) (X i) := by
    rw [Ch03.transpose_mul_self_eq_sum_vecMulVec X, Ch03.transpose_mul_self_eq_sum_vecMulVec Xdel]
    change (∑ j, f j) = (∑ j : {j : ι // j ≠ i}, f j) + f i
    rw [hs, Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hA : Xᵀ * X + Λ = B + vecMulVec (X i) (X i) := by
    rw [hGram]
    change _ + _ + _ = _ + _ + _
    ac_rfl
  simpa only [hA, add_sub_cancel_right] using rankOneResidual hB (X i) (Xᵀ *ᵥ Y) (Y i)

/-- ECON Theorem 29.1. The leave-one-out ridge identity for an arbitrary penalty
matrix whose deleted penalized Gram `Xᵀ X + Λ - Xᵢ Xᵢᵀ` is positive definite. This
covers the group penalty with an unpenalized block (`λ₁ = 0`), where `Λ` is only
positive semidefinite, and it is the remark's condition `A > 0`, `hᵢᵢ < 1`. -/
theorem theorem_29_1_of_deleted_posDef {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (Y : ι → ℝ) (Λ : Matrix κ κ ℝ) (i : ι)
    (hdel : (Xᵀ * X + Λ - vecMulVec (X i) (X i)).PosDef) :
    let A := Xᵀ * X + Λ
    let v := X i
    let h := v ⬝ᵥ (A⁻¹ *ᵥ v)
    h < 1 ∧
      Y i - v ⬝ᵥ ((A - vecMulVec v v)⁻¹ *ᵥ (Xᵀ *ᵥ Y - Y i • v)) =
        (Y i - v ⬝ᵥ (A⁻¹ *ᵥ (Xᵀ *ᵥ Y))) / (1 - h) := by
  simpa only [sub_add_cancel] using
    rankOneResidual hdel (X i) (Xᵀ *ᵥ Y) (Y i)

end Hansen_METRICS.Ch29

