import Hansen_METRICS.Ch16.DickeyFuller
import Hansen_METRICS.Ch16.DickeyFullerFitScaling

/-! Finite normalized regression readout for Dickey-Fuller statistics. -/

noncomputable section

open Matrix
open scoped Matrix

namespace Hansen_METRICS.Ch16

open Hansen_METRICS.Ch03

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The coefficient and t ratio read from the normalized sample Gram,
score, and response second moment. -/
def dickeyFullerFitReadout (G : Matrix J J ℝ) (s : J → ℝ) (D r : ℝ) (j : J) : ℝ × ℝ :=
  let b := G⁻¹ *ᵥ s
  (b j, b j / Real.sqrt ((D - r * (s ⬝ᵥ b)) * G⁻¹ j j))

private theorem fit_residual_dotProduct {I : Type*} [Fintype I]
    (A : Matrix I J ℝ) (y : I → ℝ) (hA : IsUnit (Aᵀ * A).det) :
    olsResid A y ⬝ᵥ olsResid A y = y ⬝ᵥ y - (Aᵀ *ᵥ y) ⬝ᵥ olsCoef A y := by
  let G := Aᵀ * A
  let s := Aᵀ *ᵥ y
  let b := olsCoef A y
  have hEq : G *ᵥ b = s := by
    change G *ᵥ (G⁻¹ *ᵥ s) = s
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA, Matrix.one_mulVec]
  have hCross : (A *ᵥ b) ⬝ᵥ y = s ⬝ᵥ b := by
    rw [dotProduct_comm (A *ᵥ b), ← Matrix.dotProduct_transpose_mulVec A b y, dotProduct_comm]
  have hSquare : (A *ᵥ b) ⬝ᵥ (A *ᵥ b) = s ⬝ᵥ b := by
    rw [← Matrix.dotProduct_transpose_mulVec A b (A *ᵥ b), Matrix.mulVec_mulVec, hEq, dotProduct_comm]
  change (y - A *ᵥ b) ⬝ᵥ (y - A *ᵥ b) = _
  rw [sub_dotProduct, dotProduct_sub y, dotProduct_sub (A *ᵥ b), hCross, hSquare,
    dotProduct_comm y (A *ᵥ b), hCross]
  ring

set_option maxHeartbeats 500000 in
/-- At a full-rank normalized regression, rescaling the response and
deterministic columns leaves the lagged-level t ratio unchanged. -/
theorem dickeyFuller_rescaled_fit (n : ℕ) (hn : 0 < n) (d : DFDeterministic) (Y : ℤ → ℝ)
    (w : Fin (1+0+d.columns) → ℝ) (hw : ∀ j, w j ≠ 0) {u : ℝ}
    (hu : u * (w 0)⁻¹ = (n : ℝ)) :
    let A := adfDesign 0 n d Y
    let y := adfResponse 0 n Y
    let W := A * Matrix.diagonal w
    let v := u • y
    let G := Wᵀ * W
    IsUnit G.det →
      dickeyFullerFitReadout G (Wᵀ *ᵥ v) ((n : ℝ)⁻¹ * (v ⬝ᵥ v)) (n : ℝ)⁻¹ 0 =
        ((n : ℝ) * adfCoefficient 0 n d Y 0, adfStatistic 0 n d Y) := by
  intro A y W v G hG
  let B := Aᵀ * A
  let c := olsCoef A y
  let E := Matrix.diagonal (fun j => (w j)⁻¹)
  let D := Matrix.diagonal w
  let b := olsCoef W v
  let s := Wᵀ *ᵥ v
  have hGd : G.det = D.det * B.det * D.det := by
    calc
      _ = (D * B * D).det := by
        dsimp only [G, W, D, B]
        rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
        simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.det_mul]
  have hB : IsUnit B.det := by
    by_contra h
    have hzero : B.det = 0 := by
      by_contra hnz
      exact h (isUnit_iff_ne_zero.mpr hnz)
    rw [hGd, hzero, mul_zero, zero_mul] at hG
    exact not_isUnit_zero hG
  have h := leastSquares_rescale_columns A hB y w hw u
  have hb : b 0 = (n : ℝ) * c 0 := by
    change olsCoef W v 0 = _
    rw [h.2.1, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal, ← mul_assoc, hu]
  have hInv : G⁻¹ 0 0 = ((w 0)⁻¹)^2 * B⁻¹ 0 0 := by
    change ((Wᵀ * W)⁻¹) 0 0 = _
    rw [h.1]
    change (E * B⁻¹ * E) 0 0 = _
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    ring
  have hRaw : (n : ℝ)⁻¹ * (olsResid A y ⬝ᵥ olsResid A y) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (adfResponse 0 n Y i -
        (adfDesign 0 n d Y *ᵥ adfCoefficient 0 n d Y) i)^2 := by
    simp only [olsResid, olsFitted, olsCoef, A, y, adfCoefficient, dotProduct, Pi.sub_apply, pow_two]
  have hRSS : (n : ℝ)⁻¹ * (v ⬝ᵥ v) - (n : ℝ)⁻¹ * (s ⬝ᵥ b) =
      u^2 * ((n : ℝ)⁻¹ * (olsResid A y ⬝ᵥ olsResid A y)) := by
    rw [← mul_sub, ← fit_residual_dotProduct W v hG, h.2.2,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    ring
  have hSqrt : Real.sqrt (((n : ℝ)⁻¹ * (v ⬝ᵥ v) - (n : ℝ)⁻¹ * (s ⬝ᵥ b)) *
      G⁻¹ 0 0) =
      (n : ℝ) * Real.sqrt (((n : ℝ)⁻¹ * (olsResid A y ⬝ᵥ olsResid A y)) * B⁻¹ 0 0) := by
    rw [hRSS, hInv]
    have hh : u^2 * ((n : ℝ)⁻¹ * (olsResid A y ⬝ᵥ olsResid A y)) *
        (((w 0)⁻¹)^2 * B⁻¹ 0 0) =
        (u * (w 0)⁻¹)^2 * (((n : ℝ)⁻¹ * (olsResid A y ⬝ᵥ olsResid A y)) * B⁻¹ 0 0) := by ring
    rw [hh, hu, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
  have hStat : adfStatistic 0 n d Y =
      c 0 / Real.sqrt (((n : ℝ)⁻¹ * (olsResid A y ⬝ᵥ olsResid A y)) * B⁻¹ 0 0) := by
    rw [hRaw]
    rfl
  change (b 0, b 0 / Real.sqrt (((n : ℝ)⁻¹ * (v ⬝ᵥ v) - (n : ℝ)⁻¹ * (s ⬝ᵥ b)) *
      G⁻¹ 0 0)) = ((n : ℝ) * c 0, adfStatistic 0 n d Y)
  rw [hb, hSqrt, hStat, mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hn.ne')]

end Hansen_METRICS.Ch16

