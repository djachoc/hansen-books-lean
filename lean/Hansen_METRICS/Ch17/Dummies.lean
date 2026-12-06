import Hansen_METRICS.Ch17.Within
import Mathlib.Tactic

noncomputable section

open Matrix
open scoped MatrixOrder

namespace Hansen_METRICS.Ch17

/-- ECON Theorem 17.1. One indicator column for each observed panel unit. -/
def panelDummies {n N : ℕ} (unit : Fin n → Fin N) : Matrix (Fin n) (Fin N) ℝ :=
  Matrix.of fun i j => if unit i = j then 1 else 0

/-- ECON Theorem 17.1. The number of available observations for a panel unit. -/
def panelCount {n N : ℕ} (unit : Fin n → Fin N) (j : Fin N) : ℝ :=
  ∑ i : Fin n, panelDummies unit i j

/-- ECON Theorem 17.1. The dummy-variable Gram is diagonal with the observed unit counts. -/
theorem panelDummies_gram {n N : ℕ} (unit : Fin n → Fin N) :
    (panelDummies unit)ᵀ * panelDummies unit = diagonal (panelCount unit) := by
  classical
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, panelCount]
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl]
    apply Finset.sum_congr rfl
    intro l _
    by_cases hl : unit l = i <;> simp [panelDummies, hl]
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro l _
    by_cases hl : unit l = i
    · have hj : unit l ≠ j := by simpa [hl] using h
      simp [panelDummies, hj]
    · simp [panelDummies, hl]

/-- ECON Theorem 17.1. The within matrix on the actual observations of an
unbalanced panel reduces each unit's observations by its own time average. -/
def panelWithin {n N : ℕ} (unit : Fin n → Fin N) : Matrix (Fin n) (Fin n) ℝ :=
  1 - Matrix.of fun i l => if unit i = unit l then (panelCount unit (unit i))⁻¹ else 0

/-- ECON Theorem 17.1. The within transformation is the dummy-variable residual projection. -/
theorem annih_panelDummies {n N : ℕ} (unit : Fin n → Fin N)
    (hCount : ∀ j, 0 < panelCount unit j) :
    Ch03.annih (panelDummies unit) = panelWithin unit := by
  classical
  unfold Ch03.annih Ch03.hat panelWithin
  have hi : (diagonal (panelCount unit))⁻¹ =
      diagonal (fun j => (panelCount unit j)⁻¹) := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst j
      simp [(hCount i).ne']
    · simp [h]
  rw [panelDummies_gram, hi]
  congr 1
  ext i l
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (unit i)]
  · by_cases h : unit i = unit l
    · simp [panelDummies, h]
    · have h' : unit l ≠ unit i := Ne.symm h
      simp [panelDummies, h, h']
  · intro j _ hj
    simp [panelDummies, Ne.symm hj]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- ECON Theorem 17.1. Fixed effects estimation and least squares with one
dummy per observed unit have the same slope and the same observation residuals. -/
theorem theorem_17_1 {n N k : ℕ} (unit : Fin n → Fin N)
    (hCount : ∀ j, 0 < panelCount unit j)
    (X : Matrix (Fin n) (Fin k) ℝ) (Y : Fin n → ℝ)
    (hWithin : ((panelWithin unit * X)ᵀ * (panelWithin unit * X)).PosDef) :
    let D := panelDummies unit
    let Xt := panelWithin unit * X
    let Yt := panelWithin unit *ᵥ Y
    let W := Matrix.fromCols D X
    Ch03.olsCoef W Y ∘ Sum.inr = Ch03.olsCoef Xt Yt ∧
      Y - W *ᵥ Ch03.olsCoef W Y = Yt - Xt *ᵥ Ch03.olsCoef Xt Yt := by
  intro D Xt Yt W
  have hD : (Dᵀ * D).PosDef := by
    dsimp [D]
    rw [panelDummies_gram, Matrix.posDef_diagonal_iff]
    exact hCount
  have hM : Ch03.annih D = panelWithin unit := annih_panelDummies unit hCount
  have hGram : Xtᵀ * Xt = Xᵀ * Ch03.annih D * X := by
    dsimp only [Xt]
    rw [← hM, Matrix.transpose_mul, Ch03.annih_transpose, Matrix.mul_assoc _ _ (_ * _),
      ← Matrix.mul_assoc (Ch03.annih D), Ch03.annih_idempotent hD, Matrix.mul_assoc]
  have hW : (Wᵀ * W).PosDef :=
    (Ch03.posDef_fromCols_iff D X).mpr ⟨hD, hGram ▸ hWithin⟩
  have h := Ch03.theorem_3_5 hW Y
  simpa only [hM, Xt, Yt, eq_comm] using h.2

private theorem inverse_sub_posSemidef {k : ℕ} {A B : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (h : (B - A).PosSemidef) :
    (A⁻¹ - B⁻¹).PosSemidef := by
  let D := B - A
  have hB' : B⁻¹ᵀ = B⁻¹ := by
    simpa only [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hB.inv.isHermitian
  have hD' : Dᵀ = D := by
    simpa only [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using h.isHermitian
  have h1 := h.mul_mul_conjTranspose_same B⁻¹
  have h2 := hA.inv.posSemidef.mul_mul_conjTranspose_same (B⁻¹ * D)
  simp only [conjTranspose_eq_transpose_of_trivial, hB'] at h1
  simp only [conjTranspose_eq_transpose_of_trivial, transpose_mul, hB', hD'] at h2
  have hEq : A⁻¹ - B⁻¹ = B⁻¹ * D * B⁻¹ + (B⁻¹ * D) * A⁻¹ * (D * B⁻¹) := by
    have hAinv := Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit)
    have hAinv' := Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit)
    have hBinv := Matrix.nonsing_inv_mul B ((Matrix.isUnit_iff_isUnit_det _).mp hB.isUnit)
    have hBInv' := Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det _).mp hB.isUnit)
    have hBridge : D + D * A⁻¹ * D = D * A⁻¹ * B := by
      calc
        _ = D * (A⁻¹ * A) + D * A⁻¹ * D := by rw [hAinv, mul_one]
        _ = D * A⁻¹ * B := by dsimp [D]; noncomm_ring
    calc
      _ = B⁻¹ * (B - A) * A⁻¹ := by
        rw [Matrix.mul_sub, sub_mul, hBinv, one_mul, mul_assoc, hAinv', mul_one]
      _ = B⁻¹ * (D + D * A⁻¹ * D) * B⁻¹ := by
        rw [hBridge, ← Matrix.mul_assoc B⁻¹, Matrix.mul_assoc (B⁻¹ * (D * A⁻¹)), hBInv', mul_one,
          Matrix.mul_assoc]
      _ = _ := by noncomm_ring
  rw [hEq]
  exact h1.add h2

/-- ECON Result (17.9 variance comparison of fixed effects and pooled estimators Eq. 17.28).
The within Gram drops the positive semidefinite between-unit Gram, so the
homoskedastic fixed-effects covariance dominates the pooled covariance. -/
theorem result_17_9_variance_comparison_fixed_effects {n N k : ℕ}
    (unit : Fin n → Fin N) (hCount : ∀ j, 0 < panelCount unit j)
    (X : Matrix (Fin n) (Fin k) ℝ) {v : ℝ} (hv : 0 ≤ v)
    (hWithin : ((panelWithin unit * X)ᵀ * (panelWithin unit * X)).PosDef) :
    let A := (panelWithin unit * X)ᵀ * (panelWithin unit * X)
    let B := Xᵀ * X
    v • B⁻¹ ≤ v • A⁻¹ := by
  intro A B
  let D := panelDummies unit
  have hD : (Dᵀ * D).PosDef := by
    dsimp [D]
    rw [panelDummies_gram, Matrix.posDef_diagonal_iff]
    exact hCount
  have hM : Ch03.annih D = panelWithin unit := annih_panelDummies unit hCount
  have hGram : A = Xᵀ * Ch03.annih D * X := by
    dsimp only [A]
    rw [← hM, Matrix.transpose_mul, Ch03.annih_transpose, Matrix.mul_assoc _ _ (_ * _),
      ← Matrix.mul_assoc (Ch03.annih D), Ch03.annih_idempotent hD, Matrix.mul_assoc]
  have hGap : B - A = Xᵀ * Ch03.hat D * X := by
    rw [hGram, Ch03.annih]
    dsimp [B]
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, sub_sub_cancel]
  have hGapPos : (B - A).PosSemidef := by
    rw [hGap, ← conjTranspose_eq_transpose_of_trivial]
    exact (Ch03.hat_posSemidef hD).conjTranspose_mul_mul_same X
  have hB : B.PosDef := by
    have h := hWithin.add_posSemidef hGapPos
    have hEq : A + (B - A) = B := by abel
    exact hEq ▸ h
  rw [Matrix.le_iff, ← smul_sub]
  exact (inverse_sub_posSemidef hWithin hB hGapPos).smul hv

end Hansen_METRICS.Ch17
