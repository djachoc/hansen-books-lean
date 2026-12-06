import Hansen_METRICS.Ch16.ADFPartialOut
import Hansen_METRICS.Ch16.CointegrationStatistics

noncomputable section

open Matrix
open scoped Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. The difference-lag design in the residual ADF regression. -/
def engleGrangerLagDesign (q n : ℕ) (R : ℤ → ℝ) : Matrix (Fin n) (Fin q) ℝ :=
  fun i j => R ((i.val : ℤ) + q - j.val) - R ((i.val : ℤ) + q - j.val - 1)

/-- ECON Theorem 16.20. Exact normalized inputs after partialling out the
difference lags. The number of lag columns is unrestricted. -/
def engleGrangerNormalInputs {n q : ℕ} (R : ℤ → ℝ) (c : ℝ) :
    Matrix (Fin 1) (Fin 1) ℝ × (Fin 1 → ℝ) × ℝ :=
  let Z : Matrix (Fin n) (Fin 1) ℝ := fun i _ => c * R ((i.val : ℤ) + q)
  let X := engleGrangerLagDesign q n R
  let y := adfResponse q n R
  let H := (Xᵀ * X)⁻¹
  let d := Xᵀ *ᵥ y
  (Zᵀ * Z - Zᵀ * X * H * (Xᵀ * Z),
    Zᵀ *ᵥ y - (Zᵀ * X * H) *ᵥ d,
    (n : ℝ)⁻¹ * (y ⬝ᵥ y) - (n : ℝ)⁻¹ * (d ⬝ᵥ (H *ᵥ d)))

/-- ECON Theorem 16.20. With a nonsingular lag Gram, the ADF statistic is
a one-dimensional Dickey-Fuller readout of the normalized Schur complements. -/
theorem engleGranger_partialOut_readout {n q : ℕ} (R : ℤ → ℝ) {c : ℝ} (hc : 0 < c)
    (hX : IsUnit ((engleGrangerLagDesign q n R)ᵀ * engleGrangerLagDesign q n R).det) :
    adfStatistic q n .none R =
      let z := engleGrangerNormalInputs (n := n) (q := q) R c
      (dickeyFullerFitReadout z.1 z.2.1 z.2.2 (n : ℝ)⁻¹ 0).2 := by
  let A := adfDesign q n .none R
  let X := engleGrangerLagDesign q n R
  let Z : Matrix (Fin n) (Fin 1) ℝ := fun i _ => R ((i.val : ℤ) + q)
  let y := adfResponse q n R
  let e : Fin 1 ⊕ Fin q ≃ Fin (1 + q + DFDeterministic.none.columns) := finSumFinEquiv
  have hA : A.submatrix id e = fromCols Z X := by
    ext i (j | j)
    · have hj : j = 0 := Subsingleton.elim _ _
      subst j
      change R ((i.val : ℤ) + (q : ℤ) + 1 - 1) = R ((i.val : ℤ) + q)
      congr 1
      omega
    · have hcol : (e (Sum.inr j)).val = j.val + 1 := by
        change 1 + j.val = j.val + 1
        omega
      change (if (e (Sum.inr j)).val = 0 then _ else
          if (e (Sum.inr j)).val ≤ q then _ else _) = X i j
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      simp only [X, engleGrangerLagDesign, id_eq, hcol, Nat.cast_add, Nat.cast_one]
      congr 2 <;> omega
  have he : e (Sum.inl 0) = 0 := rfl
  have hZ : Z * diagonal (fun _ : Fin 1 => c) =
      (fun i _ => c * R ((i.val : ℤ) + q) : Matrix (Fin n) (Fin 1) ℝ) := by
    ext i j
    rw [Matrix.mul_diagonal]
    exact mul_comm _ _
  change olsTRatioAt A y 0 = _
  rw [← he, ← olsTRatioAt_submatrix A e y (Sum.inl (0 : Fin 1)), hA]
  simpa only [hZ,one_smul,one_pow,one_mul,engleGrangerNormalInputs,X,y] using
    olsTRatioAt_fromCols_readout Z X y (0 : Fin 1) hX (fun _ => c) (fun _ => hc.ne') 1
      (div_pos zero_lt_one hc)

/-- ECON Theorem 16.20. With an intercept, fitted residual increments are
the same linear combination of all coordinate increments at every date. -/
theorem engleGranger_residual_increment_intercept {m : ℕ} (n : ℕ)
    (Y : ℤ → EuclideanSpace ℝ (Fin (m+1))) (t : ℤ) :
    cointegratingResidual n false Y t - cointegratingResidual n false Y (t-1) =
      ((Y t).ofLp 0 - (Y (t-1)).ofLp 0) -
        ∑ j : Fin m, (((Y t).ofLp j.succ - (Y (t-1)).ofLp j.succ) *
          cointegratingCoefficient n false Y (Sum.inr j)) := by
  simp [cointegratingResidual, dotProduct, Fintype.sum_sum_type, cointegratingDesign,
    sub_mul, Finset.sum_sub_distrib]
  ring

/-- ECON Theorem 16.20. A fitted trend adds the same scalar offset to
residual increments at every date. -/
theorem engleGranger_residual_increment_trend {m : ℕ} (n : ℕ)
    (Y : ℤ → EuclideanSpace ℝ (Fin (m+1))) (t : ℤ) :
    cointegratingResidual n true Y t - cointegratingResidual n true Y (t-1) =
      ((Y t).ofLp 0 - (Y (t-1)).ofLp 0) -
        (∑ j : Fin m, (((Y t).ofLp j.succ - (Y (t-1)).ofLp j.succ) *
          cointegratingCoefficient n true Y (Sum.inr j))) -
        cointegratingCoefficient n true Y (Sum.inl 1) := by
  simp [cointegratingResidual, dotProduct, Fintype.sum_sum_type, cointegratingDesign,
    Fin.sum_univ_two, sub_mul, Finset.sum_sub_distrib]
  ring

end Hansen_METRICS.Ch16