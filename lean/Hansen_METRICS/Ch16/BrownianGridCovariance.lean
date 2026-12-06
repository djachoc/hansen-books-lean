import Hansen_METRICS.Ch16.PathGridReadout
import Mathlib.LinearAlgebra.Matrix.PosDef

noncomputable section

open Set Filter MeasureTheory
open scoped Topology Matrix

namespace Hansen_METRICS.Ch16

private def gridIncrementLoading {n m : ℕ} (k : Fin n) :
    Matrix (Fin n × Fin m) (Fin m) ℝ :=
  fun i j => if k.val ≤ i.1.val then if j = i.2 then 1 else 0 else 0

/-- The right-grid Brownian covariance uses the min kernel. -/
def brownianRightGridCovariance {m : ℕ} (n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ :=
  fun i j => min (levelGridTime n (i.1.val+1)).val (levelGridTime n (j.1.val+1)).val * S i.2 j.2

private theorem sum_le_grid {n : ℕ} (i j : Fin n) :
    (∑ k : Fin n, if k.val ≤ i.val ∧ k.val ≤ j.val then (1 : ℝ) else 0) =
      ((min i.val j.val + 1 : ℕ) : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => if k ≤ i.val ∧ k ≤ j.val then (1 : ℝ) else 0)]
  rw [Finset.sum_ite]
  have hFilter : (Finset.range n).filter (fun k : ℕ => k ≤ i.val ∧ k ≤ j.val) =
      Finset.range (min i.val j.val + 1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    have hi := i.isLt
    have hj := j.isLt
    omega
  simp [hFilter]

private theorem incrementContribution_apply {n m : ℕ} (S : Matrix (Fin m) (Fin m) ℝ)
    (k : Fin n) (i j : Fin n × Fin m) :
    ((gridIncrementLoading k * S * (gridIncrementLoading k)ᵀ) :
      Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) i j =
      if k.val ≤ i.1.val ∧ k.val ≤ j.1.val then S i.2 j.2 else 0 := by
  by_cases hi : k.val ≤ i.1.val <;> by_cases hj : k.val ≤ j.1.val <;>
    simp [gridIncrementLoading, Matrix.mul_apply, Matrix.transpose_apply, hi, hj, ite_mul, mul_ite]

private theorem brownianRightGridCovariance_eq_sum {n m : ℕ} (S : Matrix (Fin m) (Fin m) ℝ) :
    brownianRightGridCovariance n S =
      (n : ℝ)⁻¹ • ∑ k : Fin n, gridIncrementLoading k * S * (gridIncrementLoading k)ᵀ := by
  ext i j
  have hi : i.1.val+1 ≤ n := i.1.isLt
  have hj : j.1.val+1 ≤ n := j.1.isLt
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.1.isLt)
  simp only [brownianRightGridCovariance, levelGridTime, min_eq_right hi, min_eq_right hj,
    Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, incrementContribution_apply]
  have hsum :
      (∑ k : Fin n, if k.val ≤ i.1.val ∧ k.val ≤ j.1.val then S i.2 j.2 else 0) =
       ((min i.1.val j.1.val+1 : ℕ) : ℝ) * S i.2 j.2 := by
    rw [← sum_le_grid i.1 j.1, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    split <;> simp_all
  rw [hsum]
  have hmin : min (((i.1.val+1 : ℕ) : ℝ)/n) (((j.1.val+1 : ℕ) : ℝ)/n) =
      (((min i.1.val j.1.val+1 : ℕ) : ℝ)/n) := by
    have h : Monotone (fun x : ℕ => (x : ℝ)/n) :=
      fun a b h => div_le_div_of_nonneg_right (Nat.cast_le.mpr h) hn.le
    rw [← h.map_min]
    congr 2
    omega
  rw [hmin]
  ring

/-- The covariance matrices of all finite Brownian right-grid evaluations
are positive semidefinite. -/
theorem brownianRightGridCovariance_posSemidef {m : ℕ} (n : ℕ) {S : Matrix (Fin m) (Fin m) ℝ}
    (hS : S.PosSemidef) : (brownianRightGridCovariance n S).PosSemidef := by
  rw [brownianRightGridCovariance_eq_sum]
  apply Matrix.PosSemidef.smul _ (by positivity)
  apply Matrix.posSemidef_sum
  intro k _
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hS.mul_mul_conjTranspose_same (gridIncrementLoading k)

/-- Linear weights applied to the time coordinate of a Brownian evaluation
vector, leaving its spatial coordinates in their original order. -/
def gridWeightMatrix {n m : ℕ} (w : Fin n → ℝ) : Matrix (Fin m) (Fin n × Fin m) ℝ :=
  fun j i => if i.2 = j then w i.1 else 0

/-- An increment contributes to all levels at and after its index. -/
def gridWeightTail {n : ℕ} (w : Fin n → ℝ) (k : Fin n) : ℝ :=
  ∑ i, if k.val ≤ i.val then w i else 0

private theorem weight_mul_loading {n m : ℕ} (w : Fin n → ℝ) (k : Fin n) :
    (gridWeightMatrix (m := m) w * gridIncrementLoading k) =
      gridWeightTail w k • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  ext i j
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, gridWeightMatrix, gridIncrementLoading,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, gridWeightTail]
  by_cases hij : i = j
  · subst j
    simp only [ite_true, mul_one]
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : k.val ≤ t.val
    · simp [ht, mul_ite]
    · simp [ht]
  · simp only [ite_eq_right hij, mul_zero]
    apply Finset.sum_eq_zero
    intro t _
    by_cases ht : k.val ≤ t.val
    · simp [ht, Ne.symm hij, mul_ite]
    · simp [ht]

/-- The covariance of a weighted Brownian right-grid evaluation vector is
the innovation covariance times the sum of squared cumulative weights. -/
theorem brownianRightGridCovariance_weighted {n m : ℕ}
    (S : Matrix (Fin m) (Fin m) ℝ) (w : Fin n → ℝ) :
    let A := gridWeightMatrix (m := m) w
    A * brownianRightGridCovariance n S * Aᵀ =
      ((n : ℝ)⁻¹ * ∑ k : Fin n, (gridWeightTail w k)^2) • S := by
  intro A
  rw [brownianRightGridCovariance_eq_sum, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  have hTerm (k : Fin n) :
      A * (gridIncrementLoading k * S * (gridIncrementLoading k)ᵀ) * Aᵀ =
        (gridWeightTail w k)^2 • S := by
    calc
      _ = (A * gridIncrementLoading k) * S * (A * gridIncrementLoading k)ᵀ := by
        rw [Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [weight_mul_loading, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul,
          Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, ← pow_two]
  simp_rw [hTerm]
  rw [← Finset.sum_smul, smul_smul]

end Hansen_METRICS.Ch16

