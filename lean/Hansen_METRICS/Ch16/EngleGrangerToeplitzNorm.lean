import Hansen_METRICS.Ch16.EngleGrangerGrowingGram

noncomputable section

open Matrix Set WithLp
open scoped Matrix Matrix.Norms.L2Operator Topology

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. A common bound for the absolute row and column sums bounds the
Euclidean operator norm, independently of matrix size. -/
theorem engleGranger_operatorNorm_le_row_col_abs {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ)
    {K : ℝ} (hK : 0 ≤ K) (hR : ∀ i, ∑ j, |A i j| ≤ K)
    (hC : ∀ j, ∑ i, |A i j| ≤ K) : ‖A‖ ≤ K := by
  rw [Matrix.cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hK
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK (norm_nonneg _))).mp
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  have hRow (i : Fin q) :
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) A x).ofLp i)^2 ≤ K * ∑ j, |A i j| * (x.ofLp j)^2 := by
    let w (j : Fin q) := |A i j|
    let a (j : Fin q) := Real.sqrt (w j)
    let b (j : Fin q) := a j * |x.ofLp j|
    have hW (j : Fin q) : (a j)^2 = w j := Real.sq_sqrt (abs_nonneg _)
    have hb (j : Fin q) : (b j)^2 = w j * (x.ofLp j)^2 := by
      rw [show b j = a j * |x.ofLp j| from rfl, mul_pow, hW, sq_abs]
    have hab (j : Fin q) : a j * b j = w j * |x.ofLp j| := by
      rw [show b j = a j * |x.ofLp j| from rfl, ← mul_assoc, ← sq, hW]
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
    simp only [hab, hW, hb] at hCS
    have hA : |(Matrix.toEuclideanCLM (𝕜 := ℝ) A x).ofLp i| ≤ ∑ j, w j * |x.ofLp j| := by
      change |∑ j, A i j * x.ofLp j| ≤ _
      simpa only [abs_mul, w] using Finset.abs_sum_le_sum_abs (fun j => A i j * x.ofLp j) Finset.univ
    rw [← sq_abs ((Matrix.toEuclideanCLM (𝕜 := ℝ) A x).ofLp i)]
    calc
      _ ≤ (∑ j, w j * |x.ofLp j|)^2 := pow_le_pow_left₀ (abs_nonneg _) hA 2
      _ ≤ (∑ j, w j) * ∑ j, w j * (x.ofLp j)^2 := hCS
      _ ≤ _ := mul_le_mul_of_nonneg_right (hR i) (Finset.sum_nonneg fun j _ => by dsimp [w]; positivity)
  calc
    _ ≤ ∑ i, K * ∑ j, |A i j| * (x.ofLp j)^2 := Finset.sum_le_sum fun i _ => hRow i
    _ = K * ∑ j, (∑ i, |A i j|) * (x.ofLp j)^2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ ≤ K * ∑ j, K * (x.ofLp j)^2 := by
      gcongr with j _
      exact hC j
    _ = _ := by rw [← Finset.mul_sum, ← mul_assoc, ← sq]

/-- ECON Theorem 16.20. Absolute summability of Toeplitz entries gives a dimension-free
operator bound for every finite section. -/
theorem engleGranger_toeplitz_operatorNorm_le (g : ℤ → ℝ)
    (hg : Summable fun t => |g t|) (q : ℕ) :
    ‖(show Matrix (Fin q) (Fin q) ℝ from fun i j => g ((i.val : ℤ)-j.val))‖ ≤ ∑' t : ℤ, |g t| := by
  apply engleGranger_operatorNorm_le_row_col_abs _ (tsum_nonneg fun _ => abs_nonneg _)
  · intro i
    let e : Fin q → ℤ := fun j => (i.val : ℤ)-j.val
    have he : Function.Injective e := by
      intro x y h
      apply Fin.ext
      change (i.val : ℤ)-x.val = (i.val : ℤ)-y.val at h
      omega
    simpa only [Function.comp_def, tsum_fintype] using tsum_comp_le_tsum_of_inj hg (fun _ => abs_nonneg _) he
  · intro j
    let e : Fin q → ℤ := fun i => (i.val : ℤ)-j.val
    have he : Function.Injective e := by
      intro x y h
      apply Fin.ext
      change (x.val : ℤ)-j.val = (y.val : ℤ)-j.val at h
      omega
    simpa only [Function.comp_def, tsum_fintype] using tsum_comp_le_tsum_of_inj hg (fun _ => abs_nonneg _) he

end Hansen_METRICS.Ch16
