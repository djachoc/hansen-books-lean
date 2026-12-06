import Hansen_METRICS.Ch16.EngleGrangerGrowingGram

noncomputable section

open Matrix WithLp
open scoped Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. The index multiplication operator for a finite lag vector. -/
def engleGrangerLagWeight (q : ℕ) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.diagonal fun i => (i.val : ℝ)+1

/-- ECON Theorem 16.20. The commutator of the lag index operator with a Toeplitz matrix
multiplies each lag coefficient by its signed lag. -/
theorem engleGranger_lagWeight_commutator {q : ℕ} (γ : ℤ → ℝ) :
    let A : Matrix (Fin q) (Fin q) ℝ := fun i j => γ ((i.val : ℤ)-j.val)
    engleGrangerLagWeight q * A - A * engleGrangerLagWeight q =
      fun i j => (((i.val : ℤ)-j.val : ℤ) : ℝ) * γ ((i.val : ℤ)-j.val) := by
  intro A
  ext i j
  simp only [engleGrangerLagWeight, Matrix.sub_apply]
  rw [Matrix.diagonal_mul _ A, Matrix.mul_diagonal _ A]
  simp only [A, Int.cast_sub, Int.cast_natCast]
  ring

/-- ECON Theorem 16.20. Applying the Yule-Walker normal equations after
lag-index weighting controls weighted finite predictor norms with two
commutator bounds and the same population inverse bound. -/
theorem engleGranger_weighted_finite_predictor_bounds {q : ℕ}
    (A D : Matrix (Fin q) (Fin q) ℝ) (hA : IsUnit A.det)
    {B K₁ K₂ : ℝ} (hB : 0 ≤ B)
    (hAinv : ‖A⁻¹‖ ≤ B) (hC₁ : ‖D*A-A*D‖ ≤ K₁)
    (hC₂ : ‖D*(D*A-A*D)-(D*A-A*D)*D‖ ≤ K₂)
    (x : EuclideanSpace ℝ (Fin q)) :
    let A₀ := Matrix.toEuclideanCLM (𝕜 := ℝ) A
    let D₀ := Matrix.toEuclideanCLM (𝕜 := ℝ) D
    let y := A₀ x
    ‖x‖ ≤ B*‖y‖ ∧
      ‖D₀ x‖ ≤ B*(‖D₀ y‖ + K₁*‖x‖) ∧
      ‖D₀ (D₀ x)‖ ≤ B*(‖D₀ (D₀ y)‖ + 2*K₁*‖D₀ x‖ + K₂*‖x‖) := by
  intro A₀ D₀ y
  let L₀ := Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹
  let C₁ := Matrix.toEuclideanCLM (𝕜 := ℝ) (D*A-A*D)
  let C₂ := Matrix.toEuclideanCLM (𝕜 := ℝ) (D*(D*A-A*D)-(D*A-A*D)*D)
  have hInv : L₀ * A₀ = 1 := by
    change Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ * Matrix.toEuclideanCLM (𝕜 := ℝ) A = _
    rw [← map_mul, Matrix.nonsing_inv_mul _ hA, map_one]
  have hCut (z : EuclideanSpace ℝ (Fin q)) : ‖z‖ ≤ B*‖A₀ z‖ := by
    have hL : ‖L₀‖ ≤ B := hAinv
    have hz : L₀ (A₀ z) = z := DFunLike.congr_fun hInv z
    calc
      ‖z‖ = ‖L₀ (A₀ z)‖ := congrArg norm hz.symm
      _ ≤ ‖L₀‖ * ‖A₀ z‖ := L₀.le_opNorm (A₀ z)
      _ ≤ _ := mul_le_mul_of_nonneg_right hL (norm_nonneg _)
  have hCom₁ : C₁ = D₀*A₀-A₀*D₀ := by
    change Matrix.toEuclideanCLM (𝕜 := ℝ) (D*A-A*D) = _
    simp only [map_sub, map_mul, D₀, A₀]
  have hCom₂ : C₂ = D₀*C₁-C₁*D₀ := by
    change Matrix.toEuclideanCLM (𝕜 := ℝ) (D*(D*A-A*D)-(D*A-A*D)*D) = _
    simp only [map_sub, map_mul, D₀, C₁]
  have hAD : A₀*D₀ = D₀*A₀-C₁ := by rw [hCom₁]; abel
  have hADD : A₀*(D₀*D₀) = D₀*(D₀*A₀) - (C₁*D₀ + C₁*D₀) - C₂ := by
    calc
      _ = (A₀*D₀)*D₀ := (mul_assoc _ _ _).symm
      _ = (D₀*A₀-C₁)*D₀ := congrArg (fun Z => Z*D₀) hAD
      _ = D₀*(A₀*D₀)-C₁*D₀ := by rw [sub_mul, mul_assoc]
      _ = D₀*(D₀*A₀-C₁)-C₁*D₀ := congrArg (fun Z => D₀*Z-C₁*D₀) hAD
      _ = _ := by rw [mul_sub, hCom₂]; abel
  have hD₁ : A₀ (D₀ x) = D₀ y - C₁ x := DFunLike.congr_fun hAD x
  have hD₂ : A₀ (D₀ (D₀ x)) = D₀ (D₀ y) - (C₁ (D₀ x) + C₁ (D₀ x)) - C₂ x :=
    DFunLike.congr_fun hADD x
  have hCn₁ (z : EuclideanSpace ℝ (Fin q)) : ‖C₁ z‖ ≤ K₁*‖z‖ :=
    (C₁.le_opNorm _).trans (mul_le_mul_of_nonneg_right (show ‖C₁‖ ≤ K₁ from hC₁) (norm_nonneg _))
  have hCn₂ (z : EuclideanSpace ℝ (Fin q)) : ‖C₂ z‖ ≤ K₂*‖z‖ :=
    (C₂.le_opNorm _).trans (mul_le_mul_of_nonneg_right (show ‖C₂‖ ≤ K₂ from hC₂) (norm_nonneg _))
  refine ⟨hCut x, (hCut (D₀ x)).trans (mul_le_mul_of_nonneg_left ?_ hB),
    (hCut (D₀ (D₀ x))).trans (mul_le_mul_of_nonneg_left ?_ hB)⟩
  · rw [hD₁]
    exact (norm_sub_le _ _).trans (add_le_add (le_refl _) (hCn₁ x))
  · rw [hD₂]
    apply (norm_sub_le _ _).trans
    have hMid := (norm_sub_le (D₀ (D₀ y)) (C₁ (D₀ x) + C₁ (D₀ x))).trans
      (add_le_add (le_refl _) ((norm_add_le _ _).trans (add_le_add (hCn₁ (D₀ x)) (hCn₁ (D₀ x)))))
    have hFin := add_le_add hMid (hCn₂ x)
    linarith only [hFin]

end Hansen_METRICS.Ch16
