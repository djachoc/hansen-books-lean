import Hansen_METRICS.Ch16.ADFProbabilityTools
import Mathlib.Analysis.CStarAlgebra.Matrix
import Hansen_METRICS.Ch16.ADFLagCross

open Filter MeasureTheory
open scoped Topology

namespace Hansen_METRICS.Ch16

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

private theorem sqrt_gram_norm {m d : Type*} [Fintype m] [Fintype d]
    [DecidableEq d] (A : Matrix m d ℝ) :
    Real.sqrt ‖Aᴴ * A‖ = ‖A‖ := by
  rw [Matrix.l2_opNorm_conjTranspose_mul_self, ← pow_two, Real.sqrt_sq (norm_nonneg _)]

/-- ECON Theorem 16.20. Deterministic perturbation of a row Gram by a second design. Both design
matrices may already incorporate the same sample-size normalization. -/
theorem engleGranger_gram_add_sub_norm_le {m d : Type*} [Fintype m] [Fintype d]
    [DecidableEq m] [DecidableEq d] (A T : Matrix m d ℝ) :
    ‖(A + T)ᴴ * (A + T) - Aᴴ * A‖ ≤
      ‖Tᴴ * T‖ + 2 * Real.sqrt ‖Aᴴ * A‖ * Real.sqrt ‖Tᴴ * T‖ := by
  have hExpand : (A + T)ᴴ * (A + T) - Aᴴ * A =
      Tᴴ * T + (Aᴴ * T + Tᴴ * A) := by
    simp only [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add]
    abel
  have hAT : ‖Aᴴ * T‖ ≤ ‖A‖ * ‖T‖ := by
    simpa only [Matrix.l2_opNorm_conjTranspose] using Matrix.l2_opNorm_mul Aᴴ T
  have hTA : ‖Tᴴ * A‖ ≤ ‖T‖ * ‖A‖ := by
    simpa only [Matrix.l2_opNorm_conjTranspose] using Matrix.l2_opNorm_mul Tᴴ A
  rw [hExpand, sqrt_gram_norm, sqrt_gram_norm]
  calc
    _ ≤ ‖Tᴴ * T‖ + ‖Aᴴ * T + Tᴴ * A‖ := norm_add_le _ _
    _ ≤ ‖Tᴴ * T‖ + (‖Aᴴ * T‖ + ‖Tᴴ * A‖) := add_le_add_right (norm_add_le _ _) _
    _ ≤ ‖Tᴴ * T‖ + (‖A‖ * ‖T‖ + ‖T‖ * ‖A‖) := add_le_add_right (add_le_add hAT hTA) _
    _ = _ := by ring


/-- ECON Theorem 16.20. The small tail-Gram condition suffices to discard the signed design
cross products for a rectangular design with drifting numbers of columns. -/
theorem engleGranger_gram_tail_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m d : ℕ → ℕ}
    (A T : (n : ℕ) → Ω → Matrix (Fin (m n)) (Fin (d n)) ℝ)
    (hA : ADFBoundedInProb P (fun n ω => ‖(A n ω)ᴴ * A n ω‖))
    (hT : TendstoInMeasure P (fun n ω => ‖(T n ω)ᴴ * T n ω‖) atTop (fun _ => 0)) :
    TendstoInMeasure P (fun n ω => ‖(A n ω + T n ω)ᴴ * (A n ω + T n ω)
      - (A n ω)ᴴ * A n ω‖) atTop (fun _ => 0) := by
  let X (n : ℕ) (ω : Ω) := ‖(A n ω)ᴴ * A n ω‖
  let Y (n : ℕ) (ω : Ω) := ‖(T n ω)ᴴ * T n ω‖
  have hX : ADFBoundedInProb P (fun n ω => 2 * Real.sqrt (X n ω)) := by
    refine (((adf_boundedInProb_const 1).add hA).const_mul 2).mono
      (Eventually.of_forall fun n => ae_of_all _ fun ω => ?_)
    have hx : 0 ≤ X n ω := norm_nonneg _
    have hs : Real.sqrt (X n ω) ≤ 1 + X n ω := by
      nlinarith only [Real.sq_sqrt hx, sq_nonneg (Real.sqrt (X n ω) - 1)]
    change |2 * Real.sqrt (X n ω)| ≤ |2 * (1 + X n ω)|
    rw [abs_of_nonneg (show 0 ≤ 2 * Real.sqrt (X n ω) by positivity),
      abs_of_nonneg (show 0 ≤ 2 * (1 + X n ω) by positivity)]
    exact mul_le_mul_of_nonneg_left hs (by norm_num)
  have hY : TendstoInMeasure P (fun n ω => Real.sqrt (Y n ω)) atTop (fun _ => 0) := by
    rw [adf_tendstoInMeasure_zero_iff] at hT ⊢
    intro ε hε η hη
    filter_upwards [hT (ε^2) (sq_pos_of_pos hε) η hη] with n hn
    refine (measure_mono ?_).trans hn
    intro ω hω
    change ε ≤ |Real.sqrt (Y n ω)| at hω
    rw [abs_of_nonneg (Real.sqrt_nonneg _)] at hω
    change ε^2 ≤ |Y n ω|
    rw [abs_of_nonneg (show 0 ≤ Y n ω from norm_nonneg _)]
    calc ε^2 ≤ (Real.sqrt (Y n ω))^2 := (sq_le_sq₀ hε.le (Real.sqrt_nonneg _)).2 hω
         _ = Y n ω := Real.sq_sqrt (show 0 ≤ Y n ω from norm_nonneg _)
  refine adf_tendstoInMeasure_zero_of_abs_le
    (adf_tendstoInMeasure_zero_add hT (adf_tendstoInMeasure_zero_mul hX hY))
    (Eventually.of_forall fun n => ae_of_all _ fun ω => ?_)
  rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (add_nonneg (norm_nonneg _)
    (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)))]
  exact engleGranger_gram_add_sub_norm_le (A n ω) (T n ω)
end Hansen_METRICS.Ch16
