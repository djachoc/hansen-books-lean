import Hansen_METRICS.Ch16.ADFProbabilityTools
import Mathlib.Analysis.CStarAlgebra.Matrix

noncomputable section

open Filter MeasureTheory Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. Finitely many entry-coefficient Gram errors
remain negligible when combined using bounded-in-probability coefficients.
Both the Gram dimensions and the coefficients may vary with the sample. -/
theorem engleGranger_lag_gram_direction_transfer {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {q : ℕ → ℕ} (E : ι → ι → (n : ℕ) → Ω → Matrix (Fin (q n)) (Fin (q n)) ℝ)
    (c : ι → ℕ → Ω → ℝ)
    (hc : ∀ i, ADFBoundedInProb P (c i))
    (hE : ∀ i j, TendstoInMeasure P (fun n ω => ‖E i j n ω‖) atTop (fun _ => 0)) :
    TendstoInMeasure P (fun n ω => ‖∑ i, ∑ j, (c i n ω * c j n ω) • E i j n ω‖)
      atTop (fun _ => 0) := by
  have hAbs (i : ι) : ADFBoundedInProb P (fun n ω => |c i n ω|) :=
    (hc i).mono (Eventually.of_forall fun _ => ae_of_all _ fun _ => (abs_abs _).le)
  let W (i j : ι) (n : ℕ) (ω : Ω) := |c i n ω| * |c j n ω| * ‖E i j n ω‖
  have hW (i j : ι) : TendstoInMeasure P (W i j) atTop (fun _ => 0) :=
    adf_tendstoInMeasure_zero_mul ((hAbs i).mul (hAbs j)) (hE i j)
  have hN (n : ℕ) (ω : Ω) : 0 ≤ ∑ i, ∑ j, W i j n ω :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (norm_nonneg _)
  have hZ := adf_tendstoInMeasure_zero_sum Finset.univ (fun i n ω => ∑ j, W i j n ω)
    (fun i _ => adf_tendstoInMeasure_zero_sum Finset.univ (W i) (fun j _ => hW i j))
  apply adf_tendstoInMeasure_zero_of_abs_le hZ
  refine Eventually.of_forall fun n => ae_of_all _ fun ω => ?_
  rw [abs_of_nonneg (norm_nonneg _),abs_of_nonneg (hN n ω)]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_mul]

end Hansen_METRICS.Ch16
