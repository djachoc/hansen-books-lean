import Hansen_METRICS.Ch16.ADFProbabilityTools
import Hansen_METRICS.Ch16.EngleGrangerSchurScoreStability

noncomputable section

open Filter MeasureTheory
open scoped Topology ENNReal

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. Finite sieve score and response-energy replacements
are negligible when the mark error is uniformly small and the fitted
coefficient error is small in coefficient ℓ¹. -/
theorem engleGranger_sieve_moment_perturbation_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (q : ℕ → ℕ) (s t : ℕ → Ω → ℝ)
    (S T x y : (n : ℕ) → Ω → Fin (q n) → ℝ) (D M : ℕ → Ω → ℝ)
    (hD : TendstoInMeasure P D atTop (fun _ => 0))
    (hM : ADFBoundedInProb P M)
    (hmarks : ∀ n ω j, |S n ω j-T n ω j| ≤ D n ω)
    (hbound : ∀ n ω j, |T n ω j| ≤ M n ω)
    (hFirst : TendstoInMeasure P (fun n ω => s n ω-t n ω) atTop (fun _ => 0))
    (hCoeff : TendstoInMeasure P (fun n ω => ∑ j, |x n ω j-y n ω j|) atTop (fun _ => 0))
    (hFeasible : ADFBoundedInProb P (fun n ω => ∑ j, |x n ω j|)) :
    TendstoInMeasure P (fun n ω => (s n ω-∑ j, x n ω j*S n ω j)-(t n ω-∑ j, y n ω j*T n ω j))
      atTop (fun _ => 0) := by
  have h₀ : TendstoInMeasure P (fun n ω => |s n ω-t n ω|) atTop (fun _ => 0) := by
    exact adf_tendstoInMeasure_zero_of_abs_le hFirst
      (Eventually.of_forall fun n => ae_of_all _ fun ω => by rw [abs_abs])
  have h₁ := adf_tendstoInMeasure_zero_mul hFeasible hD
  have h₂ := adf_tendstoInMeasure_zero_mul hM hCoeff
  apply adf_tendstoInMeasure_zero_of_abs_le (adf_tendstoInMeasure_zero_add
    (adf_tendstoInMeasure_zero_add h₀ h₁) h₂)
  refine Eventually.of_forall fun n => ae_of_all _ fun ω => ?_
  have hb := engleGranger_integrated_score_predictor_transfer (s n ω) (t n ω)
    (S n ω) (T n ω) (x n ω) (y n ω) (hmarks n ω) (hbound n ω)
  refine hb.trans ?_
  rw [mul_comm (D n ω)]
  exact le_abs_self _

/-- A finite-population approximation error remains negligible after
division by the positive gain or its square on bounded reciprocal events. -/
theorem engleGranger_gain_normalize_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (x Y f : ℕ → Ω → ℝ) (k : ℕ)
    (hf : ∀ n ω, f n ω ≠ 0) (hInv : ADFBoundedInProb P (fun n ω => ((f n ω)^k)⁻¹))
    (hE : TendstoInMeasure P (fun n ω => x n ω-(f n ω)^k*Y n ω) atTop (fun _ => 0)) :
    TendstoInMeasure P (fun n ω => x n ω/(f n ω)^k-Y n ω) atTop (fun _ => 0) := by
  have h := adf_tendstoInMeasure_zero_mul hInv hE
  refine TendstoInMeasure.congr (fun n => ae_of_all _ fun ω => ?_) EventuallyEq.rfl h
  have hn : (f n ω)^k ≠ 0 := pow_ne_zero _ (hf n ω)
  field_simp [hn]

end Hansen_METRICS.Ch16
