import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Probability.IdentDistrib

noncomputable section

open Set Filter MeasureTheory
open scoped Topology Asymptotics

namespace Hansen_PSE.Ch09.SmoothEdgeworth

private theorem edgeworth_sqrt_atTop :
    Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

/-- PSE Theorem 9.11.
Truncation at the square root of the sample size removes no contribution
of order (n^{-1}) from the appropriately scaled (j)-th moment,
for each (jleq 4). -/
theorem edgeworth_scaled_omitted_moments
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {v : Ω → ℝ}
    (hv : Measurable v) (hv₀ : ∀ ω, 0 ≤ v ω) (h4 : Integrable (fun ω => v ω ^ 4) P)
    {j : ℕ} (hj : j ≤ 4) :
    Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ)) ^ (4 - j) *
      ∫ ω in {ω | Real.sqrt (n : ℝ) < v ω}, v ω ^ j ∂P) atTop (𝓝 0) := by
  let T (n : ℕ) := {ω | Real.sqrt (n : ℝ) < v ω}
  let F (n : ℕ) := (T n).indicator (fun ω => (Real.sqrt (n : ℝ)) ^ (4-j) * v ω ^ j)
  have hT (n : ℕ) : MeasurableSet (T n) := measurableSet_lt measurable_const hv
  have hF (n : ℕ) : AEStronglyMeasurable (F n) P :=
    ((measurable_const.mul (hv.pow_const j)).indicator (hT n)).aestronglyMeasurable
  have hbound (n : ℕ) (ω : Ω) : ‖F n ω‖ ≤ v ω ^ 4 := by
    have hvw := hv₀ ω
    by_cases hw : ω ∈ T n
    · dsimp only [F]
      rw [indicator_of_mem hw, Real.norm_of_nonneg (by positivity)]
      change Real.sqrt (n : ℝ) < v ω at hw
      calc
        _ ≤ v ω ^ (4-j) * v ω ^ j := by gcongr
        _ = _ := by rw [← pow_add, Nat.sub_add_cancel hj]
    · simp only [F, indicator_of_notMem hw, norm_zero]
      positivity
  have hlim (ω : Ω) : Tendsto (fun n => F n ω) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [(tendsto_atTop.1 edgeworth_sqrt_atTop) (v ω)] with n hn
    have hnot : ω ∉ T n := fun h => (not_lt_of_ge hn) h
    simp only [F, indicator_of_notMem hnot]
  have h := tendsto_integral_of_dominated_convergence (fun ω => v ω ^ 4) hF h4
    (fun n => Eventually.of_forall (hbound n)) (Eventually.of_forall hlim)
  simpa only [F, integral_zero, integral_indicator, hT, integral_const_mul] using h

/-- PSE Theorem 9.11.
The rescaled higher moments of the root-sample-size-truncated law vanish for
every fixed exponent (4+j), (j>0), under the fourth moment alone. -/
theorem edgeworth_scaled_truncated_higher_moments
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {v : Ω → ℝ}
    (hv : Measurable v) (hv₀ : ∀ ω, 0 ≤ v ω) (h4 : Integrable (fun ω => v ω ^ 4) P)
    {j : ℕ} (hj : j ≠ 0) :
    Tendsto (fun n : ℕ => ((Real.sqrt (n : ℝ))⁻¹) ^ j *
      ∫ ω in {ω | v ω ≤ Real.sqrt (n : ℝ)}, v ω ^ (4 + j) ∂P) atTop (𝓝 0) := by
  let T (n : ℕ) := {ω | v ω ≤ Real.sqrt (n : ℝ)}
  let F (n : ℕ) := (T n).indicator (fun ω => v ω ^ 4 * (v ω / Real.sqrt (n : ℝ)) ^ j)
  have hT (n : ℕ) : MeasurableSet (T n) := measurableSet_le hv measurable_const
  have hF (n : ℕ) : AEStronglyMeasurable (F n) P :=
    (((hv.pow_const 4).mul ((hv.div measurable_const).pow_const j)).indicator (hT n)).aestronglyMeasurable
  have hbound (n : ℕ) (ω : Ω) : ‖F n ω‖ ≤ v ω ^ 4 := by
    have hvw := hv₀ ω
    by_cases hw : ω ∈ T n
    · dsimp only [F]
      rw [indicator_of_mem hw, Real.norm_of_nonneg (by positivity)]
      change v ω ≤ Real.sqrt (n : ℝ) at hw
      have hle : v ω / Real.sqrt (n : ℝ) ≤ 1 :=
        div_le_one_of_le₀ hw (Real.sqrt_nonneg _)
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hle)
    · simp only [F, indicator_of_notMem hw, norm_zero]
      positivity
  have hlim (ω : Ω) : Tendsto (fun n => F n ω) atTop (𝓝 0) := by
    have h₁ := ((tendsto_inv_atTop_zero.comp edgeworth_sqrt_atTop).const_mul (v ω)).pow j
    apply Filter.Tendsto.congr' _ (show Tendsto
        (fun n : ℕ => v ω ^ 4 * (v ω * (Real.sqrt (n : ℝ))⁻¹) ^ j) atTop (𝓝 0) from by
      simpa [hj] using h₁.const_mul (v ω ^ 4))
    filter_upwards [(tendsto_atTop.1 edgeworth_sqrt_atTop) (v ω)] with n hn
    simp [F, indicator_of_mem (show ω ∈ T n from hn), div_eq_mul_inv]
  have h := tendsto_integral_of_dominated_convergence (fun ω => v ω ^ 4) hF h4
    (fun n => Eventually.of_forall (hbound n)) (Eventually.of_forall hlim)
  have heq (n : ℕ) : (∫ ω, F n ω ∂P) = ((Real.sqrt (n : ℝ))⁻¹) ^ j *
      ∫ ω in T n, v ω ^ (4+j) ∂P := by
    dsimp only [F]
    rw [integral_indicator (hT n), ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun ω => by
      dsimp only
      rw [div_eq_mul_inv, mul_pow, pow_add]
      ring)
  simpa only [integral_zero] using h.congr heq

/-- PSE Theorem 9.11.
Clipping any observation with norm exceeding the square root of sample size
changes the law of a statistic by at most a probability of order (o(n^{-1})). -/
theorem edgeworth_sample_truncation_tail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {v : ℕ → Ω → ℝ}
    (hv : Measurable (v 0)) (hv₀ : ∀ ω, 0 ≤ v 0 ω)
    (h4 : Integrable (fun ω => v 0 ω ^ 4) P)
    (hid : ∀ i, ProbabilityTheory.IdentDistrib (v i) (v 0) P P) :
    Tendsto (fun n : ℕ => (n : ℝ) *
      P.real {ω | ∃ i < n, Real.sqrt (n : ℝ) < v i ω}) atTop (𝓝 0) := by
  have hsingle : Tendsto (fun n : ℕ => (n : ℝ)^2 *
      P.real {ω | Real.sqrt (n : ℝ) < v 0 ω}) atTop (𝓝 0) := by
    have h := edgeworth_scaled_omitted_moments hv hv₀ h4 (j := 0) (by decide)
    have hpow (n : ℕ) : (Real.sqrt (n : ℝ))^4 = (n : ℝ)^2 := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (Nat.cast_nonneg n)]
    simpa only [Nat.sub_zero, pow_zero, integral_const, smul_eq_mul, mul_one, hpow, measureReal_def, Measure.restrict_apply_univ] using h
  have hbound (n : ℕ) : (n : ℝ) * P.real {ω | ∃ i < n, Real.sqrt (n : ℝ) < v i ω} ≤
      (n : ℝ)^2 * P.real {ω | Real.sqrt (n : ℝ) < v 0 ω} := by
    have hunion : {ω | ∃ i < n, Real.sqrt (n : ℝ) < v i ω} =
        ⋃ i ∈ Finset.range n, v i ⁻¹' Ioi (Real.sqrt (n : ℝ)) := by ext; simp
    have heq (i : ℕ) : P.real (v i ⁻¹' Ioi (Real.sqrt (n : ℝ))) =
        P.real {ω | Real.sqrt (n : ℝ) < v 0 ω} :=
      congrArg ENNReal.toReal ((hid i).measure_mem_eq measurableSet_Ioi)
    rw [hunion, pow_two, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
    exact (measureReal_biUnion_finset_le (Finset.range n)
      (fun i => v i ⁻¹' Ioi (Real.sqrt (n : ℝ)))).trans_eq (by simp [heq])
  exact squeeze_zero (fun n => mul_nonneg (Nat.cast_nonneg n) measureReal_nonneg) hbound hsingle

end Hansen_PSE.Ch09.SmoothEdgeworth
