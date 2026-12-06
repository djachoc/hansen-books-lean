import Hansen_METRICS.Ch16.JohansenCausalMeans
import Hansen_METRICS.Ch16.JohansenIntegratedMean
import Hansen_METRICS.Ch16.JohansenTransientMoments
import Hansen_METRICS.Ch16.ADFProbabilityTools
import Hansen_PSE.Common.TendstoInMeasure

/-! Means of the observed centered stationary columns and of projected walks. -/

noncomputable section

open Matrix Finset Filter MeasureTheory ProbabilityTheory
open AsymptoticStatistics
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. A forward summable L² transient has a vanishing scaled sample mean. -/
theorem johansen_transient_sample_mean_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {r : ℕ}
    (R : ℕ → TimeSeriesL2 P r) (hR : Summable (fun t => ‖R t‖)) (j : Fin r) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n:ℝ)⁻¹ * ∑ t : Fin n, (R t.val ω).ofLp j)
      atTop (fun _ => 0) := by
  let h : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => 1)
  let O := constantTimeSeriesL2 P h
  have hO : O =ᵐ[P] fun _ => h := MemLp.coeFn_toLp _
  have hCross := granger_forward_transient_cross_ae R (fun _ => O) hR (norm_nonneg O) (fun _ => le_rfl)
  apply tendstoInMeasure_of_tendsto_ae
  · intro n
    apply AEMeasurable.aestronglyMeasurable
    apply AEMeasurable.const_mul
    apply Finset.aemeasurable_fun_sum
    intro t _
    exact (EuclideanSpace.proj (𝕜:=ℝ) j).continuous.measurable.comp_aemeasurable
      (Lp.aestronglyMeasurable (R t.val)).aemeasurable
  · filter_upwards [hCross,hO] with ω hω hOne
    apply (hω j 0).congr
    intro n
    rw [Fin.sum_univ_eq_sum_range (fun t => (R t ω).ofLp j)]
    simp only [hOne,h,WithLp.ofLp_toLp,mul_one]

/-- ECON Theorem 16.22. Adding a forward stable transient preserves a vanishing stationary
sample mean. -/
theorem johansen_observed_sample_mean_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {r : ℕ}
    (V S : ℕ → TimeSeriesL2 P r) (hR : Summable (fun t => ‖V t-S t‖))
    (hS : ∀ j, TendstoInMeasure P (fun (n : ℕ) ω => (n:ℝ)⁻¹ * ∑ t : Fin n, (S t.val ω).ofLp j)
      atTop (fun _ => 0)) (j : Fin r) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n:ℝ)⁻¹ * ∑ t : Fin n, (V t.val ω).ofLp j)
      atTop (fun _ => 0) := by
  have h := adf_tendstoInMeasure_zero_add (hS j)
    (johansen_transient_sample_mean_zero (fun t => V t-S t) hR j)
  refine h.congr_left fun n => ?_
  filter_upwards [ae_all_iff.mpr (fun t : ℕ => Lp.coeFn_sub (V t) (S t))] with ω hω
  rw [← mul_add,← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun t _ => by
    simp only [hω,Pi.sub_apply,WithLp.ofLp_sub]
    abel_nf

/-- ECON Theorem 16.22. Projecting a centered innovation walk preserves negligibility of the
mean at its Gram scale. -/
theorem johansen_projected_walk_gram_mean_negligible {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m d : ℕ} (e : VectorSeries Ω m)
    {ν : Measure (UnitPath m)} [IsProbabilityMeasure ν]
    (hF : WeakConvergesOuter (fun _ => P) (normalizedPartialSumPath e) ν)
    (L : Matrix (Fin d) (Fin m) ℝ) (j : Fin d) :
    TendstoInMeasure P (fun (n : ℕ) ω =>
      ((n:ℝ)⁻¹)^2 * ∑ t : Fin n, (L *ᵥ (vectorPartialSum e t.val ω).ofLp) j)
      atTop (fun _ => 0) := by
  have h : ∀ i : Fin m, TendstoInMeasure P (fun (n : ℕ) ω =>
      L j i * (((n:ℝ)⁻¹)^2 * ∑ t : Fin n, (vectorPartialSum e t.val ω).ofLp i))
      atTop (fun _ => 0) := fun i => by
    have hc := Hansen_PSE.Common.tendstoInMeasure_comp_continuousAt_const
      (h:=fun x : ℝ => L j i*x) (continuous_const.mul continuous_id).continuousAt
      (johansen_walk_gram_mean_negligible e hF i)
    simpa only [mul_zero] using hc
  have hSum := adf_tendstoInMeasure_zero_sum univ _ (fun i _ => h i)
  refine hSum.congr_left fun n => ae_of_all P fun ω => ?_
  simp only [Matrix.mulVec,dotProduct,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun t _ => by ring

end Hansen_METRICS.Ch16
