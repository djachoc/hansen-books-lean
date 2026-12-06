import Hansen_METRICS.Ch16.JohansenIntegratedTransients
import Hansen_METRICS.Ch16.ADFProbabilityTools
import Hansen_PSE.Common.TendstoInMeasure

/-! The joint moment array is insensitive to the forward stable transient. -/

noncomputable section

open Matrix Finset Filter MeasureTheory ProbabilityTheory Hansen_PSE.Common
open AsymptoticStatistics
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace Hansen_METRICS.Ch16

private theorem johansen_transient_sample_product_inMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m d : ℕ}
    (U : ℕ → TimeSeriesL2 P m) (V : ℕ → TimeSeriesL2 P d)
    (hU : Summable (fun n => ‖U n‖)) {b : ℝ} (hb : 0 ≤ b) (hV : ∀ n, ‖V n‖ ≤ b)
    (i : Fin m) (j : Fin d) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n:ℝ)⁻¹ * ∑ t : Fin n, (U t.val ω).ofLp i*(V t.val ω).ofLp j)
      atTop (fun _ => 0) := by
  apply tendstoInMeasure_of_tendsto_ae
  · intro n
    have hM : AEMeasurable (fun ω => ∑ t : Fin n, (U t.val ω).ofLp i*(V t.val ω).ofLp j) P := by
      apply Finset.aemeasurable_fun_sum
      intro t _
      exact ((EuclideanSpace.proj (𝕜:=ℝ) i).continuous.measurable.comp_aemeasurable
        (Lp.aestronglyMeasurable (U t.val)).aemeasurable).mul
        ((EuclideanSpace.proj (𝕜:=ℝ) j).continuous.measurable.comp_aemeasurable
          (Lp.aestronglyMeasurable (V t.val)).aemeasurable)
    exact (hM.const_mul ((n:ℝ)⁻¹)).aestronglyMeasurable
  · filter_upwards [granger_forward_transient_cross_ae U V hU hb hV] with ω hω
    refine (hω i j).congr fun n => ?_
    exact congrArg (fun x : ℝ => (n:ℝ)⁻¹*x)
      (Fin.sum_univ_eq_sum_range (fun t => (U t ω).ofLp i*(V t ω).ofLp j) n).symm

/-- ECON Theorem 16.22. A forward summable transient in stationary level columns does not
change the stationary Gram, score, or its cross product with the
left-endpoint innovation walk. -/
theorem johansen_stationary_transient_moment_perturbation {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m r : ℕ} (e : VectorSeries Ω m)
    (E : ℕ → TimeSeriesL2 P m) (hE : ∀ t : ℕ, E t =ᵐ[P] e ((t:ℤ)+1))
    (S R : ℕ → TimeSeriesL2 P r) (hR : Summable (fun n => ‖R n‖))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hS : ∀ t, ‖S t‖ ≤ a) (hEb : ∀ t, ‖E t‖ ≤ b)
    {ν : Measure (UnitPath m)} [IsProbabilityMeasure ν]
    (hF : WeakConvergesOuter (fun _ => P) (normalizedPartialSumPath e) ν) :
    let T (n : ℕ) := S n + R n
    (∀ i j : Fin r, TendstoInMeasure P (fun (n : ℕ) ω => (n:ℝ)⁻¹ * ∑ t : Fin n,
        ((T t.val ω).ofLp i*(T t.val ω).ofLp j - (S t.val ω).ofLp i*(S t.val ω).ofLp j))
      atTop (fun _ => 0)) ∧
    (∀ (i : Fin r) (j : Fin m), TendstoInMeasure P (fun (n : ℕ) ω => (n:ℝ)⁻¹ * ∑ t : Fin n,
        ((T t.val ω).ofLp i-(S t.val ω).ofLp i)*(e ((t.val:ℤ)+1) ω).ofLp j)
      atTop (fun _ => 0)) ∧
    (∀ (i : Fin m) (j : Fin r), TendstoInMeasure P (fun (n : ℕ) ω => (n:ℝ)⁻¹ * ∑ t : Fin n,
        (vectorPartialSum e t.val ω).ofLp i*((T t.val ω).ofLp j-(S t.val ω).ofLp j))
      atTop (fun _ => 0)) := by
  intro T
  have hT : ∀ᵐ ω ∂P, ∀ t : ℕ, T t ω = S t ω + R t ω :=
    ae_all_iff.mpr fun t => Lp.coeFn_add (S t) (R t)
  have hEa : ∀ᵐ ω ∂P, ∀ t : ℕ, E t ω = e ((t:ℤ)+1) ω :=
    ae_all_iff.mpr hE
  have hSum : 0 ≤ ∑' n, ‖R n‖ := tsum_nonneg fun _ => norm_nonneg _
  have hRb (n : ℕ) : ‖R n‖ ≤ ∑' n, ‖R n‖ := hR.le_tsum n (fun _ _ => norm_nonneg _)
  have hRS := johansen_transient_sample_product_inMeasure R S hR ha hS
  have hRR := johansen_transient_sample_product_inMeasure R R hR hSum hRb
  have hRE := johansen_transient_sample_product_inMeasure R E hR hb hEb
  refine ⟨?_,?_,?_⟩
  · intro i j
    have h := adf_tendstoInMeasure_zero_add (adf_tendstoInMeasure_zero_add (hRS i j) (hRS j i)) (hRR i j)
    refine TendstoInMeasure.congr_left ?_ h
    intro n
    filter_upwards [hT] with ω hω
    simp only [← mul_add,← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun t _ => by
      rw [hω]
      simp only [WithLp.ofLp_add,Pi.add_apply]
      ring
  · intro i j
    refine TendstoInMeasure.congr_left ?_ (hRE i j)
    intro n
    filter_upwards [hT,hEa] with ω hω hu
    congr 1
    exact sum_congr rfl fun t _ => by
      simp only [hω,hu,WithLp.ofLp_add,Pi.add_apply]
      ring
  · intro i j
    have hRwalk := johansen_integrated_transient_cross_tendsto e R hR hF i j
    have hNeg : TendstoInMeasure P (fun (n : ℕ) ω =>
        -((n:ℝ)⁻¹ * ∑ t : Fin n,(R t.val ω).ofLp j*(E t.val ω).ofLp i))
        atTop (fun _ => 0) := by
      simpa only [neg_zero] using tendstoInMeasure_comp_continuousAt_const
        (h:=fun a : ℝ => -a) continuous_neg.continuousAt (hRE j i)
    have h := adf_tendstoInMeasure_zero_add hRwalk hNeg
    refine TendstoInMeasure.congr_left ?_ h
    intro n
    filter_upwards [hT,hEa] with ω hω hu
    rw [← sub_eq_add_neg,← mul_sub,← sum_sub_distrib]
    congr 1
    exact sum_congr rfl fun t _ => by
      have ht : vectorPartialSum e (t.val+1) ω = vectorPartialSum e t.val ω+e ((t.val:ℤ)+1) ω := by
        simp only [vectorPartialSum,Fin.sum_univ_eq_sum_range (fun k : ℕ => e ((k:ℤ)+1) ω),sum_range_succ]
      rw [ht,hω,hu]
      simp only [WithLp.ofLp_add,Pi.add_apply]
      ring

end Hansen_METRICS.Ch16
