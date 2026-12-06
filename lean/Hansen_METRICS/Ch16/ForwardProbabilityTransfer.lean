import Hansen_METRICS.Ch16.MixingFunctionalLimit
import StatLean.AsymptoticStatistics.ForMathlib.WeakConvergence.OuterSlutsky
import Mathlib.Probability.IdentDistrib

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Topology ENNReal

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.7. A finite-dimensional control converging in
probability to a constant can be appended to an outer weak limit. -/
theorem forward_append_inMeasure {Ω D E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace D] [MeasurableSpace D] [BorelSpace D]
    [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure D} [IsProbabilityMeasure ν]
    {X : ℕ → Ω → D} {Y : ℕ → Ω → E} {c : E}
    (hX : WeakConvergesOuter (fun _ => P) X ν) (hY : TendstoInMeasure P Y atTop (fun _ => c)) :
    WeakConvergesOuter (fun _ => P) (fun n ω => (X n ω,Y n ω))
      (ν.map (fun x => (x,c))) := by
  let g (x : D) : D × E := (x,c)
  have hg : Continuous g := continuous_id.prodMk continuous_const
  let _ : IsProbabilityMeasure (ν.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.measurable.aemeasurable).mpr inferInstance
  apply (hX.map g hg hg.measurable.aemeasurable).slutsky_of_tendstoInOuterProbability_dist
  intro ε hε
  have h := (tendstoInMeasure_iff_measureReal_norm.mp hY) ε hε
  simpa only [g, Prod.dist_eq, dist_self, dist_eq_norm, max_eq_right (norm_nonneg _),
    norm_sub_rev c] using h

/-- ECON Theorem 16.7. An outer weak limit concentrated at a point implies
convergence in probability to that point. -/
theorem forward_tendstoInMeasure_of_outer_dirac {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E} {c : E}
    (hX : WeakConvergesOuter (fun _ => P) X (Measure.dirac c)) :
    TendstoInMeasure P X atTop (fun _ => c) := by
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  let C : Set E := {x | ε ≤ dist x c}
  have hC : IsClosed C := isClosed_le continuous_const (continuous_id.dist continuous_const)
  have hM : (Measure.dirac c) C = 0 := by
    rw [Measure.dirac_apply' _ hC.measurableSet]
    have hn : c ∉ C := by simp [C,hε.not_ge]
    simp [hn]
  have hL := limsup_outerMeasureStar_preimage_isClosed_le hX hC
  rw [hM] at hL
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [eventually_lt_of_limsup_lt (hL.trans_lt (ENNReal.ofReal_pos.mpr hδ))] with n hn
  have hs : P {ω | ε ≤ dist (X n ω) c} < ENNReal.ofReal δ :=
    (measure_le_outerMeasureStar P _).trans_lt hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  exact ENNReal.toReal_lt_of_lt_ofReal hs

/-- ECON Theorem 16.7. A random variable with a fixed marginal law is
negligible after square-root sample normalization, even at moving dates. -/
theorem forward_identDistrib_divSqrt_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    (hX : ∀ n, IdentDistrib (X n) Y P P) :
    TendstoInMeasure P (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ * X n ω) atTop (fun _ => 0) := by
  have hY : AEMeasurable Y P := (hX 0).aemeasurable_snd
  have hD : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hC : TendstoInMeasure P (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ * Y ω) atTop (fun _ => 0) := by
    apply tendstoInMeasure_of_tendsto_ae (fun _ => (hY.const_mul _).aestronglyMeasurable)
    exact .of_forall fun ω => by simpa only [zero_mul] using hD.mul tendsto_const_nhds
  rw [tendstoInMeasure_iff_measureReal_norm] at hC ⊢
  intro ε hε
  apply (hC ε hε).congr fun n => ?_
  let g (x : ℝ) := (Real.sqrt n)⁻¹*x
  have hG : Measurable g := measurable_const.mul measurable_id
  let A : Set ℝ := {x | ε ≤ ‖x-0‖}
  have hA : MeasurableSet A := measurableSet_le measurable_const (measurable_id.sub measurable_const).norm
  have he := (hX n).comp hG
  change P.real ((g ∘ Y) ⁻¹' A) = P.real ((g ∘ X n) ⁻¹' A)
  rw [Measure.real_def,Measure.real_def, ← Measure.map_apply_of_aemeasurable he.aemeasurable_fst hA,
    ← Measure.map_apply_of_aemeasurable he.aemeasurable_snd hA,he.map_eq]

end Hansen_METRICS.Ch16
