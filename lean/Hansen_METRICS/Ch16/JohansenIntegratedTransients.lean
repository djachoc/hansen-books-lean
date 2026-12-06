import Hansen_METRICS.Ch16.ForwardProbabilityTransfer
import Hansen_METRICS.Ch16.ForwardSumExtensions
import Hansen_METRICS.Ch16.JohansenTransientMoments

/-! Integrated scores are unaffected by summable forward transients. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Finset Set
open AsymptoticStatistics
open scoped Topology ENNReal

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. The normalized cross product of an integrated innovation path and a
summable forward L² transient vanishes without adaptation assumptions
on the transient. -/
theorem johansen_integrated_transient_cross_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m d : ℕ} (e : VectorSeries Ω m)
    (R : ℕ → TimeSeriesL2 P d) (hR : Summable (fun t => ‖R t‖))
    {ν : Measure (UnitPath m)} [IsProbabilityMeasure ν]
    (hF : WeakConvergesOuter (fun _ => P) (normalizedPartialSumPath e) ν)
    (i : Fin m) (j : Fin d) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n:ℝ)⁻¹ * ∑ t : Fin n,
      (vectorPartialSum e (t.val+1) ω).ofLp i * (R t.val ω).ofLp j)
      atTop (fun _ => 0) := by
  let X := normalizedPartialSumPath e
  let A (ω : Ω) := ∑' t, ‖R t ω‖
  let T (n : ℕ) (ω : Ω) := (Real.sqrt n)⁻¹ * A ω
  have hAm : AEMeasurable A P := AEMeasurable.tsum fun t => (Lp.aestronglyMeasurable (R t)).norm.aemeasurable
  have hT : TendstoInMeasure P T atTop (fun _ => 0) := by
    apply tendstoInMeasure_of_tendsto_ae
      (show ∀ n, AEStronglyMeasurable (T n) P from fun n => (hAm.const_mul _).aestronglyMeasurable)
    apply ae_of_all
    intro ω
    have h := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    change Tendsto (fun n => T n ω) atTop (𝓝 0)
    simpa only [T,zero_mul,Function.comp_def] using h.mul_const (A ω)
  let G (w : UnitPath m) : UnitPath m × ℝ := (w,0)
  have hG : Measurable G := measurable_id.prodMk measurable_const
  let _ : IsProbabilityMeasure (ν.map G) :=
    (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).2 inferInstance
  let readout (p : UnitPath m × ℝ) : ℝ := ‖p.1‖ * p.2
  have hReadout : Continuous readout := continuous_fst.norm.mul continuous_snd
  have hAppend := forward_append_inMeasure hF hT
  have hBound := hAppend.continuous_comp hReadout
  have hMap : (ν.map G).map readout = Measure.dirac (0:ℝ) := by
    rw [Measure.map_map hReadout.measurable hG]
    have hZ : readout ∘ G = fun _ => 0 := by funext w; simp [readout,G]
    rw [hZ,Measure.map_const,measure_univ,one_smul]
  rw [hMap] at hBound
  have hSlow := forward_tendstoInMeasure_of_outer_dirac hBound
  rw [tendstoInMeasure_iff_measureReal_norm] at hSlow ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hSlow ε hε)
    (fun _ => ENNReal.toReal_nonneg) (fun n => ?_)
  have hPoint : ∀ᵐ ω ∂P, ‖(n:ℝ)⁻¹ * ∑ t : Fin n,
      (vectorPartialSum e (t.val+1) ω).ofLp i * (R t.val ω).ofLp j‖ ≤ readout (X n ω,T n ω) := by
    filter_upwards [granger_forward_transient_summable_ae R hR] with ω hω
    let c := (Real.sqrt (n:ℝ))⁻¹
    have hc : 0 ≤ c := by dsimp only [c]; positivity
    have hc' : c*c = (n:ℝ)⁻¹ := by
      dsimp only [c]
      rw [← pow_two,inv_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
    have hEq : (n:ℝ)⁻¹ * (∑ t : Fin n,
        (vectorPartialSum e (t.val+1) ω).ofLp i * (R t.val ω).ofLp j) =
        c * ∑ t : Fin n, (X n ω (unitTimeGrid n t.succ,i)) * (R t.val ω).ofLp j := by
      rw [← hc',Finset.mul_sum,Finset.mul_sum]
      refine sum_congr rfl fun t _ => ?_
      simp only [X,normalizedPartialSumPath,seriesStepPath,seriesGridIndex_unitTimeGrid,
        Fin.val_succ,WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul,c]
      ring
    rw [hEq,norm_mul,Real.norm_of_nonneg hc]
    change _ ≤ ‖X n ω‖ * (c * A ω)
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hc
    calc
      _ ≤ ∑ t : Fin n, ‖X n ω (unitTimeGrid n t.succ,i) * (R t.val ω).ofLp j‖ :=
        norm_sum_le _ _
      _ ≤ ∑ t : Fin n, ‖X n ω‖ * ‖R t.val ω‖ := by
        refine sum_le_sum fun t _ => ?_
        rw [norm_mul]
        exact mul_le_mul (lp.norm_apply_le_norm ENNReal.top_ne_zero _ _)
          (PiLp.norm_apply_le (R t.val ω) j) (norm_nonneg _) (norm_nonneg _)
      _ ≤ _ := by
        rw [← mul_sum,Fin.sum_univ_eq_sum_range (fun t : ℕ => ‖R t ω‖)]
        exact mul_le_mul_of_nonneg_left (hω.sum_le_tsum _ fun _ _ => norm_nonneg _)
          (norm_nonneg _)
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hPoint] with ω hω hw
  have hZ : ε ≤ ‖(n:ℝ)⁻¹ * ∑ t : Fin n,
      (vectorPartialSum e (t.val+1) ω).ofLp i * (R t.val ω).ofLp j‖ := by simpa using hw
  change ε ≤ ‖readout (X n ω,T n ω) - 0‖
  rw [sub_zero,Real.norm_eq_abs]
  exact (hZ.trans hω).trans (le_abs_self _)

end Hansen_METRICS.Ch16
