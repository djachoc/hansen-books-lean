import Hansen_METRICS.Ch23.BrownianDriftMartingale
import Hansen_METRICS.Ch23.ThresholdGridCrossing
import Hansen_METRICS.Ch23.ThresholdLimitLaw
import Mathlib.MeasureTheory.Function.UniformIntegrable

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Hansen_METRICS.Ch23

private theorem unifIntegrable_one_of_two_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : ℕ → Ω → ℝ} (hf : ∀ n, AEStronglyMeasurable (f n) P)
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hbound : ∀ n, eLpNorm (f n) 2 P ≤ C) :
    UnifIntegrable f 1 P := by
  refine unifIntegrable_iff.mpr (fun ε hε => ?_)
  let K := C + 1
  have hK : K ≠ 0 := ne_of_gt (by positivity : 0 < C + 1)
  have hKfin : K ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hC, ENNReal.one_ne_top⟩
  let q := ε / K
  have hq : 0 < q := ENNReal.div_pos hε.ne' hKfin
  refine ⟨q ^ 2, by positivity, fun i s hs => ?_⟩
  have hq' : (q ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = q := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hRestr := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (μ := P.restrict s) (p := 1) (q := 2) (by norm_num) (hf i).restrict
  have hp : 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by norm_num
  rw [hp, Measure.restrict_apply_univ] at hRestr
  calc
    _ ≤ eLpNorm (f i) 2 (P.restrict s) * (P s) ^ (1 / 2 : ℝ) := hRestr
    _ ≤ C * q := by
      apply mul_le_mul'
      · exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hbound i)
      · rw [← hq']
        exact ENNReal.rpow_le_rpow hs (by norm_num)
    _ ≤ K * q := mul_le_mul' (show C ≤ C + 1 by simp) le_rfl
    _ = ε := ENNReal.mul_div_cancel hK hKfin

private theorem threshold_mExp_memLp_two {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) (T : ℝ≥0) :
    MemLp (thresholdBrownianExponential W 1 T) 2 P := by
  have hMeas : AEMeasurable (thresholdBrownianExponential W 1 T) P :=
    (((hW.aemeasurable T).const_mul 1).sub_const _).exp
  apply (memLp_two_iff_integrable_sq hMeas.aestronglyMeasurable).mpr
  have hExp : Integrable (fun ω => Real.exp (2 * W T ω)) P :=
    (hW.hasLaw_eval T).integrable_fun_comp (integrable_exp_mul_gaussianReal 2)
  apply (hExp.mul_const (Real.exp (-(T : ℝ)))).congr
  filter_upwards with ω
  rw [thresholdBrownianExponential, pow_two, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

private theorem thresholdCrossingPayoff_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    {b : ℝ} (hb : 1 ≤ b) (T : ℕ) :
    (∫ ω, thresholdCrossingPayoff (thresholdBrownianExponential W 1) T b ω ∂P) = 1 := by
  let M := thresholdBrownianExponential W 1
  let V (t : ℝ≥0) := (hW.toIsPreBrownianReal.aemeasurable t).mk (W t)
  have hVmeas (t : ℝ≥0) : Measurable (V t) :=
    (hW.toIsPreBrownianReal.aemeasurable t).measurable_mk
  have hEq (t : ℝ≥0) : W t =ᵐ[P] V t := (hW.toIsPreBrownianReal.aemeasurable t).ae_eq_mk
  have hV : IsPreBrownianReal V P := hW.toIsPreBrownianReal.congr hEq
  let stopped (u : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) :=
    u (thresholdTimeGrid n (hittingBtwn (fun i => u (thresholdTimeGrid n i))
      (Ioi b) 0 (T * (n+1)) ω)) ω
  have hStopped (n : ℕ) : stopped M n =ᵐ[P] stopped (thresholdBrownianExponential V 1) n := by
    have hs : ∀ᵐ ω ∂P, ∀ i : ℕ, W (thresholdTimeGrid n i) ω = V (thresholdTimeGrid n i) ω :=
      ae_all_iff.mpr fun i => hEq (thresholdTimeGrid n i)
    filter_upwards [hs] with ω hw
    have hgrid : ∀ i, M (thresholdTimeGrid n i) ω =
        thresholdBrownianExponential V 1 (thresholdTimeGrid n i) ω := by
      intro i
      simp only [M, thresholdBrownianExponential, hw i]
    have hHit : hittingBtwn (fun i => M (thresholdTimeGrid n i)) (Ioi b) 0 (T * (n+1)) ω =
        hittingBtwn (fun i => thresholdBrownianExponential V 1 (thresholdTimeGrid n i))
          (Ioi b) 0 (T * (n+1)) ω := by
      have hTest : (∃ i ∈ Icc 0 (T * (n+1)), M (thresholdTimeGrid n i) ω ∈ Ioi b) ↔
          (∃ i ∈ Icc 0 (T * (n+1)),
            thresholdBrownianExponential V 1 (thresholdTimeGrid n i) ω ∈ Ioi b) := by
        constructor
        · rintro ⟨i, hi, h⟩
          exact ⟨i, hi, hgrid i ▸ h⟩
        · rintro ⟨i, hi, h⟩
          exact ⟨i, hi, (hgrid i).symm ▸ h⟩
      by_cases h : ∃ i ∈ Icc 0 (T * (n+1)), M (thresholdTimeGrid n i) ω ∈ Ioi b
      · simp only [hittingBtwn_def, ite_eq_left h, ite_eq_left (hTest.mp h)]
        congr 1
        ext i
        simp only [mem_inter_iff, mem_ofPred_eq, hgrid i]
      · simp only [hittingBtwn_def, ite_eq_right h, ite_eq_right (mt hTest.mpr h)]
    dsimp only [stopped]
    rw [hHit]
    exact hgrid _
  have hEst (n : ℕ) : AEMeasurable (stopped M n) P ∧
      (∫ ω, stopped M n ω ∂P) = 1 ∧
      eLpNorm (stopped M n) 2 P ≤ eLpNorm (thresholdBrownianExponential V 1 T) 2 P := by
    have h := thresholdBrownianExponential_grid_stop hV hVmeas 1 b
      (thresholdTimeGrid n) (thresholdTimeGrid_mono n) (T * (n+1))
    dsimp only at h
    rw [thresholdTimeGrid_final] at h
    refine ⟨h.1.congr (hStopped n).symm, ?_, ?_⟩
    · exact (integral_congr_ae (hStopped n)).trans h.2.1
    · rw [eLpNorm_congr_ae (hStopped n)]
      exact h.2.2
  let L := thresholdCrossingPayoff M T b
  have hConv : ∀ᵐ ω ∂P, Tendsto (fun n => stopped M n ω) atTop (𝓝 (L ω)) := by
    filter_upwards [hW.cont, hW.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hw hw0
    have hcont : Continuous (fun t => M t ω) := by
      have h : Continuous (fun t : ℝ≥0 => Real.exp (W t ω - (t : ℝ) / 2)) :=
        Real.continuous_exp.comp (hw.sub (NNReal.continuous_coe.div_const 2))
      simpa only [M, thresholdBrownianExponential, one_mul, one_pow] using h
    have hzero : M 0 ω = 1 := by simp [M, thresholdBrownianExponential, hw0]
    exact threshold_grid_stop_tendsto M ω hcont b (hzero ▸ hb) T
  have hm : AEMeasurable L P :=
    aemeasurable_of_tendsto_metrizable_ae' (fun n => (hEst n).1) hConv
  have hL : Integrable L P := by
    apply Integrable.of_bound hm.aestronglyMeasurable b
    filter_upwards with ω
    unfold L thresholdCrossingPayoff
    split
    · rw [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hb)]
    · rename_i h
      have hpos : 0 ≤ M T ω := (Real.exp_pos _).le
      rw [Real.norm_eq_abs, abs_of_nonneg hpos]
      exact le_of_not_gt (fun hbad => h ⟨T, le_rfl, hbad⟩)
  have hTerm := threshold_mExp_memLp_two hV (T : ℝ≥0)
  have hUI := unifIntegrable_one_of_two_bound (fun n => (hEst n).1.aestronglyMeasurable)
    hTerm.eLpNorm_ne_top (fun n => (hEst n).2.2)
  have hlp := tendsto_Lp_finite_of_tendsto_ae (p := 1) le_rfl ENNReal.one_ne_top
    (fun n => (hEst n).1.aestronglyMeasurable) (memLp_one_iff_integrable.mpr hL) hUI hConv
  have hInt (n : ℕ) : Integrable (stopped M n) P :=
    (show MemLp (stopped M n) 2 P from
      lt_of_le_of_lt (hEst n).2.2 hTerm.eLpNorm_lt_top).integrable (by norm_num)
  have hLimit := tendsto_integral_of_L1' L (Eventually.of_forall hInt) hlp
  simp_rw [(fun n => (hEst n).2.1)] at hLimit
  exact tendsto_nhds_unique hLimit tendsto_const_nhds

private def thresholdCross {Ω : Type*} (M : ℝ≥0 → Ω → ℝ) (T : ℕ) (b : ℝ) : Set Ω :=
  {ω | ∃ t : ℝ≥0, t ≤ T ∧ b < M t ω}

private theorem thresholdCross_nullMeasurable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : ℝ≥0 → Ω → ℝ} (hm : ∀ t, AEMeasurable (M t) P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (T : ℕ) (b : ℝ) :
    NullMeasurableSet (thresholdCross M T b) P := by
  obtain ⟨D, hCount, hDense⟩ := TopologicalSpace.exists_countable_dense (Iic (T : ℝ≥0))
  let C : Set Ω := ⋃ s : D, {ω | b < M s.1.1 ω}
  have hC : NullMeasurableSet C P := by
    let _ := hCount.to_subtype
    exact NullMeasurableSet.iUnion fun s => (hm s.1.1).nullMeasurable measurableSet_Ioi
  apply hC.congr
  filter_upwards [hc] with ω hw
  apply propext
  change (ω ∈ C) ↔ ∃ t : ℝ≥0, t ≤ T ∧ b < M t ω
  simp only [C, mem_iUnion, mem_ofPred_eq]
  refine ⟨fun ⟨s, hs⟩ => ⟨s.1.1, s.1.2, hs⟩, ?_⟩
  rintro ⟨t, ht, hbt⟩
  let U : Set (Iic (T : ℝ≥0)) := {s | b < M s.1 ω}
  have hU : IsOpen U := isOpen_lt continuous_const (hw.comp continuous_subtype_val)
  have hne : U.Nonempty := ⟨⟨t, ht⟩, hbt⟩
  obtain ⟨s, hsU, hsD⟩ := hDense.inter_open_nonempty U hU hne
  exact ⟨⟨s, hsD⟩, hsU⟩

private theorem thresholdCross_finite {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    {b : ℝ} (hb : 1 ≤ b) (T : ℕ) :
    let A := thresholdCross (thresholdBrownianExponential W 1) T b
    NullMeasurableSet A P ∧
      0 ≤ 1 - b * P.real A ∧
      1 - b * P.real A ≤ Real.sqrt b * Real.exp (-(T : ℝ) / 8) := by
  intro A
  let M := thresholdBrownianExponential W 1
  have hM (t : ℝ≥0) : AEMeasurable (M t) P :=
    (((hW.toIsPreBrownianReal.aemeasurable t).const_mul 1).sub_const _).exp
  have hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω) := by
    filter_upwards [hW.cont] with ω hw
    have h : Continuous (fun t : ℝ≥0 => Real.exp (W t ω - (t : ℝ) / 2)) :=
      Real.continuous_exp.comp (hw.sub (NNReal.continuous_coe.div_const 2))
    simpa only [M, thresholdBrownianExponential, one_mul, one_pow] using h
  have hmA : NullMeasurableSet A P := thresholdCross_nullMeasurable hM hMc T b
  have hIntM : Integrable (M T) P :=
    (threshold_mExp_memLp_two hW.toIsPreBrownianReal T).integrable (by norm_num)
  have hSplit : thresholdCrossingPayoff M T b =
      A.indicator (fun _ => b) + Aᶜ.indicator (M T) := by
    funext ω
    by_cases hw : ω ∈ A
    · simp only [thresholdCrossingPayoff, ite_eq_left (show ∃ t : ℝ≥0, t ≤ T ∧ b < M t ω from hw),
        Pi.add_apply, indicator_of_mem hw, indicator_of_notMem (show ω ∉ Aᶜ from by simpa), add_zero]
    · simp only [thresholdCrossingPayoff, ite_eq_right (show ¬ ∃ t : ℝ≥0, t ≤ T ∧ b < M t ω from hw),
        Pi.add_apply, indicator_of_notMem hw, indicator_of_mem (show ω ∈ Aᶜ from hw), zero_add]
  have hEq := thresholdCrossingPayoff_integral hW hb T
  change (∫ ω, thresholdCrossingPayoff M T b ω ∂P) = 1 at hEq
  rw [hSplit] at hEq
  change (∫ ω, A.indicator (fun _ => b) ω + Aᶜ.indicator (M T) ω ∂P) = 1 at hEq
  rw [integral_add ((integrable_const b).integrableOn.integrable_indicator₀ hmA)
    (hIntM.integrableOn.integrable_indicator₀ hmA.compl), integral_indicator₀ hmA,
    integral_indicator₀ hmA.compl, setIntegral_const, smul_eq_mul, mul_comm (P.real A)] at hEq
  have hR : (∫ ω in Aᶜ, M T ω ∂P) = 1 - b * P.real A := by linarith
  refine ⟨hmA, ?_, ?_⟩
  · rw [← hR]
    exact integral_nonneg fun _ => (Real.exp_pos _).le
  · rw [← hR]
    exact thresholdBrownianExponential_uncrossed_tail hW.toIsPreBrownianReal T
      (zero_le_one.trans hb) ((ae_restrict_mem₀ hmA.compl).mono fun ω hω =>
        le_of_not_gt fun hbad => hω ⟨T, le_rfl, hbad⟩)

/-- The probability that Brownian motion with the threshold-test drift
never crosses a nonnegative level. -/
theorem thresholdDriftStaysBelow_probability {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    {x : ℝ} (hx : 0 ≤ x) :
    P.real (thresholdDriftStaysBelow W x) = 1 - Real.exp (-x / 2) := by
  let b := Real.exp (x / 2)
  let M := thresholdBrownianExponential W 1
  let A (T : ℕ) := thresholdCross M T b
  have hb : 1 ≤ b := Real.one_le_exp (by positivity)
  have hA (T : ℕ) : NullMeasurableSet (A T) P ∧
      0 ≤ 1 - b * P.real (A T) ∧
      1 - b * P.real (A T) ≤ Real.sqrt b * Real.exp (-(T : ℝ) / 8) :=
    thresholdCross_finite hW hb T
  have hMon : Monotone A := by
    intro j k h ω hω
    obtain ⟨t, ht, hbt⟩ := hω
    exact ⟨t, ht.trans (by exact_mod_cast h), hbt⟩
  have hAll : (⋃ T, A T)ᶜ = thresholdDriftStaysBelow W x := by
    ext ω
    simp only [mem_compl_iff, mem_iUnion, thresholdDriftStaysBelow, mem_ofPred_eq]
    refine ⟨fun hw t => ?_, fun hw hbad => ?_⟩
    · obtain ⟨T, hT⟩ := exists_nat_ge t
      by_contra! h
      apply hw
      refine ⟨T, t, hT, Real.exp_lt_exp.mpr ?_⟩
      simp only [one_mul, one_pow]
      linarith
    · obtain ⟨T, t, _, h⟩ := hbad
      have h' := Real.exp_lt_exp.mp h
      simp only [one_mul, one_pow] at h'
      linarith [hw t]
  have hMass : Tendsto (fun n => P.real (A n)) atTop (𝓝 (P.real (⋃ n, A n))) :=
    (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp
      (tendsto_measure_iUnion_atTop hMon)
  have hExp : Tendsto (fun T : ℕ => Real.exp (-(T : ℝ) / 8)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun T : ℕ => -(T : ℝ) / 8) atTop atBot := by
      apply tendsto_atBot.mpr
      intro y
      filter_upwards [tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually_ge_atTop (-8 * y)]
        with T hT
      linarith
    exact Real.tendsto_exp_atBot.comp hneg
  have hZero : Tendsto (fun T => 1 - b * P.real (A T)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
      (Eventually.of_forall fun T => (hA T).2.1) (Eventually.of_forall fun T => (hA T).2.2)
    simpa only [mul_zero] using (tendsto_const_nhds (x := Real.sqrt b)).mul hExp
  have hZero' : Tendsto (fun T => 1 - b * P.real (A T)) atTop
      (𝓝 (1 - b * P.real (⋃ T, A T))) := tendsto_const_nhds.sub (hMass.const_mul b)
  have hz := tendsto_nhds_unique hZero' hZero
  have hInv : P.real (⋃ T, A T) = Real.exp (-x / 2) := by
    rw [show Real.exp (-x / 2) = b⁻¹ by
      dsimp [b]
      rw [← Real.exp_neg]
      congr 1
      ring, ← one_div]
    apply (eq_div_iff (Real.exp_pos _).ne').mpr
    linarith
  rw [← hAll, measureReal_compl₀ (NullMeasurableSet.iUnion fun T => (hA T).1), probReal_univ, hInv]

/-- Exact one-sided and two-sided Brownian probabilities in Result 23.7. -/
theorem thresholdBrownian_maximum_probabilities {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    (hW₁ : IsBrownianReal W₁ P) (hW₂ : IsBrownianReal W₂ P)
    (hind : IndepFun (fun ω t => W₁ t ω) (fun ω t => W₂ t ω) P)
    (x : ℝ) (hx : 0 ≤ x) :
    P.real (thresholdDriftStaysBelow W₁ x) = 1 - Real.exp (-x / 2) ∧
      P.real (thresholdDriftStaysBelow W₁ x ∩ thresholdDriftStaysBelow W₂ x) =
        (1 - Real.exp (-x / 2)) ^ 2 := by
  refine ⟨thresholdDriftStaysBelow_probability hW₁ hx, ?_⟩
  rw [thresholdDriftStaysBelow_independent hW₁ hW₂ hind, thresholdDriftStaysBelow_probability hW₁ hx,
    thresholdDriftStaysBelow_probability hW₂ hx, pow_two]

end Hansen_METRICS.Ch23
