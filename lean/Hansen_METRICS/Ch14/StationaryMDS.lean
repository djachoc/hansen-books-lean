import Hansen_METRICS.Ch14.ConditionalHistory
import Hansen_METRICS.Ch14.StationarySums
import Hansen_PSE.Common.MultivariateGaussian
import StatLean.TimeSeries.ForMathlib.Probability.MartingaleCLT.BrownCLT
import Mathlib.MeasureTheory.Measure.LevyConvergence

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set StatLean.TimeSeries Hansen_PSE.Common
open scoped Topology ENNReal RealInnerProductSpace Matrix

namespace Hansen_METRICS.Ch14

set_option maxHeartbeats 2200000 in
/-- ECON Theorem 14.11. Along a stationary ergodic path, the average of
the predictable second moments converges almost surely to the population
second moment. -/
theorem stationary_predictable_second_moment_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → ℝ} (hX : ∀ t, Measurable (X t))
    (hErg : ErgodicProcess P X) (h₂ : MemLp (X 0) 2 P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
      ∑ i ∈ Finset.range n, P[fun x => (X i x) ^ 2 | pastSigma X ((i : ℤ) - 1)] ω)
      atTop (𝓝 (∫ ω, (X 0 ω) ^ 2 ∂P)) := by
  let Q := processLaw P X
  let path := fun ω t => X t ω
  have hPath : MeasurePreserving path P Q := ⟨measurable_pi_iff.mpr hX, rfl⟩
  let _ : IsProbabilityMeasure Q := ⟨by simp [Q, processLaw]⟩
  let D := fun t (y : ℤ → ℝ) => y t
  let g := fun y => (D 0 y) ^ 2
  have hd (t : ℤ) : Measurable (D t) := measurable_pi_apply t
  have hg : Integrable g Q := by
    have hD : MemLp (D 0) 2 Q :=
      (memLp_map_measure_iff (hd 0).aestronglyMeasurable hPath.measurable.aemeasurable).mpr h₂
    have h : Integrable (D 0 * D 0) Q := memLp_one_iff_integrable.mp (hD.mul hD)
    change Integrable (fun y => D 0 y * D 0 y) Q at h
    simpa only [g, pow_two] using h
  let v := Q[g | pastSigma D (-1)]
  have hv : Integrable v Q := integrable_condExp
  have hShift (t : ℤ) :
      Q[fun y => (D t y) ^ 2 | pastSigma D (t - 1)] =ᵐ[Q] v ∘ timeShiftBy t := by
    have h := condExp_comp_measurePreserving_history
      (strictlyStationary_shiftBy hErg.toMeasurePreserving t) (pastSigma_le hd (-1)) hg
    rw [pastSigma_timeShiftBy] at h
    simpa only [neg_add_eq_sub, g, D, Function.comp_def, timeShiftBy, zero_add, v] using h
  have hPull (t : ℤ) :
      P[fun x => (X t x) ^ 2 | pastSigma X (t - 1)] =ᵐ[P] (v ∘ timeShiftBy t) ∘ path := by
    have hdt : Integrable (fun y => (D t y) ^ 2) Q := by
      have h := (strictlyStationary_shiftBy hErg.toMeasurePreserving t).integrable_comp_of_integrable hg
      simpa only [g, D, Function.comp_def, timeShiftBy, zero_add] using h
    have h := condExp_comp_measurePreserving_history hPath (pastSigma_le hd (t - 1)) hdt
    rw [pastSigma_comap] at h
    exact h.trans (hPath.quasiMeasurePreserving.ae_eq_comp (hShift t))
  have hMean : (∫ y, v y ∂Q) = ∫ ω, (X 0 ω) ^ 2 ∂P := by
    change (∫ y, Q[g | pastSigma D (-1)] y ∂Q) = _
    rw [integral_condExp (pastSigma_le hd (-1))]
    exact integral_map hPath.measurable.aemeasurable hg.aestronglyMeasurable
  have hL := birkhoffAverage_ae_tendsto_integral hErg measurable_timeShift hv
  filter_upwards [hPath.quasiMeasurePreserving.ae hL, ae_all_iff.mpr hPull] with ω hω hω'
  rw [hMean] at hω
  refine hω.congr fun n => ?_
  simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  change v ((timeShiftBy 1)^[i] (path ω)) = _
  rw [iterate_timeShiftBy, mul_one]
  exact (hω' (i : ℤ)).symm

set_option maxHeartbeats 1200000 in
private theorem stationary_lindeberg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℤ → Ω → ℝ} (hX : ∀ t, Measurable (X t))
    (hS : StrictlyStationary P X) (h₂ : MemLp (X 0) 2 P) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      ∫ ω in {ω | ε * Real.sqrt n ≤ |X i ω|}, (X i ω) ^ 2 ∂P) atTop (𝓝 0) := by
  let tail := fun (n : ℕ) => {z : ℝ | ε * Real.sqrt n ≤ |z|}.indicator (fun z => z ^ 2)
  have hMeas (n : ℕ) : Measurable (tail n) :=
    (measurable_id.pow_const 2).indicator (measurableSet_le measurable_const measurable_abs)
  have hTail (n : ℕ) (t : ℤ) :
      (∫ ω in {ω | ε * Real.sqrt n ≤ |X t ω|}, (X t ω) ^ 2 ∂P) =
      ∫ ω, tail n (X 0 ω) ∂P := by
    rw [← integral_indicator (measurableSet_le measurable_const (hX t).abs)]
    change (∫ ω, tail n (X t ω) ∂P) = _
    exact ((strictlyStationary_identDistrib hX hS t).comp (hMeas n)).integral_eq
  have hG : Integrable (fun ω => (X 0 ω) ^ 2) P := by
    have h : Integrable (X 0 * X 0) P := memLp_one_iff_integrable.mp (h₂.mul h₂)
    change Integrable (fun ω => X 0 ω * X 0 ω) P at h
    simpa only [pow_two] using h
  have hl : Tendsto (fun n => ∫ ω, tail n (X 0 ω) ∂P) atTop (𝓝 0) := by
    have hT : Tendsto (fun n : ℕ => ε * Real.sqrt n) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos hε).2 (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hDom (n : ℕ) : ∀ᵐ ω ∂P, ‖tail n (X 0 ω)‖ ≤ (X 0 ω) ^ 2 := Eventually.of_forall fun ω => by
      by_cases hw : ε * Real.sqrt n ≤ |X 0 ω|
      · simp [tail, hw, Real.norm_eq_abs]
      · simp [tail, hw, sq_nonneg]
    have hPoint : ∀ᵐ ω ∂P, Tendsto (fun n => tail n (X 0 ω)) atTop (𝓝 (0 : ℝ)) :=
      Eventually.of_forall fun ω => by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hT.eventually_gt_atTop (|X 0 ω|)] with n hn
        simp [tail, show ¬ε * Real.sqrt n ≤ |X 0 ω| from not_le.mpr hn]
    simpa using tendsto_integral_of_dominated_convergence (fun ω => (X 0 ω) ^ 2)
      (fun n => ((hMeas n).comp (hX 0)).aestronglyMeasurable) hG hDom hPoint
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simp_rw [hTail, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne')]

set_option maxHeartbeats 2100000 in
/-- ECON Theorem 14.11. The scalar stationary ergodic martingale difference
central limit theorem in characteristic-function form. -/
theorem stationary_mds_charFun_clt {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℤ → Ω → ℝ} {F : ℤ → MeasurableSpace Ω}
    (hM : MartingaleDifferenceSequence P F X) (hErg : ErgodicProcess P X)
    (h₂ : MemLp (X 0) 2 P) (u : ℝ) :
    Tendsto (fun n : ℕ => charFun (P.map (normalizedSampleSum14 X n)) u) atTop
      (𝓝 (charFun (gaussianReal 0 (Real.toNNReal (∫ ω, (X 0 ω) ^ 2 ∂P))) u)) := by
  let G := fun i : ℕ => pastSigma X ((i : ℤ) - 1)
  have hX (t : ℤ) : Measurable (X t) := (hM.adapted t).measurable.mono (hM.le t) le_rfl
  have hL2 (t : ℤ) : MemLp (X t) 2 P :=
    (strictlyStationary_identDistrib hX hErg.toMeasurePreserving t).memLp_iff.mpr h₂
  let σ₂ := ∫ ω, (X 0 ω) ^ 2 ∂P
  have hσ : 0 ≤ σ₂ := integral_nonneg fun _ => sq_nonneg _
  have hNat := hM.natural
  have hm : Monotone G := by
    intro i j hij
    apply pastSigma_mono X
    omega
  have ha (i : ℕ) : Measurable[G (i + 1)] (X i) := pastSigma_measurable (Y := X) (by omega)
  have hVAE := stationary_predictable_second_moment_ae hX hErg h₂
  let V := fun (n : ℕ) ω => (n : ℝ)⁻¹ *
    ∑ i ∈ Finset.range n, P[fun x => (X i x) ^ 2 | G i] ω
  have hVₘ (n : ℕ) : AEStronglyMeasurable (V n) P := by
    have hc (i : ℕ) : Integrable (P[fun x => (X i x) ^ 2 | G i]) P := integrable_condExp
    exact ((integrable_finsetSum _ (fun i _ => hc i)).const_mul _).aestronglyMeasurable
  have hV := (tendstoInMeasure_iff_measureReal_norm.mp
    (tendstoInMeasure_of_tendsto_ae hVₘ hVAE))
  exact mds_clt_sequence (ξ := fun i => X i) (G := G) (fun i => hNat.le _) hm ha
    (fun i => hL2 i) (fun i => hNat.conditional_mean i) hσ
    (fun δ hδ => by simpa only [V, Real.norm_eq_abs, measureReal_def] using hV δ hδ)
    (fun ε hε => stationary_lindeberg hX hErg.toMeasurePreserving h₂ hε) u

set_option maxHeartbeats 2200000 in
/-- ECON Theorem 14.11. The stationary ergodic vector martingale difference CLT. -/
theorem theorem_14_11 {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {U : ℤ → Ω → EuclideanSpace ℝ (Fin d)}
    {F : ℤ → MeasurableSpace Ω} (hM : MartingaleDifferenceSequence P F U)
    (hErg : ErgodicProcess P U) (h₂ : MemLp (U 0) 2 P) :
    let V := Matrix.of fun i j : Fin d => ∫ ω, U 0 ω i * U 0 ω j ∂P
    TendstoInDistribution (m := fun _ : ℕ => mΩ) (normalizedSampleSum14 U)
      atTop id (fun _ : ℕ => P) (multivariateGaussian 0 V) := by
  intro V
  have hU (s : ℤ) : Measurable (U s) := (hM.adapted s).measurable.mono (hM.le s) le_rfl
  have hMean : (∫ ω, U 0 ω ∂P) = 0 := hM.mean_zero 0
  have hMeanCoord (i : Fin d) : (∫ ω, U 0 ω i ∂P) = 0 := by
    change (∫ ω, (EuclideanSpace.proj i) (U 0 ω) ∂P) = 0
    rw [(EuclideanSpace.proj i).integral_comp_comm (hM.integrable 0), hMean, map_zero]
  have hV : V = covMatrix (U 0) P := by
    rw [covMatrix_eq_integral_outer]
    ext i j
    simp [V, hMeanCoord]
  have hPsd : V.PosSemidef := hV.symm ▸ covMatrix_posSemidef h₂
  have hZ (n : ℕ) : Measurable (normalizedSampleSum14 U n) :=
    (Finset.measurable_fun_sum (Finset.range n) (f := fun i : ℕ => U i) fun i _ => hU i).const_smul
      ((Real.sqrt n)⁻¹)
  apply TendstoInDistribution.of_tendsto_charFun (fun n => (hZ n).aemeasurable) measurable_id.aemeasurable
  intro v
  let B : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ v
  let X := fun s ω => B (U s ω)
  have hX (s : ℤ) : Measurable (X s) := B.continuous.measurable.comp (hU s)
  have hXErg : ErgodicProcess P X := by
    have h := theorem_14_5 hU hErg (φ := fun z => B (z 0))
      (B.continuous.measurable.comp (measurable_pi_apply 0))
    simpa only [Nat.cast_zero, sub_zero, X] using h
  have hX₂ : MemLp (X 0) 2 P := B.comp_memLp' h₂
  have hXM : MartingaleDifferenceSequence P F X := by
    refine ⟨hM.le, hM.monotone,
      fun s => B.continuous.comp_stronglyMeasurable (hM.adapted s),
      fun s => B.integrable_comp (hM.integrable s), fun s => ?_⟩
    have hc := (B.comp_condExp_comm (m := F (s - 1)) (hM.integrable s)).symm
    refine hc.trans ?_
    filter_upwards [hM.conditional_mean s] with ω hw
    change B ((P[U s | F (s - 1)]) ω) = 0
    rw [hw, Pi.zero_apply, map_zero]
  have hξ := stationary_mds_charFun_clt hXM hXErg hX₂ 1
  have hXMean : (∫ ω, X 0 ω ∂P) = 0 := by
    rw [show (∫ ω, X 0 ω ∂P) = B (∫ ω, U 0 ω ∂P) from B.integral_comp_comm (hM.integrable 0),
      hMean, map_zero]
  have hQuad : (∫ ω, (X 0 ω) ^ 2 ∂P) = v.ofLp ⬝ᵥ V *ᵥ v.ofLp := by
    rw [← variance_of_integral_eq_zero (hX 0).aemeasurable hXMean, hV]
    exact variance_inner_eq_dotProduct_covMatrix h₂ v
  have hqnonneg : 0 ≤ v.ofLp ⬝ᵥ V *ᵥ v.ofLp := by
    rw [← hQuad]
    exact integral_nonneg fun _ => sq_nonneg _
  have hRhs : charFun (gaussianReal 0 (Real.toNNReal (∫ ω, (X 0 ω) ^ 2 ∂P))) 1 =
      charFun (multivariateGaussian 0 V) v := by
    rw [charFun_multivariateGaussian hPsd, charFun_gaussianReal, hQuad]
    simp [max_eq_left hqnonneg]
  have hLhs (n : ℕ) :
      charFun (P.map (normalizedSampleSum14 U n)) v = charFun (P.map (normalizedSampleSum14 X n)) 1 := by
    rw [charFun_map_eq_charFun_map_inner_one (hZ n).aemeasurable]
    congr 1
    apply congrArg (fun f : Ω → ℝ => P.map f)
    funext ω
    rw [real_inner_comm v]
    change B (normalizedSampleSum14 U n ω) = normalizedSampleSum14 X n ω
    simp [normalizedSampleSum14, X]
  simpa only [Measure.map_id, hLhs, ← hRhs] using hξ

end Hansen_METRICS.Ch14
