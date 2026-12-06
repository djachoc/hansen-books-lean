import Hansen_METRICS.Ch16.ConditionalMixingSeries
import Hansen_METRICS.Ch14.ConditionalHistory

noncomputable section

open Function Filter MeasureTheory ProbabilityTheory Set Hansen_METRICS.Ch14
open scoped Topology ENNReal Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.7. The forecast of a future coordinate from the
currently observed history. -/
def mixingForecast {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m : ℕ}
    (u : VectorSeries Ω m) (j : Fin m) (t : ℤ) (l : ℕ) : Ω → ℝ :=
  P[mixingCoordinate u j (t+(l:ℤ)+1) | Ch14.pastSigma u t]

/-- ECON Theorem 16.7. The forecast series is the predictable correction
in the martingale-coboundary decomposition. -/
def mixingTransferCoord {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m : ℕ}
    (u : VectorSeries Ω m) (j : Fin m) (t : ℤ) (ω : Ω) : ℝ :=
  ∑' l, mixingForecast P u j t l ω

/-- ECON Theorem 16.7. Express the conditional forecasts on the stationary
coordinate process, so every date uses the same shifted function. -/
theorem mixingForecast_ae_canonical {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {u : VectorSeries Ω m} {r : ℝ}
    (h : StationaryMixingIncrements P u r) (j : Fin m) (t : ℤ) (l : ℕ) :
    let Q := Ch14.processLaw P u
    let V (s : ℤ) (y : ℤ → EuclideanSpace ℝ (Fin m)) := y s
    let path (ω : Ω) (s : ℤ) := u s ω
    mixingForecast P u j t l =ᵐ[P]
      mixingForecast Q V j 0 l ∘ Ch14.timeShiftBy t ∘ path := by
  intro Q V path
  have hP : MeasurePreserving path P Q := ⟨measurable_pi_iff.mpr h.measurable, rfl⟩
  let _ : IsProbabilityMeasure Q := ⟨by simp [Q, Ch14.processLaw]⟩
  have hV : ∀ s, Measurable (V s) := measurable_pi_apply
  have hS := Ch14.strictlyStationary_shiftBy (stationaryMixingIncrements_strictlyStationary h) t
  let G (s : ℤ) := mixingCoordinate V j s
  have hG (s : ℤ) : Measurable (G s) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp (hV s)
  have hGI (s : ℤ) : Integrable (G s) Q := by
    change Integrable (G s) (P.map path)
    rw [integrable_map_measure (hG s).aestronglyMeasurable hP.measurable.aemeasurable]
    change Integrable (mixingCoordinate u j s) P
    have hr₂ : (2 : ℝ≥0∞) ≤ ENNReal.ofReal r :=
      by exact_mod_cast ENNReal.ofReal_le_ofReal h.order.le
    exact ((mixingCoordinate_moments h j s).1.mono_exponent hr₂).integrable one_le_two
  have hC := Ch14.condExp_comp_measurePreserving_history hS
    (Ch14.pastSigma_le hV 0) (hGI ((l:ℤ)+1))
  rw [Ch14.pastSigma_timeShiftBy, zero_add] at hC
  have hg : G ((l:ℤ)+1) ∘ Ch14.timeShiftBy t = G (t+(l:ℤ)+1) := by
    funext y
    dsimp [G,mixingCoordinate,V,Ch14.timeShiftBy,Function.comp_def]
    rw [show (l:ℤ)+1+t=t+(l:ℤ)+1 by ring]
  rw [hg] at hC
  have hE := Ch14.condExp_comp_measurePreserving_history hP
    (Ch14.pastSigma_le hV t) (hGI (t+(l:ℤ)+1))
  rw [Ch14.pastSigma_comap] at hE
  have he (y : ℤ → EuclideanSpace ℝ (Fin m)) :
      Q[G ((l:ℤ)+1) | Ch14.pastSigma V 0] y = mixingForecast Q V j 0 l y := by
    simp only [mixingForecast,G,zero_add]
  have hC' : Q[G (t+(l:ℤ)+1) | Ch14.pastSigma V t] =ᵐ[Q]
      mixingForecast Q V j 0 l ∘ Ch14.timeShiftBy t :=
    hC.trans (Eventually.of_forall fun y => he (Ch14.timeShiftBy t y))
  exact hE.trans (hP.quasiMeasurePreserving.ae_eq_comp hC')

/-- ECON Theorem 16.7. Shifts of a canonical observable have identical laws. -/
theorem ae_forecast_stationary_observable
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ} {u : VectorSeries Ω m} {r : ℝ} (h : StationaryMixingIncrements P u r)
    (t s : ℤ) {f : (ℤ → EuclideanSpace ℝ (Fin m)) → ℝ} (hf : Measurable f)
    {F G : Ω → ℝ}
    (hF : F =ᵐ[P] f ∘ Ch14.timeShiftBy t ∘ (fun ω (k : ℤ) => u k ω))
    (hG : G =ᵐ[P] f ∘ Ch14.timeShiftBy s ∘ (fun ω (k : ℤ) => u k ω)) :
    IdentDistrib F G P P := by
  let Q := Ch14.processLaw P u
  let path (ω : Ω) (k : ℤ) := u k ω
  have hPath : MeasurePreserving path P Q := ⟨measurable_pi_iff.mpr h.measurable,rfl⟩
  have hT := Ch14.strictlyStationary_shiftBy (stationaryMixingIncrements_strictlyStationary h) t
  have hS := Ch14.strictlyStationary_shiftBy (stationaryMixingIncrements_strictlyStationary h) s
  have hfT := hf.comp (hT.measurable.comp hPath.measurable)
  have hfS := hf.comp (hS.measurable.comp hPath.measurable)
  refine ⟨hfT.aemeasurable.congr hF.symm, hfS.aemeasurable.congr hG.symm, ?_⟩
  rw [Measure.map_congr hF, Measure.map_congr hG]
  rw [← Measure.map_map hf (hT.measurable.comp hPath.measurable),
    ← Measure.map_map hf (hS.measurable.comp hPath.measurable),
    (hT.comp hPath).map_eq, (hS.comp hPath).map_eq]

/-- ECON Theorem 16.7. Corresponding forecasts have stationary marginal
laws even though conditional expectations are defined only almost everywhere. -/
theorem mixingForecast_identDistrib {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {u : VectorSeries Ω m} {r : ℝ}
    (h : StationaryMixingIncrements P u r) (j : Fin m) (t s : ℤ) (l : ℕ) :
    IdentDistrib (mixingForecast P u j t l) (mixingForecast P u j s l) P P := by
  let Q := Ch14.processLaw P u
  let V (s : ℤ) (y : ℤ → EuclideanSpace ℝ (Fin m)) := y s
  let f := mixingForecast Q V j 0 l
  have hV : ∀ s, Measurable (V s) := measurable_pi_apply
  have hf : Measurable f :=
    (stronglyMeasurable_condExp.measurable :
      Measurable[Ch14.pastSigma V 0] f).mono (Ch14.pastSigma_le hV 0) le_rfl
  exact ae_forecast_stationary_observable h t s hf
    (mixingForecast_ae_canonical h j t l) (mixingForecast_ae_canonical h j s l)

/-- ECON Theorem 16.7. Forecast absolute means are summable at every date. -/
theorem mixingForecast_summable_integral_norm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {u : VectorSeries Ω m} {r : ℝ}
    (h : StationaryMixingIncrements P u r) (j : Fin m) (t : ℤ) :
    Summable (fun l => ∫ ω, ‖mixingForecast P u j t l ω‖ ∂P) := by
  have hS := stationaryMixingIncrements_forecast_integral_summable h j
  have he (l : ℕ) :
      (∫ ω, ‖mixingForecast P u j t l ω‖ ∂P) =
        ∫ ω, ‖P[mixingCoordinate u j ((l+1:ℕ):ℤ) | Ch14.pastSigma u 0] ω‖ ∂P := by
    have hL := ((mixingForecast_identDistrib h j t 0 l).comp continuous_norm.measurable).integral_eq
    change (∫ ω, ‖mixingForecast P u j t l ω‖ ∂P) =
      ∫ ω, ‖P[mixingCoordinate u j ((l+1:ℕ):ℤ) | Ch14.pastSigma u 0] ω‖ ∂P
    simpa only [Function.comp_apply,mixingForecast,zero_add,Int.natCast_add,Int.natCast_one]
      using hL
  exact ((summable_nat_add_iff 1).2 hS).congr (fun l => (he l).symm)

/-- ECON Theorem 16.7. The transfer itself is adapted and integrable. -/
theorem mixingTransferCoord_measurable_integrable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {u : VectorSeries Ω m} {r : ℝ}
    (h : StationaryMixingIncrements P u r) (j : Fin m) (t : ℤ) :
    Measurable[Ch14.pastSigma u t] (mixingTransferCoord P u j t) ∧
    Integrable (mixingTransferCoord P u j t) P := by
  let F := Ch14.pastSigma u t
  let _ : MeasurableSpace Ω := mΩ
  have hmeas (l : ℕ) : Measurable[F] (mixingForecast P u j t l) :=
    stronglyMeasurable_condExp.measurable
  have hM : Measurable[F] (mixingTransferCoord P u j t) := by
    let _ : MeasurableSpace Ω := F
    exact Measurable.tsum hmeas
  exact ⟨hM, forward_integrable_tsum (fun l => (hmeas l).mono (Ch14.pastSigma_le h.measurable t) le_rfl)
    (fun _ => integrable_condExp) (mixingForecast_summable_integral_norm h j t)⟩

/-- ECON Theorem 16.7. The summed conditional transfer is a shifted
observable on the stationary canonical path. -/
theorem mixingTransferCoord_ae_canonical {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {u : VectorSeries Ω m} {r : ℝ}
    (h : StationaryMixingIncrements P u r) (j : Fin m) (t : ℤ) :
    let Q := Ch14.processLaw P u
    let V (s : ℤ) (y : ℤ → EuclideanSpace ℝ (Fin m)) := y s
    let path (ω : Ω) (s : ℤ) := u s ω
    mixingTransferCoord P u j t =ᵐ[P]
      mixingTransferCoord Q V j 0 ∘ Ch14.timeShiftBy t ∘ path := by
  intro Q V path
  filter_upwards [ae_all_iff.mpr (mixingForecast_ae_canonical h j t)] with ω hω
  exact tsum_congr hω

/-- ECON Theorem 16.7. Stationarity of the summed forecasts. -/
theorem mixingTransferCoord_identDistrib {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {u : VectorSeries Ω m} {r : ℝ}
    (h : StationaryMixingIncrements P u r) (j : Fin m) (t s : ℤ) :
    IdentDistrib (mixingTransferCoord P u j t) (mixingTransferCoord P u j s) P P := by
  let Q := Ch14.processLaw P u
  let V (s : ℤ) (y : ℤ → EuclideanSpace ℝ (Fin m)) := y s
  let f := mixingTransferCoord Q V j 0
  have hV : ∀ s, Measurable (V s) := measurable_pi_apply
  have hf : Measurable f := Measurable.tsum fun l =>
    (stronglyMeasurable_condExp.measurable :
       Measurable[Ch14.pastSigma V 0] (mixingForecast Q V j 0 l)).mono (Ch14.pastSigma_le hV 0) le_rfl
  exact ae_forecast_stationary_observable h t s hf
    (mixingTransferCoord_ae_canonical h j t) (mixingTransferCoord_ae_canonical h j s)


private theorem mixingForecast_product_integrable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {u : VectorSeries Ω m} {r : ℝ}
    (h : StationaryMixingIncrements P u r) (i j : Fin m) (t : ℤ) (l : ℕ) :
    Integrable (mixingCoordinate u i t * mixingForecast P u j t l) P := by
  have hr₂ : (2 : ℝ≥0∞) ≤ ENNReal.ofReal r :=
    by exact_mod_cast ENNReal.ofReal_le_ofReal h.order.le
  let X := mixingCoordinate u i t
  let Z := mixingCoordinate u j (t+(l:ℤ)+1)
  have hX := ((mixingCoordinate_moments h i t).1.mono_exponent hr₂)
  have hZ := ((mixingCoordinate_moments h j (t+(l:ℤ)+1)).1.mono_exponent hr₂)
  have hm : Measurable[Ch14.pastSigma u t] X :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
      (Ch14.pastSigma_measurable (Y := u) le_rfl)
  have hp := condExp_mul_of_stronglyMeasurable_left hm.stronglyMeasurable
    (hX.integrable_mul hZ) (hZ.integrable one_le_two)
  exact integrable_condExp.congr hp

private theorem mixingForecast_product_identDistrib {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {u : VectorSeries Ω m} {r : ℝ}
    (h : StationaryMixingIncrements P u r) (i j : Fin m) (t s : ℤ) (l : ℕ) :
    IdentDistrib (mixingCoordinate u i t * mixingForecast P u j t l)
      (mixingCoordinate u i s * mixingForecast P u j s l) P P := by
  let Q := Ch14.processLaw P u
  let V (s : ℤ) (y : ℤ → EuclideanSpace ℝ (Fin m)) := y s
  let f := mixingCoordinate V i 0 * mixingForecast Q V j 0 l
  have hV : ∀ s, Measurable (V s) := measurable_pi_apply
  have hf : Measurable f := ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp (hV 0)).mul
    ((stronglyMeasurable_condExp.measurable :
       Measurable[Ch14.pastSigma V 0] (mixingForecast Q V j 0 l)).mono (Ch14.pastSigma_le hV 0) le_rfl)
  have he (t : ℤ) : mixingCoordinate u i t * mixingForecast P u j t l =ᵐ[P]
      f ∘ Ch14.timeShiftBy t ∘ (fun ω (k : ℤ) => u k ω) := by
    filter_upwards [mixingForecast_ae_canonical h j t l] with ω hω
    change mixingCoordinate u i t ω * mixingForecast P u j t l ω = _
    rw [hω]
    simp only [f, Pi.mul_apply, Function.comp_apply, mixingCoordinate, V, Ch14.timeShiftBy, zero_add]
    rfl
  exact ae_forecast_stationary_observable h t s hf (he t) (he s)

/-- ECON Theorem 16.7. The product of the current coordinate and each
future forecast is summable in L¹ at any date. -/
theorem mixingForecast_product_summable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {u : VectorSeries Ω m} {r : ℝ}
    (h : StationaryMixingIncrements P u r) (i j : Fin m) (t : ℤ) :
    Summable (fun l => ∫ ω, ‖(mixingCoordinate u i t * mixingForecast P u j t l) ω‖ ∂P) := by
  have hS := stationaryMixingIncrements_conditional_product_summable h i j
  have hBase := (summable_nat_add_iff 1).2 hS
  refine hBase.congr fun l => ?_
  have he := ((mixingForecast_product_identDistrib h i j t 0 l).comp continuous_norm.measurable).integral_eq
  simp only [mixingForecast,mixingCoordinate,Int.natCast_add,Int.natCast_one,zero_add,
    Pi.mul_apply,Real.norm_eq_abs,Function.comp_apply] at he ⊢
  exact he.symm

/-- ECON Theorem 16.7. The products that appear in the coboundary
correction are integrable under the original mixing assumptions. -/
theorem mixingTransferCoord_product_integrable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {u : VectorSeries Ω m} {r : ℝ}
    (h : StationaryMixingIncrements P u r) (i j : Fin m) (t : ℤ) :
    Integrable (mixingCoordinate u i t * mixingTransferCoord P u j t) P := by
  let X := mixingCoordinate u i t
  have hm (l : ℕ) : Measurable (X * mixingForecast P u j t l) := by
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp (h.measurable t)).mul
      ((stronglyMeasurable_condExp.measurable :
        Measurable[Ch14.pastSigma u t] (mixingForecast P u j t l)).mono (Ch14.pastSigma_le h.measurable t) le_rfl)
  have hI := forward_integrable_tsum hm (mixingForecast_product_integrable h i j t)
    (mixingForecast_product_summable h i j t)
  convert hI using 1
  funext ω
  change X ω * (∑' l, mixingForecast P u j t l ω) =
    ∑' l, X ω * mixingForecast P u j t l ω
  exact tsum_mul_left.symm

/-- ECON Theorem 16.7. The mean of the coboundary correction is the
one-sided covariance series with the earlier observation in the row. -/
theorem mixingTransferCoord_product_mean {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {u : VectorSeries Ω m} {r : ℝ}
    (h : StationaryMixingIncrements P u r) (i j : Fin m) :
    (∫ ω, mixingCoordinate u i 0 ω * mixingTransferCoord P u j 0 ω ∂P) =
      ∑' l : ℕ, seriesLagCovariance P u (-(l:ℤ)-1) i j := by
  let X := mixingCoordinate u i 0
  have hSum := integral_tsum_of_summable_integral_norm
    (mixingForecast_product_integrable h i j 0) (mixingForecast_product_summable h i j 0)
  have hPoint (ω : Ω) : X ω * mixingTransferCoord P u j 0 ω =
      ∑' l, X ω * mixingForecast P u j 0 l ω := tsum_mul_left.symm
  change (∫ ω, X ω * mixingTransferCoord P u j 0 ω ∂P) = _
  calc
    _ = ∑' l, ∫ ω, (X * mixingForecast P u j 0 l) ω ∂P := by
      rw [hSum]
      exact integral_congr_ae (Eventually.of_forall hPoint)
    _ = _ := ?_

  apply tsum_congr
  intro l
  have hr₂ : (2 : ℝ≥0∞) ≤ ENNReal.ofReal r :=
    by exact_mod_cast ENNReal.ofReal_le_ofReal h.order.le
  let Z := mixingCoordinate u j ((l:ℤ)+1)
  have hX := ((mixingCoordinate_moments h i 0).1.mono_exponent hr₂)
  have hZ := ((mixingCoordinate_moments h j ((l:ℤ)+1)).1.mono_exponent hr₂)
  have hm : Measurable[Ch14.pastSigma u 0] X :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
      (Ch14.pastSigma_measurable (Y := u) le_rfl)
  have hp := condExp_mul_of_stronglyMeasurable_left hm.stronglyMeasurable
    (hX.integrable_mul hZ) (hZ.integrable one_le_two)
  have he := integral_congr_ae hp
  rw [integral_condExp (Ch14.pastSigma_le h.measurable 0)] at he
  have hLag : -(-(l:ℤ)-1) = (l:ℤ)+1 := by ring
  change (∫ ω, (X * mixingForecast P u j 0 l) ω ∂P) =
    (∫ ω, (u 0 ω).ofLp i * (u (-(-(l:ℤ)-1)) ω).ofLp j ∂P)
  rw [hLag]
  have hF : mixingForecast P u j 0 l = P[Z | Ch14.pastSigma u 0] := by
    simp only [mixingForecast, Z, zero_add]
  rw [hF]
  exact he.symm

/-- ECON Theorem 16.7. Conditioning the transfer one step back removes
the first forecast term exactly. -/
theorem mixingTransferCoord_condExp_tail {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {u : VectorSeries Ω m} {r : ℝ}
    (h : StationaryMixingIncrements P u r) (j : Fin m) (t : ℤ) :
    P[mixingTransferCoord P u j t | Ch14.pastSigma u (t-1)] =ᵐ[P]
      mixingTransferCoord P u j (t-1) - mixingForecast P u j (t-1) 0 := by
  let F := Ch14.pastSigma u (t-1)
  let G := Ch14.pastSigma u t
  let _ : MeasurableSpace Ω := mΩ
  have hFG : F ≤ G := Ch14.pastSigma_mono u (by omega)
  have hG : G ≤ mΩ := Ch14.pastSigma_le h.measurable t
  let X (l : ℕ) := mixingForecast P u j t l
  let Y (l : ℕ) := mixingForecast P u j (t-1) l
  have hSum := forward_tsum_lintegral_norm_ne_top (P := P) (X := X)
    (fun _ => integrable_condExp) (mixingForecast_summable_integral_norm h j t)
  have hEq (l : ℕ) : P[X l | F] =ᵐ[P] Y (l+1) := by
    have hT := condExp_condExp_of_le hFG hG (f := mixingCoordinate u j (t+(l:ℤ)+1)) (μ := P)
    have he : t-1+((l+1:ℕ):ℤ)+1 = t+(l:ℤ)+1 := by push_cast; ring
    simpa only [X,Y,mixingForecast,he,F,G] using hT
  have hsumm := forward_ae_summable_norm (P := P) (X := Y)
    (fun _ => integrable_condExp) (mixingForecast_summable_integral_norm h j (t-1))
  have hc := condExp_tsum (m := F) (μ := P) (f := X) (fun _ => integrable_condExp.aestronglyMeasurable) hSum
  filter_upwards [hc, ae_all_iff.mpr hEq, hsumm] with ω hω ht hs
  change P[(fun a => ∑' l, X l a) | F] ω = (∑' l, Y l ω)-Y 0 ω
  rw [hω, tsum_congr ht, hs.of_norm.tsum_eq_zero_add]
  ring

end Hansen_METRICS.Ch16
