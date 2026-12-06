import Hansen_METRICS.Ch14.ConditionalHistory
import Hansen_METRICS.Ch16.TimeSeriesModels

noncomputable section

open Function MeasureTheory ProbabilityTheory Set

namespace Hansen_METRICS.Ch16

private theorem future_history_comap {Ω E : Type*} [MeasurableSpace E]
    (Y : ℤ → Ω → E) (t : ℤ) :
    (Ch14.futureSigma (fun s (y : ℤ → E) => y s) t).comap (fun ω s => Y s ω) =
      Ch14.futureSigma Y t := by
  simp only [Ch14.futureSigma, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  rfl

private theorem future_history_shift {E : Type*} [MeasurableSpace E] (t q : ℤ) :
    (Ch14.futureSigma (fun s (y : ℤ → E) => y s) t).comap (Ch14.timeShiftBy q) =
      Ch14.futureSigma (fun s (y : ℤ → E) => y s) (t + q) := by
  simp only [Ch14.futureSigma, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  apply le_antisymm
  · apply iSup_le
    intro s
    exact le_iSup_of_le ⟨s.1 + q, by have := s.2; omega⟩ le_rfl
  · apply iSup_le
    intro s
    refine le_iSup_of_le ⟨s.1 - q, by have := s.2; omega⟩ ?_
    simp only [comp_def, Ch14.timeShiftBy, sub_add_cancel, le_refl]

private theorem euclidean_history_eq_coordinate_history {Ω : Type*} {m : ℕ}
    (D : Set ℤ) (u : VectorSeries Ω m) :
    (⨆ t : D, MeasurableSpace.comap (u t) inferInstance) =
      MeasurableSpace.comap (fun ω (t : D) => (u t ω).ofLp) inferInstance := by
  apply le_antisymm
  · apply iSup_le
    intro t
    let history : Ω → D → Fin m → ℝ := fun ω s => (u s ω).ofLp
    have histMeas : Measurable[MeasurableSpace.comap history inferInstance] history :=
      Measurable.of_comap_le le_rfl
    apply Measurable.comap_le
    exact (WithLp.measurable_toLp 2 (Fin m → ℝ)).comp
      ((measurable_pi_apply t).comp histMeas)
  · let _ : MeasurableSpace Ω := ⨆ t : D, MeasurableSpace.comap (u t) inferInstance
    apply Measurable.comap_le
    exact measurable_pi_iff.mpr fun t => (WithLp.measurable_ofLp 2 (Fin m → ℝ)).comp
      (Measurable.of_comap_le (le_iSup (fun s : D => MeasurableSpace.comap (u s)
        inferInstance) t))

/-- The coordinate path law and the Euclidean-valued path law encode the same
stationarity assumption. -/
theorem stationaryMixingIncrements_strictlyStationary {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℕ} {u : VectorSeries Ω m} {r : ℝ}
    (h : StationaryMixingIncrements P u r) : Ch14.StrictlyStationary P u := by
  let coord : Ω → ℤ → Fin m → ℝ := fun ω t => (u t ω).ofLp
  let reconstruct : (ℤ → Fin m → ℝ) → ℤ → EuclideanSpace ℝ (Fin m) :=
    fun y t => WithLp.toLp 2 (y t)
  have hc : Measurable coord :=
    measurable_pi_iff.mpr fun t => (WithLp.measurable_ofLp 2 (Fin m → ℝ)).comp (h.measurable t)
  have hr : Measurable reconstruct :=
    measurable_pi_iff.mpr fun t => (WithLp.measurable_toLp 2 (Fin m → ℝ)).comp (measurable_pi_apply t)
  have hLaw : Ch14.processLaw P u = (timeSeriesLaw P u).map reconstruct := by
    unfold timeSeriesLaw Ch14.processLaw
    rw [Measure.map_map hr hc]
    rfl
  refine ⟨Ch14.measurable_timeShift, ?_⟩
  rw [hLaw, Measure.map_map Ch14.measurable_timeShift hr]
  change (timeSeriesLaw P u).map (reconstruct ∘ seriesTimeShift) =
    (timeSeriesLaw P u).map reconstruct
  rw [← Measure.map_map hr h.stationary.measurable, h.stationary.map_eq]

set_option maxHeartbeats 900000 in
/-- Under stationarity the supremum over all origins gives the same strong
mixing coefficient as the two histories anchored at date zero. -/
theorem stationaryMixingIncrements_alphaMix_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {u : VectorSeries Ω m} {r : ℝ}
    (h : StationaryMixingIncrements P u r) (lag : ℕ) :
    Ch14.alphaMix P u lag = seriesAlphaMixing P u lag := by
  let hist := fun (A B : Set Ω) => |P.real (A ∩ B) - P.real A * P.real B|
  let anchored := {z : ℝ | ∃ A B : Set Ω, MeasurableSet[Ch14.pastSigma u 0] A ∧
    MeasurableSet[Ch14.futureSigma u (lag : ℤ)] B ∧ z = hist A B}
  have hAnchor : seriesAlphaMixing P u lag = sSup anchored := by
    unfold seriesAlphaMixing anchored
    rw [show Ch14.pastSigma u 0 = _ from euclidean_history_eq_coordinate_history (Iic 0) u,
      show Ch14.futureSigma u (lag : ℤ) = _ from
        euclidean_history_eq_coordinate_history (Ici (lag : ℤ)) u]
    rfl
  rw [hAnchor]
  apply le_antisymm
  · unfold Ch14.alphaMix
    apply csSup_le
    · exact ⟨0, 0, ∅, ∅, @MeasurableSet.empty Ω (Ch14.pastSigma u _),
        @MeasurableSet.empty Ω (Ch14.futureSigma u _), by simp⟩
    rintro z ⟨t, A, B, hA, hB, rfl⟩
    let path := fun ω s => u s ω
    let Y := fun (s : ℤ) (y : ℤ → EuclideanSpace ℝ (Fin m)) => y s
    let Q := Ch14.processLaw P u
    let q := - (t - (lag : ℤ))
    have hp : MeasurePreserving path P Q := ⟨measurable_pi_iff.mpr h.measurable, rfl⟩
    have hs := Ch14.strictlyStationary_shiftBy (stationaryMixingIncrements_strictlyStationary h) q
    change MeasurableSet[Ch14.pastSigma (fun s => Y s ∘ path) (t - (lag : ℤ))] A at hA
    rw [← Ch14.pastSigma_comap path Y] at hA
    rw [← future_history_comap u] at hB
    obtain ⟨A', hA', rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
    obtain ⟨B', hB', rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB
    have hY : ∀ s, Measurable (Y s) := measurable_pi_apply
    have hAm := Ch14.pastSigma_le hY (t - (lag : ℤ)) _ hA'
    have hBm := Ch14.futureSigma_le hY t _ hB'
    let A₀ := path ⁻¹' (Ch14.timeShiftBy q ⁻¹' A')
    let B₀ := path ⁻¹' (Ch14.timeShiftBy q ⁻¹' B')
    have hA₀ : MeasurableSet[Ch14.pastSigma u 0] A₀ := by
      change MeasurableSet[Ch14.pastSigma (fun s => Y s ∘ path) 0] A₀
      rw [← Ch14.pastSigma_comap path Y]
      apply MeasurableSpace.measurableSet_comap.mpr
      refine ⟨_, ?_, rfl⟩
      have hq : t - (lag : ℤ) + q = 0 := add_neg_cancel _
      rw [← hq, ← Ch14.pastSigma_timeShiftBy]
      exact MeasurableSpace.measurableSet_comap.mpr ⟨A', hA', rfl⟩
    have hB₀ : MeasurableSet[Ch14.futureSigma u (lag : ℤ)] B₀ := by
      rw [← future_history_comap u]
      apply MeasurableSpace.measurableSet_comap.mpr
      refine ⟨_, ?_, rfl⟩
      have hq : t + q = (lag : ℤ) := by dsimp [q]; omega
      rw [← hq, ← future_history_shift]
      exact MeasurableSpace.measurableSet_comap.mpr ⟨B', hB', rfl⟩
    have hMass (C : Set (ℤ → EuclideanSpace ℝ (Fin m))) (hC : MeasurableSet C) :
        P.real (path ⁻¹' (Ch14.timeShiftBy q ⁻¹' C)) = P.real (path ⁻¹' C) := by
      unfold Measure.real
      rw [hp.measure_preimage (hs.measurable hC).nullMeasurableSet,
        hp.measure_preimage hC.nullMeasurableSet, hs.measure_preimage hC.nullMeasurableSet]
    have hSame : hist A₀ B₀ = hist (path ⁻¹' A') (path ⁻¹' B') := by
      dsimp only [hist, A₀, B₀]
      rw [← preimage_inter, ← preimage_inter, hMass (A' ∩ B') (hAm.inter hBm),
        hMass A' hAm, hMass B' hBm, preimage_inter]
    have hAbove : BddAbove anchored := by
      refine ⟨Ch14.alphaMix P u lag, ?_⟩
      rintro x ⟨C, D, hC, hD, rfl⟩
      have hC' : MeasurableSet[Ch14.pastSigma u ((lag : ℤ) - (lag : ℤ))] C := by
        rwa [sub_self]
      exact Ch14.alphaMix_bounds_events hC' hD
    change hist (path ⁻¹' A') (path ⁻¹' B') ≤ sSup anchored
    rw [← hSame]
    exact le_csSup hAbove ⟨A₀, B₀, hA₀, hB₀, rfl⟩
  · apply csSup_le
    · exact ⟨0, ∅, ∅, @MeasurableSet.empty Ω (Ch14.pastSigma u _),
        @MeasurableSet.empty Ω (Ch14.futureSigma u _), by simp [hist]⟩
    rintro z ⟨A, B, hA, hB, rfl⟩
    have hA' : MeasurableSet[Ch14.pastSigma u ((lag : ℤ) - (lag : ℤ))] A := by
      rwa [sub_self]
    exact Ch14.alphaMix_bounds_events hA' hB

end Hansen_METRICS.Ch16
