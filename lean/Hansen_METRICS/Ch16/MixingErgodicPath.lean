import Hansen_METRICS.Ch16.MixingFunctionalLimit
import Hansen_METRICS.Ch14.Ergodicity
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Hansen_METRICS.Ch14
open scoped Topology ENNReal symmDiff

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.7. The original strong-mixing summability forces the
mixing coefficients to vanish. -/
theorem stationaryMixingIncrements_alphaMix_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {u : VectorSeries Ω m} {r : ℝ}
    (h : StationaryMixingIncrements P u r) :
    Tendsto (Ch14.alphaMix P u) atTop (𝓝 0) := by
  let a : ℝ := 1-2/r
  have ha : 0 < a := sub_pos.mpr ((div_lt_one (by linarith [h.order] : 0 < r)).mpr h.order)
  have hMix : Summable (fun l => (Ch14.alphaMix P u l)^a) := by
    simpa only [a, stationaryMixingIncrements_alphaMix_eq h] using h.mixing
  have ht := (Real.continuous_rpow_const (q := a⁻¹) (inv_nonneg.mpr ha.le)).continuousAt.tendsto.comp
    hMix.tendsto_atTop_zero
  simpa only [Function.comp_def, ← Real.rpow_mul (Ch14.alphaMix_nonneg _ _ _),
    mul_inv_cancel₀ ha.ne', Real.rpow_one, Real.zero_rpow (inv_ne_zero ha.ne')] using ht

set_option maxHeartbeats 1700000 in
/-- ECON Theorem 16.7. The stationary process with vanishing strong-mixing
coefficients has an ergodic time shift on its path law. -/
theorem stationaryMixingIncrements_ergodic {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {u : VectorSeries Ω m} {r : ℝ}
    (h : StationaryMixingIncrements P u r) : ErgodicProcess P u := by
  classical
  let E := EuclideanSpace ℝ (Fin m)
  let Q := Ch14.processLaw P u
  let path (ω : Ω) : ℤ → E := fun t => u t ω
  have hPath : MeasurePreserving path P Q := ⟨measurable_pi_iff.mpr h.measurable, rfl⟩
  let _ : IsProbabilityMeasure Q := ⟨by simp [Q, Ch14.processLaw]⟩
  have hT := stationaryMixingIncrements_strictlyStationary h
  refine ⟨hT,⟨fun A hA hinv => ?_⟩⟩
  let a : ℝ := Q.real A
  have ha0 : 0 ≤ a := measureReal_nonneg
  have ha1 : a ≤ 1 := measureReal_le_one
  have hAn (n : ℕ) : Ch14.timeShift^[n] ⁻¹' A = A := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ, Set.preimage_comp, ih, hinv]
  have hkey (δ : ℝ) (hδ : 0 < δ) (j : ℕ) :
      |a-a*a| ≤ 4*δ + Ch14.alphaMix P u j := by
    obtain ⟨B,hBc,hBA⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
      (μ := Q) isSetRing_measurableCylinders
      ⟨{Set.univ}, Set.countable_singleton _,
        by simpa using univ_mem_measurableCylinders (fun _ : ℤ => E), by simp⟩
      generateFrom_measurableCylinders.symm hA (ENNReal.ofReal_pos.2 hδ)
    obtain ⟨s,W,hW,rfl⟩ := (mem_measurableCylinders B).mp hBc
    let C := cylinder (α := fun _ : ℤ => E) s W
    let p : ℤ := if k : s.Nonempty then s.max' k else 0
    let q : ℤ := if k : s.Nonempty then s.min' k else 0
    have hp (i : s) : (i : ℤ) ≤ p := by
      unfold p
      rw [dite_eq_left ⟨i.val,i.property⟩]
      exact Finset.le_max' _ _ i.property
    have hq (i : s) : q ≤ (i : ℤ) := by
      unfold q
      rw [dite_eq_left ⟨i.val,i.property⟩]
      exact Finset.min'_le _ _ i.property
    have hpq : q ≤ p := by
      by_cases hs : s.Nonempty
      · obtain ⟨i,hi⟩ := hs
        exact (hq ⟨i,hi⟩).trans (hp ⟨i,hi⟩)
      · simp [p,q,hs]
    let n : ℕ := (p-q+(j:ℤ)).toNat
    have hn : (n:ℤ) = p-q+(j:ℤ) := Int.toNat_of_nonneg (by omega)
    let D := (Ch14.timeShift^[n]) ⁻¹' C
    have hCm : MeasurableSet C := MeasurableSet.cylinder s hW
    have hDm : MeasurableSet D := (hT.iterate n).measurable hCm
    have hCp : MeasurableSet[Ch14.pastSigma u p] (path ⁻¹' C) := by
      let _ : MeasurableSpace Ω := Ch14.pastSigma u p
      exact (measurable_pi_iff.mpr fun i : s => Ch14.pastSigma_measurable (Y := u) (hp i)) hW
    have hDp : MeasurableSet[Ch14.futureSigma u (p+(j:ℤ))] (path ⁻¹' D) := by
      have he : path ⁻¹' D = (fun ω (i : s) => u ((i:ℤ)+(n:ℤ)) ω) ⁻¹' W := by
        ext ω
        change (fun i : s => ((Ch14.timeShift^[n]) (path ω)) i) ∈ W ↔ _
        rw [show Ch14.timeShift = Ch14.timeShiftBy 1 from rfl, Ch14.iterate_timeShiftBy, mul_one]
        rfl
      rw [he]
      let _ : MeasurableSpace Ω := Ch14.futureSigma u (p+(j:ℤ))
      exact (measurable_pi_iff.mpr fun i : s =>
        Ch14.futureSigma_measurable (Y := u) (show p+(j:ℤ) ≤ (i:ℤ)+(n:ℤ) by
          have := hq i
          omega)) hW
    have hMix : |Q.real (C ∩ D) - Q.real C * Q.real D| ≤ Ch14.alphaMix P u j := by
      have hPast : MeasurableSet[Ch14.pastSigma u ((p+(j:ℤ))-(j:ℤ))] (path ⁻¹' C) := by
        rwa [add_sub_cancel_right]
      have h := Ch14.alphaMix_bounds_events (P := P) hPast hDp
      have hm (S : Set (ℤ → E)) (hS : MeasurableSet S) : P.real (path ⁻¹' S) = Q.real S := by
        rw [Measure.real_def, Measure.real_def, hPath.measure_preimage hS.nullMeasurableSet]
      rw [← preimage_inter, hm _ (hCm.inter hDm), hm _ hCm, hm _ hDm] at h
      exact h
    have hDC : Q.real D = Q.real C := by
      rw [Measure.real_def, Measure.real_def, (hT.iterate n).measure_preimage hCm.nullMeasurableSet]
    have hApprox : Q.real (C ∆ A) ≤ δ :=
      ENNReal.toReal_le_of_le_ofReal hδ.le hBA.le
    have hab := (abs_measureReal_sub_le_measureReal_symmDiff
      hCm.nullMeasurableSet hA.nullMeasurableSet).trans hApprox
    have hInt : |a-Q.real (C ∩ D)| ≤ 2*δ := by
      have hSub : (C ∩ D) ∆ (A ∩ A) ⊆ (C ∆ A) ∪ (D ∆ ((Ch14.timeShift^[n]) ⁻¹' A)) := by
        rw [hAn n]
        intro x hx
        simp only [Set.symmDiff_def, mem_inter_iff, mem_union, Set.mem_sdiff] at hx ⊢
        tauto
      have hMass : Q.real (((Ch14.timeShift^[n]) ⁻¹' (C ∆ A))) = Q.real (C ∆ A) := by
        rw [Measure.real_def, Measure.real_def,
          (hT.iterate n).measure_preimage (hCm.symmDiff hA).nullMeasurableSet]
      unfold D at hSub
      rw [← preimage_symmDiff] at hSub
      have hBound := (measureReal_mono (μ := Q) hSub).trans (measureReal_union_le _ _)
      rw [hMass, Set.inter_self] at hBound
      rw [abs_sub_comm]
      exact ((abs_measureReal_sub_le_measureReal_symmDiff
        (hCm.inter hDm).nullMeasurableSet hA.nullMeasurableSet).trans hBound).trans (by linarith)
    have hb0 : 0 ≤ Q.real C := measureReal_nonneg
    have hb1 : Q.real C ≤ 1 := measureReal_le_one
    have hSq : |Q.real C * Q.real C - a*a| ≤ 2*δ := by
      rw [show Q.real C * Q.real C - a*a = (Q.real C-a)*(Q.real C+a) by ring, abs_mul,
        abs_of_nonneg (add_nonneg hb0 ha0)]
      exact (mul_le_mul_of_nonneg_right hab (add_nonneg hb0 ha0)).trans
        (by linarith only [mul_le_mul_of_nonneg_left (show Q.real C+a ≤ 2 by linarith) hδ.le])
    rw [hDC] at hMix
    have hi := abs_add_le (a-Q.real (C ∩ D)) (Q.real (C ∩ D)-Q.real C*Q.real C)
    have hj := abs_add_le ((a-Q.real (C ∩ D))+(Q.real (C ∩ D)-Q.real C*Q.real C)) (Q.real C*Q.real C-a*a)
    rw [show a-Q.real (C ∩ D)+(Q.real (C ∩ D)-Q.real C*Q.real C)+(Q.real C*Q.real C-a*a) =
      a-a*a by ring] at hj
    linarith only [hi,hj,hMix,hSq,hInt]
  have hz : |a-a*a| = 0 := by
    by_contra hne
    have hpos := lt_of_le_of_ne (abs_nonneg (a-a*a)) (Ne.symm hne)
    let δ := |a-a*a|/8
    have hδ : 0 < δ := by unfold δ; positivity
    have hEv := (stationaryMixingIncrements_alphaMix_zero h).eventually (Iio_mem_nhds hδ)
    obtain ⟨j,hj⟩ := hEv.exists
    exact (not_lt_of_ge (hkey δ hδ j)) (by dsimp [δ] at hj ⊢; linarith only [hj,hpos])
  have ha : a=0 ∨ a=1 := by
    have h0 := abs_eq_zero.mp hz
    have he : a*(1-a) = 0 := by nlinarith only [h0]
    rcases mul_eq_zero.mp he with h' | h'
    · exact Or.inl h'
    · exact Or.inr (by linarith)
  rw [eventuallyEmptyOrUniv_iff']
  rcases ha with h0 | h1
  · left
    exact ae_eq_empty.mpr ((measureReal_eq_zero_iff (measure_ne_top Q A)).mp h0)
  · right
    apply (ae_eq_univ_iff_measure_eq hA.nullMeasurableSet).mpr
    have he : Q A = 1 := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top Q A)]
      change Q.real A = 1 at h1
      rw [Measure.real_def] at h1
      simpa only [ENNReal.ofReal_one] using congrArg ENNReal.ofReal h1
    rw [he, measure_univ]

end Hansen_METRICS.Ch16
