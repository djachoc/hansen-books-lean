import Hansen_METRICS.Ch16.TimeSeriesModels
import StatLean.AsymptoticStatistics.ForMathlib.WeakConvergence.OuterProcessMapping
import StatLean.AsymptoticStatistics.EmpiricalProcess.Donsker
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Modulus bounds from outer weak convergence to continuous paths. -/

noncomputable section

open Filter MeasureTheory Set
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Topology ENNReal

namespace Hansen_METRICS.Ch16

private def uniformOscillationGood (m : ℕ) (δ ε : ℝ) : Set (UnitPath m) :=
  {p | ∃ u < ε, ∀ s t : UnitTime, dist s t < δ → ∀ j : Fin m, |p (s,j) - p (t,j)| ≤ u}

private theorem isOpen_uniformOscillationGood (m : ℕ) (δ ε : ℝ) :
    IsOpen (uniformOscillationGood m δ ε) := by
  apply Metric.isOpen_iff.2
  rintro p ⟨u, hu, hOsc⟩
  let w := (ε-u)/3
  have hw : 0 < w := by dsimp [w]; linarith only [hu]
  refine ⟨w, hw, ?_⟩
  intro q hq
  have hq' : dist q p < w := hq
  refine ⟨u+2*w, by dsimp [w]; linarith only [hu], ?_⟩
  intro s t hst j
  have hb (r : UnitTime) : |q (r,j) - p (r,j)| < w := by
    apply lt_of_le_of_lt _ hq'
    rw [dist_eq_norm]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero (q-p) (r,j)
  have he : q (s,j) - q (t,j) =
      ((q (s,j) - p (s,j)) + (p (s,j) - p (t,j))) - (q (t,j) - p (t,j)) := by ring
  rw [he]
  have h₁ := abs_sub_le ((q (s,j) - p (s,j)) + (p (s,j) - p (t,j))) 0 (q (t,j) - p (t,j))
  simp only [sub_zero, zero_sub, abs_neg] at h₁
  have h₂ := abs_add_le (q (s,j) - p (s,j)) (p (s,j) - p (t,j))
  linarith only [h₁, h₂, hOsc s t hst j, hb s, hb t]

set_option maxHeartbeats 1800000 in
/-- The probability of a large oscillation on a sufficiently short interval
is eventually small when the limiting paths are continuous. -/
theorem outer_path_limit_equicontinuous {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {S : ℕ → Ω → UnitPath m}
    {ν : Measure (UnitPath m)} [IsProbabilityMeasure ν]
    (hF : WeakConvergesOuter (fun _ => P) S ν)
    (hC : ∀ᵐ p ∂ν, ∀ j : Fin m, Continuous (fun t : UnitTime => p (t,j)))
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      P {ω | ∃ s t : UnitTime, dist s t < δ ∧ ∃ j : Fin m,
        ε < |S n ω (s,j) - S n ω (t,j)|} ≤ ENNReal.ofReal η := by
  let δ (n : ℕ) := ((n : ℝ)+1)⁻¹
  let B (n : ℕ) := (uniformOscillationGood m (δ n) ε)ᶜ
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hClose (n : ℕ) : IsClosed (B n) := (isOpen_uniformOscillationGood _ _ _).isClosed_compl
  have hAnti : Antitone B := by
    intro n p hnp v hv
    have hd : δ p ≤ δ n := by
      apply inv_anti₀ (show 0 < (n : ℝ)+1 by positivity)
      exact add_le_add (Nat.cast_le.mpr hnp) le_rfl
    intro h
    obtain ⟨u,hu,hOsc⟩ := h
    exact hv ⟨u, hu, fun s t hst j => hOsc s t (hst.trans_le hd) j⟩
  have hAE : ∀ᵐ p ∂ν, p ∉ ⋂ n, B n := by
    let _ : CompactSpace UnitTime := isCompact_iff_compactSpace.1 isCompact_Icc
    filter_upwards [hC] with p hp
    let f (t : UnitTime) : Fin m → ℝ := fun j => p (t,j)
    have hf : Continuous f := continuous_pi hp
    obtain ⟨a, ha, hDist⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous hf) (ε/2) (by positivity)
    obtain ⟨n, hn⟩ := exists_nat_gt a⁻¹
    have hn' : 0 < (n : ℝ)+1 := by positivity
    have hle : δ n < a := by
      have h₁ : (1 : ℝ) / a < (n : ℝ) := by simpa only [one_div] using hn
      have h := (div_lt_iff₀ ha).1 h₁
      change ((n : ℝ)+1)⁻¹ < a
      rw [← one_div]
      exact (div_lt_iff₀ hn').2 (by nlinarith only [h, ha])
    intro hm
    apply mem_iInter.1 hm n
    refine ⟨ε/2, by linarith only [hε], ?_⟩
    intro s t hst j
    rw [← Real.dist_eq]
    exact ((dist_le_pi_dist (f s) (f t) j).trans_lt (hDist (hst.trans hle))).le
  have hNull : ν (⋂ n, B n) = 0 := by
    simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hAE
  have hLim := tendsto_measure_iInter_atTop (μ := ν) (fun n => (hClose n).measurableSet.nullMeasurableSet)
    hAnti ⟨0, measure_ne_top _ _⟩
  rw [hNull] at hLim
  obtain ⟨j, hj⟩ := (hLim.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hη))).exists
  refine ⟨δ j, hδ j, ?_⟩
  have hPC := limsup_outerMeasureStar_preimage_isClosed_le hF (hClose j)
  filter_upwards [eventually_lt_of_limsup_lt (hPC.trans_lt hj)] with n hn
  have hsub : {ω | ∃ s t : UnitTime, dist s t < δ j ∧ ∃ a : Fin m,
      ε < |S n ω (s,a) - S n ω (t,a)|} ⊆ S n ⁻¹' B j := by
    rintro ω ⟨s,t,hst,a,ha⟩ ⟨u, hu, huv⟩
    exact (not_le_of_gt (hu.trans ha)) (huv s t hst a)
  exact (measure_mono hsub).trans (((measure_le_outerMeasureStar P _).trans hn.le))

end Hansen_METRICS.Ch16
