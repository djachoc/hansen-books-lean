import Hansen_METRICS.Ch16.EngleGrangerFittedFirstStage
import Hansen_METRICS.Ch16.EngleGrangerDriftResidual
import Hansen_METRICS.Ch16.EngleGrangerJointLevelMoments
import Hansen_METRICS.Ch16.JohansenVanishingEvents

noncomputable section

open Filter MeasureTheory Matrix
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Topology ENNReal Matrix

namespace Hansen_METRICS.Ch16

/-- The Brownian level endpoint and energy readouts together with the
first-stage residual direction. -/
def engleGrangerBrownianLevelMoments {m : ℕ} (trend : Bool) (p : UnitPath (m+1)) :
    (Fin (m+1) → ℝ) × ℝ × ℝ :=
  let z := engleGrangerBrownianDirectionPath trend p
  (z.1,engleGrangerPathEndpointChange z.2,scalarPathSquareIntegral z.2)

set_option maxHeartbeats 1200000 in
/-- ECON Theorem 16.20. Joint weak convergence for the actual growing-lag
residual endpoint change, trimmed level Gram, and fitted direction. -/
theorem engleGranger_fitted_level_moments_weak {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ}
    (Y u : VectorSeries Ω (m+1)) (trend : Bool)
    (drift : EuclideanSpace ℝ (Fin (m+1))) {r : ℝ}
    (hM : StationaryMixingIncrements P u r) (hY : ∀ t, Measurable (Y t))
    (hDrift : trend = false → drift = 0)
    (hInc : ∀ t, ∀ᵐ ω ∂P, Y t ω-Y (t-1) ω = drift+u t ω)
    (hΩ : (seriesLongRunCovariance P u).PosDef)
    (q : ℕ → ℕ) (hQ : Tendsto (fun n : ℕ => (q n:ℝ)/n) atTop (𝓝 0)) :
    let Z (t : ℤ) (ω : Ω) := Y t ω-(t:ℝ) • drift
    let c (n : ℕ) (ω : Ω) := engleGrangerFitResidualDirection
      (engleGrangerFitSolve (engleGrangerFitMoments Z trend n ω))
    ∃ ν : Measure (UnitPath (m+1)), IsVectorBrownianPathLaw (seriesLongRunCovariance P u) ν ∧
      AEMeasurable (engleGrangerBrownianLevelMoments trend) ν ∧
      WeakConvergesOuter (fun _ => P) (fun n ω =>
        let R := cointegratingResidual n trend (fun t => Y t ω)
        (c n ω,(n:ℝ)⁻¹*(R n ^ 2-R 0 ^ 2),
          (n:ℝ)⁻¹^2*(∑ i ∈ Finset.range (n-q n), (R ((q n:ℤ)+i))^2)))
        (ν.map (engleGrangerBrownianLevelMoments trend)) := by
  intro Z c
  let X := engleGrangerSampleDirectionPath Z trend
  let H := engleGrangerBrownianDirectionPath (m := m) trend
  let J (z : (Fin (m+1) → ℝ) × UnitPath 1) :=
    (z.1,engleGrangerPathEndpointChange z.2,scalarPathSquareIntegral z.2)
  let F (n : ℕ) (z : (Fin (m+1) → ℝ) × UnitPath 1) :=
    (z.1,engleGrangerPathEndpointChange z.2,engleGrangerTrimmedLevelGrid n (q n) z.2)
  have hZ (t : ℤ) : Measurable (Z t) := (hY t).sub measurable_const
  obtain ⟨ν,hν,hPath⟩ := engleGranger_drift_free_path_FCLT Y u drift hM hY hInc
  let _ : IsProbabilityMeasure ν := hν.probability
  have hD := engleGranger_sample_direction_path_law Z trend hZ hν hΩ hPath
  let _ : IsProbabilityMeasure (ν.map H) := (Measure.isProbabilityMeasure_map_iff hD.1).2 inferInstance
  have hJ := engleGranger_joint_level_path_readout_weak (ν := ν.map H) (X := X) hD.2.1
    (engleGranger_sample_direction_path_measurable Z trend hZ) hD.2.2 q hQ
  have hH : AEMeasurable H ν := hD.1
  have hJM : AEMeasurable J (ν.map H) := hJ.1
  have hRead : AEMeasurable (J ∘ H) ν := hJM.comp_aemeasurable hH
  have hLaw : WeakConvergesOuter (fun _ => P) (fun n => F n ∘ X n) ((ν.map H).map J) := hJ.2
  rw [AEMeasurable.map_map_of_aemeasurable hJM hH] at hLaw
  let _ : IsProbabilityMeasure (ν.map (J ∘ H)) :=
    (Measure.isProbabilityMeasure_map_iff hRead).2 inferInstance
  refine ⟨ν,hν,hRead,?_⟩
  have hBad := (engleGranger_fit_guard_and_tightness Z trend hZ hν hΩ hPath).1
  let E (n : ℕ) := {ω : Ω | ¬IsUnit (engleGrangerFitMoments Z trend n ω).1.det}
  have hBadReal : Tendsto (fun n => P.real (E n)) atTop (𝓝 0) := by
    rw [← ENNReal.toReal_zero]
    change Tendsto (ENNReal.toReal ∘ fun n => P (E n)) atTop (𝓝 (ENNReal.toReal 0))
    exact (ENNReal.continuousAt_toReal (x := 0) (by simp)).tendsto.comp hBad
  refine johansen_weak_agree_outside_vanishing_events hLaw E hBadReal ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  refine ae_of_all _ fun ω hω => ?_
  let R := cointegratingResidual n trend (fun t => Y t ω)
  let p := (X n ω).2
  have hRank : IsUnit (engleGrangerFitMoments Z trend n ω).1.det := not_not.mp hω
  have hYin : R = cointegratingResidual n trend (fun t => Z t ω) :=
    engleGranger_residual_remove_drift (n := n) trend (fun t => Y t ω) drift hDrift
      (engleGranger_fit_sample_scaling hn Z trend ω hRank).1
  have hP (t : ℕ) (ht : t ≤ n) : p (levelGridTime n t,0) = (Real.sqrt n)⁻¹ * R t := by
    rw [hYin]
    exact engleGranger_fit_residual_path_grid hn Z trend ω hRank t ht
  have hAt (t : ℕ) (ht : t ≤ n) :
      (p (levelGridTime n t,0))^2 = (n:ℝ)⁻¹*(R t)^2 := by
    rw [hP t ht,mul_pow,inv_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
  have hChange : engleGrangerPathEndpointChange p = (n:ℝ)⁻¹*(R n ^ 2-R 0 ^ 2) := by
    have h0 : levelGridTime n 0 = engleGrangerLevelAtZero := by
      apply Subtype.ext
      simp [levelGridTime,engleGrangerLevelAtZero]
    have h1 : levelGridTime n n = engleGrangerLevelAtOne := by
      apply Subtype.ext
      simp [levelGridTime,engleGrangerLevelAtOne,Nat.cast_ne_zero.mpr hn.ne']
    unfold engleGrangerPathEndpointChange
    rw [← h0,← h1,hAt n le_rfl,hAt 0 (Nat.zero_le n),mul_sub]
    rfl
  have hEnergy : engleGrangerTrimmedLevelGrid n (q n) p =
      (n:ℝ)⁻¹^2*(∑ i ∈ Finset.range (n-q n), (R ((q n:ℤ)+i))^2) := by
    unfold engleGrangerTrimmedLevelGrid
    have hRow (i : ℕ) (hi : i ∈ Finset.range (n-q n)) :
        (p (levelGridTime n (q n+i),0))^2 = (n:ℝ)⁻¹*(R ((q n:ℤ)+i))^2 := by
      have hi' := Finset.mem_range.mp hi
      simpa only [Nat.cast_add] using hAt (q n+i) (by omega)
    rw [Finset.sum_congr rfl hRow,← Finset.mul_sum]
    ring
  change (c n ω,engleGrangerPathEndpointChange p,engleGrangerTrimmedLevelGrid n (q n) p) =
    (c n ω,(n:ℝ)⁻¹*(R n^2-R 0^2),(n:ℝ)⁻¹^2*∑ i ∈ Finset.range (n-q n), R ((q n:ℤ)+i)^2)
  rw [hChange,hEnergy]

end Hansen_METRICS.Ch16
