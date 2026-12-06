import Hansen_METRICS.Ch16.DickeyFullerStepIntegral
import Hansen_METRICS.Ch16.JohansenDeterministicGramGrid
import Hansen_METRICS.Ch16.JohansenDeterministicScoreGrid
import Hansen_METRICS.Ch16.JohansenInnovationMoments
import Hansen_METRICS.Ch16.JohansenStepPathMeasurability

/-! Joint primitive stochastic limits for the deterministic Johansen designs. -/

noncomputable section

open Matrix Filter MeasureTheory ProbabilityTheory
open AsymptoticStatistics
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace Hansen_METRICS.Ch16

set_option maxHeartbeats 1300000 in
/-- ECON Theorem 16.22. The deterministic-design Gram and score converge jointly with the
sample innovation covariance under the stationary ergodic MDS assumptions. -/
theorem johansen_mds_joint_deterministic_gram_score {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {e : VectorSeries Ω m}
    {F : Filtration ℤ mΩ} (hM : StationaryErgodicMDS P e F)
    (model : JohansenDeterministic) (drift : Bool) :
    let Sigma := seriesLagCovariance P e 0
    ∃ ν : Measure (UnitPath m), IsVectorBrownianPathLaw Sigma ν ∧
      ∃ (Q : UnitPath m → Matrix (Fin (m+model.longColumns)) (Fin (m+model.longColumns)) ℝ)
        (J : UnitPath m → Matrix (Fin (m+model.longColumns)) (Fin m) ℝ),
        Continuous Q ∧ Measurable J ∧
        (∀ w ∈ measurableUnitPaths m,
          Q w = unitPathCrossMoment (johansenLimitRegressor model drift w) (johansenLimitRegressor model drift w)) ∧
        TendstoInMeasure ν (fun n w => unitForwardSum n (johansenLimitRegressor model drift w) w) atTop J ∧
        WeakConvergesOuter (fun _ => P) (fun n ω =>
          let w := normalizedPartialSumPath e n ω
          let x := johansenLimitRegressor model drift w
          ((vectorVARLeftGridGram n x,unitForwardSum n x w),cointegratingContemporaryProduct e n ω))
          (ν.map (fun w => ((Q w,J w),Sigma))) := by
  intro Sigma
  let p := normalizedPartialSumPath e
  let l := m+model.longColumns
  let R := johansenLimitRegressor (d:=m) model drift
  let T := Matrix (Fin m) (Fin m) ℝ
  let S := Matrix (Fin l) (Fin m) ℝ
  let D := Matrix (Fin l) (Fin l) ℝ
  have hp (n : ℕ) : Measurable (p n) := measurable_normalizedPartialSumPath e hM.measurable n
  have hPath (n : ℕ) (ω : Ω) : p n ω ∈ measurableUnitPaths m :=
    seriesStepPath_mem_measurableUnitPaths _ _
  obtain ⟨ν,hB,J₀,hJ₀,hJlim,hPrior⟩ := johansen_mds_joint_path_covariance_score hM
  let _ : IsProbabilityMeasure ν := hB.probability
  let seed₀ (w : UnitPath m) : (UnitPath m × T) × T := ((w,Sigma),J₀ w)
  let project (z : (UnitPath m × T) × T) : UnitPath m × T := (z.1.1,z.2)
  have hSeed₀ : Measurable seed₀ := (measurable_id.prodMk measurable_const).prodMk hJ₀
  have hProject : Continuous project := continuous_fst.fst.prodMk continuous_snd
  let _ : IsProbabilityMeasure (ν.map seed₀) :=
    (Measure.isProbabilityMeasure_map_iff hSeed₀.aemeasurable).mpr inferInstance
  have hF : WeakConvergesOuter (fun _ => P)
      (fun n ω => (p n ω,unitForwardSum n (p n ω) (p n ω)))
      (ν.map (fun w => (w,J₀ w))) := by
    have h := hPrior.map project hProject hProject.measurable.aemeasurable
    change WeakConvergesOuter (fun _ => P)
      (fun n ω => (p n ω,unitForwardSum n (p n ω) (p n ω))) ((ν.map seed₀).map project) at h
    rw [Measure.map_map hProject.measurable hSeed₀] at h
    exact h
  obtain ⟨J,hJ,hJconv,hJD⟩ := johansen_joint_deterministic_score hB model drift p hp
    (fun n ω => hPath n ω) J₀ hJ₀ hJlim hF
  obtain ⟨Q,hQ,hQagree⟩ := johansen_deterministic_gram_extension (d:=m) model drift
  refine ⟨ν,hB,Q,J,hQ,hJ,hQagree,hJconv,?_⟩
  let seed (w : UnitPath m) : UnitPath m × S := (w,J w)
  let j (n : ℕ) (ω : Ω) : S := unitForwardSum n (R (p n ω)) (p n ω)
  have hj (n : ℕ) : Measurable (j n) :=
    johansen_measurable_deterministic_grid_score model drift n (hp n) (hPath n)
  have hSeed : Measurable seed := measurable_id.prodMk hJ
  let _ : IsProbabilityMeasure (ν.map seed) :=
    (Measure.isProbabilityMeasure_map_iff hSeed.aemeasurable).mpr inferInstance
  have hCont : ∀ᵐ z ∂ν.map seed, ∀ i, Continuous (fun t : UnitTime => z.1 (t,i)) :=
    (ae_map_iff hSeed.aemeasurable
      ((isClosed_continuousUnitPaths m).measurableSet.preimage measurable_fst)).mpr hB.continuous_paths
  let g (z : UnitPath m × S) : D × S := (Q z.1,z.2)
  have hg : Measurable g := (hQ.measurable.comp measurable_fst).prodMk measurable_snd
  have hMap : (ν.map seed).map (fun z =>
      (unitPathCrossMoment (R z.1) (R z.1),z.2)) = ν.map (fun w => (Q w,J w)) := by
    have h₁ : (ν.map seed).map (fun z => (unitPathCrossMoment (R z.1) (R z.1),z.2)) =
        (ν.map seed).map g := by
      apply Measure.map_congr
      filter_upwards [hCont] with z hz
      exact congrArg (fun a => (a,z.2)) (hQagree z.1 (fun i => (hz i).measurable)).symm
    exact h₁.trans (Measure.map_map hg hSeed)
  have hG : WeakConvergesOuter (fun _ => P)
      (fun n ω => (vectorVARLeftGridGram n (R (p n ω)),j n ω))
      (ν.map (fun w => (Q w,J w))) := by
    have h := johansen_joint_deterministic_gram model drift hCont p j hp hj
      (fun n ω => hPath n ω) hJD
    change WeakConvergesOuter (fun _ => P)
      (fun n ω => (vectorVARLeftGridGram n (R (p n ω)),j n ω))
      ((ν.map seed).map (fun z => (unitPathCrossMoment (R z.1) (R z.1),z.2))) at h
    rw [hMap] at h
    exact h
  have hQJ : Measurable (fun w => (Q w,J w)) := hQ.measurable.prodMk hJ
  let _ : IsProbabilityMeasure (ν.map (fun w => (Q w,J w))) :=
    (Measure.isProbabilityMeasure_map_iff hQJ.aemeasurable).mpr inferInstance
  have hAll := forward_append_inMeasure hG (johansen_mds_contemporary_product_tendsto hM)
  have hA : Measurable (fun x : D × S => (x,Sigma)) := measurable_id.prodMk measurable_const
  rw [Measure.map_map hA hQJ] at hAll
  exact hAll

end Hansen_METRICS.Ch16
