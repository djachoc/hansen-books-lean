import Hansen_METRICS.Ch16.JohansenDeterministicJoint
import Hansen_METRICS.Ch16.JohansenDeterministicSampleGrid
import Hansen_METRICS.Ch16.JohansenTrailingDeterministic

/-! Primitive sample moments on the model-specific integrated coordinates. -/

noncomputable section

open Matrix Filter MeasureTheory ProbabilityTheory
open AsymptoticStatistics
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace Hansen_METRICS.Ch16

set_option maxHeartbeats 900000 in
/-- ECON Theorem 16.22. The simultaneous integrated Gram, innovation score, and innovation
covariance for the trailing coordinates of the sample have their exact
deterministic joint Brownian moment law. -/
theorem johansen_mds_joint_trailing_design_moments {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m r : ℕ} (hr : r ≤ m)
    {e : VectorSeries Ω m} {F : Filtration ℤ mΩ} (hM : StationaryErgodicMDS P e F)
    (model : JohansenDeterministic) (drift : Bool) :
    let Sigma := seriesLagCovariance P e 0
    let f := johansenTrailingIndex hr 0
    let g := johansenTrailingIndex hr model.longColumns
    let E (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin m) ℝ := fun t j => (e ((t.val:ℤ)+1) ω).ofLp j
    let X (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin (m-r+model.longColumns)) ℝ := fun t j =>
      let p := selectPathCoordinates f (normalizedPartialSumPath e n ω)
      Real.sqrt (n:ℝ)*johansenLimitRegressor model drift p (unitTimeGrid n t.castSucc,j)
    ∃ ν : Measure (UnitPath m), IsVectorBrownianPathLaw Sigma ν ∧
      ∃ (Q : UnitPath m → Matrix (Fin (m+model.longColumns)) (Fin (m+model.longColumns)) ℝ)
        (J : UnitPath m → Matrix (Fin (m+model.longColumns)) (Fin m) ℝ),
        Continuous Q ∧ Measurable J ∧
        (∀ w ∈ measurableUnitPaths m,
          Q w = unitPathCrossMoment (johansenLimitRegressor model drift w) (johansenLimitRegressor model drift w)) ∧
        TendstoInMeasure ν (fun n w => unitForwardSum n (johansenLimitRegressor model drift w) w) atTop J ∧
        WeakConvergesOuter (fun _ => P) (fun n ω => let c := (n:ℝ)⁻¹
          ((c^2 • ((X n ω)ᵀ*(X n ω)),c • ((X n ω)ᵀ*(E n ω))),c • ((E n ω)ᵀ*(E n ω))))
          (ν.map (fun w => (((Q w).submatrix g g,(J w).submatrix g id),Sigma))) := by
  intro Sigma f g E X
  obtain ⟨ν,hB,Q,J,hQ,hJ,hQA,hJlim,hLimit⟩ := johansen_mds_joint_deterministic_gram_score hM model drift
  let _ : IsProbabilityMeasure ν := hB.probability
  refine ⟨ν,hB,Q,J,hQ,hJ,hQA,hJlim,?_⟩
  let T := (Matrix (Fin (m+model.longColumns)) (Fin (m+model.longColumns)) ℝ ×
    Matrix (Fin (m+model.longColumns)) (Fin m) ℝ) × Matrix (Fin m) (Fin m) ℝ
  let D := (Matrix (Fin (m-r+model.longColumns)) (Fin (m-r+model.longColumns)) ℝ ×
    Matrix (Fin (m-r+model.longColumns)) (Fin m) ℝ) × Matrix (Fin m) (Fin m) ℝ
  let seed (w : UnitPath m) : T := ((Q w,J w),Sigma)
  have hSeed : Measurable seed := (hQ.measurable.prodMk hJ).prodMk measurable_const
  let select (z : T) : D := ((z.1.1.submatrix g g,z.1.2.submatrix g id),z.2)
  have hs : Continuous select := by
    have ha : Continuous (fun z : T => z.1.1.submatrix g g) := by
      apply continuous_matrix
      intro i j
      exact (continuous_apply (g j)).comp ((continuous_apply (g i)).comp continuous_fst.fst)
    have hb : Continuous (fun z : T => z.1.2.submatrix g id) := by
      apply continuous_matrix
      intro i j
      exact (continuous_apply j).comp ((continuous_apply (g i)).comp continuous_fst.snd)
    exact (ha.prodMk hb).prodMk continuous_snd
  have hSel := hLimit.map select hs hs.measurable.aemeasurable
  rw [Measure.map_map hs.measurable hSeed] at hSel
  intro test
  refine (hSel test).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  apply congrArg (fun c : ℝ≥0∞ => c.toReal-‖test‖*(P Set.univ).toReal)
  apply outerExpectation_congr_ae
  apply ae_of_all
  intro ω
  apply congrArg (fun z : D => ENNReal.ofReal (test z+‖test‖))
  let w := normalizedPartialSumPath e n ω
  let x := johansenLimitRegressor model drift w
  let x' := johansenLimitRegressor model drift (selectPathCoordinates f w)
  have hX : selectPathCoordinates g x = x' := johansen_select_trailing_deterministic hr model drift w
  have hG : (vectorVARLeftGridGram n x).submatrix g g = vectorVARLeftGridGram n x' := by
    rw [← hX]
    exact (johansen_select_grid_and_integral_grams g n x).1.symm
  have hS : (unitForwardSum n x w).submatrix g id = unitForwardSum n x' w := by
    rw [← hX]
    exact (johansen_select_grid_score g n x w).symm
  have h := johansen_grid_sample_gram_score hn e ω x'
  change (((vectorVARLeftGridGram n x).submatrix g g,(unitForwardSum n x w).submatrix g id),
      cointegratingContemporaryProduct e n ω) =
    ((((n:ℝ)⁻¹)^2 • ((X n ω)ᵀ*(X n ω)),(n:ℝ)⁻¹ • ((X n ω)ᵀ*(E n ω))),
      (n:ℝ)⁻¹ • ((E n ω)ᵀ*(E n ω)))
  rw [hG,hS]
  exact Prod.ext (Prod.ext h.1.symm h.2.symm) rfl

end Hansen_METRICS.Ch16
