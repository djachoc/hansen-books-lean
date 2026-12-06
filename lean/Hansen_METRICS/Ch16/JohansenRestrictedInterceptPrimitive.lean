import Hansen_METRICS.Ch16.JohansenRestrictedInterceptGrid
import Hansen_METRICS.Ch16.JohansenRestrictedInterceptMeans
import Hansen_METRICS.Ch16.JohansenAffineMixedTightness
import Hansen_METRICS.Ch16.JohansenStationaryReadout
import Hansen_METRICS.Ch16.JohansenMixedTightness
import Hansen_METRICS.Ch16.JohansenInitialLevelCore
import Hansen_METRICS.Ch16.JohansenWalkInitialLimit

/-! Restricted-intercept stochastic moments with the observed stationary stack. -/

noncomputable section

open Matrix Finset Filter MeasureTheory ProbabilityTheory Hansen_PSE.Common
open AsymptoticStatistics
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace Hansen_METRICS.Ch16

set_option maxHeartbeats 1500000 in
/-- ECON Theorem 16.22. The observed stationary stack can be paired with a recoded innovation
walk and the scaled restricted intercept. The shifted integrated core
moments converge jointly and the mixed block remains tight. -/
theorem johansen_restricted_intercept_primitive_law {Ω D : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace D] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν₀ : Measure D} [IsProbabilityMeasure ν₀] {m r s : ℕ} (hr : r ≤ m)
    {e : VectorSeries Ω m} {F : Filtration ℤ mΩ} (hM : StationaryErgodicMDS P e F)
    (W : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin s) ℝ)
    (B : Matrix (Fin (m-r)) (Fin m) ℝ)
    (V : Matrix (Fin (m-r)) (Fin (m-r)) ℝ) (H : Matrix (Fin m) (Fin m) ℝ)
    (hH : H.submatrix (johansenTrailingIndex hr 0) id = V*B)
    (C : Matrix (Fin s) (Fin s) ℝ)
    (seed : D → JohansenRawMomentBlocks s (m-r) m) (hSeed : AEMeasurable seed ν₀)
    (hC : ∀ᵐ z ∂ν₀, ((seed z).1.1.1.1,(seed z).1.1.2.1) = (C,0))
    (hRaw : WeakConvergesOuter (fun _ => P) (fun n ω =>
      let E : Matrix (Fin n) (Fin m) ℝ := fun t j => (e ((t.val:ℤ)+1) ω).ofLp j
      let X : Matrix (Fin n) (Fin (m-r)) ℝ := fun t j => (B *ᵥ (vectorPartialSum e t.val ω).ofLp) j
      johansenRawSampleMoments E (W n ω) X) (ν₀.map seed))
    (hMean : ∀ j, TendstoInMeasure P (fun (n : ℕ) ω => (n:ℝ)⁻¹*∑ t : Fin n,W n ω t j)
      atTop (fun _ => 0))
    (hSqMean : ∀ j, ADFBoundedInProb P (fun (n : ℕ) ω => (Real.sqrt (n:ℝ))⁻¹*∑ t : Fin n,W n ω t j))
    (u : Ω → Fin (m-r+1) → ℝ) (hu : ∀ j, AEMeasurable (fun ω => u ω j) P) :
    let e' (t : ℤ) (ω : Ω) := (Matrix.toEuclideanLin H).toContinuousLinearMap (e t ω)
    let Sigma := seriesLagCovariance P e' 0
    let g := johansenTrailingIndex hr 1
    let E' (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin m) ℝ := fun t j => (e' ((t.val:ℤ)+1) ω).ofLp j
    let X (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin (m-r)) ℝ :=
      fun t j => ((V*B) *ᵥ (vectorPartialSum e t.val ω).ofLp) j
    let Z (n : ℕ) : Matrix (Fin n) (Fin 1) ℝ := fun _ _ => Real.sqrt (n:ℝ)
    let X' (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin (m-r+1)) ℝ := fun t j =>
      ((Matrix.fromCols (X n ω) (Z n)).submatrix id finSumFinEquiv.symm) t j+u ω j
    (∀ i j, ADFBoundedInProb P (fun (n : ℕ) ω => ((n:ℝ)⁻¹ • ((X' n ω)ᵀ*W n ω)) i j)) ∧
    ∃ ν : Measure (UnitPath m), IsVectorBrownianPathLaw Sigma ν ∧
      ∃ (Q : UnitPath m → Matrix (Fin (m+1)) (Fin (m+1)) ℝ)
        (J : UnitPath m → Matrix (Fin (m+1)) (Fin m) ℝ),
        Continuous Q ∧ Measurable J ∧
        (∀ w ∈ measurableUnitPaths m,
          Q w = unitPathCrossMoment (johansenLimitRegressor .restrictedIntercept false w)
            (johansenLimitRegressor .restrictedIntercept false w)) ∧
        TendstoInMeasure ν (fun n w => unitForwardSum n (johansenLimitRegressor .restrictedIntercept false w) w) atTop J ∧
        WeakConvergesOuter (fun _ => P)
          (fun n ω => (johansenRawSampleMoments (E' n ω) (W n ω) (X' n ω)).1)
          (ν.map (fun w => (((C,(Q w).submatrix g g),((0 : Matrix (Fin s) (Fin m) ℝ),(J w).submatrix g id)),Sigma))) := by
  intro e' Sigma g E' X Z X'
  let d := m-r
  let E (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin m) ℝ := fun t j => (e ((t.val:ℤ)+1) ω).ofLp j
  let X₀ (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin d) ℝ := fun t j => (B *ᵥ (vectorPartialSum e t.val ω).ofLp) j
  let X₁ (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin (d+1)) ℝ :=
    (Matrix.fromCols (X n ω) (Z n)).submatrix id finSumFinEquiv.symm
  let x (n : ℕ) (ω : Ω) : JohansenRawMomentBlocks s d m := johansenRawSampleMoments (E n ω) (W n ω) (X₀ n ω)
  let _ : IsProbabilityMeasure (ν₀.map seed) :=
    (Measure.isProbabilityMeasure_map_iff hSeed).mpr inferInstance
  have hK := johansen_raw_mixed_block_bounded (ν:=ν₀.map seed) E W X₀ hRaw
  have hG₀ := johansen_raw_stationary_blocks_inMeasure x seed hSeed C (0 : Matrix (Fin s) (Fin m) ℝ) hC hRaw
  have hX (n : ℕ) (ω : Ω) : X₀ n ω*Vᵀ = X n ω := by
    funext i j
    change (∑ k, (B *ᵥ (vectorPartialSum e i.val ω).ofLp) k*V j k) =
      ((V*B) *ᵥ (vectorPartialSum e i.val ω).ofLp) j
    rw [← Matrix.mulVec_mulVec]
    exact sum_congr rfl fun k _ => mul_comm _ _
  have hAff (i : Fin 1) (j : Fin s) : ADFBoundedInProb P (fun (n : ℕ) ω => (Real.sqrt (n:ℝ))⁻¹*
      ∑ t : Fin n, ((1:ℝ)+0*((t.val:ℝ)/(n:ℝ)))*W n ω t j) := by
    simpa only [zero_mul,add_zero,one_mul] using hSqMean j
  have hK₁ (i : Fin (d+1)) (j : Fin s) : ADFBoundedInProb P (fun (n : ℕ) ω =>
      ((n:ℝ)⁻¹ • ((X₁ n ω)ᵀ*W n ω)) i j) := by
    simpa only [X₁,Z,hX,zero_mul,add_zero,mul_one] using
      johansen_affine_augmented_mixed_bounded W X₀ V (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 0) hK hAff i j
  have hMeanB (j : Fin s) := adf_boundedInProb_of_tendstoInMeasure (hMean j)
  refine ⟨johansen_fixed_shift_mixed_bounded W X₁ u hu hK₁ hMeanB,?_⟩
  have hM' : StationaryErgodicMDS P e' F := johansen_linear_stationary_mds hM H
  obtain ⟨ν,hB,Q,J,hQ,hJ,hQA,hJL,hLaw⟩ :=
    johansen_mds_joint_trailing_design_moments hr hM' .restrictedIntercept false
  let _ : IsProbabilityMeasure ν := hB.probability
  let T := (Matrix (Fin (d+1)) (Fin (d+1)) ℝ × Matrix (Fin (d+1)) (Fin m) ℝ) × Matrix (Fin m) (Fin m) ℝ
  let seedT (w : UnitPath m) : T := (((Q w).submatrix g g,(J w).submatrix g id),Sigma)
  let xGrid (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin (d+1)) ℝ := fun t j =>
    let path : UnitPath d := selectPathCoordinates (johansenTrailingIndex hr 0) (normalizedPartialSumPath e' n ω)
    Real.sqrt (n:ℝ)*johansenLimitRegressor .restrictedIntercept false path (unitTimeGrid n t.castSucc,j)
  let stat (n : ℕ) (ω : Ω) (Z : Matrix (Fin n) (Fin (d+1)) ℝ) : T :=
    let c := (n:ℝ)⁻¹
    ((c^2 • (Zᵀ*Z),c • (Zᵀ*E' n ω)),c • ((E' n ω)ᵀ*E' n ω))
  have hL : WeakConvergesOuter (fun _ => P) (fun n ω => stat n ω (xGrid n ω)) (ν.map seedT) := hLaw
  have hGJ : WeakConvergesOuter (fun _ => P) (fun n ω => stat n ω (X₁ n ω)) (ν.map seedT) := by
    intro test
    refine (hL test).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    apply congrArg (fun c : ℝ≥0∞ => c.toReal-‖test‖*(P Set.univ).toReal)
    apply outerExpectation_congr_ae
    exact ae_of_all P fun ω => congrArg
      (fun Z : Matrix (Fin n) (Fin (d+1)) ℝ => ENNReal.ofReal (test (stat n ω Z)+‖test‖))
      (johansen_restricted_intercept_walk_design hr hn H (V*B) hH e ω)
  have hE (n : ℕ) (ω : Ω) : E' n ω = E n ω*Hᵀ := by
    funext i j
    change (H *ᵥ (e ((i.val:ℤ)+1) ω).ofLp) j =
      ∑ k, (e ((i.val:ℤ)+1) ω).ofLp k*H j k
    change (∑ k, H j k*(e ((i.val:ℤ)+1) ω).ofLp k) = _
    exact sum_congr rfl fun k _ => mul_comm (H j k) ((e ((i.val:ℤ)+1) ω).ofLp k)
  let mapGF (z : Matrix (Fin s) (Fin s) ℝ × Matrix (Fin s) (Fin m) ℝ) :=
    (z.1,z.2*Hᵀ)
  have hMapGF : Continuous mapGF :=
    continuous_fst.prodMk (continuous_snd.matrix_mul continuous_const)
  have hGF : TendstoInMeasure P (fun n ω => ((x n ω).1.1.1.1,(n:ℝ)⁻¹ • ((W n ω)ᵀ*E' n ω)))
      atTop (fun _ => (C,(0 : Matrix (Fin s) (Fin m) ℝ))) := by
    simpa only [mapGF,hE,x,johansenRawSampleMoments,Matrix.zero_mul,Matrix.smul_mul,Matrix.mul_assoc] using
      tendstoInMeasure_comp_continuousAt_const (h:=mapGF) hMapGF.continuousAt hG₀
  let Q' (w : UnitPath m) := (Q w).submatrix g g
  let J' (w : UnitPath m) := (J w).submatrix g id
  have hQ' : Measurable Q' := Measurable.of_eval fun i => Measurable.of_eval fun j => by
    change Measurable (fun w => Q w (g i) (g j))
    exact ((measurable_pi_apply (g j)).comp (measurable_pi_apply (g i))).comp hQ.measurable
  have hJ' : Measurable J' := Measurable.of_eval fun i => Measurable.of_eval fun j => by
    change Measurable (fun w => J w (g i) j)
    exact ((measurable_pi_apply j).comp (measurable_pi_apply (g i))).comp hJ
  let a (n : ℕ) (ω : Ω) := (johansenRawSampleMoments (E' n ω) (W n ω) (X₁ n ω)).1
  have hA := johansen_join_stationary_and_integrated_core a C (0 : Matrix (Fin s) (Fin m) ℝ)
    Q' J' Sigma hQ'.aemeasurable hJ'.aemeasurable hGJ hGF
  let seed' (w : UnitPath m) : JohansenMomentBlocks s (d+1) m := (((C,Q' w),(0,J' w)),Sigma)
  have hSeed' : Measurable seed' :=
    ((measurable_const.prodMk hQ').prodMk (measurable_const.prodMk hJ')).prodMk measurable_const
  let _ : IsProbabilityMeasure (ν.map seed') :=
    (Measure.isProbabilityMeasure_map_iff hSeed'.aemeasurable).mpr inferInstance
  obtain ⟨ρ,hρ,hFCLT⟩ := theorem_16_1 e F hM
  let _ : IsProbabilityMeasure ρ := hρ.probability
  have hQX := johansen_restricted_intercept_gram_mean_negligible e hFCLT (V*B)
  have hE0 := johansen_innovation_sample_mean_zero hM'
  exact ⟨ν,hB,Q,J,hQ,hJ,hQA,hJL,johansen_add_initial_level_core (ν:=ν.map seed')
    E' W X₁ u hu hQX hE0 hA⟩

end Hansen_METRICS.Ch16
