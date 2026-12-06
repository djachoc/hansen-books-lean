import Hansen_METRICS.Ch07.ConsistencyAndCLT
import Hansen_METRICS.Ch16.JohansenBrownianGram
import Hansen_METRICS.Ch16.JohansenLinearInnovations
import Hansen_METRICS.Ch16.VARInnovationLinear
import Hansen_METRICS.Ch16.JohansenSampleBlocks
import Hansen_METRICS.Ch16.JohansenTraceApproximation
import Hansen_METRICS.Ch16.JohansenRandomWalkMoments
import Hansen_METRICS.Ch16.OuterContinuousReadout
import Hansen_METRICS.Ch16.VARBlockReadout

/-! Rank-zero Johansen log trace for a pure vector random walk. -/

noncomputable section

open Matrix Finset Filter MeasureTheory ProbabilityTheory Set
open AsymptoticStatistics
open scoped Topology ENNReal Matrix Matrix.Norms.L2Operator MatrixOrder

namespace Hansen_METRICS.Ch16

abbrev RankZeroSquare (m : ℕ) := Matrix (Fin m) (Fin m) ℝ
private abbrev RankZeroMoments (m : ℕ) :=
  RankZeroSquare m × RankZeroSquare m × RankZeroSquare m

private def johansenRankZeroReadout {m : ℕ} (M : RankZeroMoments m) : ℝ :=
  (M.1⁻¹*M.2.2*M.2.1⁻¹*M.2.2ᵀ).trace

private theorem johansen_rank_zero_readout_measurable {m : ℕ} :
    Measurable (johansenRankZeroReadout (m := m)) := by
  have hI := Hansen_METRICS.Ch14.measurable_matrix_total_inverse (k := m)
  have hA : Measurable (fun z : RankZeroMoments m => z.1⁻¹) := hI.comp measurable_fst
  have hB : Measurable (fun z : RankZeroMoments m => z.2.1⁻¹) := hI.comp measurable_snd.fst
  have hC : Measurable (fun z : RankZeroMoments m => z.2.2) := measurable_snd.snd
  have hD : Measurable (fun z : RankZeroMoments m => z.2.2ᵀ) :=
    (continuous_id.matrix_transpose).measurable.comp hC
  have hMul : Continuous (fun z : RankZeroSquare m × RankZeroSquare m => z.1*z.2) :=
    continuous_fst.matrix_mul continuous_snd
  have hM {f g : RankZeroMoments m → RankZeroSquare m}
      (hf : Measurable f) (hg : Measurable g) : Measurable (fun z => f z * g z) :=
    hMul.measurable.comp (hf.prodMk hg)
  have hTrace : Continuous (fun A : RankZeroSquare m => A.trace) := by
    exact continuous_finsetSum _ fun j _ => (continuous_apply j).comp (continuous_apply j)
  exact hTrace.measurable.comp (hM (hM (hM hA hC) hB) hD)

private theorem johansen_rank_zero_readout_continuousAt {m : ℕ} {M : RankZeroMoments m}
    (hG : IsUnit M.1) (hS : IsUnit M.2.1) :
    ContinuousAt (johansenRankZeroReadout (m := m)) M := by
  have hi (A : RankZeroSquare m) (hA : IsUnit A) : ContinuousAt Inv.inv A :=
    continuousAt_matrix_inv A (by
      rw [show Ring.inverse = (Inv.inv : ℝ → ℝ) from funext Ring.inverse_eq_inv]
      exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det A).mp hA).ne_zero)
  have hA : ContinuousAt (fun z : RankZeroMoments m => z.1⁻¹) M :=
    ContinuousAt.comp' (f := fun z : RankZeroMoments m => z.1) (hi M.1 hG)
      continuous_fst.continuousAt
  have hB : ContinuousAt (fun z : RankZeroMoments m => z.2.1⁻¹) M :=
    ContinuousAt.comp' (f := fun z : RankZeroMoments m => z.2.1) (hi M.2.1 hS)
      continuous_snd.fst.continuousAt
  have hC : Continuous (fun z : RankZeroMoments m => z.2.2) := continuous_snd.snd
  have hD := hC.matrix_transpose.continuousAt (x := M)
  have hMul : Continuous (fun z : RankZeroSquare m × RankZeroSquare m => z.1*z.2) :=
    continuous_fst.matrix_mul continuous_snd
  have hM {f g : RankZeroMoments m → RankZeroSquare m}
      (hf : ContinuousAt f M) (hg : ContinuousAt g M) : ContinuousAt (fun z => f z * g z) M :=
    hMul.continuousAt.comp (hf.prodMk hg)
  have hTrace : Continuous (fun A : RankZeroSquare m => A.trace) := by
    exact continuous_finsetSum _ fun j _ => (continuous_apply j).comp (continuous_apply j)
  exact hTrace.continuousAt.comp (hM (hM (hM hA hC.continuousAt) hB) hD)

def johansenRankZeroPencil {m : ℕ} (n : ℕ)
    (Y : ℤ → EuclideanSpace ℝ (Fin m)) : RankZeroSquare m × RankZeroSquare m :=
  johansenSamplePencil n 0 .none Y

private theorem johansen_rank_zero_pencil {m : ℕ} (n : ℕ)
    (Y e : ℤ → EuclideanSpace ℝ (Fin m))
    (hRec : ∀ t : ℤ, Y (t+1) = Y t + e (t+1)) :
    let X : Matrix (Fin n) (Fin m) ℝ := fun i j => (Y (i.val:ℤ)).ofLp j
    let E : Matrix (Fin n) (Fin m) ℝ := fun i j => (e ((i.val:ℤ)+1)).ofLp j
    johansenRankZeroPencil n Y = (Xᵀ*E*(Eᵀ*E)⁻¹*Eᵀ*X,Xᵀ*X) := by
  intro X E
  rw [johansenRankZeroPencil, johansenSamplePencil_blocks]
  have hZ : johansenShortDesign n 0 .none Y = 0 := by
    ext i j
    cases j with
    | inl j => exact Fin.elim0 j.1
    | inr j => exact Fin.elim0 j
  have hX : johansenLongDesign n 0 .none Y = X := by
    ext i j
    have hj : j.val < m := j.isLt
    simp [johansenLongDesign,JohansenDeterministic.longColumns,hj,X]
    rfl
  have hE : johansenResponse n 0 Y = E := by
    ext i j
    simp only [johansenResponse, Nat.cast_zero, add_zero, add_sub_cancel_right, E, hRec,
      add_sub_cancel_left]
  simp only [hZ,johansenResidualizer,Matrix.zero_mul,sub_zero,Matrix.one_mul,hX,hE]
  let X' : Matrix (Fin n) (Fin m) ℝ := (1 : Matrix (Fin n) (Fin n) ℝ) * X
  have hXX : X' = X := Matrix.one_mul X
  let pair (D : Matrix (Fin n) (Fin m) ℝ) : RankZeroSquare m × RankZeroSquare m :=
    (Dᵀ*E*(Eᵀ*E)⁻¹*Eᵀ*D,Dᵀ*D)
  have heq : pair X' = pair X := congrArg pair hXX
  exact heq

private theorem johansen_generalized_root_trace {m : ℕ} (Q G V : RankZeroSquare m)
    (lam : Fin m → ℝ) (hV : Vᵀ*G*V = 1) (hEig : Q*V = G*V*diagonal lam) :
    (G⁻¹*Q).trace = ∑ j, lam j := by
  have hU : IsUnit (Vᵀ*G*V) := hV ▸ isUnit_one
  have hVdet := (Matrix.isUnit_iff_isUnit_det V).mp (isUnit_of_mul_isUnit_right hU)
  have hGdet := (Matrix.isUnit_iff_isUnit_det G).mp
    (isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hU))
  have hEq : G⁻¹*Q = V*diagonal lam*V⁻¹ := calc
    _ = (G⁻¹*Q)*(V*V⁻¹) := by rw [Matrix.mul_nonsing_inv _ hVdet,Matrix.mul_one]
    _ = G⁻¹*(Q*V)*V⁻¹ := by simp only [Matrix.mul_assoc]
    _ = (G⁻¹*G)*V*diagonal lam*V⁻¹ := by rw [hEig]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [Matrix.nonsing_inv_mul _ hGdet,Matrix.one_mul]
  rw [hEq,Matrix.trace_mul_comm,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hVdet,
    Matrix.one_mul,Matrix.trace_diagonal]

set_option maxHeartbeats 900000 in
private theorem johansen_rank_zero_sample_trace {Ω : Type*} {m : ℕ} (n : ℕ) (hn : 0 < n)
    (Y e : VectorSeries Ω m) (ω : Ω)
    (hRec : ∀ t : ℤ, Y (t+1) ω = Y t ω + e (t+1) ω)
    (V : RankZeroSquare m) (lam : Fin m → ℝ)
    (hV : Vᵀ*(johansenRankZeroPencil n (fun t => Y t ω)).2*V = 1)
    (hEig : (johansenRankZeroPencil n (fun t => Y t ω)).1*V =
      (johansenRankZeroPencil n (fun t => Y t ω)).2*V*diagonal lam) :
    johansenRankZeroReadout (johansenRandomWalkMoments Y e n ω) = (n:ℝ) * ∑ j, lam j := by
  let X : Matrix (Fin n) (Fin m) ℝ := fun i j => (Y (i.val:ℤ) ω).ofLp j
  let E : Matrix (Fin n) (Fin m) ℝ := fun i j => (e ((i.val:ℤ)+1) ω).ofLp j
  let Q := Xᵀ*E*(Eᵀ*E)⁻¹*Eᵀ*X
  let G := Xᵀ*X
  let a := (n:ℝ)⁻¹
  have hP : johansenRankZeroPencil n (fun t => Y t ω) = (Q,G) :=
    johansen_rank_zero_pencil (m := m) n (fun t => Y t ω) (fun t => e t ω) hRec
  have hM : johansenRandomWalkMoments Y e n ω =
      (a^2 • G, a • (Eᵀ*E), a • (Xᵀ*E)) := rfl
  have hn₀ : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have ha : a ≠ 0 := inv_ne_zero hn₀
  have hs : a * (a⁻¹ * (a * (a^2)⁻¹)) = (n:ℝ) := by
    dsimp only [a]
    field_simp
  have heq : (a^2 • G)⁻¹ * (a • (Xᵀ*E)) * (a • (Eᵀ*E))⁻¹ * (a • (Xᵀ*E))ᵀ =
      (n:ℝ) • (G⁻¹*Q) := by
    rw [Hansen_METRICS.Ch07.matrix_smul_inv (pow_ne_zero _ ha),
      Hansen_METRICS.Ch07.matrix_smul_inv ha]
    simp only [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, Q, hs]
  rw [hP] at hV hEig
  rw [hM,johansenRankZeroReadout,heq,Matrix.trace_smul,smul_eq_mul,
    johansen_generalized_root_trace Q G V lam hV hEig]

set_option maxHeartbeats 1200000 in
/-- ECON Theorem 16.22. With rank zero, no lags and no deterministic terms,
the log trace of a standardized vector random walk has the Brownian trace
limit with an unrestricted initial level. -/
theorem johansen_rank_zero_random_walk_limit {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} (Y e : VectorSeries Ω m)
    {F : Filtration ℤ mΩ} (hM : StationaryErgodicMDS P e F)
    (hCov : seriesLagCovariance P e 0 = 1) (hY : ∀ t, Measurable (Y t))
    (hRec : ∀ t : ℤ, ∀ᵐ ω ∂P, Y (t+1) ω = Y t ω + e (t+1) ω)
    (lam : ℕ → Ω → Fin m → ℝ)
    (hFit : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, Antitone (lam n ω) ∧
      ∃ V : RankZeroSquare m,
        let Q := johansenRankZeroPencil n (fun t => Y t ω)
        Vᵀ*Q.2*V = 1 ∧ Q.1*V = Q.2*V*diagonal (lam n ω)) :
    ∃ ν : Measure (UnitPath m), IsVectorBrownianPathLaw 1 ν ∧
      ∃ J : UnitPath m → RankZeroSquare m, Measurable J ∧
        TendstoInMeasure ν (fun n w => unitForwardSum n w w) atTop J ∧
        WeakConvergesOuter (fun _ => P)
          (fun (n : ℕ) ω => -(n:ℝ) * ∑ j, Real.log (1 - lam n ω j))
          (ν.map (fun w => ((J w)ᵀ * (unitPathCrossMoment w w)⁻¹ * J w).trace)) := by
  obtain ⟨ν,hLaw,J,hJ,hIntegral,hLimits⟩ := johansen_random_walk_moments_limit Y e hM hY hRec
  rw [hCov] at hLaw hLimits
  let _ : IsProbabilityMeasure ν := hLaw.probability
  let g (w : UnitPath m) : RankZeroMoments m := (unitPathCrossMoment w w,1,J w)
  have hGrid (n : ℕ) : Continuous (vectorVARLeftGridGram (m := m) n) := by
    apply continuous_matrix
    intro i j
    apply continuous_const.mul
    exact continuous_finsetSum _ fun t _ =>
      ((lp.evalCLM ℝ (fun _ : UnitTime × Fin m => ℝ) ∞ (unitTimeGrid n t.castSucc,i)).continuous).mul
        ((lp.evalCLM ℝ (fun _ : UnitTime × Fin m => ℝ) ∞ (unitTimeGrid n t.castSucc,j)).continuous)
  have hGram : AEMeasurable (fun w : UnitPath m => unitPathCrossMoment w w) ν :=
    (aestronglyMeasurable_of_tendsto_ae _ (fun n => (hGrid n).measurable.aestronglyMeasurable)
      (hLaw.continuous_paths.mono fun _ hw =>
        vectorVAR_left_grid_gram_tendsto (k := id) tendsto_id tendsto_const_nhds hw)).aemeasurable
  have hg : AEMeasurable g ν := hGram.prodMk (aemeasurable_const.prodMk hJ.aemeasurable)
  let _ : IsProbabilityMeasure (ν.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg).mpr inferInstance
  have hGpos' := johansen_brownian_gram_posDef hLaw (Matrix.PosDef.one (n := Fin m)) .none false
  have hGpos : ∀ᵐ w ∂ν, (unitPathCrossMoment w w).PosDef := by
    filter_upwards [hGpos'] with w hw
    have he : johansenLimitRegressor .none false w = w := by
      apply lp.ext
      funext x
      rcases x with ⟨t,j⟩
      simp [johansenLimitRegressor,JohansenDeterministic.longColumns]
    rwa [he] at hw
  have hGdet : ∀ᵐ z ∂ν.map g, z.1.det ≠ 0 ∧ z.2.1.det ≠ 0 := by
    have hm₁ : Measurable (fun z : RankZeroMoments m => z.1.det) := continuous_fst.matrix_det.measurable
    have hm₂ : Measurable (fun z : RankZeroMoments m => z.2.1.det) := continuous_snd.fst.matrix_det.measurable
    apply (ae_map_iff hg ((measurableSet_eq_fun hm₁ measurable_const).compl.inter
      (measurableSet_eq_fun hm₂ measurable_const).compl)).2
    filter_upwards [hGpos] with w hw
    exact ⟨((Matrix.isUnit_iff_isUnit_det _).mp hw.isUnit).ne_zero,by simp [g]⟩
  have hC : ∀ᵐ z ∂ν.map g, ContinuousAt johansenRankZeroReadout z := by
    filter_upwards [hGdet] with z hz
    exact johansen_rank_zero_readout_continuousAt
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hz.1))
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hz.2))
  have hMe : ∀ n, Measurable (johansenRandomWalkMoments Y e n) := by
    intro n
    refine Measurable.prodMk ?_ ((measurable_cointegratingContemporaryProduct hM.measurable n).prodMk ?_)
    · refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
      exact (Finset.measurable_fun_sum _ fun (t : Fin n) _ =>
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp (hY _)).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp (hY _))).const_mul _
    · refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
      exact (Finset.measurable_fun_sum _ fun (t : Fin n) _ =>
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp (hY _)).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp (hM.measurable _))).const_mul _
  have hTrace : WeakConvergesOuter (fun _ => P)
      (fun n => johansenRankZeroReadout ∘ johansenRandomWalkMoments Y e n)
      ((ν.map g).map johansenRankZeroReadout) :=
    outer_weakConverges_ae_continuous_readout hLimits johansen_rank_zero_readout_measurable
      (fun n => johansen_rank_zero_readout_measurable.comp (hMe n)) hC
  have hScale : ∀ᶠ n in atTop, ∀ᵐ ω ∂P,
      johansenRankZeroReadout (johansenRandomWalkMoments Y e n ω) = (n:ℝ) * ∑ j, lam n ω j := by
    filter_upwards [hFit,eventually_gt_atTop 0] with n hn hn'
    filter_upwards [hn,ae_all_iff.mpr hRec] with ω hω hr
    obtain ⟨V,hV,hEig⟩ := hω.2
    exact johansen_rank_zero_sample_trace n hn' Y e ω hr V (lam n ω) hV hEig
  have hScaled : WeakConvergesOuter (fun _ => P)
      (fun n ω => (n:ℝ) * ∑ j, lam n ω j) ((ν.map g).map johansenRankZeroReadout) := by
    intro test
    refine (hTrace test).congr' ?_
    filter_upwards [hScale] with n hn
    have he := hn.mono fun ω hw => congrArg (fun x : ℝ => ENNReal.ofReal (test x + ‖test‖)) hw
    exact congrArg (fun c : ℝ≥0∞ => c.toReal - ‖test‖ * (P univ).toReal)
      (outerExpectation_congr_ae he)
  have hNonneg : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, ∀ j ∈ (univ : Finset (Fin m)), 0 ≤ lam n ω j := by
    filter_upwards [hFit] with n hn
    filter_upwards [hn] with ω hω
    obtain ⟨V,hV,hEig⟩ := hω.2
    have hb := (johansen_sample_deterministic_root_zero n 0 .none (fun t => Y t ω)
      (lam n ω) hω.1 V hV hEig).1
    exact fun j _ => (hb j).1
  let _ : IsProbabilityMeasure ((ν.map g).map johansenRankZeroReadout) :=
    (Measure.isProbabilityMeasure_map_iff johansen_rank_zero_readout_measurable.aemeasurable).2 inferInstance
  have hLog := johansen_log_trace_outer_limit univ lam hNonneg hScaled
  rw [AEMeasurable.map_map_of_aemeasurable johansen_rank_zero_readout_measurable.aemeasurable hg] at hLog
  have hCyclic : johansenRankZeroReadout ∘ g =
      fun w => ((J w)ᵀ * (unitPathCrossMoment w w)⁻¹ * J w).trace := by
    funext w
    change ((unitPathCrossMoment w w)⁻¹*J w*(1 : RankZeroSquare m)⁻¹*(J w)ᵀ).trace = _
    rw [inv_one, Matrix.mul_one, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [hCyclic] at hLog
  exact ⟨ν,hLaw,J,hJ,hIntegral,hLog⟩

set_option maxHeartbeats 1200000 in
/-- ECON Theorem 16.22. With rank zero, no short-run lags and no deterministic
terms, the Johansen log trace has the standard Brownian limit for every
positive definite innovation covariance and every measurable initial level. -/
theorem johansen_rank_zero_random_walk_posDef_limit {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} (Y e : VectorSeries Ω m)
    {F : Filtration ℤ mΩ} (hM : StationaryErgodicMDS P e F)
    (hCov : (seriesLagCovariance P e 0).PosDef) (hY : ∀ t, Measurable (Y t))
    (hRec : ∀ t : ℤ, ∀ᵐ ω ∂P, Y (t+1) ω = Y t ω + e (t+1) ω)
    (lam : ℕ → Ω → Fin m → ℝ)
    (hFit : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, Antitone (lam n ω) ∧
      ∃ V : RankZeroSquare m,
        let Q : RankZeroSquare m × RankZeroSquare m := johansenSamplePencil n 0 .none (fun t => Y t ω)
        Vᵀ*Q.2*V = 1 ∧ Q.1*V = Q.2*V*diagonal (lam n ω)) :
    ∃ ν : Measure (UnitPath m), IsVectorBrownianPathLaw 1 ν ∧
      ∃ J : UnitPath m → RankZeroSquare m, Measurable J ∧
        TendstoInMeasure ν (fun n w => unitForwardSum n w w) atTop J ∧
        WeakConvergesOuter (fun _ => P)
          (fun (n : ℕ) ω => -(n:ℝ) * ∑ j, Real.log (1 - lam n ω j))
          (ν.map (fun w => ((J w)ᵀ * (unitPathCrossMoment w w)⁻¹ * J w).trace)) := by
  let S := CFC.sqrt (seriesLagCovariance P e 0)
  let A := S⁻¹
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let u : VectorSeries Ω m := fun t ω => L (e t ω)
  let X : VectorSeries Ω m := fun t ω => L (Y t ω)
  obtain ⟨hS,_,_,hAW⟩ := vectorVAR_covariance_whiten hCov
  have hA : IsUnit A := Matrix.isUnit_nonsing_inv_iff.mpr hS
  have hAT : IsUnit Aᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hA
  have hM' : StationaryErgodicMDS P u F := johansen_linear_stationary_mds hM A
  have hCov' : seriesLagCovariance P u 0 = 1 := by
    change seriesLagCovariance P (fun t ω => (Matrix.toEuclideanLin A).toContinuousLinearMap (e t ω)) 0 = 1
    rw [johansen_linear_lag_zero_covariance hM A]
    exact hAW
  have hMe (t : ℤ) : Measurable (X t) := L.continuous.measurable.comp (hY t)
  have hRec' (t : ℤ) : ∀ᵐ ω ∂P, X (t+1) ω = X t ω + u (t+1) ω := by
    filter_upwards [hRec t] with ω hw
    change L (Y (t+1) ω) = L (Y t ω) + L (e (t+1) ω)
    rw [hw,map_add]
  apply johansen_rank_zero_random_walk_limit X u hM' hCov' hMe hRec' lam
  filter_upwards [hFit] with n hn
  filter_upwards [hn,ae_all_iff.mpr hRec,ae_all_iff.mpr hRec'] with ω hω hr hr'
  obtain ⟨V,hV,hQ⟩ := hω.2
  let Q := johansenRankZeroPencil n (fun t => Y t ω)
  let Q' := johansenRankZeroPencil n (fun t => X t ω)
  let Y₀ : Matrix (Fin n) (Fin m) ℝ := fun i j => (e ((i.val:ℤ)+1) ω).ofLp j
  let Y₁ : Matrix (Fin n) (Fin m) ℝ := fun i j => (Y (i.val:ℤ) ω).ofLp j
  have hRow (v : ℤ → EuclideanSpace ℝ (Fin m)) (t : Fin n → ℤ) :
      Matrix.of (fun (i : Fin n) (j : Fin m) => (L (v (t i))).ofLp j) =
        Matrix.of (fun (i : Fin n) (j : Fin m) => (v (t i)).ofLp j) * Aᵀ := by
    ext i j
    simp only [L,Matrix.of_apply,Matrix.ofLp_toEuclideanCLM,Matrix.mulVec,dotProduct,Matrix.mul_apply,Matrix.transpose_apply]
    apply sum_congr rfl
    intro k _
    exact mul_comm _ _
  let D₀ : Matrix (Fin n) (Fin m) ℝ := fun i j => (u ((i.val:ℤ)+1) ω).ofLp j
  let D₁ : Matrix (Fin n) (Fin m) ℝ := fun i j => (X (i.val:ℤ) ω).ofLp j
  have heq : Q' = ((Aᵀ)ᵀ*Q.1*Aᵀ,(Aᵀ)ᵀ*Q.2*Aᵀ) := by
    have hPQ : Q = (Y₁ᵀ*Y₀*(Y₀ᵀ*Y₀)⁻¹*Y₀ᵀ*Y₁,Y₁ᵀ*Y₁) :=
      johansen_rank_zero_pencil n (fun t => Y t ω) (fun t => e t ω) hr
    have hPQ' : Q' = (D₁ᵀ*D₀*(D₀ᵀ*D₀)⁻¹*D₀ᵀ*D₁,D₁ᵀ*D₁) :=
      johansen_rank_zero_pencil n (fun t => X t ω) (fun t => u t ω) hr'
    have hD₀ : D₀ = Y₀ * Aᵀ := hRow (fun t => e t ω) (fun i => (i.val:ℤ)+1)
    have hD₁ : D₁ = Y₁ * Aᵀ := hRow (fun t => Y t ω) (fun i => i.val)
    rw [hPQ',hPQ,hD₀,hD₁]
    exact johansen_pencil_congr_sample Y₀ Y₁ Aᵀ Aᵀ hAT
  have hOut := johansen_pencil_congr_fit Q.1 Q.2 Aᵀ V (lam n ω) hAT hV hQ
  refine ⟨hω.1,(Aᵀ)⁻¹*V,?_⟩
  let W := (Aᵀ)⁻¹*V
  change Wᵀ*Q'.2*W = 1 ∧ Q'.1*W = Q'.2*W*diagonal (lam n ω)
  rw [heq]
  exact hOut


/-- ECON Theorem 16.22. The rank-zero, lag-free, no-deterministic case with
the square-integrable level and innovation representatives used in the VECM. -/
theorem johansen_rank_zero_l2_random_walk_limit {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} (Y e : VectorSeries Ω m)
    (Y₂ E : ℤ → TimeSeriesL2 P m) (hY₂ : ∀ t, Y₂ t =ᵐ[P] Y t) (hE : ∀ t, E t =ᵐ[P] e t)
    {F : Filtration ℤ mΩ} (hM : StationaryErgodicMDS P e F)
    (hCov : (seriesLagCovariance P e 0).PosDef)
    (hRec : ∀ t : ℤ, Y₂ (t+1) - Y₂ t = E (t+1))
    (lam : ℕ → Ω → Fin m → ℝ)
    (hFit : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, Antitone (lam n ω) ∧
      ∃ V : RankZeroSquare m,
        let Q : RankZeroSquare m × RankZeroSquare m := johansenSamplePencil n 0 .none (fun t => Y t ω)
        Vᵀ*Q.2*V = 1 ∧ Q.1*V = Q.2*V*diagonal (lam n ω)) :
    ∃ ν : Measure (UnitPath m), IsVectorBrownianPathLaw 1 ν ∧
      ∃ J : UnitPath m → RankZeroSquare m, AEMeasurable J ν ∧
        TendstoInMeasure ν (fun n w => unitForwardSum n w w) atTop J ∧
        WeakConvergesOuter (fun _ => P)
          (fun (n : ℕ) ω => -(n:ℝ) * ∑ j, Real.log (1 - lam n ω j))
          (ν.map (fun w => ((J w)ᵀ * (unitPathCrossMoment w w)⁻¹ * J w).trace)) := by
  have hYae (t : ℤ) : AEStronglyMeasurable (Y t) P :=
    (Lp.aestronglyMeasurable (Y₂ t)).congr (hY₂ t)
  let X (t : ℤ) := (hYae t).mk (Y t)
  have hXm (t : ℤ) : Measurable (X t) := (hYae t).stronglyMeasurable_mk.measurable
  have hX (t : ℤ) : Y t =ᵐ[P] X t := (hYae t).ae_eq_mk
  have hRec' (t : ℤ) : ∀ᵐ ω ∂P, X (t+1) ω = X t ω + e (t+1) ω := by
    filter_upwards [Lp.coeFn_sub (Y₂ (t+1)) (Y₂ t),hY₂ (t+1),hY₂ t,hE (t+1),
      hX (t+1),hX t] with ω hsub hy₁ hy₀ he hx₁ hx₀
    have hs : Y₂ (t+1) ω - Y₂ t ω = E (t+1) ω := by
      simpa only [hRec t,Pi.sub_apply] using hsub.symm
    rw [hy₁,hy₀,he,hx₁,hx₀] at hs
    exact sub_eq_iff_eq_add'.mp hs
  have hFit' : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, Antitone (lam n ω) ∧
      ∃ V : RankZeroSquare m,
        let Q : RankZeroSquare m × RankZeroSquare m := johansenSamplePencil n 0 .none (fun t => X t ω)
        Vᵀ*Q.2*V = 1 ∧ Q.1*V = Q.2*V*diagonal (lam n ω) := by
    filter_upwards [hFit] with n hn
    filter_upwards [hn,ae_all_iff.mpr hX] with ω hw hω
    have he : (fun t => X t ω) = fun t => Y t ω := funext fun t => (hω t).symm
    rwa [he]
  obtain ⟨ν,hν,J,hJ,hForward,hLim⟩ :=
    johansen_rank_zero_random_walk_posDef_limit X e hM hCov hXm hRec' lam hFit'
  exact ⟨ν,hν,J,hJ.aemeasurable,hForward,hLim⟩

end Hansen_METRICS.Ch16
