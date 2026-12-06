import Hansen_METRICS.Ch16.CointegratingVaryingReadout
import Hansen_METRICS.Ch16.ForwardGridTimeWeights
import Hansen_METRICS.Ch16.JohansenInnovationMoments
import Hansen_METRICS.Ch16.VARGridMoments

/-! Sample level and innovation moments for a pure vector random walk. -/

noncomputable section

open Matrix Finset Filter MeasureTheory ProbabilityTheory Set
open AsymptoticStatistics
open scoped Topology ENNReal Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

abbrev JohansenSquare (m : ℕ) := Matrix (Fin m) (Fin m) ℝ
private abbrev JohansenMomentSeed (m : ℕ) :=
  ((UnitPath m × JohansenSquare m) × JohansenSquare m) × EuclideanSpace ℝ (Fin m)

private def johansenAddInitial {m : ℕ} (w : UnitPath m) (c : EuclideanSpace ℝ (Fin m)) :
    UnitPath m :=
  removeAffinePath w (-c.ofLp) 0

private theorem continuous_johansenAddInitial {m : ℕ} :
    Continuous (fun z : UnitPath m × EuclideanSpace ℝ (Fin m) => johansenAddInitial z.1 z.2) :=
  continuous_cointegrating_removeAffine.comp (continuous_fst.prodMk
    (((PiLp.continuous_ofLp 2 _).comp continuous_snd).neg.prodMk continuous_const))

private theorem johansen_add_initial_apply {m : ℕ} (w : UnitPath m)
    (c : EuclideanSpace ℝ (Fin m)) (t : UnitTime) (j : Fin m) :
    johansenAddInitial w c (t,j) = w (t,j) + c.ofLp j := by
  change w (t,j) - (-c.ofLp) j - (t:ℝ) * (0 : Fin m → ℝ) j = _
  simp only [Pi.neg_apply, Pi.zero_apply, mul_zero, sub_zero, sub_neg_eq_add]

private def johansenPathEndpoints {m : ℕ} (w : UnitPath m) : Fin m → ℝ :=
  fun j => w (⟨1,by simp [UnitTime]⟩,j) - w (⟨0,by simp [UnitTime]⟩,j)

private theorem continuous_johansenPathEndpoints {m : ℕ} :
    Continuous (johansenPathEndpoints (m := m)) := by
  apply continuous_pi
  intro j
  exact ((lp.evalCLM ℝ (fun _ : UnitTime × Fin m => ℝ) ∞ (⟨1,by simp [UnitTime]⟩,j)).continuous).sub
    ((lp.evalCLM ℝ (fun _ : UnitTime × Fin m => ℝ) ∞ (⟨0,by simp [UnitTime]⟩,j)).continuous)

private theorem johansen_added_initial_score {m : ℕ} (n : ℕ) (hn : 0 < n) (w : UnitPath m)
    (c : EuclideanSpace ℝ (Fin m)) :
    unitForwardSum n (johansenAddInitial w c) w =
      unitForwardSum n w w + Matrix.vecMulVec c.ofLp (johansenPathEndpoints w) := by
  ext i j
  simp only [unitForwardSum, Matrix.add_apply, Matrix.vecMulVec_apply, johansen_add_initial_apply,
    add_mul, sum_add_distrib, ← mul_sum]
  rw [forward_grid_constant_summation w hn j]
  rfl

private def johansenRandomWalkReadout {m : ℕ} (n : ℕ) (z : JohansenMomentSeed m) :
    JohansenSquare m × JohansenSquare m × JohansenSquare m :=
  (vectorVARLeftGridGram n (johansenAddInitial z.1.1.1 z.2),z.1.1.2,
    z.1.2 + Matrix.vecMulVec z.2.ofLp (johansenPathEndpoints z.1.1.1))

private def johansenRandomWalkLimitReadout {m : ℕ} (z : JohansenMomentSeed m) :
    JohansenSquare m × JohansenSquare m × JohansenSquare m :=
  (unitPathCrossMoment z.1.1.1 z.1.1.1,z.1.1.2,z.1.2)

private theorem continuous_johansen_left_grid_gram {m : ℕ} (n : ℕ) :
    Continuous (vectorVARLeftGridGram (m := m) n) := by
  apply continuous_matrix
  intro i j
  apply continuous_const.mul
  exact continuous_finsetSum _ fun t _ =>
    ((lp.evalCLM ℝ (fun _ : UnitTime × Fin m => ℝ) ∞ (unitTimeGrid n t.castSucc,i)).continuous).mul
      ((lp.evalCLM ℝ (fun _ : UnitTime × Fin m => ℝ) ∞ (unitTimeGrid n t.castSucc,j)).continuous)

private theorem continuous_johansen_initial_score {m : ℕ} :
    Continuous (fun z : JohansenMomentSeed m =>
      Matrix.vecMulVec z.2.ofLp (johansenPathEndpoints z.1.1.1)) := by
  apply continuous_matrix
  intro i j
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_snd).mul
    ((continuous_apply j).comp (continuous_johansenPathEndpoints.comp continuous_fst.fst.fst))

private theorem continuous_johansen_random_walk_readout {m : ℕ} (n : ℕ) :
    Continuous (johansenRandomWalkReadout (m := m) n) :=
  ((continuous_johansen_left_grid_gram n).comp
    (continuous_johansenAddInitial.comp (continuous_fst.fst.fst.prodMk continuous_snd))).prodMk
    (continuous_fst.fst.snd.prodMk (continuous_fst.snd.add continuous_johansen_initial_score))

private theorem johansen_random_walk_varying_readout {m : ℕ} (z : JohansenMomentSeed m)
    (hz : z.2 = 0) (hPath : ∀ i, Continuous (fun t : UnitTime => z.1.1.1 (t,i)))
    (k : ℕ → ℕ) (q : ℕ → JohansenMomentSeed m) (hk : Tendsto k atTop atTop)
    (hq : Tendsto q atTop (𝓝 z)) :
    Tendsto (fun n => johansenRandomWalkReadout (k n) (q n)) atTop
      (𝓝 (johansenRandomWalkLimitReadout z)) := by
  have hZero : johansenAddInitial z.1.1.1 z.2 = z.1.1.1 := by
    apply lp.ext
    funext x
    rcases x with ⟨t,j⟩
    simp only [johansen_add_initial_apply, hz, WithLp.ofLp_zero, Pi.zero_apply, add_zero]
  have hA := (continuous_johansenAddInitial.comp
    (continuous_fst.fst.fst.prodMk continuous_snd)).continuousAt.tendsto.comp hq
  change Tendsto (fun n => johansenAddInitial (q n).1.1.1 (q n).2) atTop
    (𝓝 (johansenAddInitial z.1.1.1 z.2)) at hA
  rw [hZero] at hA
  have hGram := vectorVAR_left_grid_gram_tendsto hk hA hPath
  have hCross := (continuous_fst.snd.add continuous_johansen_initial_score).continuousAt.tendsto.comp hq
  have h0 : Matrix.vecMulVec z.2.ofLp (johansenPathEndpoints z.1.1.1) = 0 := by
    rw [hz]
    ext i j
    simp
  exact hGram.prodMk_nhds ((continuous_fst.fst.snd.continuousAt.tendsto.comp hq).prodMk_nhds
    (by simpa only [Function.comp_def,Pi.add_apply,h0,add_zero] using hCross))

/-- ECON Theorem 16.22. The normalized level Gram, contemporaneous innovation covariance and
predictable level-innovation cross moment of the pure random walk. -/
def johansenRandomWalkMoments {Ω : Type*} {m : ℕ} (Y u : VectorSeries Ω m)
    (n : ℕ) (ω : Ω) : JohansenSquare m × JohansenSquare m × JohansenSquare m :=
  ((fun i j => ((n:ℝ)⁻¹)^2 * ∑ t : Fin n, (Y (t.val:ℤ) ω).ofLp i * (Y (t.val:ℤ) ω).ofLp j),
    cointegratingContemporaryProduct u n ω,
    (fun i j => (n:ℝ)⁻¹ * ∑ t : Fin n, (Y (t.val:ℤ) ω).ofLp i * (u ((t.val:ℤ)+1) ω).ofLp j))

set_option maxHeartbeats 750000 in
/-- ECON Theorem 16.22. The three normalized moment blocks of a pure vector random walk converge
jointly. Its initial level can depend on the innovations. -/
theorem johansen_random_walk_moments_limit {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} (Y u : VectorSeries Ω m)
    {F : Filtration ℤ mΩ} (hM : StationaryErgodicMDS P u F)
    (hY : ∀ t, Measurable (Y t))
    (hRec : ∀ t : ℤ, ∀ᵐ ω ∂P, Y (t+1) ω = Y t ω + u (t+1) ω) :
    let Sigma := seriesLagCovariance P u 0
    ∃ ν : Measure (UnitPath m), IsVectorBrownianPathLaw Sigma ν ∧
      ∃ J : UnitPath m → JohansenSquare m, Measurable J ∧
        TendstoInMeasure ν (fun n w => unitForwardSum n w w) atTop J ∧
        WeakConvergesOuter (fun _ => P) (johansenRandomWalkMoments Y u)
          (ν.map (fun w => (unitPathCrossMoment w w,Sigma,J w))) := by
  intro Sigma
  obtain ⟨ν,hLaw,J,hJ,hForward,hJoint⟩ := johansen_mds_joint_path_covariance_score hM
  let _ : IsProbabilityMeasure ν := hLaw.probability
  let seed₀ (w : UnitPath m) := ((w,Sigma),J w)
  have hseed₀ : Measurable seed₀ := (measurable_id.prodMk measurable_const).prodMk hJ
  let _ : IsProbabilityMeasure (ν.map seed₀) :=
    (Measure.isProbabilityMeasure_map_iff hseed₀.aemeasurable).2 inferInstance
  let seed (w : UnitPath m) : JohansenMomentSeed m := (seed₀ w,0)
  have hseed : Measurable seed := hseed₀.prodMk measurable_const
  let _ : IsProbabilityMeasure (ν.map seed) :=
    (Measure.isProbabilityMeasure_map_iff hseed.aemeasurable).2 inferInstance
  let v (n : ℕ) (ω : Ω) := (Real.sqrt n)⁻¹ • Y 0 ω
  let Z (n : ℕ) (ω : Ω) : JohansenMomentSeed m :=
    let w := normalizedPartialSumPath u n ω
    (((w,cointegratingContemporaryProduct u n ω),unitForwardSum n w w),v n ω)
  have hv : TendstoInMeasure P v atTop (fun _ => 0) := by
    apply tendstoInMeasure_of_tendsto_ae (show ∀ n, AEStronglyMeasurable (v n) P from
      fun n => ((hY 0).const_smul ((Real.sqrt n)⁻¹)).aestronglyMeasurable)
    apply ae_of_all
    intro ω
    have hh : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    change Tendsto (fun n => v n ω) atTop (𝓝 0)
    simpa only [v,zero_smul] using hh.smul_const (Y 0 ω)
  have hXZ : WeakConvergesOuter (fun _ => P) Z (ν.map seed) := by
    have hh := forward_append_inMeasure (ν := ν.map seed₀) hJoint hv
    let embed (x : (UnitPath m × JohansenSquare m) × JohansenSquare m) : JohansenMomentSeed m := (x,0)
    have hEmb : Measurable embed := measurable_id.prodMk measurable_const
    change WeakConvergesOuter (fun _ => P) Z ((ν.map seed₀).map embed) at hh
    rw [Measure.map_map hEmb hseed₀] at hh
    exact hh
  have hTyp : ∀ᵐ z ∂ν.map seed,
      z.2 = 0 ∧ ∀ i, Continuous (fun t : UnitTime => z.1.1.1 (t,i)) := by
    have hm : MeasurableSet {z : JohansenMomentSeed m | z.2 = 0 ∧
        ∀ i, Continuous (fun t : UnitTime => z.1.1.1 (t,i))} :=
      (measurableSet_eq_fun measurable_snd measurable_const).inter
        ((isClosed_continuousUnitPaths m).measurableSet.preimage measurable_fst.fst.fst)
    exact (ae_map_iff hseed.aemeasurable hm).2
      (hLaw.continuous_paths.mono fun w hw => ⟨rfl,hw⟩)
  have hg : AEMeasurable (johansenRandomWalkLimitReadout (m := m)) (ν.map seed) :=
    (aestronglyMeasurable_of_tendsto_ae _ (fun n =>
      ((continuous_johansen_random_walk_readout n).measurable).aestronglyMeasurable)
      (hTyp.mono fun z hz => johansen_random_walk_varying_readout z hz.1 hz.2 id
        (fun _ => z) tendsto_id tendsto_const_nhds)).aemeasurable
  have hMe : ∀ n, Measurable (johansenRandomWalkMoments Y u n) := by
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
  have hPathAE : ∀ᵐ ω ∂P, ∀ t : ℕ, Y (t:ℤ) ω = Y 0 ω + vectorPartialSum u t ω := by
    filter_upwards [ae_all_iff.mpr hRec] with ω hω t
    induction t with
    | zero => simp [vectorPartialSum]
    | succ t ih =>
      simp only [Nat.cast_succ]
      rw [hω t, ih]
      simp only [vectorPartialSum, Fin.sum_univ_eq_sum_range (fun r : ℕ => u ((r:ℤ)+1) ω),
        sum_range_succ, add_assoc]
  have hYeq : ∀ᶠ n in atTop, johansenRandomWalkMoments Y u n =ᵐ[P] johansenRandomWalkReadout n ∘ Z n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    filter_upwards [hPathAE] with ω hw
    let w := normalizedPartialSumPath u n ω
    let L : VectorSeries Ω m := fun t ω => (Real.sqrt n)⁻¹ • Y t ω
    have hPath : seriesStepPath n (fun j => L j ω) = johansenAddInitial w (v n ω) := by
      apply lp.ext
      funext x
      rcases x with ⟨t,j⟩
      rw [johansen_add_initial_apply]
      change (L (seriesGridIndex n t).val ω).ofLp j =
        (((Real.sqrt n)⁻¹ • vectorPartialSum u (seriesGridIndex n t).val ω).ofLp j) + (v n ω).ofLp j
      simp only [L,v,hw,smul_add,WithLp.ofLp_add,Pi.add_apply]
      exact add_comm _ _
    have hscale : (Real.sqrt (n:ℝ))⁻¹ * (Real.sqrt (n:ℝ))⁻¹ = (n:ℝ)⁻¹ := by
      rw [← pow_two, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    apply Prod.ext
    · ext i j
      change ((n:ℝ)⁻¹)^2 * ∑ t : Fin n, (Y (t.val:ℤ) ω).ofLp i * (Y (t.val:ℤ) ω).ofLp j =
        vectorVARLeftGridGram n (johansenAddInitial w (v n ω)) i j
      rw [← hPath]
      simp only [vectorVARLeftGridGram,seriesStepPath,seriesGridIndex_unitTimeGrid,Fin.val_castSucc,
        L,WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul]
      rw [Finset.mul_sum, Finset.mul_sum]
      apply sum_congr rfl
      intro t _
      rw [pow_two, ← hscale]
      ring
    · apply Prod.ext
      · rfl
      · change (fun i j => (n:ℝ)⁻¹ * ∑ t : Fin n,
          (Y (t.val:ℤ) ω).ofLp i * (u ((t.val:ℤ)+1) ω).ofLp j) =
          unitForwardSum n w w + Matrix.vecMulVec (v n ω).ofLp (johansenPathEndpoints w)
        rw [← johansen_added_initial_score n hn w (v n ω), ← hPath, unitForwardSum_sample L u]
        ext i j
        simp only [L,WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul]
        rw [← hscale, Finset.mul_sum, Finset.mul_sum]
        apply sum_congr rfl
        intro t _
        ring
  have hLim := outer_weakConverges_varying_readout hXZ hg hMe hYeq
    (hTyp.mono fun z hz => johansen_random_walk_varying_readout z hz.1 hz.2)
  rw [AEMeasurable.map_map_of_aemeasurable hg hseed.aemeasurable] at hLim
  exact ⟨ν,hLaw,J,hJ,hForward,hLim⟩

end Hansen_METRICS.Ch16
