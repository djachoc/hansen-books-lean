import Hansen_METRICS.Ch16.JohansenBrownianScore
import Hansen_METRICS.Ch16.ForwardMeshLimits
import Hansen_METRICS.Ch16.CointegratingVaryingReadout
import Hansen_METRICS.Ch16.CointegratingGridMoments
import Hansen_METRICS.Ch16.ForwardGridTimeWeights

/-! Deterministic score transformations of a joint Brownian path-and-score limit. -/

noncomputable section

open Matrix Finset Filter MeasureTheory ProbabilityTheory
open AsymptoticStatistics
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace Hansen_METRICS.Ch16

abbrev Score (d : ℕ) := Matrix (Fin d) (Fin d) ℝ
abbrev ScoreSeed (d : ℕ) := UnitPath d × Score d
private def deterministicWeightStart : UnitTime := ⟨0,by simp [UnitTime]⟩
private def deterministicWeightEnd : UnitTime := ⟨1,by simp [UnitTime]⟩

private def deterministicScoreReadout {d : ℕ} (model : JohansenDeterministic) (drift : Bool)
    (B : Score d) (mean edge trend : Fin d → ℝ) :
    Matrix (Fin (d+model.longColumns)) (Fin d) ℝ :=
  fun i j =>
    if hi : i.val < d then
      let k : Fin d := ⟨i.val, hi⟩
      match model with
      | .none | .restrictedIntercept => B k j
      | .intercept =>
        if drift && decide (i.val+1=d) then trend j else B k j-mean k*edge j
      | .restrictedTrend => B k j-mean k*edge j
    else
      match model with
      | .none | .intercept => 0
      | .restrictedIntercept => edge j
      | .restrictedTrend => trend j

private theorem continuous_deterministicScoreReadout {d : ℕ}
    (model : JohansenDeterministic) (drift : Bool) :
    Continuous (fun z : Score d × (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) =>
      deterministicScoreReadout model drift z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  apply continuous_matrix
  intro i j
  let T := Score d × (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ)
  have hB (k : Fin d) : Continuous (fun z : T => z.1 k j) :=
    (continuous_apply j).comp ((continuous_apply k).comp continuous_fst)
  have hm (k : Fin d) : Continuous (fun z : T => z.2.1 k) :=
    (continuous_apply k).comp continuous_snd.fst
  have he : Continuous (fun z : T => z.2.2.1 j) :=
    (continuous_apply j).comp continuous_snd.snd.fst
  have ht : Continuous (fun z : T => z.2.2.2 j) :=
    (continuous_apply j).comp continuous_snd.snd.snd
  cases model <;> by_cases hi : i.val < d <;>
    simp only [deterministicScoreReadout,hi,dite_true,dite_false]
  · exact hB _
  · exact continuous_const
  · exact hB _
  · exact he
  · by_cases h : (drift && decide (i.val+1=d)) = true
    · simp only [ite_eq_left h]
      exact ht
    · simp only [ite_eq_right h]
      exact (hB ⟨i.val,hi⟩).sub ((hm ⟨i.val,hi⟩).mul he)
  · exact continuous_const
  · exact (hB _).sub ((hm _).mul he)
  · exact ht

private def unitLeftTrendScore {d : ℕ} (n : ℕ) (p : UnitPath d) (j : Fin d) : ℝ :=
  ((p (deterministicWeightEnd,j)+p (deterministicWeightStart,j))/2) -
    (weightedLevelGridReadout (fun _ => 1) n 0 n n p).ofLp j

private theorem johansen_deterministic_score_exact {d n : ℕ} (hn : 0 < n)
    (model : JohansenDeterministic) (drift : Bool) (p : UnitPath d) :
    unitForwardSum n (johansenLimitRegressor model drift p) p =
      deterministicScoreReadout model drift (unitForwardSum n p p)
        (unitPathIntegral (fun _ => 1) 0 1 p).ofLp
        (fun j => p (deterministicWeightEnd,j)-p (deterministicWeightStart,j))
        (unitLeftTrendScore n p) := by
  have ht (j : Fin d) : unitLeftTrendScore n p j =
      ∑ t : Fin n, (((unitTimeGrid n t.castSucc:UnitTime):ℝ)-1/2) *
        (p (unitTimeGrid n t.succ,j)-p (unitTimeGrid n t.castSucc,j)) := by
    simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum]
    rw [forward_grid_time_summation_by_parts p hn j,← Finset.sum_sub_distrib,forward_grid_constant_summation p hn j]
    dsimp only [unitLeftTrendScore,deterministicWeightEnd,deterministicWeightStart]
    ring
  have hb (i t : _) : demeanedBrownianPath p (t,i) =
      p (t,i)-(unitPathIntegral (fun _ => 1) 0 1 p).ofLp i := by
    change p (t,i)-(unitPathIntegral (fun _ => 1) 0 1 p).ofLp i-(t:ℝ)*0 = _
    ring
  have hs (i j : Fin d) :
      unitForwardSum n (demeanedBrownianPath p) p i j = unitForwardSum n p p i j -
        (unitPathIntegral (fun _ => 1) 0 1 p).ofLp i *
          (p (deterministicWeightEnd,j)-p (deterministicWeightStart,j)) := by
    simp only [unitForwardSum,hb,sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,
      forward_grid_constant_summation p hn j,deterministicWeightEnd,deterministicWeightStart]
  ext i j
  cases model <;> by_cases hi : i.val < d
  · simp only [unitForwardSum,johansenLimitRegressor_apply,deterministicScoreReadout,dite_eq_left hi]
  · exact (hi i.isLt).elim
  · simp only [unitForwardSum,johansenLimitRegressor_apply,deterministicScoreReadout,dite_eq_left hi]
  · simp only [deterministicScoreReadout,dite_eq_right hi,← forward_grid_constant_summation p hn j,
      unitForwardSum,johansenLimitRegressor_apply,one_mul,deterministicWeightEnd,deterministicWeightStart]
  · simp only [deterministicScoreReadout,dite_eq_left hi]
    by_cases hd : (drift && decide (i.val+1=d)) = true
    · simp only [ite_eq_left hd,unitForwardSum,johansenLimitRegressor_apply,dite_eq_left hi,ht]
    · rw [ite_eq_right hd,← hs]
      simp only [unitForwardSum,johansenLimitRegressor_apply,dite_eq_left hi,ite_eq_right hd]
  · exact (hi i.isLt).elim
  · simpa only [deterministicScoreReadout,dite_eq_left hi,unitForwardSum,johansenLimitRegressor_apply]
      using hs ⟨i.val,hi⟩ j
  · simp only [deterministicScoreReadout,dite_eq_right hi,unitForwardSum,johansenLimitRegressor_apply,ht]


set_option maxHeartbeats 1800000 in
/-- ECON Theorem 16.22. The unit-grid deterministic score transforms jointly with the underlying
path and forward sum. The four deterministic designs share the same
continuous time-mean and endpoint readouts. -/
theorem johansen_joint_deterministic_score {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {nu : Measure (UnitPath d)} {S : Score d} (hB : IsVectorBrownianPathLaw S nu)
    (model : JohansenDeterministic) (drift : Bool)
    (p : ℕ → Ω → UnitPath d) (hp : ∀ n, Measurable (p n))
    (hPath : ∀ n ω j, Measurable (fun t : UnitTime => p n ω (t,j)))
    (J : UnitPath d → Score d) (hJ : Measurable J)
    (hF : TendstoInMeasure nu (fun n w => unitForwardSum n w w) atTop J)
    (hJoint : WeakConvergesOuter (fun _ => P) (fun n ω => (p n ω,unitForwardSum n (p n ω) (p n ω)))
      (nu.map (fun w => (w,J w)))) :
    ∃ K : UnitPath d → Matrix (Fin (d+model.longColumns)) (Fin d) ℝ,
      Measurable K ∧ TendstoInMeasure nu (fun n w => unitForwardSum n (johansenLimitRegressor model drift w) w) atTop K ∧
      WeakConvergesOuter (fun _ => P) (fun n ω =>
        (p n ω,unitForwardSum n (johansenLimitRegressor model drift (p n ω)) (p n ω)))
        (nu.map (fun w => (w,K w))) := by
  let _ : IsProbabilityMeasure nu := hB.probability
  obtain ⟨C,⟨C',hC'⟩,hC⟩ := exists_continuous_unitPathIntegral_extension
    (m:=d) (w:=fun _ => (1:ℝ)) measurable_const (by norm_num : (0:ℝ) ≤ 1)
    (by norm_num : (0:ℝ) ≤ 1) (by simp)
  let a (w : UnitPath d) (j : Fin d) := (C w).ofLp j
  let e (w : UnitPath d) (j : Fin d) := w (deterministicWeightEnd,j)-w (deterministicWeightStart,j)
  let b (w : UnitPath d) (j : Fin d) :=
    (w (deterministicWeightEnd,j)+w (deterministicWeightStart,j))/2
  let normedTrend (w : UnitPath d) (j : Fin d) := b w j - a w j
  let seed (w : UnitPath d) : ScoreSeed d := (w,J w)
  let R (z : ScoreSeed d) (t : Fin d → ℝ) :=
    deterministicScoreReadout model drift z.2 (a z.1) (e z.1) t
  let G (n : ℕ) (z : ScoreSeed d) := (z.1,R z (unitLeftTrendScore n z.1))
  let g (z : ScoreSeed d) := (z.1,R z (normedTrend z.1))
  let K (w : UnitPath d) := (g (seed w)).2
  have ha : Continuous a := by
    have hcc : Continuous C := hC'.continuous
    exact (PiLp.continuous_ofLp 2 _).comp hcc
  have he : Continuous e := by
    apply continuous_pi
    intro j
    exact (lp.evalCLM ℝ (fun _ : UnitTime × Fin d => ℝ) ∞ (deterministicWeightEnd,j)).continuous.sub
      (lp.evalCLM ℝ (fun _ : UnitTime × Fin d => ℝ) ∞ (deterministicWeightStart,j)).continuous
  have hb : Continuous b := by
    apply continuous_pi
    intro j
    exact ((lp.evalCLM ℝ (fun _ : UnitTime × Fin d => ℝ) ∞ (deterministicWeightEnd,j)).continuous.add
      (lp.evalCLM ℝ (fun _ : UnitTime × Fin d => ℝ) ∞ (deterministicWeightStart,j)).continuous).div_const 2
  have hTrend (n : ℕ) : Continuous (unitLeftTrendScore (d:=d) n) := by
    obtain ⟨_,hLip⟩ := weightedLevelGridReadout_lipschitz (m:=d) (w:=fun _ => 1) (W:=1) (by simp)
    have hm := (PiLp.continuous_ofLp 2 _).comp (hLip n 0 n n le_rfl).continuous
    exact hb.sub hm
  have hR : Continuous (fun z : ScoreSeed d × (Fin d → ℝ) => R z.1 z.2) :=
    (continuous_deterministicScoreReadout model drift).comp (continuous_fst.snd.prodMk
      ((ha.comp continuous_fst.fst).prodMk ((he.comp continuous_fst.fst).prodMk continuous_snd)))
  have hG (n : ℕ) : Continuous (G n) :=
    continuous_fst.prodMk (hR.comp (continuous_id.prodMk ((hTrend n).comp continuous_fst)))
  have hg : Continuous g :=
    continuous_fst.prodMk (hR.comp (continuous_id.prodMk ((hb.sub ha).comp continuous_fst)))
  have hSeed : Measurable seed := measurable_id.prodMk hJ
  have hK : Measurable K := measurable_snd.comp (hg.measurable.comp hSeed)
  have hCanonical : ∀ᵐ z ∂nu.map seed, ∀ j, Continuous (fun t : UnitTime => z.1 (t,j)) :=
    (ae_map_iff hSeed.aemeasurable ((isClosed_continuousUnitPaths d).measurableSet.preimage
      measurable_fst)).2 hB.continuous_paths
  have hVary (z : ScoreSeed d) (hz : ∀ j, Continuous (fun t : UnitTime => z.1 (t,j)))
      (n : ℕ → ℕ) (v : ℕ → ScoreSeed d) (hn : Tendsto n atTop atTop)
      (hv : Tendsto v atTop (𝓝 z)) :
      Tendsto (fun k => G (n k) (v k)) atTop (𝓝 (g z)) := by
    have hvp := (continuous_fst : Continuous (fun z : ScoreSeed d => z.1)).continuousAt.tendsto.comp hv
    have hLim := cointegrating_grid_mean_tendsto hn hvp hz (w:=fun _ => 1) continuous_const (W:=1) (by simp)
    have hOf := (PiLp.continuous_ofLp 2 _).continuousAt.tendsto.comp hLim
    have hCz := hC (fun j => (hz j).measurable)
    have hTr : Tendsto (fun k => unitLeftTrendScore (n k) (v k).1) atTop (𝓝 (normedTrend z.1)) := by
      dsimp only [normedTrend,a]
      rw [hCz]
      exact (hb.continuousAt.tendsto.comp hvp).sub hOf
    exact hvp.prodMk_nhds (hR.continuousAt.tendsto.comp (hv.prodMk_nhds hTr))
  have hScoreMeas (n : ℕ) :
      Measurable (fun w : UnitPath d => unitForwardSum n w w) :=
    (measurable_unitForwardSum n).comp (measurable_id.prodMk measurable_id)
  let Z (n : ℕ) (ω : Ω) : ScoreSeed d := (p n ω,unitForwardSum n (p n ω) (p n ω))
  have hMZ (n : ℕ) : Measurable (Z n) := (hp n).prodMk ((hScoreMeas n).comp (hp n))
  have hexact (n : ℕ) (hn : 0 < n) (w : UnitPath d)
      (hw : ∀ j, Measurable (fun t : UnitTime => w (t,j))) :
      (G n (w,unitForwardSum n w w)).2 = unitForwardSum n (johansenLimitRegressor model drift w) w := by
    rw [johansen_deterministic_score_exact hn model drift w]
    change deterministicScoreReadout model drift (unitForwardSum n w w) (C w).ofLp (e w)
      (unitLeftTrendScore n w) = _
    rw [hC hw]
  have hJdet : WeakConvergesOuter (fun _ => P) (fun n ω => G n (Z n ω)) ((nu.map seed).map g) :=
    outer_weakConverges_varying_readout (G:=G) hJoint hg.measurable.aemeasurable
      (fun n => (hG n).measurable.comp (hMZ n))
      (Eventually.of_forall fun _ => ae_of_all P fun _ => rfl)
      (hCanonical.mono fun z hz => hVary z hz)
  have hFinal : WeakConvergesOuter (fun _ => P) (fun n ω =>
        (p n ω,unitForwardSum n (johansenLimitRegressor model drift (p n ω)) (p n ω)))
      (nu.map (fun w => (w,K w))) := by
    rw [Measure.map_map hg.measurable hSeed] at hJdet
    intro test
    refine (hJdet test).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    apply congrArg (fun c : ℝ≥0∞ => c.toReal - ‖test‖*(P Set.univ).toReal)
    apply outerExpectation_congr_ae
    exact ae_of_all P fun ω => congrArg
      (fun x => ENNReal.ofReal (test (p n ω,x) + ‖test‖)) (hexact n hn (p n ω) (hPath n ω))
  refine ⟨K,hK,?_ ,hFinal⟩
  have hN (n : ℕ) : Measurable (fun w => (G n (w,unitForwardSum n w w)).2) :=
    measurable_snd.comp ((hG n).measurable.comp (measurable_id.prodMk (hScoreMeas n)))
  have hT : TendstoInMeasure nu (fun n w => (G n (w,unitForwardSum n w w)).2) atTop K := by
    apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (hN n).aestronglyMeasurable)).2
    intro n hn
    obtain ⟨k,hk, hLim⟩ := (hF.comp hn.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨k,hk,?_⟩
    filter_upwards [hLim,hB.continuous_paths] with w hw hc
    have hv : Tendsto (fun i => (w,unitForwardSum (n (k i)) w w)) atTop (𝓝 (seed w)) :=
      tendsto_const_nhds.prodMk_nhds hw
    exact continuous_snd.continuousAt.tendsto.comp (hVary (seed w) hc (n∘k) _
      (hn.tendsto_atTop.comp hk.tendsto_atTop) hv)
  rw [tendstoInMeasure_iff_dist] at hT ⊢
  intro ε hε
  refine (hT ε hε).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  apply measure_congr
  filter_upwards [hB.continuous_paths] with w hw
  rw [hexact n hn w (fun j => (hw j).measurable)]

end Hansen_METRICS.Ch16
