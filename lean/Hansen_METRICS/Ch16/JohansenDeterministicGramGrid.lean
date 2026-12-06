import Hansen_METRICS.Ch16.ForwardMeshLimits
import Hansen_METRICS.Ch16.JohansenBrownianScore
import Hansen_METRICS.Ch16.CointegratingVaryingReadout
import Hansen_METRICS.Ch16.VARGridMoments

/-! Joint convergence of deterministic Johansen design Grams and scores. -/

noncomputable section

open Matrix Finset Filter MeasureTheory ProbabilityTheory
open AsymptoticStatistics
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal NNReal

namespace Hansen_METRICS.Ch16

private def johansenContinuousRegressor {d : ℕ} (model : JohansenDeterministic)
    (drift : Bool) (C : UnitPath d → EuclideanSpace ℝ (Fin d)) (p : UnitPath d) :
    UnitPath (d+model.longColumns) := by
  let f (z : UnitTime × Fin (d+model.longColumns)) : ℝ :=
    let t := z.1
    let j := z.2
    if h : j.val < d then
      let k : Fin d := ⟨j.val,h⟩
      match model with
      | .none | .restrictedIntercept => p (t,k)
      | .intercept => if drift && decide (j.val+1=d) then (t:ℝ)-1/2 else p (t,k)-(C p).ofLp k
      | .restrictedTrend => p (t,k)-(C p).ofLp k
    else
      match model with
      | .none | .intercept => 0
      | .restrictedIntercept => 1
      | .restrictedTrend => (t:ℝ)-1/2
  refine ⟨f,memℓp_infty ⟨‖p‖+‖C p‖+1,?_⟩⟩
  rintro _ ⟨⟨t,i⟩,rfl⟩
  have hp (k : Fin d) : |p (t,k)| ≤ ‖p‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero p (t,k)
  have hcp (k : Fin d) : |(C p).ofLp k| ≤ ‖C p‖ := PiLp.norm_apply_le (C p) k
  have hc (k : Fin d) : |p (t,k)-(C p).ofLp k| ≤ ‖p‖+‖C p‖ :=
    (abs_sub _ _).trans (add_le_add (hp k) (hcp k))
  have ht : |(t:ℝ)-1/2| ≤ 1 := abs_le.mpr ⟨by linarith [t.property.1],by linarith [t.property.2]⟩
  have h₁ := norm_nonneg p
  have h₂ := norm_nonneg (C p)
  change |f (t,i)| ≤ _
  dsimp only [f]
  cases model <;> by_cases hi : i.val < d <;> simp only [hi,dite_true,dite_false]
  · exact (hp _).trans (by linarith)
  · simp
    positivity
  · exact (hp _).trans (by linarith)
  · simpa using (show 1 ≤ ‖p‖+‖C p‖+1 by linarith)
  · split
    · exact ht.trans (by linarith)
    · exact (hc _).trans (by linarith)
  · simp
    positivity
  · exact (hc _).trans (by linarith)
  · exact ht.trans (by linarith)

private theorem johansen_continuous_regressor_agree {d : ℕ} (model : JohansenDeterministic) (drift : Bool)
    (C : UnitPath d → EuclideanSpace ℝ (Fin d)) (p : UnitPath d)
    (hC : C p = unitPathIntegral (fun _ => 1) 0 1 p) :
    johansenContinuousRegressor model drift C p = johansenLimitRegressor model drift p := by
  apply lp.ext
  funext z
  rcases z with ⟨t,i⟩
  have hc (k : Fin d) : demeanedBrownianPath p (t,k) = p (t,k)-(C p).ofLp k := by
    change p (t,k)-(unitPathIntegral (fun _ => 1) 0 1 p).ofLp k-(t:ℝ)*0 = _
    rw [hC,mul_zero,sub_zero]
  cases model <;> simp only [johansenContinuousRegressor,johansenLimitRegressor_apply,hc]

private theorem johansen_continuous_regressor_lipschitz {d : ℕ}
    (model : JohansenDeterministic) (drift : Bool)
    (C : UnitPath d → EuclideanSpace ℝ (Fin d)) {M : ℝ≥0} (hC : LipschitzWith M C) :
    LipschitzWith (1+M) (johansenContinuousRegressor model drift C) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,dist_eq_norm]
  apply lp.norm_le_of_forall_le (mul_nonneg (by positivity) (norm_nonneg _))
  rintro ⟨t,i⟩
  have hx (k : Fin d) : ‖x (t,k)-y (t,k)‖ ≤ ‖x-y‖ :=
    lp.norm_apply_le_norm ENNReal.top_ne_zero (x-y) (t,k)
  have hc (k : Fin d) : ‖(C x).ofLp k-(C y).ofLp k‖ ≤ (M:ℝ)*‖x-y‖ := by
    have h := hC.dist_le_mul x y
    rw [dist_eq_norm,dist_eq_norm] at h
    exact (PiLp.norm_apply_le (C x-C y) k).trans h
  have hb (k : Fin d) : ‖(x (t,k)-(C x).ofLp k)-(y (t,k)-(C y).ofLp k)‖ ≤
      ((1+M : ℝ≥0):ℝ)*‖x-y‖ := by
    rw [show x (t,k)-(C x).ofLp k-(y (t,k)-(C y).ofLp k) =
      (x (t,k)-y (t,k))-((C x).ofLp k-(C y).ofLp k) by ring,NNReal.coe_add,NNReal.coe_one,add_mul,one_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hx k) (hc k))
  have he : ‖x-y‖ ≤ ((1+M : ℝ≥0):ℝ)*‖x-y‖ := by
    rw [NNReal.coe_add,NNReal.coe_one,add_mul,one_mul]
    exact le_add_of_nonneg_right (mul_nonneg M.coe_nonneg (norm_nonneg _))
  change ‖johansenContinuousRegressor model drift C x (t,i)-
    johansenContinuousRegressor model drift C y (t,i)‖ ≤ _
  dsimp only [johansenContinuousRegressor]
  cases model <;> by_cases hi : i.val < d <;> simp only [hi,dite_true,dite_false]
  · exact (hx _).trans he
  · simp
    positivity
  · exact (hx _).trans he
  · simp
    positivity
  · split
    · simp
      positivity
    · exact hb _
  · simp
    positivity
  · exact hb _
  · simp
    positivity

/-- ECON Theorem 16.22. A deterministic Johansen regressor formed from a continuous limiting
path has its left-grid Gram limit jointly with any accompanying statistic. -/
theorem johansen_joint_deterministic_gram {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    (model : JohansenDeterministic) (drift : Bool)
    {ν : Measure (UnitPath d × E)} [IsProbabilityMeasure ν]
    (hC : ∀ᵐ z ∂ν, ∀ j, Continuous (fun t : UnitTime => z.1 (t,j)))
    (p : ℕ → Ω → UnitPath d) (Q : ℕ → Ω → E)
    (hp : ∀ n, Measurable (p n)) (hQ : ∀ n, Measurable (Q n))
    (hMeasPath : ∀ n ω j, Measurable (fun t : UnitTime => p n ω (t,j)))
    (hW : WeakConvergesOuter (fun _ => P) (fun n ω => (p n ω,Q n ω)) ν) :
    WeakConvergesOuter (fun _ => P) (fun n ω =>
      (vectorVARLeftGridGram n (johansenLimitRegressor model drift (p n ω)),Q n ω))
      (ν.map (fun z => let w := johansenLimitRegressor model drift z.1
        (unitPathCrossMoment w w,z.2))) := by
  obtain ⟨C,⟨M,hM⟩,hAgree⟩ := exists_continuous_unitPathIntegral_extension
    (m:=d) (w:=fun _ => (1:ℝ)) measurable_const (by norm_num : (0:ℝ) ≤ 1)
    (by norm_num : (0:ℝ) ≤ 1) (by simp)
  let A := johansenContinuousRegressor model drift C
  have hA : Continuous A := (johansen_continuous_regressor_lipschitz model drift C hM).continuous
  let F (n : ℕ) (z : UnitPath d × E) := (vectorVARLeftGridGram n (A z.1),z.2)
  let f (z : UnitPath d × E) := (unitPathCrossMoment (A z.1) (A z.1),z.2)
  have hFc (n : ℕ) : Continuous (F n) := by
    have hG : Continuous (vectorVARLeftGridGram (m:=d+model.longColumns) n) := by
      apply continuous_matrix
      intro i j
      apply continuous_const.mul
      exact continuous_finsetSum _ fun t _ =>
        (lp.evalCLM ℝ (fun _ : UnitTime × Fin (d+model.longColumns) => ℝ) ∞ (unitTimeGrid n t.castSucc,i)).continuous.mul
        (lp.evalCLM ℝ (fun _ : UnitTime × Fin (d+model.longColumns) => ℝ) ∞ (unitTimeGrid n t.castSucc,j)).continuous
    exact (hG.comp (hA.comp continuous_fst)).prodMk continuous_snd
  have hPathC (z : UnitPath d × E) (hz : ∀ j, Continuous (fun t : UnitTime => z.1 (t,j)))
      (i : Fin (d+model.longColumns)) : Continuous (fun t : UnitTime => A z.1 (t,i)) := by
    have ht : Continuous (fun t : UnitTime => (t:ℝ)-1/2) := continuous_subtype_val.sub continuous_const
    dsimp only [A,johansenContinuousRegressor]
    cases model <;> by_cases hi : i.val < d <;> simp only [hi,dite_true,dite_false]
    · exact hz _
    · exact continuous_const
    · exact hz _
    · exact continuous_const
    · by_cases hiDrift : (drift && decide (i.val+1=d)) = true
      · simp only [ite_eq_left hiDrift]
        exact ht
      · simp only [ite_eq_right hiDrift]
        exact (hz _).sub continuous_const
    · exact continuous_const
    · exact (hz _).sub continuous_const
    · exact ht
  have hVar (z : UnitPath d × E) (hz : ∀ j, Continuous (fun t : UnitTime => z.1 (t,j)))
      (n : ℕ → ℕ) (z' : ℕ → UnitPath d × E) (hn : Tendsto n atTop atTop)
      (hz' : Tendsto z' atTop (𝓝 z)) :
      Tendsto (fun k => F (n k) (z' k)) atTop (𝓝 (f z)) := by
    have hA' := (hA.comp (continuous_fst : Continuous (fun z : UnitPath d × E => z.1))).continuousAt.tendsto.comp hz'
    have hE' := (continuous_snd : Continuous (fun z : UnitPath d × E => z.2)).continuousAt.tendsto.comp hz'
    exact (vectorVAR_left_grid_gram_tendsto hn hA' (hPathC z hz)).prodMk_nhds hE'
  have hm : AEMeasurable f ν :=
    (aestronglyMeasurable_of_tendsto_ae _
      (fun n => (hFc n).measurable.aestronglyMeasurable)
      (hC.mono fun z hz => hVar z hz id (fun _ => z) tendsto_id tendsto_const_nhds)).aemeasurable
  have hs := outer_weakConverges_varying_readout (G:=F) hW hm
    (fun n => (hFc n).measurable.comp ((hp n).prodMk (hQ n)))
    (Eventually.of_forall (fun n => ae_of_all P (fun _ => rfl)))
    (hC.mono fun z hz => hVar z hz)
  have hEq : (fun n ω => F n (p n ω,Q n ω)) =
      (fun n ω => (vectorVARLeftGridGram n (johansenLimitRegressor model drift (p n ω)),Q n ω)) := by
    funext n ω
    change (vectorVARLeftGridGram n (A (p n ω)), Q n ω) = _
    dsimp only [A]
    rw [johansen_continuous_regressor_agree model drift C _ (hAgree (hMeasPath n ω))]
  change WeakConvergesOuter (fun _ => P) (fun n ω => F n (p n ω,Q n ω)) (ν.map f) at hs
  rw [hEq] at hs
  convert hs using 1
  apply Measure.map_congr
  filter_upwards [hC] with z hz
  dsimp only [f,A]
  rw [johansen_continuous_regressor_agree model drift C _ (hAgree fun j => (hz j).measurable)]


/-- ECON Theorem 16.22. A continuous Gram readout agrees with the deterministic Brownian
regressor's integral Gram on all time-measurable paths. -/
theorem johansen_deterministic_gram_extension {d : ℕ} (model : JohansenDeterministic)
    (drift : Bool) :
    ∃ Q : UnitPath d → Matrix (Fin (d+model.longColumns)) (Fin (d+model.longColumns)) ℝ,
      Continuous Q ∧ ∀ w ∈ measurableUnitPaths d,
        Q w = unitPathCrossMoment (johansenLimitRegressor model drift w) (johansenLimitRegressor model drift w) := by
  obtain ⟨C,⟨M,hM⟩,hC⟩ := exists_continuous_unitPathIntegral_extension
    (m:=d) (w:=fun _ => (1:ℝ)) measurable_const (by norm_num : (0:ℝ) ≤ 1)
    (by norm_num : (0:ℝ) ≤ 1) (by simp)
  obtain ⟨I,⟨K,hK⟩,hI⟩ := exists_continuous_unitPathIntegral_extension
    (m:=1) (w:=fun _ => (1:ℝ)) measurable_const (by norm_num : (0:ℝ) ≤ 1)
    (by norm_num : (0:ℝ) ≤ 1) (by simp)
  let R := johansenContinuousRegressor model drift C
  have hR : Continuous R := (johansen_continuous_regressor_lipschitz model drift C hM).continuous
  let f (i j : Fin (d+model.longColumns)) (w : UnitPath d) : UnitPath 1 :=
    selectPathCoordinates (fun _ => i) (R w) * selectPathCoordinates (fun _ => j) (R w)
  have hf (i j : Fin (d+model.longColumns)) : Continuous (f i j) :=
    ((continuous_cointegratingSelectedPath _).comp hR).mul ((continuous_cointegratingSelectedPath _).comp hR)
  refine ⟨fun w i j => (I (f i j w)).ofLp 0, continuous_matrix ?_,?_⟩
  · intro i j
    exact (EuclideanSpace.proj (𝕜:=ℝ) (0 : Fin 1)).continuous.comp (hK.continuous.comp (hf i j))
  intro w hw
  have hTime (j : Fin (d+model.longColumns)) : Measurable (fun t : UnitTime => R w (t,j)) := by
    have ht : Measurable (fun t : UnitTime => (t:ℝ)-1/2) := measurable_subtype_coe.sub measurable_const
    dsimp only [R,johansenContinuousRegressor]
    cases model <;> by_cases hi : j.val < d <;> simp only [hi,dite_true,dite_false]
    · exact hw _
    · exact measurable_const
    · exact hw _
    · exact measurable_const
    · by_cases hiDrift : (drift && decide (j.val+1=d)) = true
      · simp only [ite_eq_left hiDrift]
        exact ht
      · simp only [ite_eq_right hiDrift]
        exact (hw _).sub measurable_const
    · exact measurable_const
    · exact (hw _).sub measurable_const
    · exact ht
  have hAgree : R w = johansenLimitRegressor model drift w :=
    johansen_continuous_regressor_agree model drift C w (hC hw)
  rw [← hAgree]
  funext i j
  have hP : f i j w ∈ measurableUnitPaths 1 := fun _ => (hTime i).mul (hTime j)
  change (I (f i j w)).ofLp 0 = unitPathCrossMoment (R w) (R w) i j
  rw [hI hP]
  change (∫ t in (0:ℝ)..1, 1*unitPathCoordinate (f i j w) 0 t) =
    ∫ t in (0:ℝ)..1, unitPathCoordinate (R w) i t*unitPathCoordinate (R w) j t
  simp only [one_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le zero_le_one] at ht
  simp only [unitPathCoordinate,dite_eq_left ht]
  rfl

/-- ECON Theorem 16.22. Deterministic-grid scores on a sample of time-measurable paths are measurable. -/
theorem johansen_measurable_deterministic_grid_score {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (model : JohansenDeterministic) (drift : Bool) (n : ℕ) {p : Ω → UnitPath d}
    (hp : Measurable p) (hPath : ∀ ω, p ω ∈ measurableUnitPaths d) :
    Measurable (fun ω => unitForwardSum n (johansenLimitRegressor model drift (p ω)) (p ω)) := by
  obtain ⟨C,⟨M,hM⟩,hC⟩ := exists_continuous_unitPathIntegral_extension
    (m:=d) (w:=fun _ => (1:ℝ)) measurable_const (by norm_num : (0:ℝ) ≤ 1)
    (by norm_num : (0:ℝ) ≤ 1) (by simp)
  let R := johansenContinuousRegressor model drift C
  have hR : Continuous R := (johansen_continuous_regressor_lipschitz model drift C hM).continuous
  have h := (measurable_unitForwardSum n).comp ((hR.measurable.comp hp).prodMk hp)
  convert h using 1
  funext ω
  change unitForwardSum n (johansenLimitRegressor model drift (p ω)) (p ω) =
    unitForwardSum n (R (p ω)) (p ω)
  exact congrArg (fun x => unitForwardSum n x (p ω))
    (johansen_continuous_regressor_agree model drift C (p ω) (hC (hPath ω))).symm

end Hansen_METRICS.Ch16
