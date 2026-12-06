import Hansen_METRICS.Ch16.CointegratingVaryingReadout
import Hansen_METRICS.Ch16.JohansenMixedBNLimit
import Hansen_METRICS.Ch16.VARGridMoments

/-! Joint integration of the innovation path and its mixed stationary moments. -/

noncomputable section

open Matrix Finset Filter MeasureTheory ProbabilityTheory
open AsymptoticStatistics
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace Hansen_METRICS.Ch16

abbrev Square (m : ℕ) := Matrix (Fin m) (Fin m) ℝ
private abbrev Seed (m d : ℕ) :=
  ((UnitPath m × Square m) × Square m) × Matrix (Fin m) (Fin d) ℝ
private abbrev Moments (m d : ℕ) :=
  ((Square m × Square m) × Square m) × Matrix (Fin m) (Fin d) ℝ

private def johansenGramReadout {m d : ℕ} (n : ℕ) (z : Seed m d) : Moments m d :=
  (((vectorVARLeftGridGram n z.1.1.1,z.1.1.2),z.1.2),z.2)

private def johansenGramLimit {m d : ℕ} (z : Seed m d) : Moments m d :=
  (((unitPathCrossMoment z.1.1.1 z.1.1.1,z.1.1.2),z.1.2),z.2)

private theorem continuous_johansenGramReadout {m d : ℕ} (n : ℕ) :
    Continuous (johansenGramReadout (m:=m) (d:=d) n) := by
  have hnow : Continuous (fun z : Seed m d => vectorVARLeftGridGram n z.1.1.1) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    apply continuous_const.mul
    exact continuous_finsetSum _ fun t _ =>
      (((lp.evalCLM ℝ (fun _ : UnitTime × Fin m => ℝ) ∞ (unitTimeGrid n t.castSucc,i)).continuous.comp continuous_fst.fst.fst).mul
        ((lp.evalCLM ℝ (fun _ : UnitTime × Fin m => ℝ) ∞ (unitTimeGrid n t.castSucc,j)).continuous.comp continuous_fst.fst.fst))
  exact ((hnow.prodMk continuous_fst.fst.snd).prodMk continuous_fst.snd).prodMk continuous_snd

private theorem johansen_grid_gram_readout_tendsto {m d : ℕ} (z : Seed m d)
    (hC : ∀ j, Continuous fun t : UnitTime => z.1.1.1 (t,j))
    (n : ℕ → ℕ) (w : ℕ → Seed m d) (hn : Tendsto n atTop atTop)
    (hw : Tendsto w atTop (𝓝 z)) :
    Tendsto (fun k => johansenGramReadout (n k) (w k)) atTop (𝓝 (johansenGramLimit z)) := by
  have hP := (continuous_fst.fst.fst : Continuous (fun z : Seed m d => z.1.1.1)).continuousAt.tendsto.comp hw
  have hC' := (continuous_fst.fst.snd : Continuous (fun z : Seed m d => z.1.1.2)).continuousAt.tendsto.comp hw
  have hJ := (continuous_fst.snd : Continuous (fun z : Seed m d => z.1.2)).continuousAt.tendsto.comp hw
  have hM := (continuous_snd : Continuous (fun z : Seed m d => z.2)).continuousAt.tendsto.comp hw
  exact (((vectorVAR_left_grid_gram_tendsto hn hP hC).prodMk_nhds hC').prodMk_nhds hJ).prodMk_nhds hM

set_option maxHeartbeats 750000 in
/-- ECON Theorem 16.22. The left-grid Gram of a pure innovation random walk converges jointly
with the innovation covariance, the predictable score and the right-grid
stationary mixed moment. -/
theorem johansen_mixed_grid_gram_joint {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m d : ℕ} {e : VectorSeries Ω m}
    {F : Filtration ℤ mΩ} (hM : StationaryErgodicMDS P e F)
    (phi : (ℕ → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d))
    (hm : Measurable phi)
    (h₂ : MemLp (fun ω => phi (fun k : ℕ => e (-(k:ℤ)) ω)) 2 P)
    (C : Matrix (Fin d) (Fin m) ℝ) :
    let Sigma := seriesLagCovariance P e 0
    let V (t : ℤ) (ω : Ω) := phi (fun k : ℕ => e (t-k) ω)
    let s (t : ℤ) (ω : Ω) :=
      C *ᵥ (e t ω).ofLp + (V t ω).ofLp - (V (t-1) ω).ofLp
    ∃ ν : Measure (UnitPath m), IsVectorBrownianPathLaw Sigma ν ∧
      ∃ J : UnitPath m → Square m, Measurable J ∧
        TendstoInMeasure ν (fun n w => unitForwardSum n w w) atTop J ∧
        WeakConvergesOuter (fun _ => P) (fun n ω =>
          let w := normalizedPartialSumPath e n ω
          (((vectorVARLeftGridGram n w,cointegratingContemporaryProduct e n ω),
            unitForwardSum n w w),
            (n:ℝ)⁻¹ • ∑ t : Fin n,
              Matrix.vecMulVec (vectorPartialSum e (t.val+1) ω).ofLp (s ((t.val:ℤ)+1) ω)))
          (ν.map (fun w => (((unitPathCrossMoment w w,Sigma),J w),(J w+Sigma)*Cᵀ))) := by
  intro Sigma V s
  obtain ⟨ν,hLaw,J,hJ,hForward,hJoint⟩ := johansen_mixed_bn_joint_limit hM phi hm h₂ C
  let _ : IsProbabilityMeasure ν := hLaw.probability
  let seed (w : UnitPath m) : Seed m d := (((w,Sigma),J w),(J w+Sigma)*Cᵀ)
  have hseed : Measurable seed := ((measurable_id.prodMk measurable_const).prodMk hJ).prodMk
    ((continuous_id.matrix_mul (continuous_const (y:=Cᵀ))).measurable.comp (hJ.add measurable_const))
  let Z (n : ℕ) (ω : Ω) : Seed m d :=
    let w := normalizedPartialSumPath e n ω
    (((w,cointegratingContemporaryProduct e n ω),unitForwardSum n w w),
      (n:ℝ)⁻¹ • ∑ t : Fin n, Matrix.vecMulVec (vectorPartialSum e (t.val+1) ω).ofLp
        (s ((t.val:ℤ)+1) ω))
  let Y (n : ℕ) (ω : Ω) := johansenGramReadout n (Z n ω)
  have hA : ∀ᵐ z ∂ν.map seed, ∀ i, Continuous (fun t : UnitTime => z.1.1.1 (t,i)) :=
    (ae_map_iff hseed.aemeasurable
      ((isClosed_continuousUnitPaths m).measurableSet.preimage measurable_fst.fst.fst)).2
      hLaw.continuous_paths
  have hG : AEMeasurable (johansenGramLimit (m:=m) (d:=d)) (ν.map seed) :=
    (aestronglyMeasurable_of_tendsto_ae _
      (fun n => (continuous_johansenGramReadout (m:=m) (d:=d) n).measurable.aestronglyMeasurable)
      (hA.mono fun z h => johansen_grid_gram_readout_tendsto z h id (fun _ => z) tendsto_id
        tendsto_const_nhds)).aemeasurable
  have hP (t : ℕ) : Measurable (vectorPartialSum e t) := by
    unfold vectorPartialSum
    exact Finset.measurable_fun_sum _ fun _ _ => hM.measurable _
  have hV (t : ℤ) : Measurable (V t) :=
    hm.comp (measurable_pi_iff.mpr fun (k : ℕ) => hM.measurable (t-k))
  have hs (t : ℤ) (i : Fin d) : Measurable (fun ω => s t ω i) := by
    simp only [s,Matrix.mulVec,dotProduct,Pi.add_apply,Pi.sub_apply]
    apply Measurable.sub
    · apply Measurable.add
      · exact Finset.measurable_fun_sum _ fun j _ =>
          ((EuclideanSpace.proj (𝕜:=ℝ) j).continuous.measurable.comp (hM.measurable t)).const_mul _
      · exact (EuclideanSpace.proj (𝕜:=ℝ) i).continuous.measurable.comp (hV t)
    · exact (EuclideanSpace.proj (𝕜:=ℝ) i).continuous.measurable.comp (hV (t-1))
  have hY (n : ℕ) : Measurable (Y n) := by
    refine (((?_: Measurable fun ω => vectorVARLeftGridGram n (normalizedPartialSumPath e n ω)).prodMk
      (measurable_cointegratingContemporaryProduct hM.measurable n)).prodMk
      (?_: Measurable fun ω => unitForwardSum n (normalizedPartialSumPath e n ω)
        (normalizedPartialSumPath e n ω))).prodMk ?_
    · refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
      simp only [vectorVARLeftGridGram,normalizedPartialSumPath,seriesStepPath,
        seriesGridIndex_unitTimeGrid,Fin.val_castSucc,WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul]
      exact (Finset.measurable_fun_sum _ fun t _ =>
        (((EuclideanSpace.proj (𝕜:=ℝ) i).continuous.measurable.comp (hP t.val)).const_mul _).mul
          (((EuclideanSpace.proj (𝕜:=ℝ) j).continuous.measurable.comp (hP t.val)).const_mul _)).const_mul _
    · refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
      simp only [unitForwardSum,normalizedPartialSumPath,seriesStepPath,
        seriesGridIndex_unitTimeGrid,Fin.val_castSucc,Fin.val_succ,WithLp.ofLp_smul,
        Pi.smul_apply,smul_eq_mul]
      exact Finset.measurable_fun_sum _ fun t _ =>
        (((EuclideanSpace.proj (𝕜:=ℝ) i).continuous.measurable.comp (hP t.val)).const_mul _).mul
          ((((EuclideanSpace.proj (𝕜:=ℝ) j).continuous.measurable.comp (hP (t.val+1))).const_mul _).sub
          (((EuclideanSpace.proj (𝕜:=ℝ) j).continuous.measurable.comp (hP t.val)).const_mul _))
    · refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
      simp only [Z,Matrix.smul_apply,Matrix.sum_apply,Matrix.vecMulVec_apply,smul_eq_mul]
      exact (Finset.measurable_fun_sum _ fun t _ =>
        ((EuclideanSpace.proj (𝕜:=ℝ) i).continuous.measurable.comp (hP (t.val+1))).mul
          (hs ((t.val:ℤ)+1) j)).const_mul _
  have hLim := outer_weakConverges_varying_readout
    (show WeakConvergesOuter (fun _ => P) Z (ν.map seed) from hJoint) hG hY
    (Eventually.of_forall fun n => ae_of_all P fun _ => rfl)
    (hA.mono fun z hz => johansen_grid_gram_readout_tendsto z hz)
  rw [AEMeasurable.map_map_of_aemeasurable hG hseed.aemeasurable] at hLim
  exact ⟨ν,hLaw,J,hJ,hForward,hLim⟩

end Hansen_METRICS.Ch16
