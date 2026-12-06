import Hansen_METRICS.Ch16.JohansenMixedGridGram
import Hansen_METRICS.Ch16.JohansenMixedTerminal

/-! The integrated and stationary designs use the same left observation date. -/

noncomputable section

open Matrix Finset Filter MeasureTheory ProbabilityTheory
open AsymptoticStatistics
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace Hansen_METRICS.Ch16

abbrev LeftSquare (m : ℕ) := Matrix (Fin m) (Fin m) ℝ
private abbrev Mixed (m d : ℕ) := Matrix (Fin m) (Fin d) ℝ
private abbrev LeftMoments (m d : ℕ) := ((LeftSquare m × LeftSquare m) × LeftSquare m) × Mixed m d

private theorem johansen_mixed_left_grid_exact {Ω : Type*} {m d : ℕ}
    (e : VectorSeries Ω m) (s : ℤ → Ω → Fin d → ℝ) (n : ℕ) (ω : Ω) :
    (n:ℝ)⁻¹ • (∑ t : Fin n, Matrix.vecMulVec (vectorPartialSum e t.val ω).ofLp (s (t.val:ℤ) ω)) =
      (n:ℝ)⁻¹ • (∑ t : Fin n,
        Matrix.vecMulVec (vectorPartialSum e (t.val+1) ω).ofLp (s ((t.val:ℤ)+1) ω)) -
      (n:ℝ)⁻¹ • Matrix.vecMulVec (vectorPartialSum e n ω).ofLp (s (n:ℤ) ω) := by
  ext i j
  let f (t : ℕ) := (vectorPartialSum e t ω).ofLp i * s (t:ℤ) ω j
  have hf : f 0 = 0 := by simp [f,vectorPartialSum]
  simp only [Matrix.sub_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply]
  change (n:ℝ)⁻¹ * (∑ t : Fin n, f t.val) =
    (n:ℝ)⁻¹ * (∑ t : Fin n, f (t.val+1)) - (n:ℝ)⁻¹ * f n
  rw [Fin.sum_univ_eq_sum_range f,Fin.sum_univ_eq_sum_range (fun t => f (t+1)),← mul_sub]
  have ht := Finset.sum_range_sub f n
  rw [hf,sub_zero,Finset.sum_sub_distrib] at ht
  congr 1
  linarith

set_option maxHeartbeats 2000000 in
/-- ECON Theorem 16.22. The integrated Gram, covariance, predictable innovation score, and the
left-grid stationary mixed moments converge with a shared Brownian path. -/
theorem johansen_mixed_left_grid_gram_joint {Ω : Type*} [mΩ : MeasurableSpace Ω]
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
      ∃ J : UnitPath m → LeftSquare m, Measurable J ∧
        TendstoInMeasure ν (fun n w => unitForwardSum n w w) atTop J ∧
        WeakConvergesOuter (fun _ => P) (fun n ω =>
          let w := normalizedPartialSumPath e n ω
          (((vectorVARLeftGridGram n w,cointegratingContemporaryProduct e n ω),
            unitForwardSum n w w),
            (n:ℝ)⁻¹ • ∑ t : Fin n,
              Matrix.vecMulVec (vectorPartialSum e t.val ω).ofLp (s (t.val:ℤ) ω)))
          (ν.map (fun w => (((unitPathCrossMoment w w,Sigma),J w),(J w+Sigma)*Cᵀ))) := by
  intro Sigma V s
  obtain ⟨ν,hLaw,J,hJ,hForward,hJoint⟩ := johansen_mixed_grid_gram_joint hM phi hm h₂ C
  let _ : IsProbabilityMeasure ν := hLaw.probability
  let seed (w : UnitPath m) : LeftMoments m d :=
    (((unitPathCrossMoment w w,Sigma),J w),(J w+Sigma)*Cᵀ)
  have hseed : AEMeasurable seed ν := by
    have hg : AEMeasurable (fun w : UnitPath m => unitPathCrossMoment w w) ν :=
      (aestronglyMeasurable_of_tendsto_ae _
        (fun n => (show Continuous (vectorVARLeftGridGram (m:=m) n) from by
          apply continuous_matrix
          intro i j
          apply continuous_const.mul
          exact continuous_finsetSum _ fun t _ =>
            (lp.evalCLM ℝ (fun _ : UnitTime × Fin m => ℝ) ∞ (unitTimeGrid n t.castSucc,i)).continuous.mul
            (lp.evalCLM ℝ (fun _ : UnitTime × Fin m => ℝ) ∞ (unitTimeGrid n t.castSucc,j)).continuous
        ).measurable.aestronglyMeasurable)
        (hLaw.continuous_paths.mono fun w hw =>
          vectorVAR_left_grid_gram_tendsto tendsto_id tendsto_const_nhds hw)).aemeasurable
    exact ((hg.prodMk aemeasurable_const).prodMk hJ.aemeasurable).prodMk
      ((continuous_id.matrix_mul (continuous_const (y:=Cᵀ))).measurable.comp_aemeasurable
        (hJ.aemeasurable.add aemeasurable_const))
  let _ : IsProbabilityMeasure (ν.map seed) := (Measure.isProbabilityMeasure_map_iff hseed).mpr inferInstance
  obtain ⟨ν',hLaw',J',hJ',_,hJt⟩ := johansen_mds_joint_path_covariance_score hM
  let _ : IsProbabilityMeasure ν' := hLaw'.probability
  let p (w : UnitPath m) := ((w,Sigma),J' w)
  have hp : Measurable p := (measurable_id.prodMk measurable_const).prodMk hJ'
  let getPath (z : (UnitPath m × LeftSquare m) × LeftSquare m) := z.1.1
  have hgetPath : Continuous getPath := continuous_fst.fst
  have hPath := hJt.continuous_comp hgetPath
  change WeakConvergesOuter (fun _ => P) (normalizedPartialSumPath e) ((ν'.map p).map getPath) at hPath
  rw [Measure.map_map hgetPath.measurable hp,show getPath ∘ p = id from rfl,Measure.map_id] at hPath
  let S (t : ℤ) (ω : Ω) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (s t ω)
  let eval (x : ℕ → Fin m → ℝ) : ℕ → EuclideanSpace ℝ (Fin m) := fun k => WithLp.toLp 2 (x k)
  let phiS (x : ℕ → Fin m → ℝ) : EuclideanSpace ℝ (Fin d) :=
    (Matrix.toEuclideanLin C).toContinuousLinearMap (eval x 0) + phi (eval x) - phi (fun k => eval x (k+1))
  have hEval : Measurable eval := measurable_pi_iff.mpr fun k =>
    (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_apply k)
  have hPhiS : Measurable phiS :=
    ((((Matrix.toEuclideanLin C).toContinuousLinearMap).continuous.measurable.comp ((measurable_pi_apply 0).comp hEval)).add
      (hm.comp hEval)).sub (hm.comp (measurable_pi_iff.mpr fun k => (measurable_pi_apply (k+1)).comp hEval))
  let eX (t : ℤ) (ω : Ω) := (e t ω).ofLp
  have heX (t : ℤ) : Measurable (eX t) := (PiLp.continuous_ofLp 2 _).measurable.comp (hM.measurable t)
  have hsEq (t : ℤ) (ω : Ω) : S t ω = phiS (fun k => eX (t-k) ω) := by
    apply WithLp.ofLp_injective 2
    have h₁ : (fun k : ℕ => eval (fun k => eX (t-k) ω) (k+1)) =
        (fun k : ℕ => e (t-1-k) ω) := by
      funext k
      simp only [eval,eX,WithLp.toLp_ofLp]
      rw [show t-((k+1 : ℕ):ℤ) = t-1-(k:ℤ) by omega]
    dsimp only [S,s,V,phiS]
    rw [h₁]
    simp only [eval,eX,WithLp.toLp_ofLp,WithLp.ofLp_add,WithLp.ofLp_sub,
      Nat.cast_zero,sub_zero]
    rfl
  have hsFun : S = fun t ω => phiS (fun k => eX (t-k) ω) := by
    funext t ω
    exact hsEq t ω
  have hSm (t : ℤ) : Measurable (S t) := by
    let U (ω : Ω) (k : ℕ) : Fin m → ℝ := eX (t-k) ω
    have hU : Measurable U := measurable_pi_iff.mpr fun k => heX (t-k)
    have hSU : S t = phiS ∘ U := funext fun ω => hsEq t ω
    rw [hSU]
    exact hPhiS.comp hU
  have hErg : Hansen_METRICS.Ch14.ErgodicProcess P S := by
    rw [hsFun]
    exact Hansen_METRICS.Ch14.theorem_14_5 heX hM.ergodic hPhiS
  have hIdent (t : ℤ) : IdentDistrib (S t) (S 0) P P :=
    Hansen_METRICS.Ch14.strictlyStationary_identDistrib hSm hErg.toMeasurePreserving t
  have hEnd := johansen_mixed_terminal_tendstoInMeasure e S hIdent hPath
  let readout (z : LeftMoments m d × Mixed m d) : LeftMoments m d := (z.1.1,z.1.2-z.2)
  have hReadout : Continuous readout := continuous_fst.fst.prodMk
    (continuous_fst.snd.sub continuous_snd)
  have hLim := (forward_append_inMeasure (ν:=ν.map seed) hJoint hEnd).continuous_comp hReadout
  let embed (x : LeftMoments m d) : LeftMoments m d × Mixed m d := (x,0)
  have hembed : Measurable embed := measurable_id.prodMk measurable_const
  have hMap : ((ν.map seed).map embed).map readout = ν.map seed := by
    rw [Measure.map_map hReadout.measurable hembed]
    have he : readout ∘ embed = id := by
      funext x
      simp [readout,embed]
    rw [he,Measure.map_id]
  rw [hMap] at hLim
  let base (n : ℕ) (ω : Ω) :=
    let w := normalizedPartialSumPath e n ω
    ((vectorVARLeftGridGram n w,cointegratingContemporaryProduct e n ω),unitForwardSum n w w)
  let right (n : ℕ) (ω : Ω) : Mixed m d := (n:ℝ)⁻¹ • ∑ t : Fin n,
    Matrix.vecMulVec (vectorPartialSum e (t.val+1) ω).ofLp (s ((t.val:ℤ)+1) ω)
  let left (n : ℕ) (ω : Ω) : Mixed m d := (n:ℝ)⁻¹ • ∑ t : Fin n,
    Matrix.vecMulVec (vectorPartialSum e t.val ω).ofLp (s (t.val:ℤ) ω)
  let endpoint (n : ℕ) (ω : Ω) : Mixed m d :=
    (n:ℝ)⁻¹ • Matrix.vecMulVec (vectorPartialSum e n ω).ofLp (S (n:ℤ) ω).ofLp
  change WeakConvergesOuter (fun _ => P)
    (fun n ω => readout ((base n ω,right n ω),endpoint n ω)) (ν.map seed) at hLim
  refine ⟨ν,hLaw,J,hJ,hForward,?_⟩
  change WeakConvergesOuter (fun _ => P) (fun n ω => (base n ω,left n ω)) (ν.map seed)
  convert hLim using 1
  funext n ω
  change (base n ω,left n ω) = (base n ω,right n ω-endpoint n ω)
  rw [show left n ω = right n ω-endpoint n ω from johansen_mixed_left_grid_exact e s n ω]

end Hansen_METRICS.Ch16
