import Hansen_METRICS.Ch16.VARSampleBlocks
import Hansen_METRICS.Ch16.StationaryCrossProduct
import Hansen_METRICS.Ch16.ADFJointLimit
import Hansen_METRICS.Ch16.ForwardSumExtensions
import Hansen_METRICS.Ch16.MartingaleFunctionalLimit

noncomputable section

open Filter Function Set MeasureTheory ProbabilityTheory Hansen_METRICS.Ch14 Hansen_PSE.Common Matrix
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Topology ENNReal Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.16. The normalized level-by-lag Gram converges to zero. -/
theorem vectorVAR_mixed_gram_tendsto {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m p : ℕ} {Y e : VectorSeries Ω m}
    {D : Fin p → Matrix (Fin m) (Fin m) ℝ} {F : Filtration ℤ mΩ}
    (hM : StationaryErgodicMDS P e F) (hY : ∀ t, Measurable (Y t))
    (hFourth : MemLp (e 0) 4 P) (hAR : stableVectorDifferenceAR P Y e D)
    (hBound : ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ t : ℤ,
      eLpNorm (fun ω => Y t ω - Y (t-1) ω) 2 P ≤ C) :
    TendstoInMeasure P (fun n => vectorVARSampleMixedGram p n Y) atTop (fun _ => 0) := by
  let s : ℤ := (p:ℤ)-1
  let P' := normalizedLevelPath (fun t => Y (t+s))
  let e' : VectorSeries Ω m := fun t => e (t+s)
  let G := (1-∑ j, D j)⁻¹
  have hM' : StationaryErgodicMDS P e' (adfShiftedFiltration F s) := adf_stationaryMDS_shift hM s
  obtain ⟨ν,hB,hF⟩ := theorem_16_1 e' (adfShiftedFiltration F s) hM'
  let _ : IsProbabilityMeasure ν := hB.probability
  let ν' := ν.map (brownianSpatialMap G)
  have hB' : IsVectorBrownianPathLaw (G*seriesLagCovariance P e' 0*Gᵀ) ν' :=
    vectorBrownianPathLaw_map_matrix (stationaryMDS_lagZero_posSemidef hM') hB G
  let _ : IsProbabilityMeasure ν' := hB'.probability
  have hLinear : WeakConvergesOuter (fun _ => P)
      (fun n ω => brownianSpatialMap G (normalizedPartialSumPath e' n ω)) ν' :=
    hF.map (brownianSpatialMap G) (brownianSpatialMap G).continuous (brownianSpatialMap G).continuous.measurable.aemeasurable
  have hX : WeakConvergesOuter (fun _ => P) P' ν' := by
    apply hLinear.slutsky_of_tendstoInOuterProbability_dist
    exact vectorVAR_level_paths_close hM hY hFourth hAR hBound s
  let η := Fintype.equivFin (Fin p × Fin m)
  let Z := vectorVARLag p Y
  let L : EuclideanSpace ℝ (Fin p × Fin m) →L[ℝ] EuclideanSpace ℝ (Fin (Fintype.card (Fin p × Fin m))) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (Fintype.card (Fin p × Fin m)) => ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i => EuclideanSpace.proj (𝕜 := ℝ) (η.symm i))
  let U (t : ℤ) (ω : Ω) := L (Z (t+(p:ℤ)) ω)
  have hZ (t : ℤ) : Measurable (Z t) := measurable_vectorVARLag hY p t
  have hU (t : ℤ) : Measurable (U t) := L.continuous.measurable.comp (hZ (t+(p:ℤ)))
  have hE := ergodicProcess_shift hZ (vectorVAR_lag_ergodic hM hY hAR hBound hFourth) (p:ℤ)
  have hErg : Ergodic seriesTimeShift (timeSeriesLaw P U) := by
    have h := theorem_14_5 (fun t => hZ (t+(p:ℤ))) hE
      (φ := fun z : ℕ → EuclideanSpace ℝ (Fin p × Fin m) => (L (z 0)).ofLp)
      ((PiLp.continuous_ofLp 2 _).measurable.comp (L.continuous.measurable.comp (measurable_pi_apply 0)))
    change ErgodicProcess P (fun t ω => (U t ω).ofLp)
    simpa only [U,Nat.cast_zero,sub_zero] using h
  obtain ⟨_,hLag⟩ := vectorVAR_lag_moment_predictability hM hAR hBound hFourth
  have hZI (t : ℤ) : Integrable (Z t) P := (hLag t).1.integrable (by norm_num)
  have hUI (t : ℤ) : Integrable (U t) P := L.integrable_comp (hZI (t+(p:ℤ)))
  have hMean (t : ℤ) : ∫ ω, U t ω ∂P = 0 := by
    change (∫ ω, L (Z (t+(p:ℤ)) ω) ∂P) = _
    rw [L.integral_comp_comm (hZI _),vectorVAR_lag_centered hM hY hFourth hAR hBound,map_zero]
  have h := theorem_16_12 P' U ν' hB'.tight hB'.continuous_paths hX hErg hU hUI hMean
  let unpack (C : Fin m → Fin (Fintype.card (Fin p × Fin m)) → ℝ) :
      Matrix (Fin m) (Fin p × Fin m) ℝ := fun i j => C i (η j)
  have hC : Continuous unpack := continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply (η j)).comp (continuous_apply i)
  let cross (n : ℕ) (ω : Ω) : Fin m → Fin (Fintype.card (Fin p × Fin m)) → ℝ :=
    fun i j => (n:ℝ)⁻¹ * ∑ t : Fin n, P' n ω (unitTimeGrid n t.succ,i) * (U ((t.val:ℤ)+1) ω).ofLp j
  have hCross : TendstoInMeasure P cross atTop (fun _ => 0) := h
  have hL : TendstoInMeasure P (fun n ω => unpack (cross n ω)) atTop (fun _ => unpack 0) :=
    tendstoInMeasure_comp_continuousAt_const (h := unpack) (Z := cross) (c := 0) hC.continuousAt hCross
  refine TendstoInMeasure.congr_left ?_ hL
  intro n
  filter_upwards [] with ω
  ext i j
  have hg (t : Fin n) : (seriesGridIndex n (unitTimeGrid n t.succ)).val = t.val+1 :=
    congrArg Fin.val (seriesGridIndex_unitTimeGrid n t.succ)
  have ht (t : Fin n) : (U ((t.val:ℤ)+1) ω).ofLp (η j) =
      vectorDifferenceLag Y ((t.val:ℤ)+p+1) ω j := by
    change (vectorVARLag p Y ((t.val:ℤ)+1+p) ω).ofLp (η.symm (η j)) = _
    rw [Equiv.symm_apply_apply,show (t.val:ℤ)+1+p = (t.val:ℤ)+p+1 by omega]
    rfl
  change (n:ℝ)⁻¹ * (∑ t : Fin n, ((Real.sqrt n)⁻¹ *
    (Y (((seriesGridIndex n (unitTimeGrid n t.succ)).val:ℤ)+s) ω).ofLp i) *
      (U ((t.val:ℤ)+1) ω).ofLp (η j)) = _
  simp only [vectorVARSampleMixedGram,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [hg,ht,show ((t.val+1:ℕ):ℤ)+s = (t.val:ℤ)+p by dsimp [s]; omega]
  ring

end Hansen_METRICS.Ch16
