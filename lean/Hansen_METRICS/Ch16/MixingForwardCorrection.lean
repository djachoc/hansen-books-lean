import Hansen_METRICS.Ch16.MixingForwardSample
import Hansen_METRICS.Ch16.ForwardProbabilityTransfer
import Hansen_PSE.Common.TendstoInMeasure

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Hansen_PSE.Common
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped ENNReal Topology Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.7. Square-root rescaling of a transfer coordinate is
negligible at any deterministic sequence of observation dates. -/
theorem mixingTransferCoord_divSqrt_small {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {z : VectorSeries Ω m} {r : ℝ}
    (h : StationaryMixingIncrements P z r) (j : Fin m) (t : ℕ → ℤ) :
    TendstoInMeasure P (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ * mixingTransferCoord P z j (t n) ω)
      atTop (fun _ => 0) :=
  forward_identDistrib_divSqrt_tendstoInMeasure (fun n => mixingTransferCoord_identDistrib h j (t n) 0)

private def forwardCoarseTransferError {m k : ℕ}
    (v : UnitPath m × EuclideanSpace ℝ (Fin (k+1) × Fin m)) :
    Matrix (Fin m) (Fin m) ℝ :=
  fun i j => ∑ t : Fin k, v.1 (unitTimeGrid k t.castSucc,i) *
    (v.2.ofLp (t.succ,j) - v.2.ofLp (t.castSucc,j))

private theorem continuous_forwardCoarseTransferError (m k : ℕ) :
    Continuous (forwardCoarseTransferError (m := m) (k := k)) := by
  apply continuous_matrix
  intro i j
  exact continuous_finsetSum _ fun (t : Fin k) _ =>
    ((lp.evalCLM ℝ (fun _ : UnitTime × Fin m => ℝ) ∞ (unitTimeGrid k t.castSucc,i)).continuous.comp
      continuous_fst).mul
      (((EuclideanSpace.proj (𝕜 := ℝ) (t.succ,j)).continuous.comp continuous_snd).sub
        ((EuclideanSpace.proj (𝕜 := ℝ) (t.castSucc,j)).continuous.comp continuous_snd))

/-- ECON Theorem 16.7. At every fixed coarse mesh, replacing the
integrator by its original increments gives a negligible error. -/
theorem mixingForward_coarse_transfer_small {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {z : VectorSeries Ω m} {r : ℝ}
    (h : StationaryMixingIncrements P z r) {ν : Measure (UnitPath m)} [IsProbabilityMeasure ν]
    (hF : WeakConvergesOuter (fun _ => P) (normalizedPartialSumPath z) ν) (k : ℕ) :
    let X := normalizedPartialSumPath z
    let W := normalizedPartialSumPath (mixingMartingaleIncrement P z)
    TendstoInMeasure P (fun n ω => unitForwardSum k (X n ω) (W n ω) -
      unitForwardSum k (X n ω) (X n ω)) atTop (fun _ => 0) := by
  intro X W
  let d (n : ℕ) (t : Fin (k+1)) := (seriesGridIndex n (unitTimeGrid k t)).val
  let T (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin (k+1) × Fin m) :=
    WithLp.toLp 2 (fun ij => (Real.sqrt n)⁻¹ * mixingTransferCoord P z ij.2 (d n ij.1) ω)
  have hT : TendstoInMeasure P T atTop (fun _ => 0) := by
    rw [tendstoInMeasure_euclideanSpace_iff_coord]
    intro ij
    exact mixingTransferCoord_divSqrt_small h ij.2 (fun n => d n ij.1)
  have hP := forward_append_inMeasure hF hT
  let f := forwardCoarseTransferError (m := m) (k := k)
  have hf := continuous_forwardCoarseTransferError m k
  let G (p : UnitPath m) : UnitPath m × EuclideanSpace ℝ (Fin (k+1) × Fin m) := (p,0)
  have hG : Measurable G := measurable_id.prodMk measurable_const
  let _ : IsProbabilityMeasure (ν.map G) :=
    (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).mpr inferInstance
  have hL := hP.continuous_comp hf
  have hMap : (ν.map G).map f = Measure.dirac (0 : Matrix (Fin m) (Fin m) ℝ) := by
    rw [Measure.map_map hf.measurable hG]
    have hZ : f ∘ G = fun _ => 0 := by
      funext p
      ext i j
      simp [f,G,forwardCoarseTransferError]
    rw [hZ,Measure.map_const,measure_univ,one_smul]
  rw [hMap] at hL
  have hSmall := forward_tendstoInMeasure_of_outer_dirac hL
  have hEq (n : ℕ) (ω : Ω) :
      f (X n ω,T n ω) = unitForwardSum k (X n ω) (W n ω) -
        unitForwardSum k (X n ω) (X n ω) := by
    ext i j
    have hD (t : Fin (k+1)) :
        W n ω (unitTimeGrid k t,j) = X n ω (unitTimeGrid k t,j) +
          (T n ω).ofLp (t,j) - (Real.sqrt n)⁻¹ * mixingTransferCoord P z j 0 ω := by
      change (Real.sqrt n)⁻¹ * (vectorPartialSum (mixingMartingaleIncrement P z) (d n t) ω).ofLp j =
        (Real.sqrt n)⁻¹ * (vectorPartialSum z (d n t) ω).ofLp j +
          (Real.sqrt n)⁻¹ * mixingTransferCoord P z j (d n t) ω -
          (Real.sqrt n)⁻¹ * mixingTransferCoord P z j 0 ω
      rw [mixingMartingale_partialSum_coord]
      ring
    simp only [f,forwardCoarseTransferError,Matrix.sub_apply,unitForwardSum]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro t _
    rw [hD t.succ,hD t.castSucc]
    ring
  exact TendstoInMeasure.congr_left
    (fun n => Eventually.of_forall (hEq n)) hSmall

set_option maxHeartbeats 1000000 in
/-- ECON Theorem 16.7. The boundary term in the summed coboundary identity
vanishes in probability. -/
theorem mixingForward_terminal_transfer_small {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {z : VectorSeries Ω m} {r : ℝ}
    (h : StationaryMixingIncrements P z r) {ν : Measure (UnitPath m)} [IsProbabilityMeasure ν]
    (hF : WeakConvergesOuter (fun _ => P) (normalizedPartialSumPath z) ν) :
    TendstoInMeasure (E := Matrix (Fin m) (Fin m) ℝ) P (fun (n : ℕ) ω => (fun i j => ((Real.sqrt n)⁻¹ *
      (vectorPartialSum z n ω).ofLp i) * ((Real.sqrt n)⁻¹ * mixingTransferCoord P z j (n:ℤ) ω) :
        Matrix (Fin m) (Fin m) ℝ)) atTop (fun _ => 0) := by
  let X := normalizedPartialSumPath z
  let T (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 (fun j => (Real.sqrt n)⁻¹ * mixingTransferCoord P z j (n:ℤ) ω)
  have hT : TendstoInMeasure P T atTop (fun _ => 0) := by
    rw [tendstoInMeasure_euclideanSpace_iff_coord]
    intro j
    exact mixingTransferCoord_divSqrt_small h j (fun n => (n:ℤ))
  have hP := forward_append_inMeasure hF hT
  let one : UnitTime := ⟨1, by simp [UnitTime]⟩
  let f (v : UnitPath m × EuclideanSpace ℝ (Fin m)) : Matrix (Fin m) (Fin m) ℝ :=
    fun i j => v.1 (one,i) * v.2.ofLp j
  have hf : Continuous f := by
    apply continuous_matrix
    intro i j
    exact ((lp.evalCLM ℝ (fun _ : UnitTime × Fin m => ℝ) ∞ (one,i)).continuous.comp
      continuous_fst).mul ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_snd)
  let G (p : UnitPath m) : UnitPath m × EuclideanSpace ℝ (Fin m) := (p,0)
  have hG : Measurable G := measurable_id.prodMk measurable_const
  let _ : IsProbabilityMeasure (ν.map G) :=
    (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).mpr inferInstance
  have hL := hP.continuous_comp hf
  have hMap : (ν.map G).map f = Measure.dirac (0 : Matrix (Fin m) (Fin m) ℝ) := by
    rw [Measure.map_map hf.measurable hG]
    have hZ : f ∘ G = fun _ => 0 := by
      funext p
      ext i j
      change p (one,i) * (0 : EuclideanSpace ℝ (Fin m)).ofLp j = 0
      simp
    rw [hZ,Measure.map_const,measure_univ,one_smul]
  rw [hMap] at hL
  have hEq (n : ℕ) (ω : Ω) :
      f (X n ω,T n ω) = fun i j =>
        ((Real.sqrt n)⁻¹ * (vectorPartialSum z n ω).ofLp i) *
          ((Real.sqrt n)⁻¹ * mixingTransferCoord P z j (n:ℤ) ω) := by
    ext i j
    have hn : (seriesGridIndex n one).val = n := by simp [seriesGridIndex_val,one]
    change ((Real.sqrt n)⁻¹ * (vectorPartialSum z (seriesGridIndex n one).val ω).ofLp i) *
        ((Real.sqrt n)⁻¹ * mixingTransferCoord P z j (n:ℤ) ω) = _
    rw [hn]
  exact TendstoInMeasure.congr_left
    (fun n => Eventually.of_forall (hEq n)) (forward_tendstoInMeasure_of_outer_dirac (E := Matrix (Fin m) (Fin m) ℝ) hL)

/-- ECON Theorem 16.7. The discrete correction matrices converge to the
one-sided covariance by the ergodic theorem coordinate by coordinate. -/
theorem mixingForward_correction_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {z : VectorSeries Ω m} {r : ℝ}
    (h : StationaryMixingIncrements P z r) :
    TendstoInMeasure (E := Matrix (Fin m) (Fin m) ℝ) P (fun (n : ℕ) ω => (fun i j => (n : ℝ)⁻¹ *
      ∑ t ∈ Finset.range n, mixingCoordinate z i ((t:ℤ)+1) ω *
        mixingTransferCoord P z j ((t:ℤ)+1) ω : Matrix (Fin m) (Fin m) ℝ))
        atTop (fun _ => ∑' l : ℕ, seriesLagCovariance P z (-(l:ℤ)-1)) := by
  let A : Matrix (Fin m) (Fin m) ℝ := ∑' l : ℕ, seriesLagCovariance P z (-(l:ℤ)-1)
  have hA (i j : Fin m) : A i j = ∑' l : ℕ, seriesLagCovariance P z (-(l:ℤ)-1) i j := by
    have hinj : Function.Injective (fun l : ℕ => -(l:ℤ)-1) := by
      intro x y he
      change -(x:ℤ)-1 = -(y:ℤ)-1 at he
      omega
    have hS (i j : Fin m) : Summable (fun l : ℕ => seriesLagCovariance P z (-(l:ℤ)-1) i j) :=
      (summable_abs_iff.mp ((stationaryMixingIncrements_endpoint h).1 i j)).comp_injective hinj
    have hSum : HasSum (fun l : ℕ => seriesLagCovariance P z (-(l:ℤ)-1))
        (Matrix.of fun i j => ∑' l : ℕ, seriesLagCovariance P z (-(l:ℤ)-1) i j) :=
      Pi.hasSum.mpr fun i => Pi.hasSum.mpr fun j => (hS i j).hasSum
    rw [show A = _ from hSum.tsum_eq]
    rfl
  apply tendstoInMeasure_of_tendsto_ae
  · intro n
    apply Measurable.aestronglyMeasurable
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    exact (Finset.measurable_fun_sum _ fun t _ =>
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp (h.measurable _)).mul
        ((mixingTransferCoord_measurable_integrable h j _).1.mono
          (Ch14.pastSigma_le h.measurable _) le_rfl)).const_mul _
  · filter_upwards [ae_all_iff.mpr fun i : Fin m =>
      ae_all_iff.mpr fun j : Fin m => mixingTransfer_product_ae_average h i j] with ω hω
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    change Tendsto _ atTop (𝓝 (A i j))
    rw [hA]
    exact hω i j

end Hansen_METRICS.Ch16
