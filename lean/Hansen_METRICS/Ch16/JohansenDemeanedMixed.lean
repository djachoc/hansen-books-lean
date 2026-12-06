import Hansen_METRICS.Ch16.JohansenDeterministicSampleGrid
import Hansen_METRICS.Ch16.JohansenMixedTightness
import Hansen_METRICS.Ch16.ADFLagCross

/-! Demeaning preserves tightness of mixed Johansen moments. -/

noncomputable section

open Matrix Finset Filter MeasureTheory ProbabilityTheory
open AsymptoticStatistics
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace Hansen_METRICS.Ch16

set_option maxHeartbeats 650000 in
/-- ECON Theorem 16.22. The mean of an integrated path is bounded at its square-root scale.
The continuous path extension agrees with the exact left-grid mean. -/
theorem johansen_projected_walk_mean_bounded {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m d : ℕ} (e : VectorSeries Ω m)
    {ν : Measure (UnitPath m)} [IsProbabilityMeasure ν]
    (h : WeakConvergesOuter (fun _ => P) (normalizedPartialSumPath e) ν)
    (A : Matrix (Fin d) (Fin m) ℝ) (j : Fin d) :
    ADFBoundedInProb P (fun (n : ℕ) ω => (Real.sqrt (n:ℝ))⁻¹*((n:ℝ)⁻¹ * ∑ t : Fin n,
      (A *ᵥ (vectorPartialSum e t.val ω).ofLp) j)) := by
  obtain ⟨C,⟨M,hM⟩,hC⟩ := exists_continuous_unitPathIntegral_extension
    (m:=m) (w:=fun _ => 1) measurable_const (by norm_num : (0:ℝ) ≤ 1)
    (by norm_num : (0:ℝ) ≤ 1) (by simp)
  let f (w : UnitPath m) := (A *ᵥ (C w).ofLp) j
  have hf : Continuous f := by
    change Continuous (fun w => ∑ i : Fin m,A j i*(C w).ofLp i)
    exact continuous_finsetSum _ fun i _ => continuous_const.mul
      ((EuclideanSpace.proj (𝕜:=ℝ) i).continuous.comp hM.continuous)
  let _ : IsProbabilityMeasure (ν.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.measurable.aemeasurable).mpr inferInstance
  have hBound := johansen_bounded_of_outer_weak (h.map f hf hf.measurable.aemeasurable)
  apply hBound.mono
  filter_upwards [eventually_gt_atTop 0] with n hn
  apply ae_of_all
  intro ω
  apply le_of_eq
  apply congrArg abs
  let x (t : ℕ) := (Real.sqrt (n:ℝ))⁻¹ • vectorPartialSum e t ω
  let w := normalizedPartialSumPath e n ω
  change (Real.sqrt (n:ℝ))⁻¹*((n:ℝ)⁻¹*∑ t : Fin n,(A *ᵥ (vectorPartialSum e t.val ω).ofLp) j) =
    f w
  have hInt : C w = unitPathIntegral (fun _ => 1) 0 1 w :=
    hC (seriesStepPath_mem_measurableUnitPaths n x)
  have hEval (i : Fin m) : (C w).ofLp i =
      (n:ℝ)⁻¹ * ∑ t : Fin n,(x t.val).ofLp i := by
    rw [hInt]
    exact johansen_step_path_integral_coordinate n hn x i
  simp only [f,Matrix.mulVec,dotProduct,hEval,x,WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun t _ => by ring

/-- ECON Theorem 16.22. Removing the integrated sample mean leaves the stationary mixed
block tight because the two mean factors have opposite square-root scales. -/
theorem johansen_demeaning_preserves_mixed_bounded {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {s d : ℕ}
    (W : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin s) ℝ)
    (X : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin d) ℝ)
    (hK : ∀ i j, ADFBoundedInProb P (fun (n : ℕ) ω =>
      ((n:ℝ)⁻¹ • ((X n ω)ᵀ*W n ω)) i j))
    (hW : ∀ j, ADFBoundedInProb P (fun (n : ℕ) ω =>
      (Real.sqrt (n:ℝ))⁻¹*∑ t : Fin n,W n ω t j))
    (hX : ∀ i, ADFBoundedInProb P (fun (n : ℕ) ω =>
      (Real.sqrt (n:ℝ))⁻¹*((n:ℝ)⁻¹*∑ t : Fin n,X n ω t i))) :
    let X' (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin d) ℝ :=
      fun t j => X n ω t j-(n:ℝ)⁻¹*∑ a : Fin n,X n ω a j
    ∀ i j, ADFBoundedInProb P (fun (n : ℕ) ω => ((n:ℝ)⁻¹ • ((X' n ω)ᵀ*W n ω)) i j) := by
  intro X' i j
  apply ((hK i j).sub ((hX i).mul (hW j))).mono
  filter_upwards [eventually_gt_atTop 0] with n hn
  apply ae_of_all
  intro ω
  apply le_of_eq
  apply congrArg abs
  let c := (n:ℝ)⁻¹
  let u := c*∑ t : Fin n,X n ω t i
  let v := ∑ t : Fin n,W n ω t j
  let k := (Real.sqrt (n:ℝ))⁻¹
  have hk : k*k = c := by
    dsimp only [k,c]
    rw [← pow_two,inv_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
  change c*(∑ t : Fin n,(X n ω t i-u)*W n ω t j) =
    c*(∑ t : Fin n,X n ω t i*W n ω t j)-k*u*(k*v)
  simp only [sub_mul,sum_sub_distrib,← mul_sum]
  rw [← hk]
  ring

end Hansen_METRICS.Ch16
