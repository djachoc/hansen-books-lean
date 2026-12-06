import Hansen_METRICS.Ch15.VectorWoldInverse
import Hansen_METRICS.Ch16.BeveridgeNelsonDecomposition

noncomputable section

open MeasureTheory
open scoped Matrix Matrix.Norms.Frobenius

namespace Hansen_METRICS.Ch16

private theorem summable_euclidean_operator_norm {m : ℕ}
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ} (hA : Summable (fun j => ‖A j‖)) :
    Summable (fun j => ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A j)‖) := by
  let T := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
  let B (i j : Fin m) := Matrix.single i j (1 : ℝ)
  have h (M : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) : ‖M i j‖ ≤ ‖M‖ := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    simp_rw [Real.rpow_two]
    exact Real.le_sqrt_of_sq_le
      ((Finset.single_le_sum (fun k _ => sq_nonneg ‖M i k‖) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ => sq_nonneg ‖M k l‖)
          (Finset.mem_univ i)))
  have hSum : Summable (fun n => ∑ i, ∑ j, ‖A n‖ * ‖T (B i j)‖) :=
    summable_sum fun _ _ => summable_sum fun _ _ => hA.mul_right _
  refine hSum.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  have hDecomp : A n = ∑ i, ∑ j, A n i j • B i j := by
    have hSingle (i j : Fin m) : Matrix.single i j (A n i j) = A n i j • B i j := by
      ext a b
      simp [B, Matrix.single, Matrix.smul_apply, smul_eq_mul, mul_ite]
    simpa only [hSingle] using Matrix.matrix_eq_sum_single (A n)
  change ‖T (A n)‖ ≤ _
  rw [hDecomp]
  simp only [map_sum, map_smul]
  rw [← hDecomp]
  calc
    _ ≤ ∑ i, ‖∑ j, A n i j • T (B i j)‖ := norm_sum_le _ _
    _ ≤ _ := Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j _ => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (h (A n) i j) (norm_nonneg _))

private def causalLpCoordinate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    (i : Fin m) : TimeSeriesL2 P m →L[ℝ] Lp ℝ 2 P :=
  (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin m => ℝ) i).compLpL 2 P

private theorem causalLpCoordinate_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} (i : Fin m) (U : TimeSeriesL2 P m) :
    ∀ᵐ ω ∂P, causalLpCoordinate i U ω = (U ω).ofLp i :=
  ContinuousLinearMap.coeFn_compLpL _ _

set_option maxHeartbeats 900000 in
private theorem causalLpCoordinate_apply {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (U : TimeSeriesL2 P m) (i : Fin m) :
    causalLpCoordinate i (woldApply A U) = ∑ j, A i j • causalLpCoordinate j U := by
  apply Lp.ext
  have hU : ∀ᵐ ω ∂P, ∀ j : Fin m, causalLpCoordinate j U ω = (U ω).ofLp j :=
    ae_all_iff.mpr fun j => causalLpCoordinate_ae j U
  have hTerms : ∀ᵐ ω ∂P, ∀ j : Fin m, (A i j • causalLpCoordinate j U) ω =
      A i j • (causalLpCoordinate j U ω) :=
    ae_all_iff.mpr fun j => Lp.coeFn_smul (A i j) (causalLpCoordinate j U)
  filter_upwards [hU, hTerms, causalLpCoordinate_ae i (woldApply A U),
    (Matrix.toEuclideanCLM (𝕜 := ℝ) A).coeFn_compLp U,
    Lp.coeFn_finsetSum (s := Finset.univ) (f := fun j => A i j • causalLpCoordinate j U)]
    with ω hu hTerms hLeft hA hRight
  change (woldApply A U) ω = _ at hA
  change causalLpCoordinate i (woldApply A U) ω = ((woldApply A U) ω).ofLp i at hLeft
  rw [hLeft, hA, hRight, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [hTerms, hu, smul_eq_mul]

set_option maxHeartbeats 1100000 in
/-- In a stable vector recurrence, a uniform two-sided L² bound selects
the absolutely summable causal solution. With stationary forcing this
solution is strictly stationary. -/
theorem stable_vectorL2_causal_solution {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ}
    (A : ℕ → Matrix (Fin m) (Fin m) ℝ) (hA : Summable (fun j => ‖A j‖))
    (hInv : ∀ z : ℂ, ‖z‖ ≤ 1 →
      IsUnit ((∑' j : ℕ, z ^ j • (A j).map Complex.ofReal).det))
    (U e : ℤ → TimeSeriesL2 P m) (hBound : ∃ D : ℝ, ∀ t, ‖U t‖ ≤ D)
    (he : StrictStationaryL2 e)
    (hEq : ∀ t : ℤ, HasSum (fun j : ℕ => woldApply (A j) (U (t-j))) (e t)) :
    ∃ C : ℕ → Matrix (Fin m) (Fin m) ℝ, Summable (fun j => ‖C j‖) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → (∑' j : ℕ, z ^ j • (C j).map Complex.ofReal) =
        (∑' j : ℕ, z ^ j • (A j).map Complex.ofReal)⁻¹) ∧
      (∀ t : ℤ, HasSum (fun j : ℕ => woldApply (C j) (e (t-j))) (U t)) ∧
      StrictStationaryL2 U := by
  obtain ⟨C, hC, hDisk, hInverse⟩ :=
    Ch15.stable_filter_causal_solution (H := Lp ℝ 2 P) A hA hInv
  let x (t : ℤ) (i : Fin m) := causalLpCoordinate i (U t)
  let f (t : ℤ) (i : Fin m) := causalLpCoordinate i (e t)
  have hCoordBound : ∃ D : ℝ, ∀ t i, ‖x t i‖ ≤ D := by
    obtain ⟨D, hD⟩ := hBound
    refine ⟨(∑ i : Fin m, ‖causalLpCoordinate (P := P) i‖) * max D 0, fun t i => ?_⟩
    exact ((causalLpCoordinate i).le_opNorm (U t)).trans
      (mul_le_mul (Finset.single_le_sum (fun j _ => norm_nonneg
        (causalLpCoordinate (P := P) j)) (Finset.mem_univ i))
        ((hD t).trans (le_max_left D 0)) (norm_nonneg _) (Finset.sum_nonneg fun j _ => norm_nonneg _))
  have hCoordEq (t : ℤ) (i : Fin m) :
      HasSum (fun k : ℕ => ∑ j, A k i j • x (t-k) j) (f t i) := by
    simpa only [causalLpCoordinate_apply, x, f] using (hEq t).mapL (causalLpCoordinate i)
  have hFiltered := hInverse x f hCoordBound hCoordEq
  have hCOp := summable_euclidean_operator_norm hC
  have hSeries (t : ℤ) : Summable (fun j : ℕ => woldApply (C j) (e (t-j))) := by
    refine (hCOp.mul_right ‖e 0‖).of_norm_bounded fun j => ?_
    have hNorm : ‖e (t-(j : ℤ))‖ = ‖e 0‖ := by
      simp only [Lp.norm_def, (stationary_L2_identDistrib e he (t-j)).eLpNorm_eq]
    rw [← hNorm]
    exact (Matrix.toEuclideanCLM (𝕜 := ℝ) (C j)).norm_compLp_le (e (t-j))
  have hRep (t : ℤ) : HasSum (fun j : ℕ => woldApply (C j) (e (t-j))) (U t) := by
    let S := ∑' j : ℕ, woldApply (C j) (e (t-j))
    have hProj (i : Fin m) : causalLpCoordinate i S = causalLpCoordinate i (U t) := by
      have hs := (hSeries t).hasSum.mapL (causalLpCoordinate i)
      simp only [causalLpCoordinate_apply] at hs
      exact (hs.tsum_eq.symm.trans (hFiltered t i).tsum_eq)
    have hEq : S = U t := by
      apply Lp.ext
      have hCoordAE (a : TimeSeriesL2 P m) : ∀ᵐ ω ∂P, ∀ i : Fin m,
          causalLpCoordinate i a ω = (a ω).ofLp i :=
        ae_all_iff.mpr fun i => causalLpCoordinate_ae i a
      filter_upwards [hCoordAE S, hCoordAE (U t)] with ω hs hu
      apply PiLp.ext
      intro i
      rw [← hs i, hProj, hu i]
    exact hEq ▸ (hSeries t).hasSum
  exact ⟨C, hC, hDisk, hRep, strictlyStationary_wold_filter C e U hCOp he hRep⟩

end Hansen_METRICS.Ch16
