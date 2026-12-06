import Hansen_METRICS.Ch16.BeveridgeNelson
import Hansen_METRICS.Ch16.GrangerRepresentation
import Hansen_METRICS.Ch16.StableCausalL2

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Function
open scoped Matrix Topology ENNReal

namespace Hansen_METRICS.Ch16

open scoped Matrix.Norms.L2Operator in
theorem granger_norm_entry_le {R : Type*} [RCLike R] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) R) (i j : Fin m) : ‖M i j‖ ≤ ‖M‖ := by
  let v : EuclideanSpace R (Fin m) := PiLp.single 2 j 1
  have hv : ‖v‖ = 1 := by simp [v, PiLp.norm_single]
  let L := Matrix.toEuclideanCLM (𝕜 := R) M
  have heq : (L v).ofLp i = M i j := by
    simp [L, v, Matrix.ofLp_toEuclideanCLM]
  rw [← heq]
  apply (PiLp.norm_apply_le (L v) i).trans
  change ‖L v‖ ≤ ‖L‖
  simpa only [hv, mul_one] using L.le_opNorm v

open scoped Matrix.Norms.L2Operator in
theorem granger_entry_abs_summable {R : Type*} [RCLike R] {m : ℕ}
    {M : ℕ → Matrix (Fin m) (Fin m) R} (hM : Summable (fun n => ‖M n‖)) :
    ∀ i j, Summable (fun n => ‖M n i j‖) :=
  fun i j => hM.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => granger_norm_entry_le (M n) i j)

section NormedMatrix
open scoped Matrix.Norms.L2Operator

theorem granger_abs_summable_of_entries {R : Type*} [RCLike R] {m : ℕ}
    {M : ℕ → Matrix (Fin m) (Fin m) R} (hM : ∀ i j, Summable (fun n => ‖M n i j‖)) :
    Summable (fun n => ‖M n‖) := by
  let E (i j : Fin m) := Matrix.single i j (1 : R)
  have hSum : Summable (fun n => ∑ i, ∑ j, ‖M n i j‖ * ‖E i j‖) :=
    summable_sum fun i _ => summable_sum fun j _ => (hM i j).mul_right _
  refine hSum.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  have hDecomp : M n = ∑ i, ∑ j, M n i j • E i j := by
    have he (i j : Fin m) : M n i j • E i j = Matrix.single i j (M n i j) := by
      ext i' j'
      simp [E, Matrix.single, Matrix.smul_apply, smul_eq_mul, mul_ite]
    simpa only [he] using Matrix.matrix_eq_sum_single (M n)
  calc
    ‖M n‖ = ‖∑ i, ∑ j, M n i j • E i j‖ := congrArg norm hDecomp
    _ ≤ ∑ i, ‖∑ j, M n i j • E i j‖ := norm_sum_le _ _
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      simpa only [norm_smul] using norm_sum_le Finset.univ (fun j => M n i j • E i j)

end NormedMatrix

open scoped Matrix.Norms.Frobenius in
private theorem granger_frobenius_summable_of_entries {m : ℕ}
    {M : ℕ → Matrix (Fin m) (Fin m) ℝ} (hM : ∀ i j, Summable (fun n => ‖M n i j‖)) :
    Summable (fun n => ‖M n‖) := by
  let E (i j : Fin m) := Matrix.single i j (1 : ℝ)
  have hSum : Summable (fun n => ∑ i, ∑ j, ‖M n i j‖ * ‖E i j‖) :=
    summable_sum fun i _ => summable_sum fun j _ => (hM i j).mul_right _
  refine hSum.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  have hDecomp : M n = ∑ i, ∑ j, M n i j • E i j := by
    have he (i j : Fin m) : M n i j • E i j = Matrix.single i j (M n i j) := by
      ext i' j'
      simp [E, Matrix.single, Matrix.smul_apply, smul_eq_mul, mul_ite]
    simpa only [he] using Matrix.matrix_eq_sum_single (M n)
  calc
    ‖M n‖ = ‖∑ i, ∑ j, M n i j • E i j‖ := congrArg norm hDecomp
    _ ≤ ∑ i, ‖∑ j, M n i j • E i j‖ := norm_sum_le _ _
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      simpa only [norm_smul] using norm_sum_le Finset.univ (fun j => M n i j • E i j)

open scoped Matrix.Norms.Frobenius in
private theorem granger_entries_summable_of_frobenius {m : ℕ}
    {M : ℕ → Matrix (Fin m) (Fin m) ℝ} (hM : Summable (fun n => ‖M n‖)) :
    ∀ i j, Summable (fun n => ‖M n i j‖) := by
  intro i j
  refine hM.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp_rw [Real.rpow_two]
  exact Real.le_sqrt_of_sq_le
    ((Finset.single_le_sum (fun k _ => sq_nonneg ‖M n i k‖) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ => sq_nonneg ‖M n k l‖)
        (Finset.mem_univ i)))

open scoped Matrix.Norms.L2Operator in
/-- ECON Theorem 16.18. Apply the checked two-sided stable recurrence theorem using the operator norm. -/
theorem granger_stable_filter {Ω : Type*} [MeasurableSpace Ω]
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
  obtain ⟨C, hC, hDisk, hRep, hStat⟩ := stable_vectorL2_causal_solution A
    (granger_frobenius_summable_of_entries (granger_entry_abs_summable hA))
    hInv U e hBound he hEq
  exact ⟨C, granger_abs_summable_of_entries (granger_entries_summable_of_frobenius hC),
    hDisk, hRep, hStat⟩

section L2
open scoped Matrix.Norms.L2Operator

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}

def grangerWoldCLM (A : Matrix (Fin m) (Fin m) ℝ) : TimeSeriesL2 P m →L[ℝ] TimeSeriesL2 P m :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ) A).compLpL 2 P

theorem granger_wold_map_sub (A : Matrix (Fin m) (Fin m) ℝ) (U V : TimeSeriesL2 P m) :
    woldApply A (U-V) = woldApply A U - woldApply A V :=
  (grangerWoldCLM (P := P) A).map_sub U V

theorem granger_wold_map_add (A : Matrix (Fin m) (Fin m) ℝ) (U V : TimeSeriesL2 P m) :
    woldApply A (U+V) = woldApply A U + woldApply A V :=
  (grangerWoldCLM (P := P) A).map_add U V

theorem granger_wold_zero (X : TimeSeriesL2 P m) :
    woldApply (0 : Matrix (Fin m) (Fin m) ℝ) X = 0 := by
  apply Lp.ext
  filter_upwards [(Matrix.toEuclideanCLM (𝕜 := ℝ) (0 : Matrix (Fin m) (Fin m) ℝ)).coeFn_compLp X,
    Lp.coeFn_zero (E := EuclideanSpace ℝ (Fin m)) (p := 2) (μ := P)] with ω h₁ h₂
  change (woldApply 0 X) ω = _
  change (woldApply 0 X) ω = _ at h₁
  rw [h₁, h₂]
  simp

theorem granger_wold_one (X : TimeSeriesL2 P m) :
    woldApply (1 : Matrix (Fin m) (Fin m) ℝ) X = X := by
  apply Lp.ext
  filter_upwards [(Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin m) (Fin m) ℝ)).coeFn_compLp X]
    with ω h
  change (woldApply 1 X) ω = X ω
  change (woldApply 1 X) ω = _ at h
  rw [h]
  apply PiLp.ext
  intro j
  simp

theorem granger_wold_mul (A B : Matrix (Fin m) (Fin m) ℝ) (X : TimeSeriesL2 P m) :
    woldApply (A * B) X = woldApply A (woldApply B X) := by
  apply Lp.ext
  filter_upwards [(Matrix.toEuclideanCLM (𝕜 := ℝ) (A*B)).coeFn_compLp X,
    (Matrix.toEuclideanCLM (𝕜 := ℝ) B).coeFn_compLp X,
    (Matrix.toEuclideanCLM (𝕜 := ℝ) A).coeFn_compLp (woldApply B X)] with ω h₁ h₂ h₃
  change (woldApply (A*B) X) ω = (woldApply A (woldApply B X)) ω
  change (woldApply (A*B) X) ω = _ at h₁
  change (woldApply A (woldApply B X)) ω = _ at h₃
  rw [h₁, h₃]
  change (woldApply B X) ω = _ at h₂
  rw [h₂]
  apply PiLp.ext
  intro j
  simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec]

theorem granger_wold_neg (A : Matrix (Fin m) (Fin m) ℝ) (X : TimeSeriesL2 P m) :
    woldApply (-A) X = -woldApply A X := by
  simpa only [neg_add_cancel, granger_wold_zero, eq_neg_iff_add_eq_zero] using
    (woldApply_add (-A) A X).symm

theorem granger_wold_norm (A : Matrix (Fin m) (Fin m) ℝ) (X : TimeSeriesL2 P m) :
    ‖woldApply A X‖ ≤ ‖A‖ * ‖X‖ :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ) A).norm_compLp_le X

def grangerWoldCoefficientCLM (X : TimeSeriesL2 P m) :
    Matrix (Fin m) (Fin m) ℝ →L[ℝ] TimeSeriesL2 P m := by
  let L : Matrix (Fin m) (Fin m) ℝ →ₗ[ℝ] TimeSeriesL2 P m := {
    toFun := fun A => woldApply A X
    map_add' := fun A B => woldApply_add A B X
    map_smul' := by
      intro c A
      apply Lp.ext
      filter_upwards [(Matrix.toEuclideanCLM (𝕜 := ℝ) (c • A)).coeFn_compLp X,
        (Matrix.toEuclideanCLM (𝕜 := ℝ) A).coeFn_compLp X,
        Lp.coeFn_smul c (woldApply A X)] with ω h₁ h₂ h₃
      change (woldApply (c • A) X) ω = (c • woldApply A X) ω
      change (woldApply (c • A) X) ω = _ at h₁
      rw [h₁, h₃]
      change (woldApply A X) ω = _ at h₂
      change _ = c • (woldApply A X) ω
      rw [h₂, map_smul, smul_apply]
    }
  exact L.mkContinuous ‖X‖ (fun A => (granger_wold_norm A X).trans_eq (mul_comm _ _))

theorem granger_wold_constant [IsFiniteMeasure P] (A : Matrix (Fin m) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    woldApply A (constantTimeSeriesL2 P x) =
      constantTimeSeriesL2 P ((Matrix.toEuclideanCLM (𝕜 := ℝ) A) x) := by
  apply Lp.ext
  filter_upwards [(Matrix.toEuclideanCLM (𝕜 := ℝ) A).coeFn_compLp (constantTimeSeriesL2 P x),
    (memLp_const (μ := P) x).coeFn_toLp,
    (memLp_const (μ := P) ((Matrix.toEuclideanCLM (𝕜 := ℝ) A) x)).coeFn_toLp] with ω h₁ h₂ h₃
  exact h₁.trans (congrArg _ h₂ |>.trans h₃.symm)

theorem granger_wold_constant_sub [IsFiniteMeasure P] (x y : EuclideanSpace ℝ (Fin m)) :
    constantTimeSeriesL2 P x - constantTimeSeriesL2 P y = constantTimeSeriesL2 P (x-y) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (constantTimeSeriesL2 P x) (constantTimeSeriesL2 P y),
    (memLp_const (μ := P) x).coeFn_toLp, (memLp_const (μ := P) y).coeFn_toLp,
    (memLp_const (μ := P) (x-y)).coeFn_toLp] with ω h₁ h₂ h₃ h₄
  change (constantTimeSeriesL2 P x - constantTimeSeriesL2 P y) ω =
    (constantTimeSeriesL2 P (x-y)) ω
  exact h₁.trans (congrArg₂ (· - ·) h₂ h₃ |>.trans h₄.symm)

end L2

end Hansen_METRICS.Ch16
