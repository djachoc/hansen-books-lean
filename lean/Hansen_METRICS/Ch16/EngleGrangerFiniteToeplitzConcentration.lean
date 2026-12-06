import Hansen_METRICS.Ch16.EngleGrangerToeplitzNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

noncomputable section

open Filter MeasureTheory Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. A finite band covering the lags provides a deterministic operator
norm bound for the Toeplitz matrix, without reference to other lags. -/
theorem engleGranger_toeplitz_norm_le_band (g : ℤ → ℝ) (q : ℕ)
    (A : Finset ℤ) (hA : ∀ i j : Fin q, ((i.val : ℤ)-j.val) ∈ A) :
    ‖(show Matrix (Fin q) (Fin q) ℝ from fun i j => g ((i.val : ℤ)-j.val))‖ ≤
      ∑ t ∈ A, |g t| := by
  have hFin (e : Fin q ↪ ℤ) (he : ∀ i, e i ∈ A) :
      (∑ i : Fin q, |g (e i)|) ≤ ∑ t ∈ A, |g t| := by
    calc
      _ = ∑ t ∈ (Finset.univ : Finset (Fin q)).map e, |g t| := by rw [Finset.sum_map]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (fun t ht => by obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp ht; exact he i)
        (fun _ _ _ => abs_nonneg _)
  apply engleGranger_operatorNorm_le_row_col_abs _ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  · intro i
    exact hFin ⟨fun j => (i.val : ℤ)-j.val, fun x y h => by apply Fin.ext; dsimp at h; omega⟩ (hA i)
  · intro j
    exact hFin ⟨fun i => (i.val : ℤ)-j.val, fun x y h => by apply Fin.ext; dsimp at h; omega⟩ (fun i => hA i j)

/-- ECON Theorem 16.20. A finite lag band transfers an entrywise first absolute moment bound
to vanishing Toeplitz operator error. The dimension can grow with n. -/
theorem engleGranger_toeplitz_tendstoInMeasure_of_lag_abs_integral {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (q : ℕ → ℕ) (A : ℕ → Finset ℤ) (g : ℕ → ℤ → Ω → ℝ) (D : ℕ → ℝ)
    (hA : ∀ n (i j : Fin (q n)), ((i.val : ℤ)-j.val) ∈ A n)
    (hg : ∀ n t, t ∈ A n → Integrable (g n t) P)
    (hD : ∀ n t, t ∈ A n → (∫ ω, |g n t ω| ∂P) ≤ D n)
    (hRate : Tendsto (fun n => ((A n).card : ℝ)*D n) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω => ‖(show Matrix (Fin (q n)) (Fin (q n)) ℝ from
      fun i j => g n ((i.val : ℤ)-j.val) ω)‖) atTop (fun _ => 0) := by
  let E (n : ℕ) (ω : Ω) := ∑ t ∈ A n, |g n t ω|
  have hEn (n : ℕ) (ω : Ω) : 0 ≤ E n ω := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hEint (n : ℕ) : Integrable (E n) P :=
    integrable_finsetSum _ (fun t ht => (hg n t ht).abs)
  have hEbd (n : ℕ) : (∫ ω, |E n ω| ∂P) ≤ ((A n).card : ℝ)*D n := by
    simp_rw [abs_of_nonneg (hEn n _)]
    unfold E
    rw [integral_finsetSum _ (fun t ht => (hg n t ht).abs)]
    exact (Finset.sum_le_sum (hD n)).trans_eq (by simp only [Finset.sum_const,nsmul_eq_mul])
  have hElim : Tendsto (fun n => ∫ ω, |E n ω| ∂P) atTop (𝓝 0) :=
    squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) hEbd hRate
  have h := adf_tendstoInMeasure_zero_of_integral (Eventually.of_forall hEint) hElim
  rw [adf_tendstoInMeasure_zero_iff] at h ⊢
  intro ε hε η hη
  filter_upwards [h ε hε η hη] with n hn
  apply (measure_mono ?_).trans hn
  intro ω hω
  let W : Matrix (Fin (q n)) (Fin (q n)) ℝ := fun i j => g n ((i.val : ℤ)-j.val) ω
  change ε ≤ |‖W‖| at hω
  change ε ≤ |E n ω|
  rw [abs_of_nonneg (norm_nonneg _)] at hω
  rw [abs_of_nonneg (hEn n ω)]
  exact hω.trans (engleGranger_toeplitz_norm_le_band (fun t => g n t ω) (q n) (A n) (hA n))

/-- ECON Theorem 16.20. The first absolute moment is bounded by the root second moment
under a probability measure. -/
theorem engleGranger_integral_abs_le_sqrt_of_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : MemLp f 2 P) :
    (∫ ω, |f ω| ∂P) ≤ Real.sqrt (∫ ω, (f ω)^2 ∂P) := by
  have h := eLpNorm_le_eLpNorm_of_exponent_le (μ := P) (f := f) (p := 1) (q := 2) one_le_two
  have h' := ENNReal.toReal_mono hf.eLpNorm_ne_top h
  rw [toReal_eLpNorm, toReal_eLpNorm, lpNorm_one_eq_integral_norm hf.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num : (2:ℝ≥0∞) ≠ 0) (by simp) hf.aestronglyMeasurable] at h'
  norm_num [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs, Real.sqrt_eq_rpow] at h' ⊢
  exact h'

end Hansen_METRICS.Ch16
