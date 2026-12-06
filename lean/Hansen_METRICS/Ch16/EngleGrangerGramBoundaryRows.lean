import Hansen_METRICS.Ch16.ADFProbabilityTools
import Hansen_METRICS.AppB.AlgebraicAndMomentInequalities

noncomputable section

open Filter MeasureTheory Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. Masking rows removes a positive Gram matrix whose operator norm is
bounded by the sum of squares in the removed rows. -/
theorem engleGranger_gram_remove_rows_bound {n q : ℕ}
    (X : Matrix (Fin n) (Fin q) ℝ) (s : Finset (Fin n)) :
    let Y : Matrix (Fin n) (Fin q) ℝ := fun i j => if i ∈ s then 0 else X i j
    ‖Xᵀ*X - Yᵀ*Y‖ ≤ ∑ i ∈ s, ∑ j, (X i j)^2 := by
  intro Y
  let Z : Matrix (Fin n) (Fin q) ℝ := fun i j => if i ∈ s then X i j else 0
  have hP : Xᵀ*X - Yᵀ*Y = Zᵀ*Z := by
    ext j k
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ s <;> simp [Y, Z, hi]
  have hZNorm := (Hansen_METRICS.AppB.result_norm_equivalence_b_20 Z).1
  change ‖Z‖ ≤ @Norm.norm _ Matrix.frobeniusNormedAddCommGroup.toNorm Z at hZNorm
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow] at hZNorm
  simp only [Real.rpow_two,Real.norm_eq_abs,sq_abs] at hZNorm
  rw [hP, ← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose_mul_self, ← sq]
  have hS : 0 ≤ ∑ i : Fin n, ∑ j : Fin q, (Z i j)^2 := Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => sq_nonneg _
  have hMajor : ‖Z‖^2 ≤ ∑ i : Fin n, ∑ j : Fin q, (Z i j)^2 := by
    calc
      _ ≤ (Real.sqrt (∑ i : Fin n, ∑ j : Fin q, (Z i j)^2))^2 :=
        pow_le_pow_left₀ (norm_nonneg _) hZNorm 2
      _ = _ := Real.sq_sqrt hS
  apply hMajor.trans_eq
  calc
    _ = ∑ i : Fin n, if i ∈ s then ∑ j, (X i j)^2 else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ s <;> simp [Z,hi]
    _ = _ := by
      rw [← Finset.sum_filter]
      congr 1
      ext i
      simp

/-- ECON Theorem 16.20. Removing at most O(q) rows from a positive lag
Gram costs o_p(1) in operator norm when `q²/n` vanishes and the design
entries have uniformly bounded second moments. -/
theorem engleGranger_gram_remove_growing_boundary_tendsto {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (N q : ℕ → ℕ) (X : (n : ℕ) → Ω → Matrix (Fin (N n)) (Fin (q n)) ℝ)
    (s : ∀ n, Finset (Fin (N n))) {C B : ℝ} (hB : 0 ≤ B)
    (hCard : ∀ n, ((s n).card : ℝ) ≤ C*(q n : ℝ))
    (hI : ∀ n i j, Integrable (fun ω => (X n ω i j)^2) P)
    (hM : ∀ n i j, (∫ ω, (X n ω i j)^2 ∂P) ≤ B)
    (hRate : Tendsto (fun n : ℕ => (q n : ℝ)^2/n) atTop (𝓝 0)) :
    let Y (n : ℕ) (ω : Ω) : Matrix (Fin (N n)) (Fin (q n)) ℝ :=
      fun i j => if i ∈ s n then 0 else X n ω i j
    TendstoInMeasure P (fun (n : ℕ) ω => ‖(n : ℝ)⁻¹ • ((X n ω)ᵀ*X n ω - (Y n ω)ᵀ*Y n ω)‖)
      atTop (fun _ => 0) := by
  intro Y
  let E (n : ℕ) (ω : Ω) := (n : ℝ)⁻¹ * ∑ i ∈ s n, ∑ j, (X n ω i j)^2
  have hEn (n : ℕ) (ω : Ω) : 0 ≤ E n ω := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
  have hI' : ∀ n, Integrable (E n) P := fun n =>
    (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI n i j).const_mul _
  have hM' (n : ℕ) : (∫ ω, |E n ω| ∂P) ≤ (C*B)*((q n : ℝ)^2/n) := by
    simp_rw [abs_of_nonneg (hEn _ _)]
    unfold E
    rw [integral_const_mul, integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hI n i j)]
    simp_rw [integral_finsetSum _ (fun j _ => hI n _ j)]
    apply (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))).trans_eq
      (show (n : ℝ)⁻¹ * (C*(q n : ℝ)*((q n : ℝ)*B)) = (C*B)*((q n : ℝ)^2/n) by
        rw [div_eq_mul_inv]; ring)
    calc
      _ ≤ ∑ _i ∈ s n, ∑ _j : Fin (q n), B := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hM n i j
      _ = ((s n).card : ℝ)*((q n : ℝ)*B) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hCard n) (mul_nonneg (Nat.cast_nonneg _) hB)
  have hMlim : Tendsto (fun n => ∫ ω, |E n ω| ∂P) atTop (𝓝 0) := by
    have hC := hRate.const_mul (C*B)
    simp only [mul_zero] at hC
    exact squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) hM' hC
  have hlim := adf_tendstoInMeasure_zero_of_integral (Eventually.of_forall hI') hMlim
  rw [adf_tendstoInMeasure_zero_iff] at hlim ⊢
  intro ε hε η hη
  filter_upwards [hlim ε hε η hη] with n hn
  refine (measure_mono ?_).trans hn
  intro ω hω
  change ε ≤ |‖(n : ℝ)⁻¹ • ((X n ω)ᵀ*X n ω - (Y n ω)ᵀ*Y n ω)‖| at hω
  rw [abs_of_nonneg (norm_nonneg _), norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))] at hω
  change ε ≤ |E n ω|
  rw [abs_of_nonneg (hEn n ω)]
  exact hω.trans (mul_le_mul_of_nonneg_left (engleGranger_gram_remove_rows_bound (X n ω) (s n))
    (inv_nonneg.mpr (Nat.cast_nonneg n)))

end Hansen_METRICS.Ch16
