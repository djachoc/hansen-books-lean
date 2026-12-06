import Hansen_METRICS.Ch16.EngleGrangerGramBoundaryRows

noncomputable section

open Filter MeasureTheory Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. The total absolute entry change from omitting
boundary rows is bounded by the lag dimension times their squared energy. -/
theorem engleGranger_gram_remove_rows_l1_bound {n q : ℕ}
    (X : Matrix (Fin n) (Fin q) ℝ) (s : Finset (Fin n)) :
    let Y : Matrix (Fin n) (Fin q) ℝ := fun i j => if i ∈ s then 0 else X i j
    (∑ j, ∑ k, |(Xᵀ*X-Yᵀ*Y) j k|) ≤ (q:ℝ)*∑ i ∈ s, ∑ j, (X i j)^2 := by
  intro Y
  have hEntry (j k : Fin q) : (Xᵀ*X-Yᵀ*Y) j k = ∑ i ∈ s, X i j * X i k := by
    simp only [Matrix.sub_apply,Matrix.mul_apply,Matrix.transpose_apply,← Finset.sum_sub_distrib]
    calc
      _ = ∑ i : Fin n, if i ∈ s then X i j * X i k else 0 := by
        exact Finset.sum_congr rfl fun i _ => by by_cases hi : i ∈ s <;> simp [Y,hi]
      _ = _ := by
        rw [← Finset.sum_filter]
        simp
  have hProd (i : Fin n) (j k : Fin q) : |X i j * X i k| ≤ ((X i j)^2+(X i k)^2)/2 := by
    rw [abs_mul]
    nlinarith only [sq_nonneg (|X i j|-|X i k|),sq_abs (X i j),sq_abs (X i k)]
  calc
    _ ≤ ∑ j : Fin q, ∑ k : Fin q, ∑ i ∈ s, |X i j*X i k| := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro k _
      rw [hEntry]
      exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ s, ∑ j : Fin q, ∑ k : Fin q, |X i j*X i k| := by
      calc
        _ = ∑ j : Fin q, ∑ i ∈ s, ∑ k : Fin q, |X i j*X i k| := by
          exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ ≤ ∑ i ∈ s, ∑ j : Fin q, ∑ k : Fin q, ((X i j)^2+(X i k)^2)/2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hProd i j k
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        div_eq_mul_inv,← Finset.sum_mul,← Finset.mul_sum]
      ring

/-- ECON Theorem 16.20. The total absolute entry error from masking O(q)
rows of the sample lag Gram vanishes when q³/n tends to zero. -/
theorem engleGranger_gram_remove_growing_boundary_l1_tendsto {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (N q : ℕ → ℕ) (X : (n : ℕ) → Ω → Matrix (Fin (N n)) (Fin (q n)) ℝ)
    (s : ∀ n, Finset (Fin (N n))) {C B : ℝ} (hB : 0 ≤ B)
    (hCard : ∀ n, ((s n).card : ℝ) ≤ C*(q n : ℝ))
    (hI : ∀ n i j, Integrable (fun ω => (X n ω i j)^2) P)
    (hM : ∀ n i j, (∫ ω, (X n ω i j)^2 ∂P) ≤ B)
    (hRate : Tendsto (fun n : ℕ => (q n : ℝ)^3/n) atTop (𝓝 0)) :
    let Y (n : ℕ) (ω : Ω) : Matrix (Fin (N n)) (Fin (q n)) ℝ :=
      fun i j => if i ∈ s n then 0 else X n ω i j
    TendstoInMeasure P (fun (n : ℕ) ω =>
      ∑ i, ∑ j, |((n:ℝ)⁻¹ • ((X n ω)ᵀ*X n ω - (Y n ω)ᵀ*Y n ω)) i j|) atTop (fun _ => 0) := by
  intro Y
  let E (n : ℕ) (ω : Ω) := ((n:ℝ)⁻¹*(q n:ℝ)) * ∑ i ∈ s n, ∑ j, (X n ω i j)^2
  have hEn (n : ℕ) (ω : Ω) : 0 ≤ E n ω := by
    dsimp [E]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
  have hEint (n : ℕ) : Integrable (E n) P :=
    (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI n i j).const_mul _
  have hAbs (n : ℕ) : (∫ ω, |E n ω| ∂P) ≤ (C*B)*((q n:ℝ)^3/n) := by
    simp_rw [abs_of_nonneg (hEn _ _)]
    unfold E
    rw [integral_const_mul,integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hI n i j)]
    simp_rw [integral_finsetSum _ (fun j _ => hI n _ j)]
    refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans_eq
      (show (n:ℝ)⁻¹*(q n:ℝ)*(C*(q n:ℝ)*((q n:ℝ)*B)) = (C*B)*((q n:ℝ)^3/n) by
        rw [div_eq_mul_inv]; ring)
    calc
      _ ≤ ∑ _i ∈ s n, ∑ _j : Fin (q n), B := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hM n i j
      _ = ((s n).card : ℝ)*((q n:ℝ)*B) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hCard n) (mul_nonneg (Nat.cast_nonneg _) hB)
  have hRate' := hRate.const_mul (C*B)
  rw [mul_zero] at hRate'
  have hMlim := squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) hAbs hRate'
  apply adf_tendstoInMeasure_zero_of_abs_le (adf_tendstoInMeasure_zero_of_integral (Eventually.of_forall hEint) hMlim)
  refine Eventually.of_forall fun n => ae_of_all _ fun ω => ?_
  rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _),
    abs_of_nonneg (hEn n ω)]
  have hN : 0 ≤ (n:ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  simp only [Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg hN,← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (engleGranger_gram_remove_rows_l1_bound (X n ω) (s n)) hN).trans_eq
    (by simp only [E,mul_assoc])

/-- ECON Theorem 16.20. The boundary row energy times the lag dimension
converges to zero under the q³/n condition and bounded second moments. -/
theorem engleGranger_removed_row_energy_l1_tendsto {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (N q : ℕ → ℕ) (X : (n : ℕ) → Ω → Matrix (Fin (N n)) (Fin (q n)) ℝ)
    (s : ∀ n, Finset (Fin (N n))) {C B : ℝ} (hB : 0 ≤ B)
    (hCard : ∀ n, ((s n).card : ℝ) ≤ C*(q n : ℝ))
    (hI : ∀ n i j, Integrable (fun ω => (X n ω i j)^2) P)
    (hM : ∀ n i j, (∫ ω, (X n ω i j)^2 ∂P) ≤ B)
    (hRate : Tendsto (fun n : ℕ => (q n : ℝ)^3/n) atTop (𝓝 0)) :
    TendstoInMeasure P (fun (n : ℕ) ω => ((n:ℝ)⁻¹*(q n:ℝ)) * ∑ i ∈ s n, ∑ j, (X n ω i j)^2)
      atTop (fun _ => 0) := by
  let E (n : ℕ) (ω : Ω) := ((n:ℝ)⁻¹*(q n:ℝ)) * ∑ i ∈ s n, ∑ j, (X n ω i j)^2
  have hEn (n : ℕ) (ω : Ω) : 0 ≤ E n ω := by
    dsimp [E]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
  have hEint (n : ℕ) : Integrable (E n) P :=
    (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI n i j).const_mul _
  have hAbs (n : ℕ) : (∫ ω, |E n ω| ∂P) ≤ (C*B)*((q n:ℝ)^3/n) := by
    simp_rw [abs_of_nonneg (hEn _ _)]
    unfold E
    rw [integral_const_mul,integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hI n i j)]
    simp_rw [integral_finsetSum _ (fun j _ => hI n _ j)]
    refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans_eq
      (show (n:ℝ)⁻¹*(q n:ℝ)*(C*(q n:ℝ)*((q n:ℝ)*B)) = (C*B)*((q n:ℝ)^3/n) by
        rw [div_eq_mul_inv]; ring)
    calc
      _ ≤ ∑ _i ∈ s n, ∑ _j : Fin (q n), B := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hM n i j
      _ = ((s n).card : ℝ)*((q n:ℝ)*B) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hCard n) (mul_nonneg (Nat.cast_nonneg _) hB)
  have hRate' := hRate.const_mul (C*B)
  rw [mul_zero] at hRate'
  have hMlim := squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) hAbs hRate'
  exact adf_tendstoInMeasure_zero_of_integral (Eventually.of_forall hEint) hMlim

end Hansen_METRICS.Ch16
