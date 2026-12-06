import Hansen_METRICS.Ch16.EngleGrangerFiniteToeplitzConcentration

noncomputable section

open Matrix
open scoped Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. The largest absolute column sum of a finite lag
matrix, with value zero when the lag order is zero. -/
def engleGrangerLagColumnNorm {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) : ℝ :=
  ↑(Finset.univ.sup fun j : Fin q => Real.toNNReal (∑ i, |A i j|))

/-- ECON Theorem 16.20. Every column is controlled by the finite induced ℓ¹ norm. -/
theorem engleGranger_lag_column_le {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) (j : Fin q) :
    ∑ i, |A i j| ≤ engleGrangerLagColumnNorm A := by
  unfold engleGrangerLagColumnNorm
  have h : Real.toNNReal (∑ i, |A i j|) ≤
      Finset.univ.sup (fun k : Fin q => Real.toNNReal (∑ i, |A i k|)) :=
    Finset.le_sup (f := fun k : Fin q => Real.toNNReal (∑ i, |A i k|)) (Finset.mem_univ j)
  simpa only [Real.coe_toNNReal', max_eq_left (Finset.sum_nonneg fun i _ => abs_nonneg (A i j))] using
    (NNReal.coe_le_coe.mpr h : (↑(Real.toNNReal (∑ i, |A i j|)):ℝ) ≤ _)

/-- ECON Theorem 16.20. A nonnegative common column bound bounds the induced ℓ¹ norm. -/
theorem engleGranger_lag_column_norm_le {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ j, ∑ i, |A i j| ≤ B) : engleGrangerLagColumnNorm A ≤ B := by
  unfold engleGrangerLagColumnNorm
  have h' : Finset.univ.sup (fun j : Fin q => Real.toNNReal (∑ i, |A i j|)) ≤ Real.toNNReal B :=
    Finset.sup_le fun j _ => Real.toNNReal_mono (h j)
  simpa only [Real.coe_toNNReal', max_eq_left hB] using (NNReal.coe_le_coe.mpr h' : (_:ℝ) ≤ _)

/-- ECON Theorem 16.20. The induced ℓ¹ norm satisfies the triangle inequality. -/
theorem engleGranger_lag_column_norm_add_le {q : ℕ} (A B : Matrix (Fin q) (Fin q) ℝ) :
    engleGrangerLagColumnNorm (A+B) ≤ engleGrangerLagColumnNorm A+engleGrangerLagColumnNorm B := by
  apply engleGranger_lag_column_norm_le _ (by unfold engleGrangerLagColumnNorm; positivity)
  intro j
  simp only [Matrix.add_apply]
  exact (Finset.sum_le_sum (fun i _ => abs_add_le (A i j) (B i j))).trans
    (by
      rw [Finset.sum_add_distrib]
      exact add_le_add (engleGranger_lag_column_le A j) (engleGranger_lag_column_le B j))

/-- ECON Theorem 16.20. The sum of absolute errors over the lag band bounds
the maximum absolute column sum of the corresponding Toeplitz error. -/
theorem engleGranger_toeplitz_column_norm_le_band (g : ℤ → ℝ) (q : ℕ)
    (A : Finset ℤ) (hA : ∀ i j : Fin q, ((i.val : ℤ)-j.val) ∈ A) :
    engleGrangerLagColumnNorm (show Matrix (Fin q) (Fin q) ℝ from
      fun i j => g ((i.val:ℤ)-j.val)) ≤ ∑ h ∈ A, |g h| := by
  apply engleGranger_lag_column_norm_le _ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  intro j
  let e : Fin q ↪ ℤ := ⟨fun i => (i.val:ℤ)-j.val, fun x y h => by apply Fin.ext; dsimp at h; omega⟩
  calc
    _ = ∑ h ∈ (Finset.univ : Finset (Fin q)).map e, |g h| := by rw [Finset.sum_map]; rfl
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (fun t ht => by obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp ht; exact hA i j)
      (fun _ _ _ => abs_nonneg _)

/-- ECON Theorem 16.20. The sum over every entry bounds the maximum absolute column sum. -/
theorem engleGranger_lag_column_norm_le_total {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) :
    engleGrangerLagColumnNorm A ≤ ∑ j, ∑ i, |A i j| := by
  apply engleGranger_lag_column_norm_le _ (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
  intro j
  exact Finset.single_le_sum (f := fun j => ∑ i, |A i j|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)

end Hansen_METRICS.Ch16
