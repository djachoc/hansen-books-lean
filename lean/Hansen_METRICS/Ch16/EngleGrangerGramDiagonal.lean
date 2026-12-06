import Hansen_METRICS.Ch16.ADFProbabilityTools

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. Two equal-length windows of a nonnegative sequence have sums differing
by at most the combined mass of their boundary intervals. -/
theorem engleGranger_shifted_sum_boundary (f : ℕ → ℝ) (hf : ∀ t, 0 ≤ f t)
    (n j q : ℕ) (hj : j ≤ q) :
    |(∑ t ∈ Finset.range n, f (t+j)) - ∑ t ∈ Finset.range n, f t| ≤
      ∑ t ∈ Finset.range q, (f t + f (t+n)) := by
  have h₁ := Finset.sum_range_add f j n
  have h₂ := Finset.sum_range_add f n j
  rw [Nat.add_comm j n] at h₁
  have hEq : (∑ t ∈ Finset.range n, f (t+j)) - ∑ t ∈ Finset.range n, f t =
      (∑ t ∈ Finset.range j, f (t+n)) - ∑ t ∈ Finset.range j, f t := by
    simp only [Nat.add_comm] at h₁ h₂ ⊢
    linarith only [h₁, h₂]
  rw [hEq]
  have hA : 0 ≤ ∑ t ∈ Finset.range j, f (t+n) := Finset.sum_nonneg fun t _ => hf _
  have hB : 0 ≤ ∑ t ∈ Finset.range j, f t := Finset.sum_nonneg fun t _ => hf _
  calc
    _ ≤ (∑ t ∈ Finset.range j, f (t+n)) + ∑ t ∈ Finset.range j, f t := by
      simpa only [abs_of_nonneg hA, abs_of_nonneg hB] using
        abs_sub (∑ t ∈ Finset.range j, f (t+n)) (∑ t ∈ Finset.range j, f t)
    _ = ∑ t ∈ Finset.range j, (f t + f (t+n)) := by rw [Finset.sum_add_distrib, add_comm]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj) fun t _ _ =>
      add_nonneg (hf _) (hf _)

/-- ECON Theorem 16.20. All growing-lag diagonal Gram averages lie within
one vanishing-probability envelope of the unshifted square average if the
series has a fixed finite second moment and `q / n` goes to zero. -/
theorem engleGranger_gram_diagonal_boundary_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (u : ℕ → Ω → ℝ) (q : ℕ → ℕ)
    (hI : ∀ t, Integrable (fun ω => (u t ω)^2) P)
    {a : ℝ} (hA : ∀ t, (∫ ω, (u t ω)^2 ∂P) = a)
    (hRate : Tendsto (fun n : ℕ => (q n : ℝ)/n) atTop (𝓝 0)) :
    let D (n : ℕ) (ω : Ω) := (n : ℝ)⁻¹ *
      ∑ t ∈ Finset.range (q n), ((u t ω)^2+(u (t+n) ω)^2)
    TendstoInMeasure P D atTop (fun _ => 0) ∧
      ∀ n ω j, j ≤ q n →
        |((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, (u (t+j) ω)^2) -
            ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, (u t ω)^2)| ≤ D n ω := by
  intro D
  constructor
  · apply adf_tendstoInMeasure_zero_of_integral
    · exact Eventually.of_forall fun n => (integrable_finsetSum _ fun t _ => (hI t).add (hI (t+n))).const_mul _
    · have hD (n : ℕ) : (∫ ω, |D n ω| ∂P) = (2*a)*((q n : ℝ)/n) := by
        have hnon (ω : Ω) : 0 ≤ D n ω := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
          (Finset.sum_nonneg fun t _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
        simp_rw [abs_of_nonneg (hnon _)]
        unfold D
        have hInt : ∀ t ∈ Finset.range (q n), Integrable (fun ω => (u t ω)^2+(u (t+n) ω)^2) P :=
          fun t _ => (hI t).add (hI (t+n))
        rw [integral_const_mul, integral_finsetSum _ hInt]
        have hTerm (t : ℕ) : (∫ ω, (u t ω)^2+(u (t+n) ω)^2 ∂P) = a+a := by
          calc
            _ = (∫ ω, (u t ω)^2 ∂P) + ∫ ω, (u (t+n) ω)^2 ∂P := integral_add (hI t) (hI (t+n))
            _ = _ := by rw [hA, hA]
        simp only [hTerm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, div_eq_mul_inv]
        ring
      simpa only [hD, mul_zero] using hRate.const_mul (2*a)
  · intro n ω j hj
    rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
    exact mul_le_mul_of_nonneg_left (engleGranger_shifted_sum_boundary
      (fun t => (u t ω)^2) (fun _ => sq_nonneg _) n j (q n) hj)
      (inv_nonneg.mpr (Nat.cast_nonneg _))

end Hansen_METRICS.Ch16
