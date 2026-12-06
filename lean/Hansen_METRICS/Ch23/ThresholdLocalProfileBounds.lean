import Hansen_METRICS.Ch23.ThresholdProfileDesign
import Hansen_METRICS.Ch23.ThresholdGainBounds

noncomputable section

open Matrix Set
open scoped BigOperators Matrix Matrix.Norms.Elementwise

namespace Hansen_METRICS.Ch23

local notation "E[" k "]" => EuclideanSpace ℝ (Fin k)

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). Misclassification changes the fitted threshold signal only between the
candidate and true cutoffs. -/
def thresholdMismatch {n k₂ : ℕ} (x₂ : ℕ → E[k₂]) (q : ℕ → ℝ)
    (γ₀ γ : ℝ) (c : E[k₂]) (δ : ℝ) (i : Fin n) : ℝ :=
  ((if γ₀ ≤ q i then 1 else 0) - (if γ ≤ q i then 1 else 0)) *
    (δ * inner ℝ c (x₂ i))

private theorem thresholdMismatch_abs {n k₂ : ℕ} (x₂ : ℕ → E[k₂]) (q : ℕ → ℝ)
    (γ₀ γ : ℝ) (c : E[k₂]) (δ : ℝ) (i : Fin n) :
    |thresholdMismatch x₂ q γ₀ γ c δ i| =
      |δ| * (Ico (min γ₀ γ) (max γ₀ γ)).indicator
        (fun _ => |inner ℝ c (x₂ i)|) (q i) := by
  by_cases h₁ : γ₀ ≤ q i <;> by_cases h₂ : γ ≤ q i
  · have hmem : q i ∉ Ico (min γ₀ γ) (max γ₀ γ) := fun h => (not_lt_of_ge (max_le h₁ h₂)) h.2
    simp [thresholdMismatch, h₁, h₂, hmem]
  · have ht : γ₀ ≤ γ := h₁.trans (le_of_not_ge h₂)
    simp [thresholdMismatch, h₁, h₂, min_eq_left ht, max_eq_right ht, lt_of_not_ge h₂, abs_mul]
  · have ht : γ ≤ γ₀ := h₂.trans (le_of_not_ge h₁)
    simp [thresholdMismatch, h₁, h₂, min_eq_right ht, max_eq_left ht, lt_of_not_ge h₁, abs_mul]
  · have hmem : q i ∉ Ico (min γ₀ γ) (max γ₀ γ) := fun h => (not_le_of_gt
      (lt_min (lt_of_not_ge h₁) (lt_of_not_ge h₂))) h.1
    simp [thresholdMismatch, h₁, h₂, hmem]

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). The sample score caused by cutoff misclassification is controlled by
the weighted sample mass between the two cutoffs. -/
theorem threshold_mismatch_normalized_score_le {n k₁ k₂ : ℕ}
    (x₁ : ℕ → E[k₁]) (x₂ : ℕ → E[k₂]) (q : ℕ → ℝ)
    (γ₀ γ : ℝ) (c : E[k₂]) (δ : ℝ) :
    ‖(Real.sqrt n)⁻¹ •
      ((thresholdDesign (n := n) x₁ x₂ q γ)ᵀ *ᵥ thresholdMismatch (n := n) x₂ q γ₀ γ c δ)‖ ≤
      ((Real.sqrt n)⁻¹ * |δ|) * ∑ i : Fin n,
        (Ico (min γ₀ γ) (max γ₀ γ)).indicator
          (fun _ => (‖x₁ i‖ + ‖x₂ i‖) * |inner ℝ c (x₂ i)|) (q i) := by
  let X := thresholdDesign (n := n) x₁ x₂ q γ
  let v := thresholdMismatch (n := n) x₂ q γ₀ γ c δ
  let B := Ico (min γ₀ γ) (max γ₀ γ)
  let w (i : Fin n) := B.indicator
    (fun _ => (‖x₁ i‖ + ‖x₂ i‖) * |inner ℝ c (x₂ i)|) (q i)
  have hX (i : Fin n) (j : Fin k₁ ⊕ Fin k₂) : |X i j| ≤ ‖x₁ i‖ + ‖x₂ i‖ := by
    cases j with
    | inl j =>
      have h := PiLp.norm_apply_le (x₁ i) j
      rw [Real.norm_eq_abs] at h
      exact h.trans (le_add_of_nonneg_right (norm_nonneg _))
    | inr j =>
      by_cases ht : γ ≤ q i
      · have h := PiLp.norm_apply_le (x₂ i) j
        rw [Real.norm_eq_abs] at h
        simpa only [X, thresholdDesign, Matrix.of_apply, Sum.elim_inr, ite_eq_left ht] using
          h.trans (le_add_of_nonneg_left (norm_nonneg (x₁ i)))
      · simp [X, thresholdDesign, ht, add_nonneg]
  have hprod (i : Fin n) (j : Fin k₁ ⊕ Fin k₂) : |X i j * v i| ≤ |δ| * w i := by
    rw [abs_mul]
    change |X i j| * |thresholdMismatch x₂ q γ₀ γ c δ i| ≤ |δ| * w i
    rw [thresholdMismatch_abs]
    by_cases hq : q i ∈ B
    · simp only [w, B] at *
      rw [indicator_of_mem hq, indicator_of_mem hq]
      calc
        _ ≤ (‖x₁ i‖ + ‖x₂ i‖) * (|δ| * |inner ℝ c (x₂ i)|) :=
          mul_le_mul_of_nonneg_right (hX i j) (by positivity)
        _ = _ := by ring
    · simp [w, B, hq]
  have hnorm (j : Fin k₁ ⊕ Fin k₂) : |(Xᵀ *ᵥ v) j| ≤ |δ| * ∑ i : Fin n, w i := by
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hprod i j)
  have hInv : 0 ≤ (Real.sqrt (n : ℝ))⁻¹ := by positivity
  have hW (i : Fin n) : 0 ≤ w i := indicator_nonneg (fun _ _ => by positivity) _
  have hRhs : 0 ≤ ((Real.sqrt (n : ℝ))⁻¹ * |δ|) * ∑ i : Fin n, w i :=
    mul_nonneg (mul_nonneg hInv (abs_nonneg _)) (Finset.sum_nonneg fun i _ => hW i)
  refine (pi_norm_le_iff_of_nonneg hRhs).2 fun j => ?_
  simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hInv, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hnorm j) hInv

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). Positive local drift dominates a candidate cutoff's marked score and
projection correction once the latter two contributions are small. -/
theorem profiledThresholdLoss_strict_of_local_bounds {n k₁ k₂ : ℕ}
    (hn : 0 < n) (x₁ : ℕ → E[k₁]) (x₂ : ℕ → E[k₂]) (q y e : ℕ → ℝ)
    (γ₀ γ : ℝ) (a : E[k₁]) (c : E[k₂]) (δ : ℝ)
    (hy : ∀ i, y i = thresholdFit a (δ • c) (x₁ i) (x₂ i) (q i) γ₀ + e i)
    (hG₀ : ((thresholdDesign (n := n) x₁ x₂ q γ₀)ᵀ * thresholdDesign x₁ x₂ q γ₀).PosDef)
    (hG : ((thresholdDesign (n := n) x₁ x₂ q γ)ᵀ * thresholdDesign x₁ x₂ q γ).PosDef)
    {m A B C : ℝ} :
    let X := thresholdDesign (n := n) x₁ x₂ q γ
    let v := thresholdMismatch (n := n) x₂ q γ₀ γ c δ
    let E : Fin n → ℝ := fun i => e i
    m ≤ v ⬝ᵥ v → |2 * (E ⬝ᵥ v)| ≤ m/4 →
    ‖(((n : ℝ)⁻¹ • (Xᵀ * X))⁻¹)‖ ≤ C →
    ‖(Real.sqrt n)⁻¹ • (Xᵀ *ᵥ E)‖ ≤ A →
    ‖(Real.sqrt n)⁻¹ • (Xᵀ *ᵥ v)‖ ≤ B →
    2 * (((k₁+k₂ : ℕ) : ℝ)^2 * C) * (A^2+B^2) < 3*m/4 →
    profiledThresholdLoss n x₁ x₂ q y γ₀ < profiledThresholdLoss n x₁ x₂ q y γ := by
  dsimp only
  intro hDrift hScore hInv hA hB hGain
  let X := thresholdDesign (n := n) x₁ x₂ q γ
  let X₀ := thresholdDesign (n := n) x₁ x₂ q γ₀
  let v := thresholdMismatch (n := n) x₂ q γ₀ γ c δ
  let E : Fin n → ℝ := fun i => e i
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h0 : 0 ≤ thresholdProjectionGain X₀ E := by
    change 0 ≤ thresholdGramScoreGain (X₀ᵀ * X₀) (X₀ᵀ *ᵥ E)
    exact thresholdGramScoreGain_nonneg hG₀ _
  have h1 : thresholdProjectionGain X (E+v) ≤ 2 * (((k₁+k₂ : ℕ) : ℝ)^2 * C) * (A^2+B^2) := by
    rw [thresholdProjectionGain_scaled hG _ hn', Matrix.mulVec_add, smul_add]
    simpa only [Fintype.card_sum, Fintype.card_fin] using
      thresholdGramScoreGain_add_upper ((Real.sqrt n)⁻¹ • (Xᵀ *ᵥ E))
        ((Real.sqrt n)⁻¹ • (Xᵀ *ᵥ v)) hInv hA hB
  have hh := profiledThresholdLoss_difference hn x₁ x₂ q y e γ₀ γ a c δ hy hG₀ hG
  change (n : ℝ) * (profiledThresholdLoss n x₁ x₂ q y γ -
    profiledThresholdLoss n x₁ x₂ q y γ₀) =
      v ⬝ᵥ v + 2 * (E ⬝ᵥ v) - thresholdProjectionGain X (E+v) + thresholdProjectionGain X₀ E at hh
  have hpos : 0 < (n : ℝ) * (profiledThresholdLoss n x₁ x₂ q y γ -
      profiledThresholdLoss n x₁ x₂ q y γ₀) := by
    rw [hh]
    change m ≤ v ⬝ᵥ v at hDrift
    change |2 * (E ⬝ᵥ v)| ≤ m/4 at hScore
    linarith only [hDrift, (abs_le.mp hScore).1, h0, h1, hGain]
  exact sub_pos.mp (pos_of_mul_pos_right hpos hn'.le)

end Hansen_METRICS.Ch23
