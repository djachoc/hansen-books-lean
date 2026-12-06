import Hansen_METRICS.Ch23.ThresholdLocalProfileBounds
import Hansen_METRICS.Ch23.ThresholdLocalProfileMarks

noncomputable section

open Matrix Set
open scoped BigOperators Matrix Matrix.Norms.Elementwise

namespace Hansen_METRICS.Ch23

local notation "E[" k "]" => EuclideanSpace ℝ (Fin k)

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). Two one-sided drift bounds and the maximal marked noise bound
exclude a candidate in the first dyadic shell of any local scale. -/
theorem profiledThresholdLoss_strict_on_good_shell {n k₁ k₂ : ℕ}
    (hn : 0 < n) (x₁ : ℕ → E[k₁]) (x₂ : ℕ → E[k₂]) (q y e : ℕ → ℝ)
    (γ₀ : ℝ) (a : E[k₁]) (c : E[k₂]) (δ : ℝ) {h t : ℝ} (hh : 0 < h)
    (ht : t ∈ Icc (-2 : ℝ) 2) (ht₁ : 1 ≤ |t|)
    (hy : ∀ i, y i = thresholdFit a (δ • c) (x₁ i) (x₂ i) (q i) γ₀ + e i)
    (hG₀ : ((thresholdDesign (n := n) x₁ x₂ q γ₀)ᵀ * thresholdDesign x₁ x₂ q γ₀).PosDef)
    (hG : ((thresholdDesign (n := n) x₁ x₂ q (γ₀+h*t))ᵀ *
      thresholdDesign x₁ x₂ q (γ₀+h*t)).PosDef) {m A B C : ℝ} :
    let X := thresholdDesign (n := n) x₁ x₂ q (γ₀+h*t)
    let Q := fun i : Fin n => q i
    let d := fun i : Fin n => inner ℝ c (x₂ i)
    let E := fun i : Fin n => e i
    let F := fun u => ∑ i : Fin n, (thresholdLocalBin Q γ₀ h (-2) u).indicator (fun j => (d j)^2) i
    let V := fun u => ∑ i : Fin n, (thresholdLocalBin Q γ₀ h (-2) u).indicator (fun j => E j * d j) i
    m ≤ δ^2 * (F 1 - F 0) → m ≤ δ^2 * (F 0 - F (-1)) →
    |2 * δ * (V t - V 0)| ≤ m/4 →
    ‖(((n : ℝ)⁻¹ • (Xᵀ * X))⁻¹)‖ ≤ C →
    ‖(Real.sqrt n)⁻¹ • (Xᵀ *ᵥ E)‖ ≤ A →
    ((Real.sqrt n)⁻¹ * |δ|) * ∑ i : Fin n,
      (thresholdLocalBin Q γ₀ h (-2) 2).indicator (fun j => (‖x₁ j‖ + ‖x₂ j‖) * |d j|) i ≤ B →
    2 * (((k₁+k₂ : ℕ) : ℝ)^2 * C) * (A^2+B^2) < 3*m/4 →
    profiledThresholdLoss n x₁ x₂ q y γ₀ <
      profiledThresholdLoss n x₁ x₂ q y (γ₀+h*t) := by
  dsimp only
  let γ := γ₀+h*t
  let X := thresholdDesign (n := n) x₁ x₂ q γ
  let Q := fun i : Fin n => q i
  let d := fun i : Fin n => inner ℝ c (x₂ i)
  let E := fun i : Fin n => e i
  let F := fun u => ∑ i : Fin n, (thresholdLocalBin Q γ₀ h (-2) u).indicator (fun j => (d j)^2) i
  let V := fun u => ∑ i : Fin n, (thresholdLocalBin Q γ₀ h (-2) u).indicator (fun j => E j * d j) i
  let v := thresholdMismatch (n := n) x₂ q γ₀ γ c δ
  intro hp hm hs hInv hA hMass hProjection
  change m ≤ δ^2 * (F 1 - F 0) at hp
  change m ≤ δ^2 * (F 0 - F (-1)) at hm
  change |2 * δ * (V t - V 0)| ≤ m/4 at hs
  have hDec := threshold_local_profile_mark_decomposition Q d E (γ := γ₀) hh (by norm_num : (-2 : ℝ) ≤ 0) ht.1 δ
  change (∑ i, (v i)^2) = δ^2 * |F t - F 0| ∧ (∑ i, E i * v i) = δ * (V t - V 0) at hDec
  have hMono : Monotone F := by
    intro u s hus
    have hSub : thresholdLocalBin Q γ₀ h (-2) u ⊆ thresholdLocalBin Q γ₀ h (-2) s := by
      intro i hi
      exact ⟨hi.1, hi.2.trans_le hus⟩
    exact Finset.sum_le_sum fun i _ => indicator_le_indicator_of_subset hSub
      (fun i => sq_nonneg (d i)) i
  have hLower : m ≤ v ⬝ᵥ v := by
    rw [dotProduct]
    simp_rw [← pow_two]
    rw [hDec.1]
    by_cases hp' : 0 ≤ t
    · have ht' : 1 ≤ t := by simpa only [abs_of_nonneg hp'] using ht₁
      refine hp.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
      rw [abs_of_nonneg (sub_nonneg.mpr (hMono hp'))]
      exact sub_le_sub_right (hMono ht') _
    · have ht' : t ≤ -1 := by
        rw [abs_of_neg (lt_of_not_ge hp')] at ht₁
        linarith only [ht₁]
      refine hm.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
      rw [abs_of_nonpos (sub_nonpos.mpr (hMono (le_of_not_ge hp'))), neg_sub]
      exact sub_le_sub_left (hMono ht') _
  have hScore : |2 * (E ⬝ᵥ v)| ≤ m/4 := by
    rw [dotProduct, hDec.2, ← mul_assoc]
    exact hs
  have hVbound : ‖(Real.sqrt n)⁻¹ • (Xᵀ *ᵥ v)‖ ≤ B := by
    refine (threshold_mismatch_normalized_score_le x₁ x₂ q γ₀ γ c δ).trans ?_
    refine le_trans ?_ hMass
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine Finset.sum_le_sum fun i _ => ?_
    let z (j : Fin n) := (‖x₁ j‖ + ‖x₂ j‖) * |d j|
    let D := thresholdLocalBin Q γ₀ h (-2) 2
    change (Ico (min γ₀ γ) (max γ₀ γ)).indicator (fun _ => z i) (q i) ≤ D.indicator z i
    by_cases hBetween : q i ∈ Ico (min γ₀ γ) (max γ₀ γ)
    · have hl : γ₀+h*(-2) ≤ min γ₀ γ := by
        refine le_min (by nlinarith only [hh]) ?_
        exact add_le_add_right (mul_le_mul_of_nonneg_left ht.1 hh.le) γ₀
      have hu : max γ₀ γ ≤ γ₀+h*2 := by
        refine max_le (by nlinarith only [hh]) ?_
        exact add_le_add_right (mul_le_mul_of_nonneg_left ht.2 hh.le) γ₀
      have hDi : i ∈ D := by
        change (-2 : ℝ) ≤ (q i - γ₀) / h ∧ (q i - γ₀) / h < 2
        refine ⟨(le_div_iff₀ hh).2 ?_, (div_lt_iff₀ hh).2 ?_⟩
        · linarith only [hl.trans hBetween.1]
        · linarith only [hBetween.2.trans_le hu]
      simp only [indicator_of_mem hBetween, indicator_of_mem hDi, le_rfl]
    · rw [indicator_of_notMem hBetween]
      exact indicator_nonneg (fun _ _ => by positivity) _
  exact profiledThresholdLoss_strict_of_local_bounds hn x₁ x₂ q y e γ₀ γ a c δ hy hG₀ hG
    hLower hScore hInv hA hVbound hProjection

end Hansen_METRICS.Ch23
