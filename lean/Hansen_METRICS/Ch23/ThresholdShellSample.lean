import Hansen_METRICS.Ch23.ThresholdShellExclusion
import Hansen_METRICS.Ch23.ThresholdShellConcentration
import Hansen_METRICS.Ch23.ThresholdShellRawScore

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Matrix AsymptoticStatistics.EmpiricalProcess
open scoped BigOperators ENNReal Matrix Matrix.Norms.Elementwise

namespace Hansen_METRICS.Ch23

local notation "E[" k "]" => EuclideanSpace ℝ (Fin k)

private theorem threshold_local_bin_indicator_sub {Ω : Type*}
    (q : Ω → ℝ) (γ r : ℝ) {lo a b : ℝ} (hla : lo ≤ a) (hab : a ≤ b)
    (w : Ω → ℝ) (x : Ω) :
    (thresholdLocalBin q γ r lo b).indicator w x -
      (thresholdLocalBin q γ r lo a).indicator w x =
        (thresholdLocalBin q γ r a b).indicator w x := by
  let u := (q x-γ)/r
  by_cases h : lo ≤ u <;> by_cases ha : a ≤ u <;> by_cases hb : b ≤ u
  all_goals
    have hl : x ∈ thresholdLocalBin q γ r lo b ↔ lo ≤ u ∧ ¬b ≤ u := by
      change lo ≤ u ∧ u < b ↔ _
      rw [not_le]
    have hmid : x ∈ thresholdLocalBin q γ r lo a ↔ lo ≤ u ∧ ¬a ≤ u := by
      change lo ≤ u ∧ u < a ↔ _
      rw [not_le]
    have hr : x ∈ thresholdLocalBin q γ r a b ↔ a ≤ u ∧ ¬b ≤ u := by
      change a ≤ u ∧ u < b ↔ _
      rw [not_le]
    simp only [Set.indicator, hl, hmid, hr]
    simp [h, ha, hb] <;> first
      | exact (h (hla.trans ha)).elim
      | exact (ha (hab.trans hb)).elim

private theorem threshold_local_bin_sum_sub {Ω : Type*} {ι : Type*} [Fintype ι]
    (X : ι → Ω) (q : Ω → ℝ) (γ r : ℝ) {lo a b : ℝ} (hla : lo ≤ a) (hab : a ≤ b)
    (w : Ω → ℝ) :
    (∑ i, (thresholdLocalBin q γ r lo b).indicator w (X i)) -
      (∑ i, (thresholdLocalBin q γ r lo a).indicator w (X i)) =
        ∑ i, (thresholdLocalBin q γ r a b).indicator w (X i) := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => threshold_local_bin_indicator_sub q γ r hla hab w (X i)

private theorem threshold_mark_sum_eq_size_mul_avg {Ω : Type*} {n : ℕ} (hn : 0 < n)
    (w : Ω → ℝ) (X : Fin n → Ω) :
    ∑ i, w (X i) = (n : ℝ) * empiricalAvg w n X := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [empiricalAvg, ← mul_assoc, mul_inv_cancel₀ hn', one_mul]

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). The probability that a candidate in a local shell improves the
fitted threshold criterion is controlled by its drift and score tails
on the event that the Gram and baseline error score are well behaved. -/
theorem threshold_sample_shell_probability {Ω Ξ : Type*}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (X : ℕ → Ξ → Ω) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hLaw : μ.map (X 0) = P) {k₁ k₂ : ℕ}
    (x₁ : Ω → E[k₁]) (x₂ : Ω → E[k₂]) (q e : Ω → ℝ) (hq : Measurable q)
    (γ₀ : ℝ) (a : E[k₁]) (c : E[k₂]) {s L M A C : ℝ}
    (hs : 0 < s) (hL : 0 < L) (hM : 0 ≤ M) :
    ∃ K : ℝ≥0∞, K < ∞ ∧
    ∀ {d : ℝ}, 0 < d → ∀ {n : ℕ}, 0 < n → ∀ (y : ℕ → Ξ → ℝ),
    (∀ i ξ, y i ξ = thresholdFit a (d • c) (x₁ (X i ξ)) (x₂ (X i ξ)) (q (X i ξ)) γ₀ + e (X i ξ)) →
    ∀ {r : ℝ}, 0 < r → r ≤ 1 →
    let signal := fun ω => (inner ℝ c (x₂ ω))^2
    let noise := fun ω => e ω * inner ℝ c (x₂ ω)
    let weight := fun ω => (‖x₁ ω‖ + ‖x₂ ω‖) * |inner ℝ c (x₂ ω)|
    let Lbin := thresholdLocalBin q γ₀ r (-1) 0
    let Rbin := thresholdLocalBin q γ₀ r 0 1
    let Bin := thresholdLocalBin q γ₀ r (-2) 2
    let F (ξ : Ξ) (γ : ℝ) := profiledThresholdLoss n (fun i => x₁ (X i ξ)) (fun i => x₂ (X i ξ))
      (fun i => q (X i ξ)) (fun i => y i ξ) γ
    let D (ξ : Ξ) (γ : ℝ) := thresholdDesign (n := n) (fun i => x₁ (X i ξ)) (fun i => x₂ (X i ξ))
      (fun i => q (X i ξ)) γ
    let bnd (ξ : Ξ) (γ : ℝ) :=
      ((D ξ γ)ᵀ * D ξ γ).PosDef ∧
        ‖(((n : ℝ)⁻¹ • ((D ξ γ)ᵀ * D ξ γ))⁻¹)‖ ≤ C ∧
        ‖(Real.sqrt n)⁻¹ • ((D ξ γ)ᵀ *ᵥ fun i : Fin n => e (X i.val ξ))‖ ≤ A
    MemLp signal 2 P → MemLp noise 2 P → MemLp weight 2 P → Measurable noise →
    (P[noise | MeasurableSpace.comap q inferInstance] =ᵐ[P] 0) →
    2*s*r ≤ (∫ ω in Lbin, signal ω ∂P) → 2*s*r ≤ (∫ ω in Rbin, signal ω ∂P) →
    (∫ ω in Lbin, (signal ω)^2 ∂P) ≤ L*r →
    (∫ ω in Rbin, (signal ω)^2 ∂P) ≤ L*r →
    (∫ ω in Bin, (noise ω)^2 ∂P) ≤ M*r →
    (∫ ω in Bin, weight ω ∂P) ≤ L*r →
    (∫ ω in Bin, (weight ω)^2 ∂P) ≤ L*r →
    2 * (((k₁+k₂ : ℕ) : ℝ)^2 * C) *
      (A^2 + (((Real.sqrt n)⁻¹ * d) * ((n : ℝ)*(2*L*r)))^2) <
      3*(s*((n : ℝ)*d^2*r))/4 →
    μ {ξ | ((D ξ γ₀)ᵀ * D ξ γ₀).PosDef ∧
      ∃ t ∈ Icc (-2 : ℝ) 2, 1 ≤ |t| ∧ bnd ξ (γ₀+r*t) ∧ F ξ (γ₀+r*t) ≤ F ξ γ₀} ≤
      ENNReal.ofReal (L/(s^2*(n : ℝ)*r)) + ENNReal.ofReal (L/(s^2*(n : ℝ)*r)) +
      ENNReal.ofReal (L/(L^2*(n : ℝ)*r)) +
      K / ENNReal.ofReal ((s/8) * Real.sqrt ((n : ℝ)*d^2*r)) := by
  obtain ⟨K, hK, hNoiseTail⟩ := threshold_shell_raw_score_tail M hM
  refine ⟨K, hK, ?_⟩
  intro d hd n hn y hy r hr hr₁
  dsimp only
  intro hS₂ hN₂ hW₂ hNm hZero hLeft hRight hL₂ hR₂ hNbound hW hWbound hNuisance
  let signal := fun ω => (inner ℝ c (x₂ ω))^2
  let noise := fun ω => e ω * inner ℝ c (x₂ ω)
  let weight := fun ω => (‖x₁ ω‖ + ‖x₂ ω‖) * |inner ℝ c (x₂ ω)|
  let Lbin := thresholdLocalBin q γ₀ r (-1) 0
  let Rbin := thresholdLocalBin q γ₀ r 0 1
  let Bin := thresholdLocalBin q γ₀ r (-2) 2
  let obs (ξ : Ξ) (i : Fin n) := X i.val ξ
  let l (ξ : Ξ) := empiricalAvg (Lbin.indicator signal) n (obs ξ)
  let rr (ξ : Ξ) := empiricalAvg (Rbin.indicator signal) n (obs ξ)
  let w (ξ : Ξ) := empiricalAvg (Bin.indicator weight) n (obs ξ)
  let V (u : ℝ) (ξ : Ξ) := ∑ i : Fin n, (thresholdLocalBin q γ₀ r (-2) u).indicator noise (obs ξ i)
  let Λ := (n : ℝ)*d^2*r
  let E₁ := {ξ | l ξ < s*r}
  let E₂ := {ξ | rr ξ < s*r}
  let E₃ := {ξ | 2*L*r < w ξ}
  let E₄ := {ξ | ∃ t : Icc (-2 : ℝ) 2, (s/8)*Λ ≤ |d*(V t.val ξ-V 0 ξ)|}
  have hE₁ : μ E₁ ≤ ENNReal.ofReal (L/(s^2*(n : ℝ)*r)) := by
    refine (measure_mono ?_).trans (threshold_band_average_deviation_bound P μ X hX hind hid hLaw
      hq hS₂ γ₀ (-1) 0 hr hs hn hL₂)
    intro ξ hξ
    change l ξ < s*r at hξ
    change s*r ≤ |l ξ - ∫ ω in Lbin, signal ω ∂P|
    exact (by linarith only [hLeft, hξ] : s*r ≤ -(l ξ - ∫ ω in Lbin, signal ω ∂P)).trans (neg_le_abs _)
  have hE₂ : μ E₂ ≤ ENNReal.ofReal (L/(s^2*(n : ℝ)*r)) := by
    refine (measure_mono ?_).trans (threshold_band_average_deviation_bound P μ X hX hind hid hLaw
      hq hS₂ γ₀ 0 1 hr hs hn hR₂)
    intro ξ hξ
    change rr ξ < s*r at hξ
    change s*r ≤ |rr ξ - ∫ ω in Rbin, signal ω ∂P|
    exact (by linarith only [hRight, hξ] : s*r ≤ -(rr ξ - ∫ ω in Rbin, signal ω ∂P)).trans (neg_le_abs _)
  have hE₃ : μ E₃ ≤ ENNReal.ofReal (L/(L^2*(n : ℝ)*r)) := by
    refine (measure_mono ?_).trans (threshold_band_average_deviation_bound P μ X hX hind hid hLaw
      hq hW₂ γ₀ (-2) 2 hr hL hn hWbound)
    intro ξ hξ
    change 2*L*r < w ξ at hξ
    change L*r ≤ |w ξ - ∫ ω in Bin, weight ω ∂P|
    exact (by linarith only [hW, hξ] : L*r ≤ w ξ - ∫ ω in Bin, weight ω ∂P).trans (le_abs_self _)
  let o : Icc (-2 : ℝ) 2 := ⟨0, by norm_num⟩
  have hE₄ : μ E₄ ≤ K / ENNReal.ofReal ((s/8) * Real.sqrt Λ) :=
    hNoiseTail P μ X hX hind hid hLaw hq hNm hN₂ hZero γ₀ hr hr₁ o hn hNbound hd (by positivity)
  refine (measure_mono (t := E₁ ∪ (E₂ ∪ (E₃ ∪ E₄))) ?_).trans ?_
  · rintro ξ ⟨hG₀, t, ht, ht₁, ⟨hG, hInv, hNoise⟩, hOrder⟩
    by_contra hbad
    have hb₁ : s*r ≤ l ξ := le_of_not_gt fun h => hbad (Or.inl h)
    have hb₂ : s*r ≤ rr ξ := le_of_not_gt fun h => hbad (Or.inr (Or.inl h))
    have hb₃ : w ξ ≤ 2*L*r := le_of_not_gt fun h => hbad (Or.inr (Or.inr (Or.inl h)))
    have hb₄ : |d*(V t ξ-V 0 ξ)| < (s/8)*Λ :=
      lt_of_not_ge fun h => hbad (Or.inr (Or.inr (Or.inr ⟨⟨t, ht⟩, h⟩)))
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    let F (u : ℝ) := ∑ i : Fin n, (thresholdLocalBin q γ₀ r (-2) u).indicator signal (obs ξ i)
    have hBinL : F 0 - F (-1) = (n : ℝ) * l ξ := by
      change (∑ i, (thresholdLocalBin q γ₀ r (-2) 0).indicator signal (obs ξ i)) -
        (∑ i, (thresholdLocalBin q γ₀ r (-2) (-1)).indicator signal (obs ξ i)) = _
      rw [threshold_local_bin_sum_sub (obs ξ) q γ₀ r (by norm_num) (by norm_num) signal]
      exact threshold_mark_sum_eq_size_mul_avg hn _ _
    have hBinR : F 1 - F 0 = (n : ℝ) * rr ξ := by
      change (∑ i, (thresholdLocalBin q γ₀ r (-2) 1).indicator signal (obs ξ i)) -
        (∑ i, (thresholdLocalBin q γ₀ r (-2) 0).indicator signal (obs ξ i)) = _
      rw [threshold_local_bin_sum_sub (obs ξ) q γ₀ r (by norm_num) (by norm_num) signal]
      exact threshold_mark_sum_eq_size_mul_avg hn _ _
    have hDrift (g : ℝ) (hg : s*r ≤ g) : s*Λ ≤ d^2*((n : ℝ)*g) := by
      apply le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg hn'.le) (sq_nonneg _))
      dsimp only [Λ]; ring_nf; rfl
    have hScore : |2*d*(V t ξ - V 0 ξ)| ≤ s*Λ/4 := by
      rw [mul_assoc, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith only [hb₄]
    have hMass : ((Real.sqrt n)⁻¹*d) * ∑ i : Fin n, Bin.indicator weight (obs ξ i) ≤
        ((Real.sqrt n)⁻¹*d)*((n : ℝ)*(2*L*r)) := by
      rw [threshold_mark_sum_eq_size_mul_avg hn _ _]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb₃ hn'.le) (by positivity)
    refine (not_lt_of_ge hOrder) (profiledThresholdLoss_strict_on_good_shell
      hn (fun i => x₁ (X i ξ)) (fun i => x₂ (X i ξ)) (fun i => q (X i ξ)) (fun i => y i ξ)
      (fun i => e (X i ξ)) γ₀ a c d hr ht ht₁ (fun i => hy i ξ) hG₀ hG
      (m := s*Λ) (A := A) (B := ((Real.sqrt n)⁻¹*d)*((n : ℝ)*(2*L*r))) (C := C)
      ?_ ?_ hScore hInv hNoise ?_ hNuisance)
    · change s*Λ ≤ d^2 * (F 1 - F 0)
      rw [hBinR]
      exact hDrift _ hb₂
    · change s*Λ ≤ d^2 * (F 0 - F (-1))
      rw [hBinL]
      exact hDrift _ hb₁
    · rw [abs_of_pos hd]
      exact hMass
  · calc
      _ ≤ μ E₁ + (μ E₂ + (μ E₃ + μ E₄)) :=
        (measure_union_le _ _).trans (add_le_add_right
          ((measure_union_le _ _).trans (add_le_add_right (measure_union_le _ _) _)) _)
      _ ≤ _ := by
        simpa only [add_assoc] using add_le_add hE₁ (add_le_add hE₂ (add_le_add hE₃ hE₄))

end Hansen_METRICS.Ch23
