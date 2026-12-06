import Hansen_METRICS.Ch23.ThresholdSampleGram
import Hansen_METRICS.Ch23.ThresholdLocalProfileBounds
import Hansen_METRICS.Ch23.ThresholdShellConcentration

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Matrix AsymptoticStatistics.EmpiricalProcess
open scoped BigOperators ENNReal Matrix Matrix.Norms.Elementwise Topology

namespace Hansen_METRICS.Ch23

local notation "E[" k "]" => EuclideanSpace ℝ (Fin k)

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). The Gram is uniformly close to the true-cutoff population Gram on
every fixed compact set in local cutoff units. -/
theorem threshold_compact_sample_gram_uniform {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Ξ} [IsProbabilityMeasure μ] {k₁ k₂ : ℕ}
    (X : ℕ → Ξ → Ω) (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hLaw : HasLaw (X 0) P μ) (x₁ : Ω → E[k₁]) (x₂ : Ω → E[k₂]) (q : Ω → ℝ)
    (hx₁ : Measurable x₁) (hx₂ : Measurable x₂) (hq : Measurable q)
    (h₁ : MemLp x₁ 4 P) (h₂ : MemLp x₂ 4 P)
    (hAtom : ∀ t, P {ω | q ω = t} = 0) (γ : ℝ) (lo hi : ℝ)
    (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (h0 : Tendsto h atTop (𝓝 0)) :
    let Q := Ch02.gramMatrix P (thresholdPopulationFeature x₁ x₂ q γ)
    ∀ ε > 0, Tendsto (fun n : ℕ => μ.real {ξ | ∃ t : Icc lo hi, ε ≤
      dist (thresholdNormalizedSampleGram (n := n) (fun i => x₁ (X i ξ))
        (fun i => x₂ (X i ξ)) (fun i => q (X i ξ)) (γ+h n*t.val)) Q}) atTop (𝓝 0) := by
  dsimp only
  intro ε hε
  let G := fun t => Ch02.gramMatrix P (thresholdPopulationFeature x₁ x₂ q t)
  have hCont : Continuous G := threshold_population_gram_continuous x₁ x₂ q hq hAtom
    (threshold_euclidean_coordinate_memLp hx₁ (h₁.mono_exponent (by norm_num)))
    (threshold_euclidean_coordinate_memLp hx₂ (h₂.mono_exponent (by norm_num)))
  obtain ⟨d,hd,hD⟩ := (Metric.continuousAt_iff.1 hCont.continuousAt) (ε/2) (half_pos hε)
  have hSG := threshold_sample_gram_uniform_wlln X hind hid hLaw x₁ x₂ q
    hx₁ hx₂ hq h₁ h₂ hAtom (γ-d) (γ+d) (ε/2) (half_pos hε)
  have hT : Tendsto (fun n => max |lo| |hi| * h n) atTop (𝓝 0) := by
    simpa only [mul_zero] using h0.const_mul (max |lo| |hi|)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSG
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hT.eventually (Iio_mem_nhds (show 0 < d by exact hd))] with n hn
  refine measureReal_mono ?_ (measure_ne_top μ _)
  rintro ξ ⟨t,ht⟩
  let s := γ+h n*t.val
  have hB : |t.val| ≤ max |lo| |hi| := abs_le.mpr ⟨
    (neg_le_neg (le_max_left _ _)).trans ((neg_abs_le lo).trans t.prop.1),
    t.prop.2.trans ((le_abs_self hi).trans (le_max_right _ _))⟩
  have hNear : dist s γ < d := by
    rw [Real.dist_eq, show s-γ = h n*t.val by dsimp [s]; ring, abs_mul, abs_of_pos (hh n)]
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hB (hh n).le).trans_lt hn
  have hIn : s ∈ Icc (γ-d) (γ+d) := by
    rw [Real.dist_eq] at hNear
    have hn' := abs_lt.mp hNear
    exact ⟨by linarith only [hn'.1], by linarith only [hn'.2]⟩
  refine ⟨s, hIn, ?_⟩
  let S := thresholdNormalizedSampleGram (n := n) (fun i => x₁ (X i ξ))
    (fun i => x₂ (X i ξ)) (fun i => q (X i ξ)) s
  change ε/2 ≤ ‖S-G s‖
  rw [← dist_eq_norm]
  have hPop := hD hNear
  change ε ≤ dist S (G γ) at ht
  linarith only [ht,hPop,dist_triangle S (G s) (G γ)]

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). The normalization of the omitted signal score is negligible
uniformly on a fixed compact local window. -/
theorem threshold_compact_mismatch_score_vanish {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Ξ} [IsProbabilityMeasure μ]
    (X : ℕ → Ξ → Ω) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hLaw : μ.map (X 0) = P) {k₁ k₂ : ℕ}
    (x₁ : Ω → E[k₁]) (x₂ : Ω → E[k₂]) (q : Ω → ℝ) (hq : Measurable q)
    (c : E[k₂]) (γ : ℝ) {lo hi : ℝ} (hI : (0 : ℝ) ∈ Icc lo hi)
    (h d : ℕ → ℝ) (hh : ∀ n, 0 < h n) (h0 : Tendsto h atTop (𝓝 0))
    (hnh : Tendsto (fun n : ℕ => (n : ℝ)*h n) atTop atTop)
    (hd : ∀ n > 0, 0 < d n)
    (hScale : ∀ (n : ℕ), 0 < n → (n : ℝ)*(d n)^2*h n = 1)
    {C : ℝ} (hC : 0 < C) :
    let w := fun ω => (‖x₁ ω‖+‖x₂ ω‖) * |inner ℝ c (x₂ ω)|
    let B (n : ℕ) := thresholdLocalBin q γ (h n) lo hi
    MemLp w 2 P →
    (∀ᶠ n in atTop, (∫ ω in B n, w ω ∂P) ≤ C*h n ∧
      (∫ ω in B n, (w ω)^2 ∂P) ≤ C*h n) →
    ∀ ε > 0, Tendsto (fun n : ℕ => μ.real {ξ | ∃ t : Icc lo hi, ε ≤
      ‖(Real.sqrt n)⁻¹ •
        ((thresholdDesign (n := n) (fun i => x₁ (X i ξ)) (fun i => x₂ (X i ξ))
          (fun i => q (X i ξ)) (γ+h n*t.val))ᵀ *ᵥ
            thresholdMismatch (fun i => x₂ (X i ξ)) (fun i => q (X i ξ)) γ (γ+h n*t.val) c (d n))‖})
      atTop (𝓝 0) := by
  dsimp only
  intro hw hMom ε hε
  let w := fun ω => (‖x₁ ω‖+‖x₂ ω‖) * |inner ℝ c (x₂ ω)|
  let B n := thresholdLocalBin q γ (h n) lo hi
  let A (n : ℕ) (ξ : Ξ) := empiricalAvg ((B n).indicator w) n (fun i : Fin n => X i.val ξ)
  let bad (n : ℕ) := {ξ | 2*C*h n < A n ξ}
  have hBudget : Tendsto (fun n : ℕ => (ENNReal.ofReal (C/(C^2*((n : ℝ)*h n)))).toReal) atTop (𝓝 0) := by
    have hU : Tendsto (fun n : ℕ => ((n : ℝ)*h n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hnh
    have hV := hU.const_mul (C/C^2)
    refine (by simpa only [mul_zero, Function.comp_def] using hV :
      Tendsto (fun n : ℕ => (C/C^2)*((n : ℝ)*h n)⁻¹) atTop (𝓝 0)).congr (fun n => ?_)
    have hn : 0 ≤ (n : ℝ)*h n := mul_nonneg (Nat.cast_nonneg _) (hh n).le
    rw [ENNReal.toReal_ofReal (by positivity), div_mul_eq_div_div]
    rfl
  have hS : Tendsto (fun n => 2*C*Real.sqrt (h n)) atTop (𝓝 0) := by
    have hRoot : Tendsto (fun n => Real.sqrt (h n)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        Real.continuous_sqrt.continuousAt.tendsto.comp h0
    simpa only [mul_zero] using hRoot.const_mul (2*C)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hBudget
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ), hMom, hS.eventually (Iio_mem_nhds hε)]
    with n hn hLoc hsmall
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hd' := hd n hn
  have hScale' : (Real.sqrt n) * d n * h n = Real.sqrt (h n) := by
    apply (sq_eq_sq₀ (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hd'.le) (hh n).le)
      (Real.sqrt_nonneg _)).1
    calc
      _ = ((n : ℝ)*(d n)^2*h n)*h n := by rw [mul_pow,mul_pow,Real.sq_sqrt hn'.le]; ring
      _ = _ := by rw [hScale n hn, one_mul, Real.sq_sqrt (hh n).le]
  have hSqrtFactor : (Real.sqrt n)⁻¹ * (n : ℝ) = Real.sqrt n :=
    (inv_mul_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr hn').ne').2 (Real.mul_self_sqrt hn'.le).symm
  have hCheb := threshold_band_average_deviation_bound P μ X hX hind hid hLaw hq hw γ lo hi
    (hh n) hC hn hLoc.2
  refine (measureReal_mono (s₂ := bad n) ?_ (measure_ne_top μ (bad n))).trans ?_
  · rintro ξ ⟨t,ht⟩
    by_contra hBad
    have hA : A n ξ ≤ 2*C*h n := le_of_not_gt hBad
    let s := γ+h n*t.val
    have hSbound := threshold_mismatch_normalized_score_le (n := n)
      (fun i => x₁ (X i ξ)) (fun i => x₂ (X i ξ)) (fun i => q (X i ξ)) γ s c (d n)
    have hOnBand (i : Fin n) (hi' : q (X i.val ξ) ∈ Ico (min γ s) (max γ s)) :
        X i.val ξ ∈ B n := by
      have hlo : γ+h n*lo ≤ min γ s := by
        refine le_min ?_ (add_le_add_right (mul_le_mul_of_nonneg_left t.prop.1 (hh n).le) γ)
        linarith only [mul_nonpos_of_nonneg_of_nonpos (hh n).le hI.1]
      have hhi : max γ s ≤ γ+h n*hi := by
        refine max_le ?_ (add_le_add_right (mul_le_mul_of_nonneg_left t.prop.2 (hh n).le) γ)
        linarith only [mul_nonneg (hh n).le hI.2]
      change lo ≤ (q (X i.val ξ)-γ)/h n ∧ (q (X i.val ξ)-γ)/h n < hi
      refine ⟨(le_div_iff₀ (hh n)).2 ?_, (div_lt_iff₀ (hh n)).2 ?_⟩
      · linarith only [hlo.trans hi'.1]
      · linarith only [hi'.2.trans_le hhi]
    have hWbound :
        (∑ i : Fin n, (Ico (min γ s) (max γ s)).indicator
          (fun _ => w (X i.val ξ)) (q (X i.val ξ))) ≤ ∑ i : Fin n, (B n).indicator w (X i.val ξ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi' : q (X i.val ξ) ∈ Ico (min γ s) (max γ s)
      · rw [indicator_of_mem hi', indicator_of_mem (hOnBand i hi')]
      · rw [indicator_of_notMem hi']
        exact indicator_nonneg (fun _ _ => by dsimp [w]; positivity) _
    have hAvg : (∑ i : Fin n, (B n).indicator w (X i.val ξ)) = (n : ℝ)*A n ξ := by
      unfold A empiricalAvg
      rw [← mul_assoc, mul_inv_cancel₀ hn'.ne', one_mul]
    have hh' : ((Real.sqrt n)⁻¹ * |d n|) * ((n : ℝ)*(2*C*h n)) = 2*C*Real.sqrt (h n) := by
      rw [abs_of_pos (hd n hn)]
      calc
        _ = ((Real.sqrt n)⁻¹ * (n : ℝ)) * (d n*(2*C*h n)) := by ring
        _ = _ := by rw [hSqrtFactor]; linear_combination (2*C)*hScale'
    have hSsum : (∑ i : Fin n, (B n).indicator w (X i.val ξ)) ≤ (n : ℝ)*(2*C*h n) := by
      rw [hAvg]
      exact mul_le_mul_of_nonneg_left hA hn'.le
    have hCmp := mul_le_mul_of_nonneg_left (hWbound.trans hSsum)
      (by positivity : 0 ≤ (Real.sqrt n)⁻¹ * |d n|)
    apply (not_lt_of_ge ht)
    exact (hSbound.trans (hCmp.trans_eq hh')).trans_lt hsmall
  · have hSub : bad n ⊆ {ξ | C*h n ≤ |A n ξ - ∫ ω in B n, w ω ∂P|} := by
      intro ξ hξ
      change 2*C*h n < A n ξ at hξ
      change C*h n ≤ |A n ξ - ∫ ω in B n, w ω ∂P|
      exact (by linarith only [hξ,hLoc.1] : C*h n ≤ A n ξ - ∫ ω in B n, w ω ∂P).trans (le_abs_self _)
    apply ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hSub).trans ?_)
    simpa only [mul_assoc] using hCheb

end Hansen_METRICS.Ch23
