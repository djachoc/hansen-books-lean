import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace Hansen_METRICS.Ch23

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic).
Put a reversed Brownian increment segment before a second independent Brownian path. -/
def thresholdConcatenatedBrownian {Ω : Type*}
    (W₁ W₂ : ℝ≥0 → Ω → ℝ) (R : ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ :=
  W₁ R ω - W₁ (R-t) ω + W₂ (t-R) ω

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic).
The concatenated process is a Brownian motion. -/
theorem threshold_concatenated_isBrownian {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    (h₁ : IsBrownianReal W₁ ν) (h₂ : IsBrownianReal W₂ ν)
    (hInd : IndepFun (fun ω t => W₁ t ω) (fun ω t => W₂ t ω) ν) (R : ℝ≥0) :
    IsBrownianReal (thresholdConcatenatedBrownian W₁ W₂ R) ν := by
  classical
  let L (t : ℝ≥0) : Ω → ℝ := W₁ R - W₁ (R-t)
  let U (t : ℝ≥0) : Ω → ℝ := W₂ (t-R)
  have hL : IsGaussianProcess L ν := by
    apply h₁.isGaussianProcess.of_isGaussianProcess
    intro t
    exact ⟨{R, R-t}, {
      toFun x := x ⟨R, by simp⟩ - x ⟨R-t, by simp⟩
      map_add' x y := by simp; abel
      map_smul' c x := by simp; ring }, by simp [L]⟩
  have hU : IsGaussianProcess U ν := h₂.isGaussianProcess.comp_right (fun t => t-R)
  have hGaussian : IsGaussianProcess (thresholdConcatenatedBrownian W₁ W₂ R) ν := by
    constructor
    intro J
    let F (x : ℝ≥0 → ℝ) (j : J) := x R - x (R-j.val)
    let H (x : ℝ≥0 → ℝ) (j : J) := x (j.val-R)
    have hF : Measurable F := measurable_pi_iff.mpr fun _ =>
      (measurable_pi_apply _).sub (measurable_pi_apply _)
    have hH : Measurable H := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
    have hi := hInd.comp hF hH
    have hJ := IndepFun.hasGaussianLaw (hL.hasGaussianLaw J) (hU.hasGaussianLaw J) hi
    let A : ((J → ℝ) × (J → ℝ)) →L[ℝ] (J → ℝ) :=
      ContinuousLinearMap.fst ℝ _ _ + ContinuousLinearMap.snd ℝ _ _
    exact hJ.map_fun A
  have hMemL (t : ℝ≥0) : MemLp (L t) 2 ν := (hL.hasGaussianLaw_eval t).memLp_two
  have hMemU (t : ℝ≥0) : MemLp (U t) 2 ν := (hU.hasGaussianLaw_eval t).memLp_two
  have hCross (s t : ℝ≥0) : cov[L s, U t; ν] = 0 := by
    apply IndepFun.covariance_eq_zero _ (hMemL s) (hMemU t)
    exact hInd.comp ((measurable_pi_apply R).sub (measurable_pi_apply (R-s)))
      (measurable_pi_apply (t-R))
  refine ⟨hGaussian.isPreBrownianReal_of_covariance ?_ ?_, ?_⟩
  · intro t
    change ∫ ω, L t ω + U t ω ∂ν = 0
    rw [integral_add ((hMemL t).integrable one_le_two) ((hMemU t).integrable one_le_two)]
    change (∫ ω, W₁ R ω - W₁ (R-t) ω ∂ν) + (∫ ω, W₂ (t-R) ω ∂ν) = 0
    rw [integral_sub (h₁.integrable_eval _) (h₁.integrable_eval _),
      h₁.integral_eval, h₁.integral_eval, h₂.integral_eval]
    norm_num
  · intro s t hst
    change cov[L s + U s, L t + U t; ν] = (s : ℝ)
    rw [covariance_add_left (hMemL s) (hMemU s) ((hMemL t).add (hMemU t)),
      covariance_add_right (hMemL s) (hMemL t) (hMemU t),
      covariance_add_right (hMemU s) (hMemL t) (hMemU t), hCross,
      covariance_comm (U s) (L t), hCross, add_zero, zero_add]
    have hMem₁ (u : ℝ≥0) : MemLp (W₁ u) 2 ν := (h₁.isGaussianProcess.hasGaussianLaw_eval u).memLp_two
    have hm₁ : R-s ≤ R := tsub_le_self
    have hm₂ : R-t ≤ R-s := tsub_le_tsub_left hst R
    have hm₃ : R-t ≤ R := hm₂.trans hm₁
    have hm₄ : s-R ≤ t-R := tsub_le_tsub_right hst R
    change cov[fun ω => W₁ R ω - W₁ (R-s) ω, fun ω => W₁ R ω - W₁ (R-t) ω; ν] +
      cov[W₂ (s-R), W₂ (t-R); ν] = (s : ℝ)
    rw [covariance_fun_sub_fun_sub (hMem₁ R) (hMem₁ (R-s)) (hMem₁ R) (hMem₁ (R-t))]
    simp only [h₁.covariance_eval, h₂.covariance_eval, min_self,
      min_eq_right hm₃, min_eq_left hm₁, min_eq_right hm₂, min_eq_left hm₄]
    by_cases hs : s ≤ R
    · rw [tsub_eq_zero_of_le hs, NNReal.coe_zero, NNReal.coe_sub hs, add_zero]
      ring
    · rw [tsub_eq_zero_of_le (not_le.mp hs).le, NNReal.coe_zero, NNReal.coe_sub (not_le.mp hs).le]
      ring
  · filter_upwards [h₁.cont, h₂.cont] with ω hLeft hRight
    change Continuous (fun t : ℝ≥0 => W₁ R ω - W₁ (R-t) ω + W₂ (t-R) ω)
    fun_prop

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic).
Centering the concatenated path at its join gives the required signed Brownian
increments on both sides. -/
theorem threshold_concatenated_brownian_center {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    (h₁ : IsBrownianReal W₁ ν) (h₂ : IsBrownianReal W₂ ν) (R : ℝ≥0) :
    ∀ᵐ ω ∂ν, ∀ t : ℝ≥0,
      (t ≤ R → thresholdConcatenatedBrownian W₁ W₂ R t ω -
        thresholdConcatenatedBrownian W₁ W₂ R R ω = -W₁ (R-t) ω) ∧
      (R ≤ t → thresholdConcatenatedBrownian W₁ W₂ R t ω -
        thresholdConcatenatedBrownian W₁ W₂ R R ω = W₂ (t-R) ω) := by
  filter_upwards [h₁.eval_zero_ae_eq_zero, h₂.eval_zero_ae_eq_zero] with ω h0₁ h0₂
  intro t
  constructor
  · intro ht
    simp only [thresholdConcatenatedBrownian, tsub_eq_zero_of_le ht, tsub_self, h0₁, h0₂,
      sub_zero, add_zero]
    ring
  · intro ht
    simp [thresholdConcatenatedBrownian, tsub_eq_zero_of_le ht, h0₁, h0₂]

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic).
A time-rescaled Brownian join realizes the signed local quadratic-loss limit
as a pair of positively oriented, time-rescaled Brownian motions with drift. -/
theorem threshold_brownian_drift_rescale {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    (h₁ : IsBrownianReal W₁ ν) (h₂ : IsBrownianReal W₂ ν)
    (hInd : IndepFun (fun ω t => W₁ t ω) (fun ω t => W₂ t ω) ν)
    (R c : ℝ≥0) (hc : c ≠ 0) :
    ∃ W, IsBrownianReal W ν ∧ ∀ᵐ ω ∂ν, ∀ t : ℝ≥0,
      (t ≤ R → -2 * Real.sqrt (c : ℝ) * (W t ω - W R ω) - (c * (R-t) : ℝ≥0).val =
        2 * W₁ (c * (R-t)) ω - (c * (R-t) : ℝ≥0).val) ∧
      (R ≤ t → -2 * Real.sqrt (c : ℝ) * (W t ω - W R ω) - (c * (t-R) : ℝ≥0).val =
        2 * W₂ (c * (t-R)) ω - (c * (t-R) : ℝ≥0).val) := by
  let L (t : ℝ≥0) (ω : Ω) := (Real.sqrt (c : ℝ))⁻¹ * W₁ (c*t) ω
  let U (t : ℝ≥0) (ω : Ω) := (Real.sqrt (c : ℝ))⁻¹ * (-W₂) (c*t) ω
  have hL : IsBrownianReal L ν := h₁.smul hc
  have hU : IsBrownianReal U ν := h₂.neg.smul hc
  have hInd' : IndepFun (fun ω t => L t ω) (fun ω t => U t ω) ν := by
    exact hInd.comp
      (measurable_pi_iff.mpr fun t => (measurable_pi_apply (c*t)).const_mul _)
      (measurable_pi_iff.mpr fun t => (measurable_pi_apply (c*t)).neg.const_mul _)
  have hc' : Real.sqrt (c : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast
    (pos_of_ne_zero hc : 0 < c))).ne'
  refine ⟨_, threshold_concatenated_isBrownian hL hU hInd' R, ?_⟩
  filter_upwards [threshold_concatenated_brownian_center hL hU R] with ω hw
  intro t
  constructor
  · intro ht
    rw [(hw t).1 ht]
    dsimp [L]
    field_simp
  · intro ht
    rw [(hw t).2 ht]
    dsimp [U]
    field_simp

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic).
The normalized, two-sided compact criterion has the Brownian time-change
representation on the full real interval around the cutoff. -/
theorem threshold_brownian_compact_readout {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    (h₁ : IsBrownianReal W₁ ν) (h₂ : IsBrownianReal W₂ ν)
    (hInd : IndepFun (fun ω t => W₁ t ω) (fun ω t => W₂ t ω) ν)
    (R c : ℝ≥0) (hc : c ≠ 0) :
    ∃ W, IsBrownianReal W ν ∧ ∀ᵐ ω ∂ν, ∀ s : ℝ, -(R : ℝ) ≤ s → s ≤ (R : ℝ) →
      -2 * Real.sqrt (c : ℝ) * (W (Real.toNNReal (s+R)) ω - W R ω) - (c : ℝ) * |s| =
        2 * (if s ≤ 0 then W₁ ((c : ℝ) * |s|).toNNReal ω
             else W₂ ((c : ℝ) * |s|).toNNReal ω) - (c : ℝ) * |s| := by
  obtain ⟨W, hW, hRead⟩ := threshold_brownian_drift_rescale h₁ h₂ hInd R c hc
  refine ⟨W, hW, ?_⟩
  filter_upwards [hRead] with ω hw
  intro s hl _hr
  let t := Real.toNNReal (s+R)
  have ht : (t : ℝ) = s + R := Real.coe_toNNReal _ (by linarith)
  by_cases hs : s ≤ 0
  · have hTR : t ≤ R := by
      have h : (t : ℝ) ≤ (R : ℝ) := by rw [ht]; linarith
      exact_mod_cast h
    have hDiff : ((R-t : ℝ≥0) : ℝ) = |s| := by
      rw [NNReal.coe_sub hTR, ht, abs_of_nonpos hs]
      ring
    have hTimes : ((c * (R-t) : ℝ≥0) : ℝ) = (c : ℝ) * |s| := by
      rw [NNReal.coe_mul, hDiff]
    have hIndex : c * (R-t) = ((c : ℝ) * |s|).toNNReal := by
      apply NNReal.eq
      rw [hTimes, Real.coe_toNNReal _ (by positivity)]
    rw [ite_eq_left hs, ← hIndex, ← hTimes]
    exact (hw t).1 hTR
  · have hRT : R ≤ t := by
      have h : (R : ℝ) ≤ (t : ℝ) := by rw [ht]; linarith
      exact_mod_cast h
    have hDiff : ((t-R : ℝ≥0) : ℝ) = |s| := by
      rw [NNReal.coe_sub hRT, ht, abs_of_pos (lt_of_not_ge hs)]
      ring
    have hTimes : ((c * (t-R) : ℝ≥0) : ℝ) = (c : ℝ) * |s| := by
      rw [NNReal.coe_mul, hDiff]
    have hIndex : c * (t-R) = ((c : ℝ) * |s|).toNNReal := by
      apply NNReal.eq
      rw [hTimes, Real.coe_toNNReal _ (by positivity)]
    rw [ite_eq_right hs, ← hIndex, ← hTimes]
    exact (hw t).2 hRT

end Hansen_METRICS.Ch23
