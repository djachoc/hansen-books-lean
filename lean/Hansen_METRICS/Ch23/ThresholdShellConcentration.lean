import Hansen_METRICS.Ch23.ThresholdLocalMoments
import StatLean.AsymptoticStatistics.EmpiricalProcess.IIDChebyshev

noncomputable section

open MeasureTheory ProbabilityTheory Set AsymptoticStatistics.EmpiricalProcess
open scoped ENNReal

namespace Hansen_METRICS.Ch23

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). The local average of a square-integrable mark differs from its mean
by a fixed fraction of the band width with probability of order 1/(nr). -/
theorem threshold_band_average_deviation_bound {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (X : ℕ → Ξ → Ω) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hLaw : μ.map (X 0) = P)
    {q z : Ω → ℝ} (hq : Measurable q) (hz : MemLp z 2 P) (γ lo hi : ℝ)
    {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) {n : ℕ} (hn : 0 < n)
    {K : ℝ} (hK : (∫ ω in thresholdLocalBin q γ r lo hi, (z ω)^2 ∂P) ≤ K * r) :
    let B := thresholdLocalBin q γ r lo hi
    μ {ξ | ε * r ≤ |empiricalAvg (B.indicator z) n (fun i : Fin n => X i.val ξ) -
        ∫ ω in B, z ω ∂P|} ≤ ENNReal.ofReal (K / (ε^2 * (n : ℝ) * r)) := by
  let B := thresholdLocalBin q γ r lo hi
  let w := B.indicator z
  have hB : MeasurableSet B := thresholdLocalBin_measurableSet hq _ _ _ _
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hS := Real.sqrt_pos.mpr hn'
  have hCut : 0 < Real.sqrt n * (ε * r) := mul_pos hS (mul_pos hε hr)
  have hCheb := empiricalProcess_chebyshev_tail P μ X hX hind hid hLaw n w (hz.indicator hB) hCut
  have hEq : (fun ω => (w ω)^2) = B.indicator (fun ω => (z ω)^2) := by
    funext ω
    by_cases h : ω ∈ B <;> simp [w, h]
  rw [hEq, integral_indicator hB] at hCheb
  refine (measure_mono ?_).trans (hCheb.trans (ENNReal.ofReal_le_ofReal ?_))
  · intro ξ hξ
    change Real.sqrt n * (ε * r) ≤
      |empiricalProcess P n (fun i : Fin n => X i.val ξ) w|
    rw [empiricalProcess, abs_mul, abs_of_pos hS]
    apply mul_le_mul_of_nonneg_left _ hS.le
    rw [show (∫ ω, w ω ∂P) = ∫ ω in B, z ω ∂P from integral_indicator hB]
    exact hξ
  · calc
      _ ≤ K * r / (Real.sqrt n * (ε * r))^2 :=
        div_le_div_of_nonneg_right hK (sq_nonneg _)
      _ = K / (ε^2 * (n : ℝ) * r) := by
        rw [mul_pow, Real.sq_sqrt hn'.le, mul_pow]
        field_simp [hε.ne', hr.ne', hn'.ne']

end Hansen_METRICS.Ch23
