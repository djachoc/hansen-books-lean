import StatLean.AsymptoticStatistics.EmpiricalProcess.ChangingLindeberg
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section

open Filter MeasureTheory Set AsymptoticStatistics.EmpiricalProcess
open scoped ENNReal Topology

namespace Hansen_METRICS.Ch23

/-- Uniformly bounded second moments and a fourth moment of order the
inverse bandwidth give changing-envelope Lindeberg when the expected
number of observations in a local bin diverges. -/
theorem threshold_local_changingLindeberg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (Φ : ℕ → Ω → ℝ) (hΦ : ∀ n, Measurable (Φ n))
    (hSq : ∀ n, Integrable (fun ω => Φ n ω ^ 2) P)
    (hFourth : ∀ n, Integrable (fun ω => Φ n ω ^ 4) P)
    {a : ℝ} (hSecondT : Tendsto (fun n => ∫ ω, Φ n ω ^ 2 ∂P) atTop (𝓝 a))
    {h : ℕ → ℝ} (hh : ∀ n, 0 < h n)
    (hnT : Tendsto (fun n : ℕ => (n : ℝ) * h n) atTop atTop)
    {K : ℝ}
    (hb : ∀ᶠ n in atTop, (∫ ω, Φ n ω ^ 4 ∂P) ≤ K / h n) :
    ChangingLindeberg P Φ := by
  constructor
  · have hBound : Bornology.IsBounded (range (fun n => ∫ ω, Φ n ω ^ 2 ∂P)) :=
      Metric.isBounded_range_of_tendsto _ hSecondT
    obtain ⟨C, hC⟩ := hBound.bddAbove
    refine ⟨ENNReal.ofReal C, ENNReal.ofReal_lt_top, fun n => ?_⟩
    rw [← ofReal_integral_eq_lintegral_ofReal (hSq n) (Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hC (mem_range_self n))
  · intro ε hε
    let A (n : ℕ) := {ω | ε * Real.sqrt n < |Φ n ω|}
    have hA (n : ℕ) : MeasurableSet (A n) :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp (hΦ n))
    let B (n : ℕ) := K / (ε ^ 2 * ((n : ℝ) * h n))
    have hB : Tendsto B atTop (𝓝 0) := by
      have hDecay := (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).comp hnT
      have hEq (n : ℕ) : B n = (K / ε ^ 2) * ((n : ℝ) * h n)⁻¹ := by
        dsimp only [B]
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]
      have hDecay' : Tendsto (fun n : ℕ => (K / ε ^ 2) * ((n : ℝ) * h n)⁻¹) atTop (𝓝 0) := by
        simpa only [mul_zero, Function.comp_apply] using hDecay.const_mul (K / ε ^ 2)
      exact hDecay'.congr fun n => (hEq n).symm
    have hB' : Tendsto (ENNReal.ofReal ∘ B) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hB)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      hB' (Eventually.of_forall fun _ => zero_le)
    filter_upwards [eventually_gt_atTop 0, hb] with n hn hbn
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    have hscale : 0 < ε ^ 2 * (n : ℝ) := by positivity
    have hPoint : ∀ᵐ ω ∂P.restrict (A n),
        Φ n ω ^ 2 ≤ (ε ^ 2 * (n : ℝ))⁻¹ * Φ n ω ^ 4 := by
      filter_upwards [ae_restrict_mem (hA n)] with ω hω
      have hCross : ε * Real.sqrt n ≤ |Φ n ω| := (show _ < _ from hω).le
      have hs := pow_le_pow_left₀ (by positivity : 0 ≤ ε * Real.sqrt n) hCross 2
      rw [mul_pow, Real.sq_sqrt hnR.le, sq_abs] at hs
      rw [← div_eq_inv_mul, le_div_iff₀ hscale]
      nlinarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg (Φ n ω))]
    have hIntegral : (∫ ω in A n, Φ n ω ^ 2 ∂P) ≤ B n := by
      calc
        _ ≤ ∫ ω in A n, (ε ^ 2 * (n : ℝ))⁻¹ * Φ n ω ^ 4 ∂P :=
          integral_mono_ae (hSq n).integrableOn ((hFourth n).const_mul _).integrableOn hPoint
        _ ≤ ∫ ω, (ε ^ 2 * (n : ℝ))⁻¹ * Φ n ω ^ 4 ∂P :=
          setIntegral_le_integral ((hFourth n).const_mul _)
            (Eventually.of_forall fun _ => by positivity)
        _ = (ε ^ 2 * (n : ℝ))⁻¹ * (∫ ω, Φ n ω ^ 4 ∂P) := integral_const_mul _ _
        _ ≤ (ε ^ 2 * (n : ℝ))⁻¹ * (K / h n) :=
          mul_le_mul_of_nonneg_left hbn (inv_nonneg.mpr hscale.le)
        _ = B n := by
          dsimp only [B]
          field_simp [hε.ne', hnR.ne', (hh n).ne']
    change (∫⁻ ω in A n, ENNReal.ofReal (Φ n ω ^ 2) ∂P) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal (hSq n).integrableOn
      (Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hIntegral

end Hansen_METRICS.Ch23
