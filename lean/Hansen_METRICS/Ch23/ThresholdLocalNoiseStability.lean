import Hansen_METRICS.Ch23.ThresholdShellScore
import Hansen_METRICS.Ch23.ThresholdLocalProfileMarks

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set AsymptoticStatistics.EmpiricalProcess
open scoped BigOperators ENNReal Topology

namespace Hansen_METRICS.Ch23

private theorem threshold_local_band_eLpNorm_two {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : Ω → ℝ} (hf : MemLp f 2 P) :
    eLpNorm f 2 P = ENNReal.ofReal (Real.sqrt (∫ x, (f x)^2 ∂P)) := by
  rw [eLpNorm_eq_eLpNorm' (by norm_num) (by simp) hf.aestronglyMeasurable, ENNReal.toReal_ofNat]
  rw [eLpNorm'_eq_lintegral_enorm]
  have heq (x : Ω) : ‖f x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal ((f x)^2) := by
    rw [Real.enorm_eq_ofReal_abs]
    calc
      _ = ENNReal.ofReal (|f x| ^ (2 : ℝ)) :=
        ENNReal.ofReal_rpow_of_nonneg (p := (2 : ℝ)) (abs_nonneg (f x)) (by norm_num)
      _ = _ := by rw [Real.rpow_two, sq_abs]
  simp_rw [heq]
  rw [← ofReal_integral_eq_lintegral_ofReal hf.integrable_sq (ae_of_all _ fun _ => sq_nonneg _),
    Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => sq_nonneg _) (by norm_num),
    one_div]

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). On a shrinking cutoff range, centered unscaled error-mark scores
have uniformly vanishing increments at the root-sample-size scale. -/
theorem threshold_local_unscaled_score_increments_vanish {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Ξ} [IsProbabilityMeasure μ]
    (X : ℕ → Ξ → Ω) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hLaw : μ.map (X 0) = P) {q z : Ω → ℝ} (hq : Measurable q) (hz : Measurable z)
    (hz₂ : MemLp z 2 P) (γ : ℝ) (hAtom : P {ω | q ω = γ} = 0)
    {lo hi : ℝ} (a : Icc lo hi) (h : ℕ → ℝ) (hh : ∀ n, 0 < h n)
    (h0 : Tendsto h atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n => μ.real {ξ | ∃ t : Icc lo hi, ε ≤
      |empiricalProcess P n (fun i : Fin n => X i.val ξ)
        ((thresholdLocalBin q γ (h n) lo t.val).indicator z) -
      empiricalProcess P n (fun i : Fin n => X i.val ξ)
        ((thresholdLocalBin q γ (h n) lo a.val).indicator z)|}) atTop (𝓝 0) := by
  intro ε hε
  let B (n : ℕ) := thresholdLocalBin q γ (h n) lo hi
  let m (n : ℕ) := ∫ ω in B n, (z ω)^2 ∂P
  have hB (n : ℕ) : MeasurableSet (B n) := thresholdLocalBin_measurableSet hq _ _ _ _
  have hM : Tendsto m atTop (𝓝 0) := by
    let F (n : ℕ) := (B n).indicator (fun ω => (z ω)^2)
    have hInt : Tendsto (fun n => ∫ ω, F n ω ∂P) atTop (𝓝 (∫ _ : Ω, (0 : ℝ) ∂P)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun ω => (z ω)^2)
        (Eventually.of_forall fun n => ((hz.pow_const 2).indicator (hB n)).aestronglyMeasurable)
        (Eventually.of_forall fun n => ae_of_all _ fun ω => ?_) hz₂.integrable_sq ?_
      · by_cases hBν : ω ∈ B n <;> simp [F, hBν, sq_nonneg]
      · have hNE : ∀ᵐ ω ∂P, q ω ≠ γ := ae_iff.mpr (by simpa only [not_ne_iff] using hAtom)
        filter_upwards [hNE] with ω hω
        have hDist : 0 < |q ω-γ| := abs_pos.mpr (sub_ne_zero.mpr hω)
        have hT : Tendsto (fun n => max |lo| |hi| * h n) atTop (𝓝 0) := by
          simpa only [mul_zero] using h0.const_mul (max |lo| |hi|)
        apply tendsto_const_nhds.congr'
        filter_upwards [hT.eventually (Iio_mem_nhds hDist)] with n hn
        exact (indicator_of_notMem (fun hnB => (not_le_of_gt hn) (thresholdLocalBin_bound (hh n) hnB)) _).symm
    simpa only [F, integral_indicator (hB _), integral_zero, m] using hInt
  have hm₀ (n : ℕ) : 0 ≤ m n := integral_nonneg fun _ => sq_nonneg _
  obtain ⟨K, hK, hTail⟩ := threshold_band_score_tail
  have hNormEq (n : ℕ) : eLpNorm ((B n).indicator (fun ω => |z ω|)) 2 P =
      ENNReal.ofReal (Real.sqrt (m n)) := by
    have hzabs : MemLp (fun ω => |z ω|) 2 P := by simpa only [Real.norm_eq_abs] using hz₂.norm
    rw [threshold_local_band_eLpNorm_two (hzabs.indicator (hB n))]
    have hE : (fun ω => ((B n).indicator (fun y => |z y|) ω)^2) =
        (B n).indicator (fun ω => (z ω)^2) := by
      funext ω
      by_cases hω : ω ∈ B n <;> simp [hω, sq_abs]
    rw [hE, integral_indicator (hB n)]
  let b (n : ℕ) := (2*(K*ENNReal.ofReal (Real.sqrt (m n)) + ENNReal.ofReal (2*m n))) / ENNReal.ofReal ε
  have hSqrt : Tendsto (fun n => Real.sqrt (m n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp hM
  have hRoot : Tendsto (fun n => ENNReal.ofReal (Real.sqrt (m n))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hSqrt
  have hErr : Tendsto (fun n => ENNReal.ofReal (2*m n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hM.const_mul 2)
  have hSum : Tendsto (fun n => K * ENNReal.ofReal (Real.sqrt (m n)) + ENNReal.ofReal (2*m n))
      atTop (𝓝 0) := by
    simpa only [mul_zero, zero_add] using
      (ENNReal.Tendsto.const_mul hRoot (Or.inr hK.ne)).add hErr
  have hLim : Tendsto b atTop (𝓝 0) := by
    simpa only [b, mul_zero, ENNReal.zero_div] using
      ENNReal.Tendsto.div_const (ENNReal.Tendsto.const_mul hSum (Or.inr (by norm_num : (2:ℝ≥0∞) ≠ ∞)))
        (Or.inr (ENNReal.ofReal_ne_zero_iff.mpr hε))
  have hReal : Tendsto (fun n => (b n).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).tendsto.comp hLim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hReal
    (Eventually.of_forall fun _ => measureReal_nonneg) (Eventually.of_forall fun n => ?_)
  apply ENNReal.toReal_mono
  · exact ENNReal.div_ne_top (by finiteness) (ENNReal.ofReal_ne_zero_iff.mpr hε)
  have hBnd := hTail P μ X hX hind hid hLaw hq hz hz₂ γ (h n) a n hε
  change _ ≤ (2*(K*eLpNorm ((B n).indicator (fun ω => |z ω|)) 2 P +
    ENNReal.ofReal (2*(Real.sqrt n*((n : ℝ)+1)⁻¹)*m n))) / ENNReal.ofReal ε at hBnd
  rw [hNormEq] at hBnd
  refine hBnd.trans (ENNReal.div_le_div_right ?_ _)
  refine mul_le_mul_right (add_le_add_right (ENNReal.ofReal_le_ofReal ?_) _) _
  have hFac : Real.sqrt n * ((n : ℝ)+1)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]
    nlinarith only [sq_nonneg (Real.sqrt (n : ℝ) - 1), Real.sq_sqrt (Nat.cast_nonneg n)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hFac (by norm_num : (0 : ℝ) ≤ 2)) (hm₀ n)

end Hansen_METRICS.Ch23
