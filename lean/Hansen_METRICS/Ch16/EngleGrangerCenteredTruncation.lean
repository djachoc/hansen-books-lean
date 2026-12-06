import Hansen_METRICS.Ch14.NeweyWestMixing
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. The part of a mark above an absolute cutoff. -/
def engleGrangerTailMark (L : ℝ) (x : ℝ) : ℝ := if L < |x| then x else 0

/-- ECON Theorem 16.20. The centered tail removed when clipping and recentering observations. -/
def engleGrangerCenteredTail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (L : ℝ) (f : Ω → ℝ) : Ω → ℝ :=
  fun ω => engleGrangerTailMark L (f ω) - ∫ x, engleGrangerTailMark L (f x) ∂P

private theorem measurable_engleGrangerTailMark (L : ℝ) : Measurable (engleGrangerTailMark L) :=
  measurable_id.piecewise (measurableSet_lt measurable_const continuous_abs.measurable) measurable_const

private theorem engleGrangerTailMark_abs_le (L x : ℝ) : |engleGrangerTailMark L x| ≤ |x| := by
  unfold engleGrangerTailMark
  split_ifs <;> simp

private theorem engleGrangerTailMark_memLp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : Ω → ℝ} (hf : Measurable f) {q : ℝ≥0∞} (hF : MemLp f q P) (L : ℝ) :
    MemLp (fun ω => engleGrangerTailMark L (f ω)) q P := by
  apply hF.of_le ((measurable_engleGrangerTailMark L).comp hf).aestronglyMeasurable
  simpa only [Real.norm_eq_abs,Function.comp_apply] using ae_of_all P fun ω => engleGrangerTailMark_abs_le L (f ω)

/-- ECON Theorem 16.20. The first absolute moment of the centered tail decays at least at
rate `L^(1-r)` under a finite `r`th moment. -/
theorem engleGranger_centered_tail_integral_abs_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f)
    {r : ℝ} (hr : 1 < r) (hF : MemLp f (ENNReal.ofReal r) P) {L : ℝ} (hL : 0 < L) :
    (∫ ω, |engleGrangerCenteredTail P L f ω| ∂P) ≤
      2*L^(1-r) * (∫ ω, |f ω|^r ∂P) := by
  let T := fun ω => engleGrangerTailMark L (f ω)
  have hr0 : 0 < r := by linarith
  have hT : MemLp T (ENNReal.ofReal r) P := engleGrangerTailMark_memLp hf hF L
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hr.le
  have hI : Integrable T P := hT.integrable hp1
  have hfPow : Integrable (fun ω => |f ω|^r) P := by
    have h := (integrable_norm_rpow_iff hf.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hr0).ne' ENNReal.ofReal_ne_top).2 hF
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hr0.le] using h
  have hPt (ω : Ω) : |T ω| ≤ L^(1-r)*|f ω|^r := by
    dsimp only [T,engleGrangerTailMark]
    split_ifs with h
    · have hPos : 0 < |f ω| := hL.trans h
      have hm : L^(r-1) ≤ |f ω|^(r-1) := Real.rpow_le_rpow hL.le h.le (by linarith)
      have hN : |f ω| * L^(r-1) ≤ |f ω|^r := calc
        _ ≤ |f ω| * |f ω|^(r-1) := mul_le_mul_of_nonneg_left hm hPos.le
        _ = |f ω|^(1:ℝ) * |f ω|^(r-1) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hPos]; congr 1; ring
      calc
        _ ≤ |f ω|^r / L^(r-1) := (le_div_iff₀ (Real.rpow_pos_of_pos hL _)).2 hN
        _ = _ := by rw [div_eq_mul_inv, ← Real.rpow_neg hL.le, show -(r - 1) = 1 - r by ring, mul_comm]
    · simp only [abs_zero]
      exact mul_nonneg (Real.rpow_nonneg hL.le _) (Real.rpow_nonneg (abs_nonneg _) _)
  have hTbound : (∫ ω, |T ω| ∂P) ≤ L^(1-r) * (∫ ω, |f ω|^r ∂P) := by
    rw [← integral_const_mul]
    exact integral_mono hI.abs (hfPow.const_mul _) hPt
  have hμ : |∫ ω, T ω ∂P| ≤ ∫ ω, |T ω| ∂P := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := P) T
  have hcent : (∫ ω, |engleGrangerCenteredTail P L f ω| ∂P) ≤ (∫ ω, |T ω| ∂P) + |∫ ω, T ω ∂P| := by
    have hDom : Integrable (fun ω => |T ω| + |∫ x, T x ∂P|) P := hI.abs.add (integrable_const _)
    have hA : Integrable (fun ω => |engleGrangerCenteredTail P L f ω|) P :=
      (hI.sub (integrable_const _)).abs
    have hh := integral_mono hA hDom (fun ω => abs_sub (T ω) (∫ x, T x ∂P))
    rw [integral_add hI.abs (integrable_const _), integral_const,measureReal_def,measure_univ,
      ENNReal.toReal_one, one_smul] at hh
    exact hh
  linarith only [hcent,hμ,hTbound]

/-- ECON Theorem 16.20. The centered tail has vanishing marginal `L^r` norm as the cutoff
increases, under the same moment hypothesis. -/
theorem engleGranger_centered_tail_lpNorm_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f)
    {r : ℝ} (hr : 1 < r) (hF : MemLp f (ENNReal.ofReal r) P) :
    Tendsto (fun L : ℝ => lpNorm (engleGrangerCenteredTail P L f) (ENNReal.ofReal r) P)
      atTop (𝓝 0) := by
  let T (L : ℝ) (ω : Ω) := engleGrangerTailMark L (f ω)
  have hr0 : 0 < r := by linarith
  have hp0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr0).ne'
  have hT (L : ℝ) : MemLp (T L) (ENNReal.ofReal r) P := engleGrangerTailMark_memLp hf hF L
  have hfPow : Integrable (fun ω => |f ω|^r) P := by
    have h := (integrable_norm_rpow_iff hf.aestronglyMeasurable hp0 ENNReal.ofReal_ne_top).2 hF
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hr0.le] using h
  have hPow : Tendsto (fun L : ℝ => ∫ ω, |T L ω|^r ∂P) atTop (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence
      (μ := P) (l := (atTop : Filter ℝ)) (F := fun L ω => |T L ω|^r)
      (f := fun _ => (0 : ℝ)) (fun ω => |f ω|^r) (Eventually.of_forall fun L =>
        ((measurable_engleGrangerTailMark L).comp hf).abs.pow_const r |>.aestronglyMeasurable)
      ?_ hfPow ?_
    · simpa only [integral_zero] using h
    · refine Eventually.of_forall fun L => ae_of_all _ fun ω => ?_
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact Real.rpow_le_rpow (abs_nonneg _) (engleGrangerTailMark_abs_le L (f ω)) hr0.le
    · refine ae_of_all _ fun ω => tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop |f ω|] with L hL
      simp only [T,engleGrangerTailMark,ite_eq_right (not_lt_of_ge hL),abs_zero,Real.zero_rpow hr0.ne']
  have hRaw : Tendsto (fun L : ℝ => lpNorm (T L) (ENNReal.ofReal r) P) atTop (𝓝 0) := by
    have ht := hPow.rpow_const (Or.inr (inv_nonneg.mpr hr0.le))
    rw [Real.zero_rpow (inv_ne_zero hr0.ne')] at ht
    refine ht.congr fun L => ?_
    rw [lpNorm_eq_integral_norm_rpow_toReal hp0 ENNReal.ofReal_ne_top (hT L).aestronglyMeasurable,
      ENNReal.toReal_ofReal hr0.le]
    simp only [Real.norm_eq_abs]
  have h' := hRaw.const_mul (2:ℝ)
  rw [mul_zero] at h'
  refine squeeze_zero (fun _ => lpNorm_nonneg) (fun L => ?_) h'
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hr.le
  have hAbs (L : ℝ) : |∫ ω, T L ω ∂P| ≤ lpNorm (T L) (ENNReal.ofReal r) P := by
    have h₂ := ENNReal.toReal_mono (hT L).eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le (μ := P) (f := T L) hp1)
    rw [toReal_eLpNorm,toReal_eLpNorm,lpNorm_one_eq_integral_norm (hT L).aestronglyMeasurable] at h₂
    have h₁ : |∫ ω, T L ω ∂P| ≤ ∫ ω, |T L ω| ∂P := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := P) (T L)
    exact h₁.trans h₂
  calc
    _ ≤ lpNorm (T L) (ENNReal.ofReal r) P +
        lpNorm (fun _ : Ω => ∫ ω, T L ω ∂P) (ENNReal.ofReal r) P := lpNorm_sub_le (hT L) hp1
    _ ≤ _ := by
      rw [lpNorm_const hp0 (MeasureTheory.IsProbabilityMeasure.ne_zero P), measureReal_def,
        measure_univ,ENNReal.toReal_one,Real.one_rpow,mul_one,Real.norm_eq_abs]
      linarith only [hAbs L]

end Hansen_METRICS.Ch16
