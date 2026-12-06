import Hansen_METRICS.Ch23.ThresholdPopulationRank
import Hansen_METRICS.Ch23.ThresholdProjectionScale
import Mathlib.Topology.Order.Compact

noncomputable section

open Filter MeasureTheory Matrix Set
open scoped Matrix Matrix.Norms.Elementwise Topology

namespace Hansen_METRICS.Ch23

local notation "E[" k "]" => EuclideanSpace ℝ (Fin k)

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). The population mark cross moment is continuous in the threshold. -/
theorem threshold_population_crossMoment_continuous {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {k₁ k₂ : ℕ} (x₁ : Ω → E[k₁]) (x₂ : Ω → E[k₂]) (q : Ω → ℝ)
    {z : Ω → ℝ} (hz : MemLp z 2 P) (hq : Measurable q)
    (hNoAtom : ∀ t, P {x | q x = t} = 0)
    (h₂ : ∀ j, MemLp (fun ω => (x₂ ω).ofLp j) 2 P) :
    Continuous (fun γ => Ch02.crossMoment P (thresholdPopulationFeature x₁ x₂ q γ) z) := by
  apply continuous_pi
  intro i
  cases i with
  | inl i =>
    change Continuous (fun _ : ℝ => ∫ ω, (x₁ ω).ofLp i * z ω ∂P)
    exact continuous_const
  | inr i =>
    let w := fun ω => (x₂ ω).ofLp i * z ω
    have hw : Integrable w P := (h₂ i).integrable_mul hz
    have h := (continuous_const (y := ∫ x, w x ∂P)).sub (threshold_halfline_mark_continuous hq hw hNoAtom)
    refine h.congr fun t => ?_
    have hEval (ω : Ω) : thresholdPopulationFeature x₁ x₂ q t ω (Sum.inr i) * z ω =
        (q ⁻¹' Ici t).indicator w ω := by
      by_cases ht : t ≤ q ω <;> simp [thresholdPopulationFeature, thresholdDesign, w, ht]
    simp only [Ch02.crossMoment, hEval]
    rw [integral_indicator (hq measurableSet_Ici)]
    have heq : q ⁻¹' Ici t = (q ⁻¹' Iio t)ᶜ := by ext x; simp [not_lt]
    rw [heq]
    have hs := integral_add_compl (hq (measurableSet_Iio (a := t))) hw
    change (∫ x, w x ∂P) - (∫ x in q ⁻¹' Iio t, w x ∂P) = ∫ x in (q ⁻¹' Iio t)ᶜ, w x ∂P
    linarith only [hs]

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). Population residual loss when projecting a signal onto the threshold design. -/
def thresholdPopulationResidualLoss {Ω : Type*} [MeasurableSpace Ω] {k₁ k₂ : ℕ}
    (P : Measure Ω) (x₁ : Ω → E[k₁]) (x₂ : Ω → E[k₂]) (q z : Ω → ℝ) (γ : ℝ) : ℝ :=
  (∫ ω, (z ω)^2 ∂P) - thresholdGramScoreGain
    (Ch02.gramMatrix P (thresholdPopulationFeature x₁ x₂ q γ))
    (Ch02.crossMoment P (thresholdPopulationFeature x₁ x₂ q γ) z)

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). The projection identification condition of Result 23.7 gives a positive uniform separation
on the search set away from the true threshold. -/
theorem threshold_population_residual_separation {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {k₁ k₂ : ℕ} (x₁ : Ω → E[k₁]) (x₂ : Ω → E[k₂]) (q : Ω → ℝ)
    {z : Ω → ℝ} (hz : MemLp z 2 P)
    (hx₁ : Measurable x₁) (hx₂ : Measurable x₂) (hq : Measurable q)
    (hNoAtom : ∀ t, P {x | q x = t} = 0) (h₁ : MemLp x₁ 2 P) (h₂ : MemLp x₂ 2 P)
    {γ₀ : ℝ} {Γ : Set ℝ} (hΓ : IsCompact Γ)
    (hRank : ∀ γ ∈ Γ, (Ch02.gramMatrix P (thresholdPopulationFeature x₁ x₂ q γ)).PosDef)
    (hIdentified : ∀ γ ∈ Γ, γ ≠ γ₀ → ∀ b : E[k₁] × E[k₂],
      0 < ∫ ω, (z ω - thresholdFit b.1 b.2 (x₁ ω) (x₂ ω) (q ω) γ)^2 ∂P)
    {r : ℝ} (hr : 0 < r) :
    ∃ c > 0, ∀ γ ∈ Γ, r ≤ |γ - γ₀| → c ≤ thresholdPopulationResidualLoss P x₁ x₂ q z γ := by
  let F := fun γ => thresholdPopulationFeature x₁ x₂ q γ
  let G := fun γ => Ch02.gramMatrix P (F γ)
  let u := fun γ => Ch02.crossMoment P (F γ) z
  let L := thresholdPopulationResidualLoss P x₁ x₂ q z
  have hG : Continuous G := threshold_population_gram_continuous x₁ x₂ q hq hNoAtom
      (threshold_euclidean_coordinate_memLp hx₁ h₁) (threshold_euclidean_coordinate_memLp hx₂ h₂)
  have hu : Continuous u := threshold_population_crossMoment_continuous x₁ x₂ q hz hq hNoAtom
      (threshold_euclidean_coordinate_memLp hx₂ h₂)
  have hL : ContinuousOn L Γ := by
    intro t ht
    have hU : IsUnit (G t).det := (Matrix.isUnit_iff_isUnit_det _).mp (hRank t ht).isUnit
    have hcont : ContinuousAt (fun v => thresholdGramScoreGain (G v) (u v)) t :=
      ContinuousAt.comp₂ (g := G) (h := u) (x := t)
        (continuousAt_thresholdGramScoreGain hU (u t)) hG.continuousAt hu.continuousAt
    exact (continuousAt_const.sub hcont).continuousWithinAt
  have hLp (t : ℝ) (ht : t ∈ Γ) (hne : t ≠ γ₀) : 0 < L t := by
    have hA : Ch02.Assumption2_1 P (F t) z :=
      ⟨hz, threshold_population_feature_memLp x₁ x₂ q t hx₁ hx₂ hq h₁ h₂, hRank t ht⟩
    obtain ⟨b, hb⟩ := thresholdCoefficients_surjective (Ch02.blpCoef P (F t) z)
    have hExact : L t = ∫ ω, (z ω - thresholdFit b.1 b.2 (x₁ ω) (x₂ ω) (q ω) t)^2 ∂P := by
      rw [show L t = ∫ ω, (Ch02.blpError P (F t) z ω)^2 ∂P from
          (Ch02.result_2_20_linear_predictor_error_variance hA).1.symm]
      apply integral_congr_ae
      refine ae_of_all _ fun ω => congrArg (fun k : ℝ => (z ω - k)^2) ?_
      rw [← hb]
      exact thresholdDesign_mulVec (fun _ => x₁ ω) (fun _ => x₂ ω) (fun _ => q ω) t b (0 : Fin 1)
    rw [hExact]
    exact hIdentified t ht hne b
  let K := Γ ∩ {γ : ℝ | r ≤ |γ - γ₀|}
  have hK : IsCompact K := by
    refine hΓ.inter_right ?_
    exact isClosed_le continuous_const (continuous_id.sub continuous_const).abs
  by_cases hne : K.Nonempty
  · obtain ⟨t, ht, hmin⟩ := hK.exists_isMinOn hne (hL.mono inter_subset_left)
    refine ⟨L t, hLp t ht.1 ?_, fun γ hγ hdist => hmin ⟨hγ, hdist⟩⟩
    intro heq
    have hdist := ht.2
    change r ≤ |t - γ₀| at hdist
    simp only [heq, sub_self, abs_zero, not_le.mpr hr] at hdist
  · refine ⟨1, one_pos, fun γ hγ hdist => False.elim ?_⟩
    exact hne ⟨γ, hγ, hdist⟩

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). Under the density, rank, identification, and fourth-moment
assumptions of Result 23.7, the projected threshold signal is uniformly separated away
from the true threshold. -/
theorem threshold_population_residual_separation_from_hypotheses {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k₁ k₂ : ℕ}
    (x₁ : Ω → E[k₁]) (x₂ : Ω → E[k₂]) (q : Ω → ℝ)
    (hx₁ : Measurable x₁) (hx₂ : Measurable x₂) (hq : Measurable q)
    (h₁ : MemLp x₁ 4 P) (h₂ : MemLp x₂ 4 P) {f : ℝ → ℝ}
    (hDensity : P.map q = volume.withDensity (fun t => ENNReal.ofReal (f t)))
    (γ₀ : ℝ) (c : E[k₂]) {Γ : Set ℝ} (hΓ : IsCompact Γ)
    (hRank : ∀ γ ∈ Γ, ∀ b : E[k₁] × E[k₂], b ≠ 0 →
      0 < ∫ ω, (thresholdFit b.1 b.2 (x₁ ω) (x₂ ω) (q ω) γ)^2 ∂P)
    (hIdentified : ∀ γ ∈ Γ, γ ≠ γ₀ → ∀ b : E[k₁] × E[k₂],
      0 < ∫ ω, (thresholdFit 0 c (x₁ ω) (x₂ ω) (q ω) γ₀ -
        thresholdFit b.1 b.2 (x₁ ω) (x₂ ω) (q ω) γ)^2 ∂P)
    {r : ℝ} (hr : 0 < r) :
    ∃ m > 0, ∀ γ ∈ Γ, r ≤ |γ - γ₀| →
      m ≤ thresholdPopulationResidualLoss P x₁ x₂ q
        (fun ω => thresholdFit 0 c (x₁ ω) (x₂ ω) (q ω) γ₀) γ := by
  have hNoAtom (t : ℝ) : P {x | q x = t} = 0 := by
    change P (q ⁻¹' {t}) = 0
    have hNull : volume.restrict ({t} : Set ℝ) = 0 :=
      Measure.restrict_eq_zero.mpr (measure_singleton t)
    rw [← Measure.map_apply hq (measurableSet_singleton _), hDensity,
      withDensity_apply _ (measurableSet_singleton _), hNull, lintegral_zero_measure]
  have h₁' : MemLp x₁ 2 P := h₁.mono_exponent (by norm_num)
  have h₂' : MemLp x₂ 2 P := h₂.mono_exponent (by norm_num)
  have hc := (innerSL ℝ c).comp_memLp' h₂'
  have hz : MemLp (fun ω => thresholdFit 0 c (x₁ ω) (x₂ ω) (q ω) γ₀) 2 P := by
    convert hc.indicator (hq (measurableSet_Ici (a := γ₀))) using 1
    funext ω
    by_cases hqω : γ₀ ≤ q ω <;> simp [thresholdFit, hqω]
  exact threshold_population_residual_separation x₁ x₂ q hz hx₁ hx₂ hq hNoAtom h₁' h₂'
    hΓ (threshold_population_gram_from_hypotheses x₁ x₂ q hx₁ hx₂ hq h₁ h₂ hDensity hRank).2 hIdentified hr

end Hansen_METRICS.Ch23
