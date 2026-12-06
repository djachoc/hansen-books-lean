import Hansen_METRICS.Ch02.LinearProjectionAndCIA
import Hansen_METRICS.Ch23.ThresholdProfileDesign
import Hansen_METRICS.Ch23.ThresholdUniformSampleMoments
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.HausdorffDistance

noncomputable section

open Matrix MeasureTheory Set
open scoped BigOperators ENNReal Matrix Matrix.Norms.Elementwise Topology

namespace Hansen_METRICS.Ch23

local notation "E[" k "]" => EuclideanSpace ℝ (Fin k)

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). Population threshold-regression feature vector in the design's
coefficient coordinates. -/
def thresholdPopulationFeature {Ω : Type*} {k₁ k₂ : ℕ}
    (x₁ : Ω → E[k₁]) (x₂ : Ω → E[k₂]) (q : Ω → ℝ) (γ : ℝ) (ω : Ω) :
    Fin k₁ ⊕ Fin k₂ → ℝ :=
  thresholdDesign (n := 1) (fun _ => x₁ ω) (fun _ => x₂ ω) (fun _ => q ω) γ 0



/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). Every Euclidean regressor coordinate has its block's square-integrability. -/
theorem threshold_euclidean_coordinate_memLp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {k : ℕ} {x : Ω → E[k]} (hm : Measurable x) (hL : MemLp x 2 P)
    (i : Fin k) : MemLp (fun ω => (x ω).ofLp i) 2 P := by
  exact hL.norm.mono' ((EuclideanSpace.proj i).continuous.measurable.comp hm).aestronglyMeasurable
    (ae_of_all _ fun ω => PiLp.norm_apply_le (x ω) i)

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). Square-integrability of the two regressor blocks supplies the
coordinatewise moment required for every cutoff design. -/
theorem threshold_population_feature_memLp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {k₁ k₂ : ℕ}
    (x₁ : Ω → E[k₁]) (x₂ : Ω → E[k₂]) (q : Ω → ℝ) (γ : ℝ)
    (hx₁ : Measurable x₁) (hx₂ : Measurable x₂) (hq : Measurable q)
    (h₁ : MemLp x₁ 2 P) (h₂ : MemLp x₂ 2 P) :
    ∀ j, MemLp (fun ω => thresholdPopulationFeature x₁ x₂ q γ ω j) 2 P := by
  intro j
  cases j with
  | inl i => exact threshold_euclidean_coordinate_memLp hx₁ h₁ i
  | inr i =>
    convert (threshold_euclidean_coordinate_memLp hx₂ h₂ i).indicator (hq (measurableSet_Ici (a := γ))) using 1
    funext ω
    by_cases h : γ ≤ q ω <;> simp [thresholdPopulationFeature, thresholdDesign, h]

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). The rank condition of Result 23.7 is exactly positive definiteness of the
population Gram in the finite threshold design coordinates. -/
theorem threshold_population_gram_posDef {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {k₁ k₂ : ℕ}
    (x₁ : Ω → E[k₁]) (x₂ : Ω → E[k₂]) (q : Ω → ℝ) (γ : ℝ)
    (hCoord : ∀ j, MemLp (fun ω => thresholdPopulationFeature x₁ x₂ q γ ω j) 2 P)
    (hRank : ∀ b : E[k₁] × E[k₂], b ≠ 0 →
      0 < ∫ ω, (thresholdFit b.1 b.2 (x₁ ω) (x₂ ω) (q ω) γ)^2 ∂P) :
    (Ch02.gramMatrix P (thresholdPopulationFeature x₁ x₂ q γ)).PosDef := by
  let X := thresholdPopulationFeature x₁ x₂ q γ
  let G := Ch02.gramMatrix P X
  have hGram := Ch02.gramMatrix_posSemidef hCoord
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hGram.2.2.isHermitian, fun b hb => ?_⟩
  obtain ⟨u, hu⟩ := thresholdCoefficients_surjective b
  have hu₀ : u ≠ 0 := by
    intro h
    apply hb
    rw [← hu, h]
    funext i
    cases i <;> rfl
  have heval (ω : Ω) :
      X ω ⬝ᵥ b = thresholdFit u.1 u.2 (x₁ ω) (x₂ ω) (q ω) γ := by
    rw [← hu]
    exact thresholdDesign_mulVec (fun _ => x₁ ω) (fun _ => x₂ ω) (fun _ => q ω) γ u (0 : Fin 1)
  have hQuad : b ⬝ᵥ (G *ᵥ b) =
      ∫ ω, (thresholdFit u.1 u.2 (x₁ ω) (x₂ ω) (q ω) γ)^2 ∂P := by
    refine (hGram.2.1 b).trans (integral_congr_ae (ae_of_all _ ?_))
    intro ω
    exact congrArg (fun r : ℝ => r^2) (heval ω)
  change 0 < star b ⬝ᵥ (G *ᵥ b)
  rw [star_trivial, hQuad]
  exact hRank u hu₀

private theorem threshold_upper_mark_continuous {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {q z : Ω → ℝ} (hq : Measurable q) (hz : Integrable z P)
    (hNoAtom : ∀ t, P {x | q x = t} = 0) :
    Continuous (fun t => ∫ x, (q ⁻¹' Ici t).indicator z x ∂P) := by
  have h := (continuous_const (y := ∫ x, z x ∂P)).sub (threshold_halfline_mark_continuous hq hz hNoAtom)
  refine h.congr fun t => ?_
  rw [integral_indicator (hq measurableSet_Ici)]
  have heq : q ⁻¹' Ici t = (q ⁻¹' Iio t)ᶜ := by ext x; simp [not_lt]
  rw [heq]
  have hs := integral_add_compl (hq (measurableSet_Iio (a := t))) hz
  change (∫ x, z x ∂P) - (∫ x in q ⁻¹' Iio t, z x ∂P) = ∫ x in (q ⁻¹' Iio t)ᶜ, z x ∂P
  linarith only [hs]

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). The population threshold Gram varies continuously with the cutoff
under an atomless threshold law and square-integrable regressors. -/
theorem threshold_population_gram_continuous {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {k₁ k₂ : ℕ} (x₁ : Ω → E[k₁]) (x₂ : Ω → E[k₂]) (q : Ω → ℝ)
    (hq : Measurable q) (hNoAtom : ∀ t, P {x | q x = t} = 0)
    (h₁ : ∀ i, MemLp (fun ω => (x₁ ω).ofLp i) 2 P)
    (h₂ : ∀ i, MemLp (fun ω => (x₂ ω).ofLp i) 2 P) :
    Continuous (fun γ => Ch02.gramMatrix P (thresholdPopulationFeature x₁ x₂ q γ)) := by
  apply continuous_matrix
  intro i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      change Continuous (fun _ : ℝ => ∫ ω, (x₁ ω).ofLp i * (x₁ ω).ofLp j ∂P)
      exact continuous_const
    | inr j =>
      convert threshold_upper_mark_continuous hq ((h₁ i).integrable_mul (h₂ j)) hNoAtom using 1
      funext γ
      apply integral_congr_ae
      refine ae_of_all _ fun ω => ?_
      by_cases h : γ ≤ q ω <;>
        simp [thresholdPopulationFeature, thresholdDesign, h]
  | inr i =>
    cases j with
    | inl j =>
      convert threshold_upper_mark_continuous hq ((h₂ i).integrable_mul (h₁ j)) hNoAtom using 1
      funext γ
      apply integral_congr_ae
      refine ae_of_all _ fun ω => ?_
      by_cases h : γ ≤ q ω <;>
        simp [thresholdPopulationFeature, thresholdDesign, h]
    | inr j =>
      convert threshold_upper_mark_continuous hq ((h₂ i).integrable_mul (h₂ j)) hNoAtom using 1
      funext γ
      apply integral_congr_ae
      refine ae_of_all _ fun ω => ?_
      by_cases h : γ ≤ q ω <;>
        simp [thresholdPopulationFeature, thresholdDesign, h]


/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). The regressor moments and threshold density of Result 23.7 imply a
continuous population Gram family whose matrices are positive definite
throughout the threshold search set, under the rank condition of Result 23.7. -/
theorem threshold_population_gram_from_hypotheses {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k₁ k₂ : ℕ}
    (x₁ : Ω → E[k₁]) (x₂ : Ω → E[k₂]) (q : Ω → ℝ)
    (hx₁ : Measurable x₁) (hx₂ : Measurable x₂) (hq : Measurable q)
    (h₁ : MemLp x₁ 4 P) (h₂ : MemLp x₂ 4 P) {f : ℝ → ℝ}
    (hDensity : P.map q = volume.withDensity (fun t => ENNReal.ofReal (f t)))
    {Γ : Set ℝ}
    (hRank : ∀ γ ∈ Γ, ∀ b : E[k₁] × E[k₂], b ≠ 0 →
      0 < ∫ ω, (thresholdFit b.1 b.2 (x₁ ω) (x₂ ω) (q ω) γ)^2 ∂P) :
    Continuous (fun γ => Ch02.gramMatrix P (thresholdPopulationFeature x₁ x₂ q γ)) ∧
      ∀ γ ∈ Γ, (Ch02.gramMatrix P (thresholdPopulationFeature x₁ x₂ q γ)).PosDef := by
  have hNoAtom (t : ℝ) : P {x | q x = t} = 0 := by
    change P (q ⁻¹' {t}) = 0
    have hr : volume.restrict ({t} : Set ℝ) = 0 :=
      Measure.restrict_eq_zero.mpr (measure_singleton t)
    rw [← Measure.map_apply hq (measurableSet_singleton _), hDensity,
      withDensity_apply _ (measurableSet_singleton _), hr, lintegral_zero_measure]
  have h₁' : MemLp x₁ 2 P := h₁.mono_exponent (by norm_num)
  have h₂' : MemLp x₂ 2 P := h₂.mono_exponent (by norm_num)
  exact ⟨threshold_population_gram_continuous x₁ x₂ q hq hNoAtom
      (threshold_euclidean_coordinate_memLp hx₁ h₁') (threshold_euclidean_coordinate_memLp hx₂ h₂'),
    fun γ hγ => threshold_population_gram_posDef x₁ x₂ q γ
      (threshold_population_feature_memLp x₁ x₂ q γ hx₁ hx₂ hq h₁' h₂') (hRank γ hγ)⟩

end Hansen_METRICS.Ch23
