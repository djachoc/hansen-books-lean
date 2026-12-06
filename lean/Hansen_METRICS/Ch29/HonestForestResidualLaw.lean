import Hansen_METRICS.Ch29.HonestForestExpectedDiameter
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

noncomputable section

open Filter MeasureTheory Set
open scoped Classical NNReal

namespace Hansen_METRICS.Ch29

/-- A centered conditional residual stays centered after pushing forward to
its observation law and conditioning on the same feature. -/
theorem forest_condExp_zero_of_data_law {Ω E X : Type*} [mΩ : MeasurableSpace Ω]
    [mE : MeasurableSpace E] [MeasurableSpace X] {μ : Measure Ω} {Q : Measure E}
    [IsFiniteMeasure μ] [IsFiniteMeasure Q]
    (data : Ω → E) (hData : MeasurePreserving data μ Q)
    (feature : E → X) (hFeature : Measurable feature)
    (r : E → ℝ) (hr : Integrable r Q)
    (h₀ : μ[r ∘ data | MeasurableSpace.comap (feature ∘ data) inferInstance] =ᵐ[μ] 0) :
    Q[r | MeasurableSpace.comap feature inferInstance] =ᵐ[Q] 0 := by
  have hg : MeasurableSpace.comap feature inferInstance ≤ mE := hFeature.comap_le
  have hG₀ : MeasurableSpace.comap (feature ∘ data) inferInstance ≤ mΩ :=
    (hFeature.comp hData.measurable).comap_le
  let : IsFiniteMeasure (Q.trim hg) := isFiniteMeasure_trim hg
  let : IsFiniteMeasure (μ.trim hG₀) := isFiniteMeasure_trim hG₀
  have hi := hData.integrable_comp_of_integrable hr
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq hg hr
  · exact fun _ _ _ => (integrable_zero _ _ _).integrableOn
  · intro s hs _
    obtain ⟨B,hB,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
    have hM : AEStronglyMeasurable r (Measure.map data μ) := by
      rw [hData.map_eq]
      exact hr.aestronglyMeasurable
    have hMap : (∫ z in feature ⁻¹' B, r z ∂Q) =
        ∫ ω in (feature ∘ data) ⁻¹' B, (r ∘ data) ω ∂μ := by
      rw [← hData.map_eq]
      exact setIntegral_map (hFeature hB) hM hData.measurable.aemeasurable
    have hBs : MeasurableSet[MeasurableSpace.comap (feature ∘ data) inferInstance] ((feature ∘ data) ⁻¹' B) :=
      MeasurableSpace.measurableSet_comap.mpr ⟨B,hB,rfl⟩
    rw [hMap, ← setIntegral_condExp hG₀ hi hBs]
    rw [setIntegral_congr_ae (hG₀ _ hBs) (h₀.mono fun ω hω _ => hω)]
    simp
  · exact stronglyMeasurable_const.aestronglyMeasurable

/-- ECON Result (29.17). Pass the book's conditional mean and uniform feature
law to the joint law of a single observation, giving an integrable centered
residual for the prediction-bias calculation. -/
theorem forest_residual_law_of_conditional_mean {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    (Z : Ω → (Fin d → ℝ) × ℝ) (hZ : Measurable Z)
    (m : (Fin d → ℝ) → ℝ) (L : ℝ≥0)
    (hm : LipschitzOnWith L m (Icc (0 : Fin d → ℝ) 1))
    (hY : Integrable (fun ω => (Z ω).2) μ)
    (hUniform : Measure.map (fun ω => (Z ω).1) μ = volume.restrict (Icc (0 : Fin d → ℝ) 1))
    (hMean : μ[(fun ω => (Z ω).2) | MeasurableSpace.comap (fun ω => (Z ω).1) inferInstance] =ᵐ[μ]
      fun ω => m (Z ω).1) :
    let Q := Measure.map Z μ
    let r (z : (Fin d → ℝ) × ℝ) := z.2-m z.1
    (∀ᵐ z ∂Q, z.1 ∈ Icc (0 : Fin d → ℝ) 1) ∧
      Integrable (Prod.snd : (Fin d → ℝ) × ℝ → ℝ) Q ∧ Integrable r Q ∧
      Q[r | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[Q] 0 := by
  intro Q r
  let C := Icc (0 : Fin d → ℝ) 1
  let X (ω : Ω) := (Z ω).1
  have hg : MeasurableSpace.comap X inferInstance ≤ mΩ := hZ.fst.comap_le
  let : IsFiniteMeasure (μ.trim hg) := isFiniteMeasure_trim hg
  have hQ : MeasurePreserving Z μ Q := ⟨hZ,rfl⟩
  have hMap : Measure.map (Prod.fst : (Fin d → ℝ) × ℝ → Fin d → ℝ) Q = volume.restrict C := by
    change Measure.map Prod.fst (Measure.map Z μ) = _
    rw [Measure.map_map measurable_fst hZ]
    exact hUniform
  have hCube : ∀ᵐ z ∂Q, z.1 ∈ C := by
    apply ae_of_ae_map measurable_fst.aemeasurable
    rw [hMap]
    exact ae_restrict_mem measurableSet_Icc
  let M := C.piecewise m (fun _ => 0)
  have hM : Measurable M :=
    hm.continuousOn.measurable_piecewise continuous_const.continuousOn measurableSet_Icc
  have hrM : AEStronglyMeasurable r Q := by
    apply ((measurable_snd.sub (hM.comp measurable_fst)).aestronglyMeasurable (μ := Q)).congr
    filter_upwards [hCube] with z hz
    change z.2-M z.1 = z.2-m z.1
    rw [show M z.1 = m z.1 from piecewise_eq_of_mem C m _ hz]
  have hYQ : Integrable (Prod.snd : (Fin d → ℝ) × ℝ → ℝ) Q :=
    (integrable_map_measure measurable_snd.aestronglyMeasurable hZ.aemeasurable).mpr hY
  have hmI : Integrable (fun ω => m (X ω)) μ := Integrable.congr integrable_condExp hMean
  have hrI : Integrable r Q :=
    (integrable_map_measure hrM hZ.aemeasurable).mpr (hY.sub hmI)
  have hMStrong : AEStronglyMeasurable[MeasurableSpace.comap X inferInstance] (fun ω => m (X ω)) μ :=
    stronglyMeasurable_condExp.aestronglyMeasurable.congr hMean
  have hCenter : μ[r ∘ Z | MeasurableSpace.comap X inferInstance] =ᵐ[μ] 0 := by
    filter_upwards [condExp_sub hY hmI (MeasurableSpace.comap X inferInstance), hMean, condExp_of_aestronglyMeasurable' hg hMStrong hmI]
      with ω hDifference hGiven hMω
    change μ[(fun ω => (Z ω).2) - (fun ω => m (X ω)) | MeasurableSpace.comap X inferInstance] ω = 0
    rw [hDifference, Pi.sub_apply, hGiven, hMω]
    exact sub_self _
  exact ⟨hCube,hYQ,hrI,forest_condExp_zero_of_data_law Z hQ Prod.fst measurable_fst r hrI hCenter⟩

end Hansen_METRICS.Ch29
