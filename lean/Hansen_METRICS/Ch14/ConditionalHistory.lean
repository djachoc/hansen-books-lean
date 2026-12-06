import Hansen_METRICS.Ch14.Mixing
import Hansen_METRICS.Ch14.MartingaleDifferences

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace Hansen_METRICS.Ch14

/-- ECON Theorem 14.11. Pulling back the sigma algebra of a process's
history gives the history sigma algebra of the pulled-back process. -/
theorem pastSigma_comap {Ω Ξ E : Type*} [MeasurableSpace E]
    (f : Ω → Ξ) (Y : ℤ → Ξ → E) (t : ℤ) :
    (pastSigma Y t).comap f = pastSigma (fun s => Y s ∘ f) t := by
  simp only [pastSigma, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]

/-- ECON Theorem 14.11. A canonical history pulled back by an integer shift
is the history at the translated date. -/
theorem pastSigma_timeShiftBy {E : Type*} [MeasurableSpace E] (t j : ℤ) :
    (pastSigma (fun s (y : ℤ → E) => y s) t).comap (timeShiftBy j) =
      pastSigma (fun s (y : ℤ → E) => y s) (t + j) := by
  rw [pastSigma_comap]
  let Y : ℤ → (ℤ → E) → E := fun s y => y s
  change pastSigma (fun s => Y (s + j)) t = pastSigma Y (t + j)
  apply le_antisymm
  · apply iSup_le
    intro i
    exact (pastSigma_measurable (Y := Y) (show i.1 + j ≤ t + j by have := i.2; omega)).comap_le
  · apply iSup_le
    intro i
    have hi : (i.1 - j) ≤ t := by have := i.2; omega
    have h := pastSigma_measurable (Y := fun s => Y (s + j)) hi
    simpa only [sub_add_cancel] using h.comap_le

set_option maxHeartbeats 1000000 in
/-- ECON Theorem 14.11. Conditional expectation commutes with a
measure-preserving pullback when the conditioning sigma algebra is pulled
back as well. -/
theorem condExp_comp_measurePreserving_history {Ω Ξ E : Type*} [mΩ : MeasurableSpace Ω]
    [mΞ : MeasurableSpace Ξ] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f : Ω → Ξ} (hf : MeasurePreserving f P Q) {m : MeasurableSpace Ξ} (hm : m ≤ mΞ)
    {g : Ξ → E} (hg : Integrable g Q) :
    P[g ∘ f | m.comap f] =ᵐ[P] Q[g | m] ∘ f := by
  let _ : MeasurableSpace Ξ := mΞ
  have hle : m.comap f ≤ mΩ := (MeasurableSpace.comap_mono hm).trans hf.measurable.comap_le
  have hfm : @Measurable Ω Ξ (m.comap f) m f := .of_comap_le le_rfl
  have hc : Integrable (Q[g | m]) Q := integrable_condExp
  have hComp := hf.integrable_comp_of_integrable hc
  have hMap (h : Ξ → E) (hh : AEStronglyMeasurable h Q) {s : Set Ξ}
      (hs : MeasurableSet s) :
      (∫ x in f ⁻¹' s, h (f x) ∂P) = ∫ y in s, h y ∂Q := by
    have h' : AEStronglyMeasurable h (P.map f) := hf.map_eq.symm ▸ hh
    rw [← setIntegral_map hs h' hf.measurable.aemeasurable, hf.map_eq]
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq hle (hf.integrable_comp_of_integrable hg)
  · intro _ _ _
    exact hComp.integrableOn
  · intro s hs _
    obtain ⟨A, hA, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
    change (∫ x in f ⁻¹' A, Q[g | m] (f x) ∂P) = ∫ x in f ⁻¹' A, g (f x) ∂P
    rw [hMap _ hc.aestronglyMeasurable (hm _ hA), hMap _ hg.aestronglyMeasurable (hm _ hA),
      setIntegral_condExp hm hg hA]
  · exact (stronglyMeasurable_condExp.comp_measurable hfm).aestronglyMeasurable

/-- ECON Theorem 14.11. A martingale difference for an adapted filtration
is a martingale difference for its own observation history. -/
theorem MartingaleDifferenceSequence.natural {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : ℤ → MeasurableSpace Ω}
    {U : ℤ → Ω → E} (h : MartingaleDifferenceSequence P F U) :
    MartingaleDifferenceSequence P (pastSigma U) U := by
  have hNat (t : ℤ) : pastSigma U t ≤ F t := by
    apply iSup_le
    intro s
    exact ((h.adapted s.1).mono (h.monotone s.2)).measurable.comap_le
  refine ⟨fun t => (hNat t).trans (h.le t), pastSigma_mono U,
    fun t => (pastSigma_measurable (Y := U) (show t ≤ t from le_rfl)).stronglyMeasurable,
    h.integrable, ?_⟩
  intro t
  exact (condExp_condExp_of_le (f := U t) (hNat (t - 1)) (h.le _)).symm.trans
    ((condExp_congr_ae (h.conditional_mean t)).trans (EventuallyEq.of_eq (condExp_zero)))

end Hansen_METRICS.Ch14
