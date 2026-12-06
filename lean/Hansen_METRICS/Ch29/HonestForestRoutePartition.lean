import Hansen_METRICS.Ch29.HonestForestAdaptedSplits
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

noncomputable section

open MeasureTheory Set Function

namespace Hansen_METRICS.Ch29

/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
A split-probability inequality on fixed branches transfers to the random query
history when each branch can measure the restriction of any query-history event. -/
theorem forest_condExp_inequality_on_routes {Ω I : Type*} [Fintype I]
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (g : I → MeasurableSpace Ω) (hg : ∀ i, g i ≤ mΩ)
    (route : Ω → I)
    (hTrace : ∀ (i : I) (s : Set Ω), MeasurableSet[m] s →
      MeasurableSet[g i] (s ∩ {ω | route ω = i}))
    {f₁ f₂ : Ω → ℝ} (hf₁ : Integrable f₁ μ) (hf₂ : Integrable f₂ μ)
    (f₁' f₂' : I → Ω → ℝ)
    (hf₁' : ∀ i, Integrable (f₁' i) μ) (hf₂' : ∀ i, Integrable (f₂' i) μ)
    (hEq₁ : ∀ i, EqOn f₁ (f₁' i) {ω | route ω = i})
    (hEq₂ : ∀ i, EqOn f₂ (f₂' i) {ω | route ω = i})
    (hFixed : ∀ i, μ[f₁' i | g i] ≤ᵐ[μ] μ[f₂' i | g i]) :
    μ[f₁ | m] ≤ᵐ[μ] μ[f₂ | m] := by
  classical
  let _ : IsFiniteMeasure (μ.trim hm) := isFiniteMeasure_trim hm
  apply ae_of_ae_trim hm
  refine @ae_le_of_forall_setIntegral_le Ω m (μ.trim hm) _ _
    (integrable_condExp.trim hm stronglyMeasurable_condExp)
    (integrable_condExp.trim hm stronglyMeasurable_condExp) ?_
  intro s hs _
  rw [← setIntegral_trim hm stronglyMeasurable_condExp hs,
    ← setIntegral_trim hm stronglyMeasurable_condExp hs,
    setIntegral_condExp hm hf₁ hs, setIntegral_condExp hm hf₂ hs]
  let S (i : I) := s ∩ {ω | route ω = i}
  have hMeas (i : I) : @MeasurableSet Ω mΩ (S i) := (hg i) _ (hTrace i s hs)
  have hDisjoint : Pairwise (Disjoint on S) := by
    intro i j hij
    change Disjoint (S i) (S j)
    rw [Set.disjoint_left]
    exact fun ω hi hj => hij ((show route ω = i from hi.2).symm.trans hj.2)
  have hUnion : (⋃ i, S i) = s := by
    ext ω
    simp [S]
  rw [← hUnion, integral_iUnion_fintype hMeas hDisjoint (fun _ => hf₁.integrableOn),
    integral_iUnion_fintype hMeas hDisjoint (fun _ => hf₂.integrableOn)]
  apply Finset.sum_le_sum
  intro i _
  let _ : IsFiniteMeasure (μ.trim (hg i)) := isFiniteMeasure_trim (hg i)
  calc
    _ = ∫ ω in S i, f₁' i ω ∂μ := setIntegral_congr_fun (hMeas i) ((hEq₁ i).mono inter_subset_right)
    _ = ∫ ω in S i, μ[f₁' i | g i] ω ∂μ :=
      (setIntegral_condExp (hg i) (hf₁' i) (hTrace i s hs)).symm
    _ ≤ ∫ ω in S i, μ[f₂' i | g i] ω ∂μ :=
      integral_mono_ae integrable_condExp.integrableOn integrable_condExp.integrableOn
        (ae_restrict_of_ae (hFixed i))
    _ = ∫ ω in S i, f₂' i ω ∂μ := setIntegral_condExp (hg i) (hf₂' i) (hTrace i s hs)
    _ = _ := setIntegral_congr_fun (hMeas i) ((hEq₂ i).symm.mono inter_subset_right)

end Hansen_METRICS.Ch29
