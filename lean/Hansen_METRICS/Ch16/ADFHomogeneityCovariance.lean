import Hansen_METRICS.Ch16.ADFJointScoreLimit

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.13. Under conditional homoskedasticity, the innovation
has zero population covariance with each short-run score coordinate. -/
theorem adf_homoskedastic_innovation_score_covariance_zero
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {q : ℕ} {beta : Fin q → ℝ} {Y e : ℤ → Ω → ℝ} {F : Filtration ℤ mΩ}
    (hM : StationaryErgodicMDS P (scalarAsVector e) F)
    (hVar : 0 < ∫ ω, (e 0 ω)^2 ∂P) (hY : ∀ t, Measurable (Y t))
    (hD : stableDifferenceAR P beta Y e) (hCausal : StationaryCausalDifferenceAR P beta Y e)
    (hHomo : ∃ s : ℝ, ∀ t : ℤ, P[(fun ω => e t ω^2) | F (t-1)] =ᵐ[P] fun _ => s)
    (j : Fin q) :
    (∫ ω, differenceLags q Y 0 ω j * (e 0 ω)^2 ∂P) = 0 := by
  let x : Ω → ℝ := fun ω => differenceLags q Y 0 ω j
  let u : Ω → ℝ := fun ω => e 0 ω
  let J : EuclideanSpace ℝ (Fin q) →L[ℝ] ℝ := EuclideanSpace.proj j
  have he₂ : MemLp u 2 P :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp_memLp' (hM.square_integrable 0)
  have hLag := (adf_causal_lag_properties hM hD hCausal (p := 2) (by norm_num) he₂).2 0
  have hPred : AEStronglyMeasurable[F (0 - 1)] x P :=
    J.continuous.comp_aestronglyMeasurable hLag.2
  have hx : (∫ ω, x ω ∂P) = 0 := by
    have ht : 0 - (j.val : ℤ) - 1 - 1 = 0 - (j.val : ℤ) - 2 := by omega
    simpa only [x, differenceLags, ht] using
      (adf_causal_difference_properties hM hY hD hCausal hVar).2.2.1 (0 - (j.val : ℤ) - 1)
  obtain ⟨W, hW, hEq⟩ := adf_score_has_martingale_version hM hY hD hCausal (Or.inr hHomo)
  have hScore : MemLp (x * u) 2 P := by
    refine ((EuclideanSpace.proj (𝕜 := ℝ) j.succ).comp_memLp'
      (hW.square_integrable 0)).ae_eq ?_
    filter_upwards [hEq 0] with ω hω
    simp [hω, adfInnovationScore, x, u]
  have hI : Integrable (x * (fun ω => u ω ^ 2)) P := by
    convert hScore.integrable_mul he₂ using 1
    funext ω
    simp only [Pi.mul_apply, pow_two, mul_assoc]
  obtain ⟨s, hs⟩ := hHomo
  have hPull := condExp_mul_of_aestronglyMeasurable_left hPred hI he₂.integrable_sq
  have hCond : P[x * (fun ω => u ω^2) | F (0 - 1)] =ᵐ[P] fun ω => x ω * s := by
    filter_upwards [hPull, hs 0] with ω hp hv
    exact hp.trans (congrArg (x ω * ·) hv)
  change (∫ ω, (x * (fun ω => u ω^2)) ω ∂P) = 0
  rw [← integral_condExp (F.le (0-1)), integral_congr_ae hCond, integral_mul_const, hx, zero_mul]

end Hansen_METRICS.Ch16