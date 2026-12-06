import Hansen_METRICS.Ch20.SeriesSampling
import Mathlib.Probability.Moments.Variance

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix ENNReal Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch20

/-- ECON Theorem 20.6. A common square-integrable score has exact centered-sum
second moment under independent sampling from its population law. -/
theorem series_common_score_second_moment
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Ξ} [IsProbabilityMeasure μ]
    (W : ℕ → Ξ → Ω) (hW : ∀ i, Measurable (W i))
    (hInd : iIndepFun W μ) (hLaw : ∀ i, μ.map (W i) = P)
    (g : Ω → ℝ) (hg : Measurable g) (hg₂ : MemLp g 2 P) (n : ℕ) :
    (∫ ξ, (∑ i : Fin n, (g (W i ξ) - ∫ ω, g ω ∂P))^2 ∂μ) =
      (n : ℝ) * (∫ ω, (g ω - ∫ t, g t ∂P)^2 ∂P) := by
  let F (i : Fin n) (ξ : Ξ) := g (W i ξ) - ∫ ω, g ω ∂P
  let f (ω : Ω) := g ω - ∫ t, g t ∂P
  have hF (i : Fin n) : F i = f ∘ W i := rfl
  have hf : Measurable f := hg.sub measurable_const
  have hf₂ : MemLp f 2 P := hg₂.sub (memLp_const _)
  have hfg0 : (∫ ω, f ω ∂P) = 0 := by
    dsimp [f]
    rw [integral_sub (hg₂.integrable (by norm_num)) (integrable_const _)]
    simp
  have hF₂ (i : Fin n) : MemLp (F i) 2 μ := by
    rw [hF]
    exact hf₂.comp_measurePreserving ⟨hW i, hLaw i⟩
  have hF0 (i : Fin n) : (∫ ξ, F i ξ ∂μ) = 0 := by
    change (∫ ξ, f (W i ξ) ∂μ) = 0
    rw [← integral_map (hW i).aemeasurable hf.aestronglyMeasurable, hLaw, hfg0]
  have hFsq (i : Fin n) : (∫ ξ, (F i ξ)^2 ∂μ) = ∫ ω, f ω^2 ∂P := by
    change (∫ ξ, (f (W i ξ))^2 ∂μ) = _
    rw [← integral_map (hW i).aemeasurable (hf.pow_const 2).aestronglyMeasurable, hLaw]
  have hsum (i j : Fin n) (hij : i ≠ j) : F i ⟂ᵢ[μ] F j := by
    rw [hF, hF]
    exact (hInd.indepFun (fun h => hij (Fin.ext h))).comp hf hf
  have hsum₂ : MemLp (∑ i, F i) 2 μ :=
    memLp_finsetSum' _ (fun i _ => hF₂ i)
  have hsum0 : (∫ ξ, (∑ i, F i) ξ ∂μ) = 0 := by
    simp_rw [Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _ => (hF₂ i).integrable (by norm_num))]
    simp only [hF0, Finset.sum_const_zero]
  have hv := IndepFun.variance_sum (s := (Finset.univ : Finset (Fin n)))
    (fun i _ => hF₂ i) (fun i _ j _ hij => hsum i j hij)
  rw [variance_eq_sub hsum₂] at hv
  change (∫ ξ, (∑ i, F i) ξ ^ 2 ∂μ) - (∫ ξ, (∑ i, F i) ξ ∂μ)^2 = _ at hv
  rw [hsum0, zero_pow (by decide : 2 ≠ 0), sub_zero] at hv
  have hi_var (i : Fin n) : variance (F i) μ = ∫ ω, f ω^2 ∂P := by
    rw [variance_eq_sub (hF₂ i)]
    change (∫ ξ, (F i ξ)^2 ∂μ) - (∫ ξ, F i ξ ∂μ)^2 = _
    rw [hFsq, hF0]
    simp
  simp_rw [hi_var, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hv
  simpa only [F, f, Finset.sum_apply] using hv

end Hansen_METRICS.Ch20
