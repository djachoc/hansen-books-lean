import Hansen_METRICS.Ch20.SeriesOracleScore
import Hansen_METRICS.Ch04.FiniteSampleAndGaussMarkov
import Hansen_METRICS.Ch12.BekkerMoments
import Hansen_METRICS.Ch14.ConditionalHistory

/-! Conditional second moments for the fitted series score. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace Hansen_METRICS.Ch20

section Weighted

variable {Ξ I : Type*} [mΞ : MeasurableSpace Ξ] [Fintype I]
  {μ : Measure Ξ} [IsProbabilityMeasure μ] {m : MeasurableSpace Ξ}

set_option maxHeartbeats 400000 in
/-- Conditionally centered errors with pairwise zero conditional cross
moments satisfy a quadratic bound for weights measurable in the design. -/
theorem series_weighted_sample_second_moment
    (hm : m ≤ mΞ) (e w : I → Ξ → ℝ) (he₂ : ∀ i, MemLp (e i) 2 μ)
    (hw : ∀ i, Measurable[m] (w i))
    (hOrth : ∀ i j, i ≠ j → μ[e i * e j | m] =ᵐ[μ] 0)
    {C B : ℝ} (hC : 0 ≤ C)
    (hVar : ∀ i, μ[fun ξ => (e i ξ)^2 | m] ≤ᵐ[μ] fun _ => C)
    (hEnergy : ∀ ξ, ∑ i, (w i ξ)^2 ≤ B) :
    MemLp (fun ξ => ∑ i, w i ξ * e i ξ) 2 μ ∧
      (∫ ξ, (∑ i, w i ξ * e i ξ)^2 ∂μ) ≤ C * B := by
  classical
  let _ : MeasurableSpace Ξ := mΞ
  let f (i : I) (ξ : Ξ) := w i ξ * e i ξ
  have hb (i : I) (ξ : Ξ) : ‖w i ξ‖ ≤ Real.sqrt B := by
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ((Finset.single_le_sum ?_ (Finset.mem_univ i)).trans (hEnergy ξ))
    exact fun j _ => sq_nonneg (w j ξ)
  have hf₂ (i : I) : MemLp (f i) 2 μ :=
    (he₂ i).of_le_mul (c := Real.sqrt B) (((hw i).mono hm le_rfl).aestronglyMeasurable.mul (he₂ i).aestronglyMeasurable)
      (ae_of_all _ fun ξ => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hb i ξ) (norm_nonneg _))
  refine ⟨memLp_finsetSum _ (fun i _ => hf₂ i), ?_⟩
  change (∫ ξ, (∑ i, f i ξ)^2 ∂μ) ≤ _
  have hfOrth (i j : I) (hij : i ≠ j) : (∫ ξ, f i ξ * f j ξ ∂μ) = 0 := by
    have heq : (fun ξ => f i ξ * f j ξ) = (w i * w j) * (e i * e j) := by
      funext ξ
      simp only [Pi.mul_apply, f]
      ring
    rw [heq, ← integral_condExp hm]
    have hpull := condExp_stronglyMeasurable_mul_of_bound hm
      ((hw i).mul (hw j)).stronglyMeasurable ((he₂ i).integrable_mul (he₂ j))
      (Real.sqrt B * Real.sqrt B)
      (ae_of_all _ fun ξ => by
        rw [Pi.mul_apply, norm_mul]
        exact mul_le_mul (hb i ξ) (hb j ξ) (norm_nonneg _) (Real.sqrt_nonneg _))
    have hz : μ[w i * w j * (e i * e j) | m] =ᵐ[μ] 0 := by
      filter_upwards [hpull, hOrth i j hij] with ξ hp h0
      rw [hp, Pi.mul_apply, h0, Pi.zero_apply, mul_zero]
    rw [integral_congr_ae hz]
    simp
  rw [Hansen_METRICS.Ch12.bekker_integral_sq_sum f hf₂ hfOrth]
  have hI (i : I) : Integrable (fun ξ => (w i ξ)^2 * C) μ := by
    apply (integrable_const (B*C)).mono'
      ((((hw i).mono hm le_rfl).pow_const 2).mul_const C).aestronglyMeasurable
    exact ae_of_all _ fun ξ => by
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hC)]
      exact mul_le_mul_of_nonneg_right
        ((Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => sq_nonneg (w j ξ))
          (Finset.mem_univ i)).trans (hEnergy ξ)) hC
  have hBound (i : I) : (∫ ξ, (f i ξ)^2 ∂μ) ≤ ∫ ξ, (w i ξ)^2 * C ∂μ := by
    have heq : (fun ξ => (f i ξ)^2) = (fun ξ => (w i ξ)^2) * (fun ξ => (e i ξ)^2) := by
      funext ξ
      simp only [Pi.mul_apply, f, mul_pow]
    have hi : Integrable (fun ξ => (e i ξ)^2) μ :=
      (memLp_two_iff_integrable_sq (he₂ i).aestronglyMeasurable).1 (he₂ i)
    have hpull := condExp_stronglyMeasurable_mul_of_bound hm
      ((hw i).pow_const 2).stronglyMeasurable hi B
      (ae_of_all _ fun ξ => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact (Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => sq_nonneg (w j ξ))
          (Finset.mem_univ i)).trans (hEnergy ξ))
    rw [heq, ← integral_condExp hm]
    apply integral_mono_ae integrable_condExp (hI i)
    filter_upwards [hpull, hVar i] with ξ hp hc
    rw [hp, Pi.mul_apply]
    exact mul_le_mul_of_nonneg_left hc (sq_nonneg _)
  refine (Finset.sum_le_sum (fun i _ => hBound i)).trans ?_
  rw [← integral_finsetSum _ (fun i _ => hI i)]
  have hLe (ξ : Ξ) : (∑ i, (w i ξ)^2 * C) ≤ B * C := by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hEnergy ξ) hC
  simpa [measureReal_def, mul_comm B C] using
    integral_mono (integrable_finsetSum _ fun i _ => hI i) (integrable_const _) hLe

end Weighted

section Regression

variable {Ω Ξ S : Type*} [MeasurableSpace Ω] [mΞ : MeasurableSpace Ξ] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Ξ} {k : ℕ → ℕ}
  (R : SeriesRegression Ω Ξ S P μ k)

/-- The upper kernel-moment bound gives the corresponding conditional
expectation inequality on the population space. -/
theorem series_error_condExp_sq_le {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ᵐ x ∂(P.map R.regressor), errorSecondMoment P (R.outcome - R.mean ∘ R.regressor) R.regressor x ≤
      ENNReal.ofReal C) :
    P[fun ω => ((R.outcome - R.mean ∘ R.regressor) ω)^2 |
      MeasurableSpace.comap R.regressor ‹MeasurableSpace S›] ≤ᵐ[P] fun _ => C := by
  have hsq : Integrable (fun ω => ((R.outcome - R.mean ∘ R.regressor) ω)^2) P :=
    (memLp_two_iff_integrable_sq R.measurable_error.aestronglyMeasurable).1 R.error_memLp
  have hm : Measurable (fun e : ℝ => e^2) := measurable_id.pow_const 2
  have hBound' : ∀ᵐ ω ∂P,
      errorSecondMoment P (R.outcome - R.mean ∘ R.regressor) R.regressor (R.regressor ω) ≤
        ENNReal.ofReal C := ae_of_ae_map R.measurable_regressor.aemeasurable hBound
  filter_upwards [condExp_ae_eq_integral_condDistrib R.measurable_regressor
    R.measurable_error.aemeasurable hm.stronglyMeasurable hsq, hBound'] with ω hω hb
  rw [hω, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
    hm.aestronglyMeasurable]
  have hc := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  simpa only [ENNReal.toReal_ofReal hC, errorSecondMoment] using hc

/-- The observed regressors in the finite sample define the design on which
the score weights are allowed to depend. -/
def seriesRegressorSample (n : ℕ) (ξ : Ξ) (i : Fin n) : S :=
  R.regressor (R.draw i ξ)

abbrev seriesDesignSigma (n : ℕ) : MeasurableSpace Ξ :=
  MeasurableSpace.comap (seriesRegressorSample R n) inferInstance

omit [IsProbabilityMeasure P] in
theorem series_designSigma_le (n : ℕ) : seriesDesignSigma R n ≤ mΞ := by
  have h : Measurable (seriesRegressorSample R n) :=
    Measurable.of_eval fun i => R.measurable_regressor.comp (R.measurable_draw i)
  exact h.comap_le

/-- Structural errors from different draws have zero conditional cross
moments given the design, and their conditional second moments stay bounded. -/
theorem series_sample_error_conditional_moments [IsProbabilityMeasure μ]
    (n : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ᵐ x ∂(P.map R.regressor), errorSecondMoment P (R.outcome - R.mean ∘ R.regressor) R.regressor x ≤
      ENNReal.ofReal C) :
    let e (i : Fin n) (ξ : Ξ) := (R.outcome - R.mean ∘ R.regressor) (R.draw i ξ)
    (∀ i, MemLp (e i) 2 μ) ∧
    (∀ i j, i ≠ j → μ[e i * e j | seriesDesignSigma R n] =ᵐ[μ] 0) ∧
    (∀ i, μ[fun ξ => (e i ξ)^2 | seriesDesignSigma R n] ≤ᵐ[μ] fun _ => C) := by
  let e (i : Fin n) := (R.outcome - R.mean ∘ R.regressor) ∘ R.draw i
  let Z (i : Fin n) (ξ : Ξ) := (e i ξ, R.regressor (R.draw i ξ))
  let f (p : ℝ × S) := p.1^2
  have hZMeas (i : Fin n) : Measurable (Z i) :=
    (R.measurable_error.prodMk R.measurable_regressor).comp (R.measurable_draw i)
  have hZInd : iIndepFun Z μ :=
    (R.independent_draws.precomp Fin.val_injective).comp
      (fun _ ω => ((R.outcome - R.mean ∘ R.regressor) ω, R.regressor ω))
      (fun _ => R.measurable_error.prodMk R.measurable_regressor)
  have hDraw (i : Fin n) : MeasurePreserving (R.draw i) μ P :=
    ⟨R.measurable_draw i, R.population_law i⟩
  have he₂ (i : Fin n) : MemLp (e i) 2 μ := R.error_memLp.comp_measurePreserving (hDraw i)
  have heMean (i : Fin n) :
      μ[e i | MeasurableSpace.comap (fun ξ => (Z i ξ).2) ‹MeasurableSpace S›] =ᵐ[μ] 0 := by
    have hc := Hansen_METRICS.Ch14.condExp_comp_measurePreserving_history (hDraw i)
      R.measurable_regressor.comap_le (R.error_memLp.integrable one_le_two)
    rw [MeasurableSpace.comap_comp] at hc
    exact hc.trans ((hDraw i).quasiMeasurePreserving.ae_eq_comp R.condExp_error_ae_zero)
  refine ⟨he₂, ?_, ?_⟩
  · intro i j hij
    exact Hansen_METRICS.Ch04.condExp_mul_indep_join_eq_zero hZMeas hZInd hij
      measurable_fst measurable_fst ((he₂ i).integrable one_le_two) ((he₂ j).integrable one_le_two) (heMean i)
  · intro i
    have hi₂ : Integrable (fun ξ => (e i ξ)^2) μ :=
      (memLp_two_iff_integrable_sq (he₂ i).aestronglyMeasurable).1 (he₂ i)
    have hPop : Integrable (fun ω => ((R.outcome - R.mean ∘ R.regressor) ω)^2) P :=
      (memLp_two_iff_integrable_sq R.measurable_error.aestronglyMeasurable).1 R.error_memLp
    have hOne := Hansen_METRICS.Ch14.condExp_comp_measurePreserving_history (hDraw i)
      R.measurable_regressor.comap_le hPop
    rw [MeasurableSpace.comap_comp] at hOne
    have hFull := Hansen_METRICS.Ch04.condExp_indep_join hZMeas hZInd i
      (measurable_fst.pow_const 2 : Measurable f) hi₂
    have hBoth := hFull.trans hOne
    filter_upwards [hBoth, (hDraw i).quasiMeasurePreserving.ae (series_error_condExp_sq_le R hC hBound)] with ξ hξ hB
    exact le_of_eq_of_le hξ hB

end Regression

end Hansen_METRICS.Ch20

