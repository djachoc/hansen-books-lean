import Hansen_METRICS.Ch20.SeriesConditionalScore
import Hansen_METRICS.Ch20.SeriesGramInputs

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Hansen_METRICS.Ch20

variable {Ω Ξ S : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Ξ} {k : ℕ → ℕ}
  (R : SeriesRegression Ω Ξ S P μ k)

/-- ECON Result (20.21 Gaussian strong approximation for series process).
The cubed norm of one whitened score costs one factor of the basis envelope
and one factor of dimension. The latter comes from the isotropic second moment. -/
theorem series_score_third_moment_le (d : ℕ)
    (hQ : (seriesGram (P.map R.regressor) (R.basis d)).PosDef)
    {M : ℝ} (hM : 0 ≤ M)
    (hMom : ∀ᵐ x ∂(P.map R.regressor), (∫⁻ e, ENNReal.ofReal (|e|^3)
      ∂condDistrib (R.outcome - R.mean ∘ R.regressor) R.regressor P x) ≤ ENNReal.ofReal M) :
    (∫⁻ ω, ENNReal.ofReal
      (‖(R.outcome - R.mean ∘ R.regressor) ω •
        whitenedSeries (P.map R.regressor) (R.basis d) (R.regressor ω)‖ ^ 3) ∂P) ≤
      ENNReal.ofReal (M * seriesEnvelope (P.map R.regressor) (R.basis d) * d) := by
  let Q := P.map R.regressor
  let W := whitenedSeries Q (R.basis d)
  let E := R.outcome - R.mean ∘ R.regressor
  let ζ := seriesEnvelope Q (R.basis d)
  have hζ (x : S) : ‖W x‖ ≤ ζ := R.toSeriesDesign.norm_whitened_basis_le_envelope d x
  have hζ₀ : 0 ≤ ζ := (norm_nonneg _).trans (hζ (R.regressor (Classical.choice (nonempty_of_isProbabilityMeasure P))))
  have hW : Measurable W := R.toSeriesDesign.measurable_whitened_basis d
  let F : S × ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (‖z.2 • W z.1‖ ^ 3)
  have hF : Measurable F := (((measurable_snd.smul (hW.comp measurable_fst)).norm).pow_const 3).ennreal_ofReal
  have hExp : (∫⁻ x, ENNReal.ofReal (‖W x‖ ^ 2) ∂Q) = ENNReal.ofReal d := by
    have : IsProbabilityMeasure Q :=
      (Measure.isProbabilityMeasure_map_iff R.measurable_regressor.aemeasurable).2 inferInstance
    have hBound (x : S) : ‖W x‖ ^ 2 ≤ ζ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hζ x) _
    have hCo (j : Fin d) : Integrable (fun x => (W x).ofLp j ^ 2) Q := by
      refine (integrable_const (ζ ^ 2)).mono' (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp
        hW).pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (sq_le_sq.mpr (by simpa only [abs_of_nonneg (norm_nonneg (W x)), Real.norm_eq_abs]
        using PiLp.norm_apply_le (W x) j)).trans (hBound x)
    have hI : Integrable (fun x => ‖W x‖ ^ 2) Q := by
      simpa only [EuclideanSpace.real_norm_sq_eq] using (integrable_finsetSum _ fun j _ => hCo j)
    rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ => sq_nonneg _)]
    congr 1
    simp_rw [EuclideanSpace.real_norm_sq_eq]
    rw [integral_finsetSum _ (fun j _ => hCo j)]
    have hOrtho := whitenedSeries_orthonormal hQ (R.toSeriesDesign.basis_coordinate_memLp d)
    calc
      _ = ∑ j : Fin d, (1 : ℝ) := Finset.sum_congr rfl fun j _ => by
        simpa only [pow_two, W, seriesGram, Matrix.one_apply_eq] using congrFun (congrFun hOrtho j) j
      _ = _ := by simp
  change (∫⁻ ω, F (R.regressor ω, E ω) ∂P) ≤ _
  rw [← lintegral_map hF (R.measurable_regressor.prodMk R.measurable_error),
    ← compProd_map_condDistrib R.measurable_regressor.aemeasurable R.measurable_error.aemeasurable,
    Measure.lintegral_compProd hF]
  calc
    _ ≤ ∫⁻ x, (ENNReal.ofReal (M * ζ)) * ENNReal.ofReal (‖W x‖ ^ 2) ∂Q := by
      apply lintegral_mono_ae
      filter_upwards [hMom] with x hx
      have hm3 : Measurable (fun e : ℝ => ENNReal.ofReal (|e| ^ 3)) :=
        (measurable_id.abs.pow_const 3).ennreal_ofReal
      calc
        _ ≤ ∫⁻ e, ENNReal.ofReal (ζ * ‖W x‖ ^ 2) * ENNReal.ofReal (|e| ^ 3)
            ∂condDistrib E R.regressor P x := by
          apply lintegral_mono
          intro e
          change F (x,e) ≤ ENNReal.ofReal (ζ * ‖W x‖ ^ 2) * ENNReal.ofReal (|e| ^ 3)
          rw [← ENNReal.ofReal_mul (mul_nonneg hζ₀ (sq_nonneg _))]
          apply ENNReal.ofReal_le_ofReal
          simp only [norm_smul, Real.norm_eq_abs, mul_pow]
          calc
            _ = (‖W x‖ * ‖W x‖ ^ 2) * |e| ^ 3 := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hζ x) (sq_nonneg _))
              (pow_nonneg (abs_nonneg _) _)
        _ ≤ ENNReal.ofReal (ζ * ‖W x‖ ^ 2) * ENNReal.ofReal M := by
          rw [lintegral_const_mul _ hm3]
          gcongr
        _ = _ := by
          rw [← ENNReal.ofReal_mul (mul_nonneg hζ₀ (sq_nonneg _)),
            ← ENNReal.ofReal_mul (mul_nonneg hM hζ₀)]
          congr 1
          ring
    _ = _ := by
      rw [lintegral_const_mul _ (hW.norm.pow_const 2).ennreal_ofReal, hExp,
        ← ENNReal.ofReal_mul (mul_nonneg hM hζ₀)]

end Hansen_METRICS.Ch20
