import Hansen_METRICS.Ch20.SeriesOracleScore

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal Matrix MatrixOrder

namespace Hansen_METRICS.Ch20

/-- ECON Result (20.21 Gaussian strong approximation for series process).
The largest norm of the whitened basis is at least the square root of its
dimension, because each orthonormalized coordinate has unit second moment. -/
theorem series_sqrt_dim_le_envelope {Ω Ξ S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace S]
    {P : Measure Ω} {μ : Measure Ξ} {k : ℕ → ℕ} [IsProbabilityMeasure P]
    (R : SeriesRegression Ω Ξ S P μ k) (d : ℕ)
    (hQ : (seriesGram (P.map R.regressor) (R.basis d)).PosDef) :
    Real.sqrt d ≤ seriesEnvelope (P.map R.regressor) (R.basis d) := by
  let Q := P.map R.regressor
  let : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff R.measurable_regressor.aemeasurable).2 inferInstance
  let W := whitenedSeries Q (R.basis d)
  let ζ := seriesEnvelope Q (R.basis d)
  have hpoint (x : S) : ‖W x‖ ≤ ζ :=
    R.toSeriesDesign.norm_whitened_basis_le_envelope d x
  have hζ : 0 ≤ ζ := (norm_nonneg _).trans
    (hpoint (R.regressor (Classical.choice (nonempty_of_isProbabilityMeasure P))))
  have hG : seriesGram Q (fun x => (W x).ofLp) = 1 :=
    whitenedSeries_orthonormal hQ (series_memLp_of_posDef (R.measurable_basis d) hQ)
  have h1 (j : Fin d) : (∫ x, ((W x).ofLp j)^2 ∂Q) = 1 := by
    simpa [seriesGram, pow_two] using congrFun (congrFun hG j) j
  have hInt (j : Fin d) : Integrable (fun x => ((W x).ofLp j)^2) Q :=
    (series_whitened_memLp R d hQ j).integrable_sq
  have hN (x : S) : ‖W x‖^2 = ∑ j : Fin d, ((W x).ofLp j)^2 :=
    EuclideanSpace.real_norm_sq_eq (W x)
  have hi : Integrable (fun x => ‖W x‖^2) Q := by
    simp only [hN]
    exact integrable_finsetSum _ (fun j _ => hInt j)
  have hDim : (∫ x, ‖W x‖^2 ∂Q) = d := by
    simp_rw [hN, integral_finsetSum _ (fun j _ => hInt j), h1]
    simp
  have hsq := integral_mono hi (integrable_const (ζ^2))
    (fun x => (sq_le_sq₀ (norm_nonneg _) hζ).2 (hpoint x))
  rw [hDim] at hsq
  have hreal : (d : ℝ) ≤ ζ^2 := by
    change (d : ℝ) ≤ ∫ _ : S, ζ^2 ∂Q at hsq
    simpa [integral_const, measureReal_def, measure_univ] using hsq
  exact (Real.sqrt_le_iff).2 ⟨hζ,hreal⟩

end Hansen_METRICS.Ch20
