import Hansen_METRICS.Ch20.SeriesFunctionalNormality
import Hansen_METRICS.Ch20.SeriesRiskBounds
import Hansen_METRICS.Ch20.SeriesApproximation

/-! Linear-spline approximation rates (Theorems 20.2 and 20.7), polynomial
approximation of continuous targets, and the book's centred forms of the
functional and pointwise normal limits (Theorems 20.8, 20.9 and 20.10). -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix ENNReal

namespace Hansen_METRICS.Ch20

/-- ECON Theorem 20.2. A basis whose span contains every linear spline on the
uniform knot grid has best uniform error at most the linear-interpolation curvature
bound. -/
theorem theorem_20_2_linear_spline_uniform {a b M : ℝ} {N : ℕ} (hab : a < b) (hN : 0 < N)
    {m : ℝ → ℝ} (hm : ContDiffOn ℝ 2 m (Icc a b))
    (hM : ∀ x ∈ Ioo a b, |deriv (deriv m) x| ≤ M) {d : ℕ} (X : Icc a b → Fin d → ℝ)
    (hSpan : ∀ g : ℝ → ℝ, SeriesSplineOn (seriesUniformKnots a b N) 1 g →
      ∃ β : Fin d → ℝ, ∀ x : Icc a b, seriesPredictor X β x = g x) :
    seriesUniformError X (fun x : Icc a b => m x) ≤
      ENNReal.ofReal ((b-a)^2 * M / (8 * (N : ℝ)^2)) := by
  obtain ⟨g, hg, hbound⟩ := linear_spline_uniform_error hab hN hm hM
  obtain ⟨β, hβ⟩ := hSpan g hg
  unfold seriesUniformError
  refine (iInf_le _ β).trans (iSup_le fun x => ?_)
  rw [hβ x]
  exact ENNReal.ofReal_le_ofReal (hbound x x.property)

/-- ECON Theorem 20.2. For a basis whose span contains the uniform-knot linear
splines, the population projection error is of order the squared inverse number of
knot intervals when the second derivative is bounded. -/
theorem theorem_20_2_linear_spline {a b M : ℝ} {N : ℕ} (hab : a < b) (hN : 0 < N)
    {m : ℝ → ℝ} (hm : ContDiffOn ℝ 2 m (Icc a b))
    (hM : ∀ x ∈ Ioo a b, |deriv (deriv m) x| ≤ M)
    {P : Measure (Icc a b)} [IsProbabilityMeasure P] {d : ℕ} {X : Icc a b → Fin d → ℝ}
    (hX : ∀ j, MemLp (fun x => X x j) 2 P) (hm2 : MemLp (fun x : Icc a b => m x) 2 P)
    (hQ : (seriesGram P X).PosDef)
    (hSpan : ∀ g : ℝ → ℝ, SeriesSplineOn (seriesUniformKnots a b N) 1 g →
      ∃ β : Fin d → ℝ, ∀ x : Icc a b, seriesPredictor X β x = g x) :
    seriesL2Error P X (fun x : Icc a b => m x) ≤ (b-a)^2 * M / (8 * (N : ℝ)^2) := by
  have hmid : (a+b)/2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM _ hmid)
  have hq : 0 ≤ (b-a)^2 * M / (8 * (N : ℝ)^2) := by positivity
  exact (ENNReal.ofReal_le_ofReal_iff hq).1
    ((theorem_20_2 hX hm2 hQ).trans (theorem_20_2_linear_spline_uniform hab hN hm hM X hSpan))

/-- ECON Theorem 20.2. For a continuous target on a compact interval, the
population projection error of the polynomial series tends to zero. -/
theorem theorem_20_2_polynomial_continuous {a b : ℝ} {m : ℝ → ℝ}
    (hm : ContinuousOn m (Icc a b)) {P : Measure (Icc a b)} [IsProbabilityMeasure P]
    (hm2 : MemLp (fun x : Icc a b => m x) 2 P)
    (hQ : ∀ K, (seriesGram P (seriesPolynomialBasis a b K)).PosDef) :
    Tendsto (fun K => seriesL2Error P (seriesPolynomialBasis a b K) (fun x => m x))
      atTop (𝓝 0) := by
  have hXm (K : ℕ) : Measurable (seriesPolynomialBasis a b K) := by
    apply Measurable.of_eval
    intro j
    exact measurable_subtype_coe.pow_const (j : ℕ)
  have hE : Tendsto (fun K => ENNReal.ofReal
      (seriesL2Error P (seriesPolynomialBasis a b K) (fun x => m x))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (series_continuous_polynomial_approximation hm) (fun _ => bot_le)
      (fun K => theorem_20_2 (series_memLp_of_posDef (hXm K) (hQ K)) hm2 (hQ K))
  have hR := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hE
  simpa only [Function.comp_def, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), seriesL2Error,
    ENNReal.toReal_zero] using hR

/-- ECON Theorem 20.7. The integrated squared error rate (20.25) for bases whose
spans contain the uniform-knot linear splines, with a bounded second derivative. -/
theorem theorem_20_7_linear_spline {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Ξ} [IsProbabilityMeasure μ]
    {k : ℕ → ℕ} {a b M : ℝ} (hab : a < b) (R : SeriesRegression Ω Ξ (Icc a b) P μ k)
    (hA : Assumption20_1 (P.map R.regressor) k R.basis) (hσ : seriesUniformVarianceBound R)
    {m : ℝ → ℝ} (hmean : ∀ x : Icc a b, R.mean x = m x) (hm : ContDiffOn ℝ 2 m (Icc a b))
    (hM : ∀ x ∈ Ioo a b, |deriv (deriv m) x| ≤ M)
    (hSpan : ∀ᶠ n in atTop, ∃ N : ℕ, 0 < N ∧ (k n : ℝ) ≤ 2 * N ∧
      ∀ g : ℝ → ℝ, SeriesSplineOn (seriesUniformKnots a b N) 1 g →
        ∃ β : Fin (k n) → ℝ, ∀ x : Icc a b, seriesPredictor (R.basis (k n)) β x = g x) :
    SeriesIsBigOInProb μ (seriesISE R) (fun n => ((k n : ℝ)^4)⁻¹ + (k n : ℝ)/n) := by
  have hmid : (a+b)/2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM _ hmid)
  apply (theorem_20_7 R hA hσ).2
  refine ⟨(b-a)^2 * M / 2, by positivity, ?_⟩
  filter_upwards [hSpan, hA.dimension.eventually (eventually_gt_atTop 0)] with n hn hk
  obtain ⟨N, hN, hKN, hS⟩ := hn
  have hmean' : R.mean = fun x : Icc a b => m x := funext hmean
  rw [hmean']
  refine (theorem_20_2_linear_spline_uniform hab hN hm hM (R.basis (k n)) hS).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hK : (0 : ℝ) < k n := by exact_mod_cast hk
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  rw [div_div]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  nlinarith

section Bridge

variable {Ω Ξ S : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace S]
  {P : Measure Ω} {μ : Measure Ξ} {k : ℕ → ℕ}

omit [MeasurableSpace S] in
/-- ECON Theorem 20.8. A series predictor lies in any function space containing
the basis coordinates. -/
theorem theorem_20_8_predictor_mem (M : Submodule ℝ (S → ℝ)) {d : ℕ} (X : S → Fin d → ℝ)
    (hX : ∀ j, (fun x => X x j) ∈ M) (b : Fin d → ℝ) : seriesPredictor X b ∈ M := by
  have h : seriesPredictor X b = ∑ j, b j • (fun x => X x j) := by
    funext x
    simp [seriesPredictor, Finset.sum_apply, mul_comm]
  rw [h]
  exact M.sum_mem fun j _ => M.smul_mem _ (hX j)

omit [MeasurableSpace S] in
/-- ECON Theorem 20.8. A linear functional evaluated at a series predictor is the
dot product of its basis representer with the coefficients. -/
theorem theorem_20_8_predictor_apply (M : Submodule ℝ (S → ℝ)) (a : M →ₗ[ℝ] ℝ) {d : ℕ}
    (X : S → Fin d → ℝ) (hX : ∀ j, (fun x => X x j) ∈ M) (b : Fin d → ℝ) :
    a ⟨seriesPredictor X b, theorem_20_8_predictor_mem M X hX b⟩ =
      (fun j => a ⟨fun x => X x j, hX j⟩) ⬝ᵥ b := by
  have h : (⟨seriesPredictor X b, theorem_20_8_predictor_mem M X hX b⟩ : M) =
      ∑ j, b j • (⟨fun x => X x j, hX j⟩ : M) := by
    apply Subtype.ext
    funext x
    simp [seriesPredictor, Finset.sum_apply, mul_comm]
  rw [h, map_sum]
  simp only [map_smul, smul_eq_mul, dotProduct]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- ECON Theorem 20.8. The book's form (20.26): the fitted functional minus the
target plus the functional of the projection error, scaled by the square root of
n over the score variance, is asymptotically standard normal. -/
theorem theorem_20_8_functional_form [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    (R : SeriesRegression Ω Ξ S P μ k)
    (hA : Assumption20_1 (P.map R.regressor) k R.basis)
    (hN : R.normalityAssumptions) (M : Submodule ℝ (S → ℝ)) (a : M →ₗ[ℝ] ℝ)
    (hm : R.mean ∈ M) (hX : ∀ n (j : Fin (k n)), (fun x => R.basis (k n) x j) ∈ M)
    (ha : ∀ᶠ n in atTop, (fun j => a ⟨fun x => R.basis (k n) x j, hX n j⟩) ≠ 0) :
    TendstoInDistribution
      (fun (n : ℕ) (ξ : Ξ) =>
        Real.sqrt ((n : ℝ) / ∫ ω, (seriesFunctionalScore R (k n)
          (fun j => a ⟨fun x => R.basis (k n) x j, hX n j⟩) ω)^2 ∂P) *
        (a ⟨seriesPredictor (R.basis (k n)) (fittedSeriesCoefficient R n ξ),
            theorem_20_8_predictor_mem M _ (hX n) _⟩ - a ⟨R.mean, hm⟩ +
          a ⟨seriesResidual (P.map R.regressor) (R.basis (k n)) R.mean,
            M.sub_mem hm (theorem_20_8_predictor_mem M _ (hX n) _)⟩))
      atTop id (fun _ => μ) (gaussianReal 0 1) := by
  have hEq : (fun (n : ℕ) (ξ : Ξ) =>
        Real.sqrt ((n : ℝ) / ∫ ω, (seriesFunctionalScore R (k n)
          (fun j => a ⟨fun x => R.basis (k n) x j, hX n j⟩) ω)^2 ∂P) *
        (a ⟨seriesPredictor (R.basis (k n)) (fittedSeriesCoefficient R n ξ),
            theorem_20_8_predictor_mem M _ (hX n) _⟩ - a ⟨R.mean, hm⟩ +
          a ⟨seriesResidual (P.map R.regressor) (R.basis (k n)) R.mean,
            M.sub_mem hm (theorem_20_8_predictor_mem M _ (hX n) _)⟩)) =
      fun n => seriesCenteredStatistic R n
        (fun j => a ⟨fun x => R.basis (k n) x j, hX n j⟩) := by
    funext n ξ
    have hr : (⟨seriesResidual (P.map R.regressor) (R.basis (k n)) R.mean,
        M.sub_mem hm (theorem_20_8_predictor_mem M _ (hX n) _)⟩ : M) =
        ⟨R.mean, hm⟩ - ⟨seriesPredictor (R.basis (k n))
          (seriesCoefficient (P.map R.regressor) (R.basis (k n)) R.mean),
          theorem_20_8_predictor_mem M _ (hX n) _⟩ := rfl
    rw [hr, map_sub, theorem_20_8_predictor_apply M a (R.basis (k n)) (hX n),
      theorem_20_8_predictor_apply M a (R.basis (k n)) (hX n)]
    simp only [seriesCenteredStatistic, dotProduct_sub]
    ring
  rw [hEq]
  exact theorem_20_8 R hA hN M a hm hX ha

/-- ECON Theorem 20.9. The book's form (20.27): the fitted value minus the
regression function plus the pointwise projection error, standardized, is
asymptotically standard normal. -/
theorem theorem_20_9_bias_form [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    (R : SeriesRegression Ω Ξ S P μ k)
    (hA : Assumption20_1 (P.map R.regressor) k R.basis)
    (hN : R.normalityAssumptions) (x : S) (hx : ∀ᶠ n in atTop, R.basis (k n) x ≠ 0) :
    TendstoInDistribution (fun (n : ℕ) (ξ : Ξ) =>
      Real.sqrt ((n : ℝ) / ∫ ω, (seriesFunctionalScore R (k n) (R.basis (k n) x) ω)^2 ∂P) *
        (seriesPredictor (R.basis (k n)) (fittedSeriesCoefficient R n ξ) x - R.mean x +
          seriesResidual (P.map R.regressor) (R.basis (k n)) R.mean x))
      atTop id (fun _ => μ) (gaussianReal 0 1) := by
  have hEq : (fun (n : ℕ) (ξ : Ξ) =>
      Real.sqrt ((n : ℝ) / ∫ ω, (seriesFunctionalScore R (k n) (R.basis (k n) x) ω)^2 ∂P) *
        (seriesPredictor (R.basis (k n)) (fittedSeriesCoefficient R n ξ) x - R.mean x +
          seriesResidual (P.map R.regressor) (R.basis (k n)) R.mean x)) =
      fun n => seriesCenteredStatistic R n (R.basis (k n) x) := by
    funext n ξ
    simp only [seriesCenteredStatistic, seriesResidual, seriesPredictor, Pi.sub_apply,
      dotProduct, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hEq]
  exact theorem_20_9 R hA hN x hx

/-- ECON Theorem 20.10. Undersmoothing when the constant function lies in the span
of the basis, which forces pointwise leverage at least one. -/
theorem theorem_20_10_of_constant_in_span [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    (R : SeriesRegression Ω Ξ S P μ k)
    (hA : Assumption20_1 (P.map R.regressor) k R.basis)
    (hN : R.normalityAssumptions) (x : S)
    (hc : ∀ᶠ n in atTop, ∃ c : Fin (k n) → ℝ, ∀ z, seriesPredictor (R.basis (k n)) c z = 1)
    (hδ : Tendsto (fun (n : ℕ) =>
      (n : ℝ≥0∞) * (seriesUniformError (R.basis (k n)) R.mean)^2) atTop (𝓝 0)) :
    TendstoInDistribution (fun n => seriesPointwiseStatistic R n x)
      atTop id (fun _ => μ) (gaussianReal 0 1) := by
  refine theorem_20_10 R hA hN x ?_ hδ
  filter_upwards [hc] with n hn
  obtain ⟨c, hc1⟩ := hn
  have : IsProbabilityMeasure (P.map R.regressor) :=
    (Measure.isProbabilityMeasure_map_iff R.measurable_regressor.aemeasurable).2 inferInstance
  have hQ := hA.positiveGram (k n)
  have hX := series_memLp_of_posDef (R.measurable_basis (k n)) hQ
  have h := series_predictor_leverage_bound hX hQ c x
  have hI : (∫ z, (seriesPredictor (R.basis (k n)) c z)^2 ∂(P.map R.regressor)) = 1 := by
    simp [hc1]
  rw [hI, Real.sqrt_one, mul_one, hc1, abs_one] at h
  exact h

end Bridge

end Hansen_METRICS.Ch20
