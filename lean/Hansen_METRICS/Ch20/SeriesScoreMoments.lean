import Hansen_METRICS.Ch20.SeriesFitWhitening
import Hansen_METRICS.Ch20.SeriesRateInputs
import Hansen_METRICS.Ch20.SeriesMoments
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! ECON Chapter 20: Series Score Second Moments. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix MatrixOrder ENNReal Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch20

variable {Ω Ξ S : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Ξ} [IsProbabilityMeasure μ] {k : ℕ → ℕ}

private theorem measurable_seriesPredictor {d : ℕ} {X : S → Fin d → ℝ}
    (hX : Measurable X) (b : Fin d → ℝ) : Measurable (seriesPredictor X b) :=
  Finset.measurable_sum _ fun j _ => (hX.eval (a := j)).mul_const (b j)

/-- ECON Theorem 20.6. Whitening preserves measurability of the basis. -/
theorem measurable_whitenedSeries {d : ℕ} {Q : Measure S}
    {X : S → Fin d → ℝ} (hX : Measurable X) : Measurable (whitenedSeries Q X) := by
  let H := (CFC.sqrt (seriesGram Q X))⁻¹
  change Measurable fun x => WithLp.toLp 2 (H *ᵥ X x)
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun j => ?_)
  change Measurable (fun x => ∑ l : Fin d, H j l * X x l)
  exact Finset.measurable_sum _ fun l _ => (hX.eval (a := l)).const_mul (H j l)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
/-- ECON Theorem 20.6. The finite coordinate envelopes imply the pointwise
bound by the supremum of the whitened basis norm. -/
theorem series_whitened_norm_le_envelope (D : SeriesDesign Ω Ξ S P μ k)
    (d : ℕ) (x : S) :
    ‖whitenedSeries (P.map D.regressor) (D.basis d) x‖ ≤
      seriesEnvelope (P.map D.regressor) (D.basis d) := by
  let X := D.basis d
  let Q := P.map D.regressor
  let H := (CFC.sqrt (seriesGram Q X))⁻¹
  let z := whitenedSeries Q X
  choose C hC using D.bounded_basis d
  let B (j : Fin d) := ∑ l, |H j l| * C l
  have hAbs (y : S) (j : Fin d) : |z y j| ≤ B j := by
    change |∑ l, H j l * X y l| ≤ _
    calc
      _ ≤ ∑ l, |H j l * X y l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := Finset.sum_le_sum fun l _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hC l y) (abs_nonneg _)
  change ‖z x‖ ≤ sSup (range fun y : S => ‖z y‖)
  apply le_csSup _ (mem_range_self x)
  refine ⟨Real.sqrt (∑ j, (B j)^2), ?_⟩
  rintro _ ⟨y, rfl⟩
  apply Real.le_sqrt_of_sq_le
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_le_sum fun j _ => by
    rw [← sq_abs (z y j)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hAbs y j) 2

omit [IsProbabilityMeasure μ] in
/-- ECON Theorem 20.6. The population approximation residual is square-integrable. -/
theorem series_residual_memLp (R : SeriesRegression Ω Ξ S P μ k)
    (n : ℕ) (hQ : (seriesGram (P.map R.regressor) (R.basis (k n))).PosDef) :
    MemLp (seriesResidual (P.map R.regressor) (R.basis (k n)) R.mean) 2 (P.map R.regressor) := by
  let X := R.basis (k n)
  let b := seriesCoefficient (P.map R.regressor) X R.mean
  exact R.mean_memLp.sub (memLp_finsetSum _ fun j _ =>
    ((series_memLp_of_posDef (R.measurable_basis (k n)) hQ j)).mul_const (b j))

omit [IsProbabilityMeasure μ] in
private theorem series_structural_error_mean_zero (R : SeriesRegression Ω Ξ S P μ k)
    {w : S → ℝ} (hw : Measurable w) (C : ℝ) (hC : ∀ x, |w x| ≤ C) :
    ∫ ω, w (R.regressor ω) * (R.outcome ω - R.mean (R.regressor ω)) ∂P = 0 := by
  have hℱ : (inferInstance : MeasurableSpace S).comap R.regressor ≤ mΩ := R.measurable_regressor.comap_le
  let m := R.mean ∘ R.regressor
  let e := R.outcome - m
  let t := w ∘ R.regressor
  have h₂m : MemLp m 2 P :=
    R.mean_memLp.comp_measurePreserving ⟨R.measurable_regressor, rfl⟩
  have hYm := h₂m.integrable one_le_two
  have hY := R.square_integrable_outcome.integrable one_le_two
  have hmℱ : StronglyMeasurable[(inferInstance : MeasurableSpace S).comap R.regressor] m := (R.measurable_mean.comp (comap_measurable _)).stronglyMeasurable
  have htℱ : StronglyMeasurable[(inferInstance : MeasurableSpace S).comap R.regressor] t := (hw.comp (comap_measurable _)).stronglyMeasurable
  have hte : Integrable (t * e) P :=
    (hY.sub hYm).bdd_mul (c := C) (hw.comp R.measurable_regressor).aestronglyMeasurable
      (Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs, t, Function.comp_apply] using hC (R.regressor ω))
  have hcond : P[e | (inferInstance : MeasurableSpace S).comap R.regressor] =ᵐ[P] (0 : Ω → ℝ) := by
    refine (condExp_sub hY hYm ((inferInstance : MeasurableSpace S).comap R.regressor)).trans ?_
    rw [condExp_of_stronglyMeasurable hℱ hmℱ hYm]
    filter_upwards [R.conditional_mean] with ω hω
    change P[R.outcome | (inferInstance : MeasurableSpace S).comap R.regressor] ω - m ω = 0
    exact sub_eq_zero.mpr hω
  have hm0 := condExp_mul_of_stronglyMeasurable_left htℱ hte (hY.sub hYm)
  change (∫ ω, (t * e) ω ∂P) = 0
  rw [← integral_condExp (μ := P) (f := t * e) hℱ,
    integral_congr_ae (hm0.trans (EventuallyEq.mul EventuallyEq.rfl hcond)), mul_zero]
  exact integral_zero _ _

omit [IsProbabilityMeasure μ] in
/-- ECON Theorem 20.6. The population approximation residual is orthogonal
to the whitened basis coordinates. -/
theorem series_whitened_residual_orthogonal (R : SeriesRegression Ω Ξ S P μ k)
    (n : ℕ) (hQ : (seriesGram (P.map R.regressor) (R.basis (k n))).PosDef) (j : Fin (k n)) :
    ∫ x, (whitenedSeries (P.map R.regressor) (R.basis (k n)) x).ofLp j *
      seriesResidual (P.map R.regressor) (R.basis (k n)) R.mean x ∂P.map R.regressor = 0 := by
  let X := R.basis (k n)
  let Q := P.map R.regressor
  let H := (CFC.sqrt (seriesGram Q X))⁻¹
  let ρ := seriesResidual Q X R.mean
  have hX := series_memLp_of_posDef (R.measurable_basis (k n)) hQ
  have hρ := series_residual_memLp R n hQ
  have heq (x : S) : (whitenedSeries Q X x).ofLp j * ρ x =
      ∑ l, H j l * (X x l * ρ x) := by
    change (∑ l, H j l * X x l) * ρ x = _
    simp only [Finset.sum_mul, mul_assoc]
  change (∫ x, (whitenedSeries Q X x).ofLp j * ρ x ∂Q) = 0
  simp_rw [heq]
  have hInt (l : Fin (k n)) : Integrable (fun x => H j l * (X x l * ρ x)) Q :=
    ((hX l).integrable_mul hρ).const_mul _
  rw [integral_finsetSum _ fun l _ => hInt l]
  have hZero (l : Fin (k n)) : (∫ x, X x l * ρ x ∂Q) = 0 :=
    series_population_residual_orthogonal hX R.mean_memLp hQ l
  simp only [integral_const_mul, hZero, mul_zero, Finset.sum_const_zero]

omit [IsProbabilityMeasure μ] in
/-- ECON Theorem 20.6. The population whitened series score has mean zero. -/
theorem series_populationScore_mean_zero (R : SeriesRegression Ω Ξ S P μ k)
    (n : ℕ) (hQ : (seriesGram (P.map R.regressor) (R.basis (k n))).PosDef) (j : Fin (k n)) :
    ∫ ω, (whitenedSeries (P.map R.regressor) (R.basis (k n)) (R.regressor ω)).ofLp j *
      seriesRegressionResidual R n ω ∂P = 0 := by
  let X := R.basis (k n)
  let Q := P.map R.regressor
  let ζ := seriesEnvelope Q X
  let w := fun x => (whitenedSeries Q X x).ofLp j
  let ρ := seriesResidual Q X R.mean
  let e := R.outcome - R.mean ∘ R.regressor
  have hw : Measurable w :=
    (PiLp.continuous_apply 2 _ j).measurable.comp (measurable_whitenedSeries (R.measurable_basis _))
  have hζ (x : S) : |w x| ≤ ζ :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (whitenedSeries Q X x) j).trans
      (series_whitened_norm_le_envelope R.toSeriesDesign (k n) x)
  have hρ := series_residual_memLp R n hQ
  have hρm : Measurable ρ := R.measurable_mean.sub (measurable_seriesPredictor (R.measurable_basis _) _)
  have hw₂ : MemLp w 2 Q := (memLp_top_of_bound hw.aestronglyMeasurable ζ
    (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hζ x)).mono_exponent le_top
  have he₂ : MemLp e 2 P :=
    R.square_integrable_outcome.sub (R.mean_memLp.comp_measurePreserving ⟨R.measurable_regressor,rfl⟩)
  have hw₂' : MemLp (w ∘ R.regressor) 2 P :=
    hw₂.comp_measurePreserving ⟨R.measurable_regressor,rfl⟩
  have hρ' : MemLp (ρ ∘ R.regressor) 2 P :=
    hρ.comp_measurePreserving ⟨R.measurable_regressor,rfl⟩
  have hρ₀ : ∫ x, w x * ρ x ∂Q = 0 := series_whitened_residual_orthogonal R n hQ j
  have hE (ω : Ω) : seriesRegressionResidual R n ω = e ω + ρ (R.regressor ω) := by
    change R.outcome ω - _ = R.outcome ω - R.mean (R.regressor ω) + (R.mean (R.regressor ω) - _)
    ring
  change (∫ ω, w (R.regressor ω) * seriesRegressionResidual R n ω ∂P) = 0
  simp_rw [hE, mul_add]
  have hIntE : Integrable (fun ω => w (R.regressor ω) * e ω) P := hw₂'.integrable_mul he₂
  have hIntR : Integrable (fun ω => w (R.regressor ω) * ρ (R.regressor ω)) P := hw₂'.integrable_mul hρ'
  rw [integral_add hIntE hIntR]
  have hzE : (∫ ω, w (R.regressor ω) * e ω ∂P) = 0 :=
    series_structural_error_mean_zero R hw ζ hζ
  have hzρ : (∫ ω, w (R.regressor ω) * ρ (R.regressor ω) ∂P) = 0 :=
    (integral_map R.measurable_regressor.aemeasurable (hw.mul hρm).aestronglyMeasurable).symm.trans hρ₀
  rw [hzE, hzρ, zero_add]
set_option maxHeartbeats 1250000 in
/-- ECON Theorem 20.6. The averaged whitened score for a centered residual has
an integrable squared norm with expectation equal to its population second
moment divided by sample size. -/
theorem series_averageWhitenedScore_secondMoment (D : SeriesDesign Ω Ξ S P μ k)
    (n : ℕ) (e : Ω → ℝ) (he : Measurable e) (he₂ : MemLp e 2 P)
    (hMean : ∀ j : Fin (k n), ∫ ω,
      (whitenedSeries (P.map D.regressor) (D.basis (k n)) (D.regressor ω)).ofLp j * e ω ∂P = 0) :
    let z := whitenedSeries (P.map D.regressor) (D.basis (k n)) ∘ D.regressor
    let average (ξ : Ξ) : EuclideanSpace ℝ (Fin (k n)) := WithLp.toLp 2 (fun j =>
      (n : ℝ)⁻¹ * ∑ i : Fin n, (z (D.draw i ξ)).ofLp j * e (D.draw i ξ))
    Integrable (fun ω => ‖z ω‖^2 * (e ω)^2) P ∧
    Integrable (fun ξ => ‖average ξ‖^2) μ ∧
    (∫ ξ, ‖average ξ‖^2 ∂μ) =
      (n : ℝ)⁻¹ * ∫ ω, ‖z ω‖^2 * (e ω)^2 ∂P := by
  intro z average
  let X := D.basis (k n)
  let Q := P.map D.regressor
  let ζ := seriesEnvelope Q X
  have hz : Measurable z := (measurable_whitenedSeries (D.measurable_basis _)).comp D.measurable_regressor

  let g (j : Fin (k n)) (ω : Ω) := z ω j * e ω
  have hg (j : Fin (k n)) : Measurable (g j) :=
    ((PiLp.continuous_apply 2 _ j).measurable.comp hz).mul he
  have hg₂ (j : Fin (k n)) : MemLp (g j) 2 P := by
    refine (he₂.const_mul ζ).mono (hg j).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    simp only [g, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (z ω) j).trans
        ((series_whitened_norm_le_envelope D _ (D.regressor ω)).trans (le_abs_self _)))
      (abs_nonneg _)
  have hg0 (j : Fin (k n)) : (∫ ω, g j ω ∂P) = 0 := hMean j
  let F (j : Fin (k n)) (ξ : Ξ) := (n : ℝ)⁻¹ * ∑ i : Fin n, g j (D.draw i ξ)
  have hF₂ (j : Fin (k n)) : MemLp (F j) 2 μ :=
    (memLp_finsetSum _ fun (i : Fin n) _ =>
      (hg₂ j).comp_measurePreserving ⟨D.measurable_draw i, D.population_law i⟩).const_mul _
  have hNormP (ω : Ω) : ‖z ω‖^2 * (e ω)^2 = ∑ j, (g j ω)^2 := by
    simp only [EuclideanSpace.real_norm_sq_eq, Finset.sum_mul, g, mul_pow]
  have hNormS (ξ : Ξ) : ‖average ξ‖^2 = ∑ j, (F j ξ)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
  have hIntP (j : Fin (k n)) : Integrable (fun ω => (g j ω)^2) P := by
    simp only [pow_two]
    change Integrable (g j * g j) P
    exact (hg₂ j).integrable_mul (hg₂ j)
  have hIntS (j : Fin (k n)) : Integrable (fun ξ => (F j ξ)^2) μ := by
    simp only [pow_two]
    change Integrable (F j * F j) μ
    exact (hF₂ j).integrable_mul (hF₂ j)
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [hNormP]
    exact integrable_finsetSum _ fun j _ => hIntP j
  · simp_rw [hNormS]
    exact integrable_finsetSum _ fun j _ => hIntS j
  have hM (j : Fin (k n)) :
      (∫ ξ, (F j ξ)^2 ∂μ) = (n : ℝ)⁻¹ * ∫ ω, (g j ω)^2 ∂P := by
    have h := series_common_score_second_moment D.draw D.measurable_draw D.independent_draws
      D.population_law (g j) (hg j) (hg₂ j) n
    simp only [hg0, sub_zero] at h
    simp only [F, mul_pow, integral_const_mul, h]
    have hscale : ((n : ℝ)⁻¹)^2 * (n : ℝ) = (n : ℝ)⁻¹ := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · field_simp [Nat.cast_ne_zero.mpr hn.ne']
    rw [← mul_assoc, hscale]
  simp_rw [hNormP, hNormS]
  rw [integral_finsetSum _ (fun j _ => hIntP j), integral_finsetSum _ (fun j _ => hIntS j), Finset.mul_sum]
  simp only [hM]


/-- ECON Theorem 20.6. The population series residual has the exact
independent-sampling score second moment. -/
theorem series_averageScore_secondMoment (R : SeriesRegression Ω Ξ S P μ k)
    (n : ℕ) (hQ : (seriesGram (P.map R.regressor) (R.basis (k n))).PosDef) :
    let z := whitenedSeries (P.map R.regressor) (R.basis (k n)) ∘ R.regressor
    let e := seriesRegressionResidual R n
    Integrable (fun ω => ‖z ω‖^2 * (e ω)^2) P ∧
    Integrable (fun ξ => ‖seriesAverageScore R n ξ‖^2) μ ∧
    (∫ ξ, ‖seriesAverageScore R n ξ‖^2 ∂μ) =
      (n : ℝ)⁻¹ * ∫ ω, ‖z ω‖^2 * (e ω)^2 ∂P := by
  intro z e
  let X := R.basis (k n)
  let Q := P.map R.regressor
  have he : Measurable e := R.measurable_outcome.sub
    ((measurable_seriesPredictor (R.measurable_basis _) _).comp R.measurable_regressor)
  have hX := series_memLp_of_posDef (R.measurable_basis (k n)) hQ
  have hProj : MemLp (seriesPredictor X (seriesCoefficient Q X R.mean)) 2 Q :=
    memLp_finsetSum _ fun j _ => (hX j).mul_const _
  have he₂ : MemLp e 2 P :=
    R.square_integrable_outcome.sub (hProj.comp_measurePreserving ⟨R.measurable_regressor, rfl⟩)
  exact series_averageWhitenedScore_secondMoment R.toSeriesDesign n e he he₂
    (series_populationScore_mean_zero R n hQ)


end Hansen_METRICS.Ch20
