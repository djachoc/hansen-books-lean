import Hansen_METRICS.Ch20.SeriesOracleCouplingTransfer
import Hansen_METRICS.Ch20.SeriesIsotropicIidCoupling
import Hansen_METRICS.Ch20.SeriesEnvelopeDimension
import Hansen_METRICS.Ch20.SeriesCouplingQuantitativeInputs

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix MatrixOrder ENNReal InnerProductSpace

namespace Hansen_METRICS.Ch20

/-- ECON Result (20.21 Gaussian strong approximation for series process).
The quantitative series coupling also holds for discontinuous basis functions
and at any regressor value where the totalized pointwise statistic is defined. -/
theorem result_20_21_gaussian_strong_approximation_series_core
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Ξ} [IsProbabilityMeasure μ]
    {q : ℕ} {S : Set (EuclideanSpace ℝ (Fin q))}
    {k : ℕ → ℕ} (R : SeriesRegression Ω Ξ S P μ k)
    (hA : Assumption20_1 (P.map R.regressor) k R.basis)
    (hN : R.normalityAssumptions)
    (hMom : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂(P.map R.regressor), (∫⁻ e, ENNReal.ofReal (|e|^3)
      ∂condDistrib (R.outcome - R.mean ∘ R.regressor) R.regressor P x) ≤ ENNReal.ofReal M)
    (hCoupling : Tendsto (fun (n : ℕ) =>
      (seriesEnvelope (P.map R.regressor) (R.basis (k n)))^2 *
        (k n : ℝ)^4 * (Real.log (k n : ℝ))^3 / n) atTop (𝓝 0))
    (hResidual : Tendsto (fun n =>
      seriesEnvelope (P.map R.regressor) (R.basis (k n)) *
        seriesL2Error (P.map R.regressor) (R.basis (k n)) R.mean *
        Real.sqrt (Real.log (k n : ℝ))) atTop (𝓝 0))
    (hBias : Tendsto (fun (n : ℕ) => ⨆ x : S,
      ENNReal.ofReal (Real.sqrt (Real.log (k n : ℝ) * n) *
        |seriesResidual (P.map R.regressor) (R.basis (k n)) R.mean x| /
        Real.sqrt (∫ ω, (seriesFunctionalScore R (k n) (R.basis (k n) x) ω)^2 ∂P))) atTop (𝓝 0)) :
    ∃ ν : Measure (Ξ × (∀ n, EuclideanSpace ℝ (Fin (k n)))), IsProbabilityMeasure ν ∧
      ν.map Prod.fst = μ ∧
      (∀ n, ν.map (fun z => z.2 n) = multivariateGaussian 0 (1 : Matrix (Fin (k n)) _ ℝ)) ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n =>
        ν {z | ENNReal.ofReal ε ≤ ⨆ x : S, ENNReal.ofReal (Real.sqrt (Real.log (k n : ℝ)) *
          |seriesPointwiseStatistic R n x z.1 - seriesGaussianProcess R n (z.2 n) x|)})
        atTop (𝓝 0) := by
  obtain ⟨b, hb, hbVariance⟩ := hN.positiveVariance
  obtain ⟨M, hM, hMom⟩ := hMom
  obtain ⟨Cg, hCg, hGaussian⟩ := series_standardGaussian_third_moment_bound
  let ζ (n : ℕ) := seriesEnvelope (P.map R.regressor) (R.basis (k n))
  let Cb := ((Real.sqrt b)⁻¹)^3 * M
  let β (n : ℕ) := (Cb+Cg)*ζ n*(k n : ℝ)
  let E (n : ℕ) := EuclideanSpace ℝ (Fin (k n))
  let Y (n : ℕ) := seriesCouplingIsotropicRow R (k n)
  let ν (n : ℕ) := P.map (Y n)
  have hY (n : ℕ) : Measurable (Y n) := measurable_seriesCouplingIsotropicRow R _
  let _ (n : ℕ) : IsProbabilityMeasure (ν n) :=
    (Measure.isProbabilityMeasure_map_iff (hY n).aemeasurable).2 inferInstance
  have hPos (n : ℕ) : IsUnit (seriesCouplingFactor R (k n)).det :=
    series_coupling_factor_det_unit R _ (hA.positiveGram _) hb hbVariance
  have hMean (n : ℕ) (u : E n) : (∫ z, ⟪u,z⟫_ℝ ∂ν n) = 0 := by
    have hf : Continuous (fun z : E n => ⟪u,z⟫_ℝ) := by fun_prop
    have hMap : (∫ z, ⟪u,z⟫_ℝ ∂ν n) = ∫ ω, ⟪u,Y n ω⟫_ℝ ∂P :=
      integral_map (hY n).aemeasurable hf.aestronglyMeasurable
    rw [hMap]
    have hEq (ω : Ω) : ⟪u,Y n ω⟫_ℝ = ⟪Y n ω,u⟫_ℝ := real_inner_comm _ _
    simpa only [hEq] using (series_isotropic_row_mean_square R _ (hA.positiveGram _) (hPos _) u).1
  have hCov (n : ℕ) (u v : E n) :
      (∫ z, ⟪u,z⟫_ℝ * ⟪v,z⟫_ℝ ∂ν n) = ⟪u,v⟫_ℝ := by
    have hf : Continuous (fun z : E n => ⟪u,z⟫_ℝ * ⟪v,z⟫_ℝ) := by fun_prop
    exact (integral_map (hY n).aemeasurable hf.aestronglyMeasurable).trans
      (series_isotropic_row_cross R _ (hA.positiveGram _) (hPos _) u v)
  have h3 (n : ℕ) : Integrable (fun ω => ‖Y n ω‖^3) P ∧
      (∫ ω, ‖Y n ω‖^3 ∂P) ≤ Cb*ζ n*(k n : ℝ) :=
    series_isotropic_row_third_bound R _ (hA.positiveGram _) hb hM hbVariance hMom
  have hCube (n : ℕ) : Integrable (fun z => ‖z‖^3) (ν n) :=
    (integrable_map_measure ((continuous_norm.pow 3).aestronglyMeasurable)
      (hY n).aemeasurable).mpr (h3 n).1
  have hDim (n : ℕ) : Real.sqrt (k n) ≤ ζ n :=
    series_sqrt_dim_le_envelope R _ (hA.positiveGram _)
  have hζ (n : ℕ) : 0 ≤ ζ n := (Real.sqrt_nonneg _).trans (hDim n)
  have hβ (n : ℕ) : (∫ z, ‖z‖^3 ∂ν n) +
      (∫ z, ‖z‖^3 ∂stdGaussian (E n)) ≤ β n := by
    have hf : Continuous (fun z : E n => ‖z‖^3) := by fun_prop
    have hMap : (∫ z, ‖z‖^3 ∂ν n) = ∫ ω, ‖Y n ω‖^3 ∂P :=
      integral_map (hY n).aemeasurable hf.aestronglyMeasurable
    rw [hMap]
    calc
      _ ≤ Cb*ζ n*(k n : ℝ) + Cg*(Real.sqrt (k n)*(k n : ℝ)) := add_le_add (h3 n).2 (hGaussian _)
      _ ≤ Cb*ζ n*(k n : ℝ) + Cg*(ζ n*(k n : ℝ)) := by gcongr; exact hDim n
      _ = _ := by dsimp [β]; ring
  have hζ₁ : ∀ᶠ n in atTop, 1 ≤ ζ n := by
    filter_upwards [(tendsto_atTop.1 hA.dimension) 1] with n hn
    have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ k n by exact_mod_cast hn)
    rw [Real.sqrt_one] at h
    exact h.trans (hDim n)
  have hSchedule := (series_smoothing_schedule_rates hA.dimension ζ hζ₁
    (series_third_moment_coupling_rate ζ hζ hCoupling)).2
  have hRate : Tendsto (fun n => (β n / Real.sqrt n) *
      ((k n : ℝ)^3 / n + 2*(k n : ℝ))) atTop (𝓝 0) := by
    simpa only [β, div_eq_mul_inv, mul_assoc, mul_zero] using hSchedule.const_mul (Cb+Cg)
  obtain ⟨coupling, hSource, hFirst, hSecond, hTail⟩ :=
    series_normalized_iid_pairwise_coupling hA.dimension ν hMean hCov hCube β hβ hRate
  have hSum (n : ℕ) :
      μ.map (seriesIsotropicSampleSum R n) =
        seriesConvolutionPower ((ν n).map (fun z => (Real.sqrt n)⁻¹ • z)) n := by
    let c : ℝ := (Real.sqrt n)⁻¹
    let U : Ω → E n := fun ω => c • Y n ω
    let X (i : Fin n) (ξ : Ξ) := U (R.draw i ξ)
    have hU : Measurable U := (hY n).const_smul c
    have hI : iIndepFun X μ :=
      (R.independent_draws.precomp Fin.val_injective).comp (fun _ => U) (fun _ => hU)
    let _ : IsProbabilityMeasure ((ν n).map (fun z => c • z)) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
    have hX (i : Fin n) : μ.map (X i) = (ν n).map (fun z => c • z) := by
      change μ.map (U ∘ R.draw i.val) = (P.map (Y n)).map (fun z => c • z)
      rw [← Measure.map_map hU (R.measurable_draw _), R.population_law,
        Measure.map_map (by fun_prop) (hY n)]
      rfl
    have h := series_map_indepSum_eq_convolutionPower X
      (fun i => (hU.comp (R.measurable_draw i)).aemeasurable) hI _ hX
    have hEq : (fun ξ => ∑ i, X i ξ) = seriesIsotropicSampleSum R n := by
      funext ξ
      simp only [X, U, Y, c, seriesIsotropicSampleSum, Finset.smul_sum]
    exact hEq ▸ h
  obtain ⟨ρ, hProb, hfst, hsnd, hPair⟩ :=
    series_pairwise_of_isotropic_coupling R hA hPos coupling hSource
      (fun n => (hFirst n).trans (hSum n).symm) hSecond hTail
  let _ (n : ℕ) : IsProbabilityMeasure (ρ n) := hProb n
  exact series_gaussian_strong_of_pairwise R hA hN hCoupling hResidual hBias ρ hfst hsnd hPair

/-- ECON Result (20.21 Gaussian strong approximation for series process).
On an extension with the original sample marginal, the studentized series
process is uniformly approximated by the corresponding Gaussian process. -/
theorem result_20_21_gaussian_strong_approximation_series
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Ξ} [IsProbabilityMeasure μ]
    {q : ℕ} {S : Set (EuclideanSpace ℝ (Fin q))} (_hS : IsCompact S)
    {k : ℕ → ℕ} (R : SeriesRegression Ω Ξ S P μ k)
    (hA : Assumption20_1 (P.map R.regressor) k R.basis)
    (hN : R.normalityAssumptions)
    (_hx : ∀ n x, R.basis (k n) x ≠ 0)
    (hMom : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂(P.map R.regressor), (∫⁻ e, ENNReal.ofReal (|e|^3)
      ∂condDistrib (R.outcome - R.mean ∘ R.regressor) R.regressor P x) ≤ ENNReal.ofReal M)
    (_hLip : ∃ C h : ℝ, 0 < C ∧ 0 ≤ h ∧ ∀ d : ℕ,
      LipschitzWith (Real.toNNReal (C * (d : ℝ)^h))
        (whitenedSeries (P.map R.regressor) (R.basis d)))
    (hCoupling : Tendsto (fun (n : ℕ) =>
      (seriesEnvelope (P.map R.regressor) (R.basis (k n)))^2 *
        (k n : ℝ)^4 * (Real.log (k n : ℝ))^3 / n) atTop (𝓝 0))
    (hResidual : Tendsto (fun n =>
      seriesEnvelope (P.map R.regressor) (R.basis (k n)) *
        seriesL2Error (P.map R.regressor) (R.basis (k n)) R.mean *
        Real.sqrt (Real.log (k n : ℝ))) atTop (𝓝 0))
    (hBias : Tendsto (fun (n : ℕ) => ⨆ x : S,
      ENNReal.ofReal (Real.sqrt (Real.log (k n : ℝ) * n) *
        |seriesResidual (P.map R.regressor) (R.basis (k n)) R.mean x| /
        Real.sqrt (∫ ω, (seriesFunctionalScore R (k n) (R.basis (k n) x) ω)^2 ∂P))) atTop (𝓝 0)) :
    ∃ ν : Measure (Ξ × (∀ n, EuclideanSpace ℝ (Fin (k n)))), IsProbabilityMeasure ν ∧
      ν.map Prod.fst = μ ∧
      (∀ n, ν.map (fun z => z.2 n) = multivariateGaussian 0 (1 : Matrix (Fin (k n)) _ ℝ)) ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n =>
        ν {z | ENNReal.ofReal ε ≤ ⨆ x : S, ENNReal.ofReal (Real.sqrt (Real.log (k n : ℝ)) *
          |seriesPointwiseStatistic R n x z.1 - seriesGaussianProcess R n (z.2 n) x|)})
        atTop (𝓝 0) := by
  exact result_20_21_gaussian_strong_approximation_series_core R hA hN hMom hCoupling hResidual hBias

end Hansen_METRICS.Ch20
