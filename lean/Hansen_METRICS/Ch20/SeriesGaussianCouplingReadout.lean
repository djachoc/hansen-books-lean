import Hansen_METRICS.Ch20.SeriesUniformLinearization
import Hansen_METRICS.Ch20.SeriesCouplingExtension
import Mathlib.Probability.Distributions.Gaussian.Multivariate

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix MatrixOrder ENNReal InnerProductSpace

namespace Hansen_METRICS.Ch20

def seriesStructuralCovariance
    {Ω Ξ S : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace S]
    {P : Measure Ω} {μ : Measure Ξ} {k : ℕ → ℕ}
    (R : SeriesRegression Ω Ξ S P μ k) (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  let Qinv := (seriesGram (P.map R.regressor) (R.basis d))⁻¹
  let Ωhat : Matrix (Fin d) (Fin d) ℝ := fun j l => ∫ ω,
    R.basis d (R.regressor ω) j * R.basis d (R.regressor ω) l *
      (R.outcome ω - R.mean (R.regressor ω))^2 ∂P
  Qinv * Ωhat * Qinv

def seriesGaussianProcess
    {Ω Ξ S : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace S]
    {P : Measure Ω} {μ : Measure Ξ} {k : ℕ → ℕ}
    (R : SeriesRegression Ω Ξ S P μ k) (n : ℕ) (G : EuclideanSpace ℝ (Fin (k n))) (x : S) : ℝ :=
  let d := k n
  let a := R.basis d x
  (a ⬝ᵥ (CFC.sqrt (seriesStructuralCovariance R d) *ᵥ G.ofLp)) /
    Real.sqrt (∫ ω, (seriesFunctionalScore R d a ω)^2 ∂P)



variable {Ω Ξ S : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace S]
  {P : Measure Ω} {μ : Measure Ξ} {k : ℕ → ℕ}
  (R : SeriesRegression Ω Ξ S P μ k)

/-- ECON Result (20.21 Gaussian strong approximation for series process).
Measurability of the population-normalized vector score. -/
theorem measurable_seriesOracleVector (n : ℕ) : Measurable (seriesOracleVector R n) := by
  unfold seriesOracleVector
  exact (Finset.measurable_sum _ fun (i : Fin n) _ => (R.measurable_error.comp (R.measurable_draw i)).smul
    ((measurable_seriesWhitenedSampleRow R n i).mono (series_designSigma_le R n) le_rfl)).const_smul (Real.sqrt (n : ℝ))⁻¹

/-- Gaussian vector in the same coordinates as the whitened oracle score. -/
def seriesGaussianOracleVector (n : ℕ) (G : EuclideanSpace ℝ (Fin (k n))) :
    EuclideanSpace ℝ (Fin (k n)) :=
  WithLp.toLp 2 (CFC.sqrt (seriesGram (P.map R.regressor) (R.basis (k n))) *ᵥ
    (CFC.sqrt (seriesStructuralCovariance R (k n)) *ᵥ G.ofLp))

/-- ECON Result (20.21 Gaussian strong approximation for series process).
The Gaussian process is the same normalized directional readout as the oracle. -/
theorem series_gaussianProcess_eq_inner (n : ℕ) (x : S)
    (G : EuclideanSpace ℝ (Fin (k n)))
    (hQ : (seriesGram (P.map R.regressor) (R.basis (k n))).PosDef) :
    seriesGaussianProcess R n G x =
      ⟪seriesGaussianOracleVector R n G, seriesNormalizedDirection R (k n) (R.basis (k n) x)⟫_ℝ := by
  let M := CFC.sqrt (seriesGram (P.map R.regressor) (R.basis (k n)))
  let w := CFC.sqrt (seriesStructuralCovariance R (k n)) *ᵥ G.ofLp
  let a := R.basis (k n) x
  obtain ⟨hM, hMt, _, _⟩ := series_whitening_properties R (k n) hQ
  change M.PosDef at hM
  change Mᵀ = M at hMt
  have hmatrix : IsUnit M.det := Matrix.isUnit_iff_isUnit_det _ |>.mp hM.isUnit
  rw [seriesNormalizedDirection, real_inner_smul_right]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change (a ⬝ᵥ w) / _ = _ * ((M⁻¹ *ᵥ a) ⬝ᵥ (M *ᵥ w))
  rw [← Matrix.dotProduct_transpose_mulVec M w (M⁻¹ *ᵥ a), hMt, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hmatrix, Matrix.one_mulVec, dotProduct_comm w a]
  exact div_eq_inv_mul _ _


/-- ECON Result (20.21 Gaussian strong approximation for series process).
The finite-dimensional coupling obligation suffices for the target uniform
process approximation on one sample-preserving extension. -/
theorem series_gaussian_strong_of_pairwise [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    (hA : Assumption20_1 (P.map R.regressor) k R.basis) (hN : R.normalityAssumptions)
    (hRate : Tendsto (fun n =>
      (seriesEnvelope (P.map R.regressor) (R.basis (k n)))^2 *
        (k n : ℝ)^4 * (Real.log (k n : ℝ))^3 / n) atTop (𝓝 0))
    (hResidual : Tendsto (fun n =>
      seriesEnvelope (P.map R.regressor) (R.basis (k n)) *
        seriesL2Error (P.map R.regressor) (R.basis (k n)) R.mean *
        Real.sqrt (Real.log (k n : ℝ))) atTop (𝓝 0))
    (hBias : Tendsto (fun (n : ℕ) => ⨆ x : S,
      ENNReal.ofReal (Real.sqrt (Real.log (k n : ℝ) * n) *
        |seriesResidual (P.map R.regressor) (R.basis (k n)) R.mean x| /
        Real.sqrt (∫ ω, (seriesFunctionalScore R (k n) (R.basis (k n) x) ω)^2 ∂P))) atTop (𝓝 0))
    (ρ : (n : ℕ) → Measure (EuclideanSpace ℝ (Fin (k n)) × EuclideanSpace ℝ (Fin (k n))))
    [∀ n, IsProbabilityMeasure (ρ n)]
    (hfst : ∀ n, (ρ n).fst = μ.map (seriesOracleVector R n))
    (hsnd : ∀ n, (ρ n).snd = multivariateGaussian 0 (1 : Matrix (Fin (k n)) _ ℝ))
    (hPair : ∀ ε : ℝ, 0 < ε → Tendsto (fun n =>
      ρ n {z | ENNReal.ofReal ε ≤ ⨆ x : S, ENNReal.ofReal
        (Real.sqrt (Real.log (k n : ℝ)) *
          |⟪ z.1 - seriesGaussianOracleVector R n z.2,
            seriesNormalizedDirection R (k n) (R.basis (k n) x)⟫_ℝ|)})
        atTop (𝓝 0)) :
    ∃ ν : Measure (Ξ × (∀ n, EuclideanSpace ℝ (Fin (k n)))), IsProbabilityMeasure ν ∧
      ν.map Prod.fst = μ ∧
      (∀ n, ν.map (fun z => z.2 n) = multivariateGaussian 0 (1 : Matrix (Fin (k n)) _ ℝ)) ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n =>
        ν {z | ENNReal.ofReal ε ≤ ⨆ x : S, ENNReal.ofReal (Real.sqrt (Real.log (k n : ℝ)) *
          |seriesPointwiseStatistic R n x z.1 - seriesGaussianProcess R n (z.2 n) x|)})
        atTop (𝓝 0) := by
  let U (n : ℕ) (x : S) (y : EuclideanSpace ℝ (Fin (k n))) :=
    ⟪y, seriesNormalizedDirection R (k n) (R.basis (k n) x)⟫_ℝ
  let L (n : ℕ) := Real.sqrt (Real.log (k n : ℝ))
  have hU (n : ℕ) (x : S) (ξ : Ξ) :
      U n x (seriesOracleVector R n ξ) = seriesOracleStatistic R n (R.basis (k n) x) ξ :=
    (series_oracleStatistic_eq_inner R n ξ (R.basis (k n) x) (hA.positiveGram _)).symm
  have hDiff (n : ℕ) (x : S)
      (z : EuclideanSpace ℝ (Fin (k n)) × EuclideanSpace ℝ (Fin (k n))) :
      U n x z.1 - seriesGaussianProcess R n z.2 x =
        ⟪z.1 - seriesGaussianOracleVector R n z.2,
          seriesNormalizedDirection R (k n) (R.basis (k n) x)⟫_ℝ := by
    rw [series_gaussianProcess_eq_inner R n x z.2 (hA.positiveGram _), inner_sub_left]
  obtain ⟨ν, hν, hs, hg, ht⟩ := series_uniform_coupling_of_oracle μ
    (seriesOracleVector R) (measurable_seriesOracleVector R) ρ hfst
    (seriesPointwiseStatistic R) U (fun n x g => seriesGaussianProcess R n g x) L
    (fun _ => Real.sqrt_nonneg _)
    (fun ε hε => by
      simpa only [L, hU] using
        series_uniform_pointwise_oracle_tendsto R hA hN hRate hResidual hBias ε hε)
    (fun ε hε => by simpa only [L, hDiff] using hPair ε hε)
  exact ⟨ν, hν, hs, fun n => (hg n).trans (hsnd n), ht⟩

end Hansen_METRICS.Ch20

