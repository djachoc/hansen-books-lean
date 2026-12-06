import StatLean.AsymptoticStatistics.ForMathlib.GaussianMGF
import StatLean.AsymptoticStatistics.ForMathlib.InProbability
import Mathlib.Probability.Moments.CovarianceBilin
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
Shared Piece: Multivariate Gaussian Pushforwards and Entrywise Covariance Matrices.

Provides reusable covariance-matrix and rectangular linear pushforward lemmas on
`EuclideanSpace ℝ (Fin k)`:
* `covMatrix X P`: the `k × k` entrywise covariance matrix `Matrix.of fun i j => cov[X · i, X · j; P]`.
* `covMatrix_transpose`, `variance_inner_eq_dotProduct_covMatrix`, `covMatrix_posSemidef`,
  `covMatrix_eq_integral_outer`: symmetry, quadratic-form identity `Var[⟪t, X⟫] = t ⬝ᵥ Σ *ᵥ t`,
  and positive semidefiniteness under `MemLp X 2 P`.
* `clmToMatrix`: matrix representation `Matrix (Fin k) (Fin ℓ) ℝ` of a continuous linear map
  `EuclideanSpace ℝ (Fin ℓ) →L[ℝ] EuclideanSpace ℝ (Fin k)`, with continuity and Fréchet-derivative
  measurability lemmas.
* `multivariateGaussian_map_clm`: rectangular pushforward
  `(multivariateGaussian μ S).map L = multivariateGaussian (L μ) (clmToMatrix L * S * (clmToMatrix L)ᵀ)`,
  allowing singular `S` and arbitrary dimensions `ℓ, k`.
* `tendstoInDistribution_iff_weakConverges`: bridge between Mathlib's `TendstoInDistribution`
  and StatLean's `AsymptoticStatistics.WeakConverges`.

Reused across Chapters 8, 9, 10, 11, and 18.
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Hansen_PSE.Common

/-- Pushforward of a probability measure under an a.e.-measurable map is a probability measure. -/
theorem isProbabilityMeasure_map_of_aemeasurable
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → E} (hX : AEMeasurable X P) :
    IsProbabilityMeasure (P.map X) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hX MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-- Entrywise `k × k` covariance matrix of a random vector `X : Ω → EuclideanSpace ℝ (Fin k)`. -/
def covMatrix {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin k)) (P : Measure Ω) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => cov[fun ω => X ω i, fun ω => X ω j; P]

/-- Symmetry of the entrywise covariance matrix. -/
@[simp]
theorem covMatrix_transpose {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin k)) (P : Measure Ω) :
    (covMatrix X P)ᵀ = covMatrix X P := by
  ext i j
  simp [covMatrix, covariance_comm]

/-- Quadratic-form variance identity `Var[⟪t, X⟫; P] = t ⬝ᵥ covMatrix X P *ᵥ t` under `MemLp X 2 P`. -/
theorem variance_inner_eq_dotProduct_covMatrix {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin k)} (hX : MemLp X 2 P)
    (t : EuclideanSpace ℝ (Fin k)) :
    Var[fun ω => ⟪t, X ω⟫; P] = t.ofLp ⬝ᵥ (covMatrix X P) *ᵥ t.ofLp := by
  have hXi : ∀ i : Fin k, MemLp (fun ω => X ω i) 2 P := hX.eval_piLp
  have htX : ∀ i : Fin k, MemLp (fun ω => t i * X ω i) 2 P := fun i => (hXi i).const_mul (t i)
  have hinner : (fun ω => ⟪t, X ω⟫) = fun ω => ∑ i : Fin k, t i * X ω i := by
    ext ω
    simp [PiLp.inner_apply, mul_comm]
  rw [hinner, ← covariance_self (Finset.aemeasurable_fun_sum Finset.univ fun i _ =>
      (htX i).aemeasurable),
    covariance_fun_sum_fun_sum htX htX]
  simp only [dotProduct, mulVec, covMatrix, of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [covariance_const_mul_left, covariance_const_mul_right]
  ring

/-- Positive semidefiniteness of `covMatrix X P` under `MemLp X 2 P`. -/
theorem covMatrix_posSemidef {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin k)} (hX : MemLp X 2 P) :
    (covMatrix X P).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun a => ?_⟩
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact covMatrix_transpose X P
  · simpa using (variance_inner_eq_dotProduct_covMatrix hX (WithLp.toLp 2 a)).symm.trans_ge
      (variance_nonneg _ P)

/-- Centered integral representation of `covMatrix X P`. -/
theorem covMatrix_eq_integral_outer {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {k : ℕ} (X : Ω → EuclideanSpace ℝ (Fin k)) :
    covMatrix X P = Matrix.of fun i j =>
      ∫ ω, (X ω i - (∫ ω', X ω' i ∂P)) * (X ω j - (∫ ω', X ω' j ∂P)) ∂P := by
  ext i j
  simp [covMatrix, covariance]

/-- Matrix representation `Matrix (Fin k) (Fin ℓ) ℝ` of a continuous linear map
`L : EuclideanSpace ℝ (Fin ℓ) →L[ℝ] EuclideanSpace ℝ (Fin k)`. -/
def clmToMatrix {ℓ k : ℕ}
    (L : EuclideanSpace ℝ (Fin ℓ) →L[ℝ] EuclideanSpace ℝ (Fin k)) :
    Matrix (Fin k) (Fin ℓ) ℝ :=
  Matrix.toEuclideanLin.symm L.toLinearMap

@[simp]
theorem matrixToEuclideanCLMRect_clmToMatrix {ℓ k : ℕ}
    (L : EuclideanSpace ℝ (Fin ℓ) →L[ℝ] EuclideanSpace ℝ (Fin k)) :
    ProbabilityTheory.matrixToEuclideanCLMRect (clmToMatrix L) = L := by
  ext x i
  change (Matrix.toEuclideanLin (Matrix.toEuclideanLin.symm L.toLinearMap) x) i = L x i
  simp

@[simp]
theorem clmToMatrix_matrixToEuclideanCLMRect {ℓ k : ℕ}
    (A : Matrix (Fin k) (Fin ℓ) ℝ) :
    clmToMatrix (ProbabilityTheory.matrixToEuclideanCLMRect A) = A :=
  Matrix.toEuclideanLin.symm_apply_apply A

/-- `(i, j)`-entry of `clmToMatrix L` obtained by evaluating `L` on the `j`-th standard basis vector. -/
theorem clmToMatrix_apply {ℓ k : ℕ}
    (L : EuclideanSpace ℝ (Fin ℓ) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (i : Fin k) (j : Fin ℓ) :
    clmToMatrix L i j = L (EuclideanSpace.single j 1) i := by
  conv_rhs => rw [← matrixToEuclideanCLMRect_clmToMatrix L]
  rw [ProbabilityTheory.ofLp_matrixToEuclideanCLMRect]
  simp [mulVec, dotProduct, PiLp.single_apply]

/-- Continuity of each matrix entry `L ↦ clmToMatrix L i j`. -/
theorem continuous_clmToMatrix_apply {ℓ k : ℕ} (i : Fin k) (j : Fin ℓ) :
    Continuous (fun L : EuclideanSpace ℝ (Fin ℓ) →L[ℝ] EuclideanSpace ℝ (Fin k) =>
      clmToMatrix L i j) := by
  simp_rw [clmToMatrix_apply]
  exact (PiLp.continuous_apply 2 (fun _ : Fin k => ℝ) i).comp
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin k)) (EuclideanSpace.single j 1)).continuous

/-- Borel measurability of each Jacobian entry `x ↦ clmToMatrix (fderiv ℝ h x) i j`, unconditional
on regularity of `h`. -/
theorem measurable_clmToMatrix_fderiv_apply {ℓ k : ℕ}
    (h : EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin k)) (i : Fin k) (j : Fin ℓ) :
    Measurable (fun x => clmToMatrix (fderiv ℝ h x) i j) := by
  simp_rw [clmToMatrix_apply]
  exact (PiLp.continuous_apply 2 (fun _ : Fin k => ℝ) i).measurable.comp
    (measurable_fderiv_apply_const ℝ h (EuclideanSpace.single j 1))

/-- Rectangular continuous-linear pushforward of `multivariateGaussian μ S`:
`(multivariateGaussian μ S).map L = multivariateGaussian (L μ) (clmToMatrix L * S * (clmToMatrix L)ᵀ)`
for any positive semidefinite `S` (possibly singular). -/
theorem multivariateGaussian_map_clm {ℓ k : ℕ}
    (L : EuclideanSpace ℝ (Fin ℓ) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (μ : EuclideanSpace ℝ (Fin ℓ))
    {S : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hS : S.PosSemidef) :
    (multivariateGaussian μ S).map L =
      multivariateGaussian (L μ) (clmToMatrix L * S * (clmToMatrix L)ᵀ) := by
  conv_lhs => rw [← matrixToEuclideanCLMRect_clmToMatrix L]
  rw [ProbabilityTheory.multivariateGaussian_map_rectangular (clmToMatrix L) μ hS,
    matrixToEuclideanCLMRect_clmToMatrix]

/-- Equivalence between Mathlib's `TendstoInDistribution` along `atTop` and StatLean's
`AsymptoticStatistics.WeakConverges` of the pushforward laws. -/
theorem tendstoInDistribution_iff_weakConverges
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {Ω' : Type*} [MeasurableSpace Ω']
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ∀ n, Ω n → E} {Z : Ω' → E}
    (hX : ∀ n, AEMeasurable (X n) (P n)) (hZ : AEMeasurable Z P') :
    TendstoInDistribution X atTop Z P P' ↔
      AsymptoticStatistics.WeakConverges (fun n => (P n).map (X n)) (P'.map Z) := by
  have : ∀ n, IsProbabilityMeasure ((P n).map (X n)) :=
    fun n => isProbabilityMeasure_map_of_aemeasurable (hX n)
  have : IsProbabilityMeasure (P'.map Z) := isProbabilityMeasure_map_of_aemeasurable hZ
  constructor
  · intro h f
    exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h.tendsto) f
  · intro h
    exact ⟨hX, hZ, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr h⟩

end Hansen_PSE.Common
