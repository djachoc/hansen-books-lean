import Hansen_METRICS.Ch03.LeastSquaresAlgebra

/-! # ECON Chapter 28: Model-Selection Criteria -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped ProbabilityTheory NNReal ENNReal Matrix BigOperators Topology

noncomputable section

namespace Hansen_METRICS.Ch28

/-- ECON Result (28.8 least squares cross-validation formula).
The leave-one-out residual divides the full-sample residual by one minus leverage.
Squaring and summing yields the least-squares cross-validation score. -/
theorem result_28_8_least_squares_cross_validation
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {X : Matrix ι κ ℝ} (hX : (Xᵀ * X).PosDef)
    (hLev : ∀ i : ι, Ch03.lev X i < 1) (Y : ι → ℝ) :
    (∀ i, Ch03.looError X Y i = Ch03.olsResid X Y i / (1 - Ch03.lev X i)) ∧
    ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, Ch03.looError X Y i ^ 2) =
      (Fintype.card ι : ℝ)⁻¹ *
        ∑ i : ι, ((1 - Ch03.lev X i) ^ 2)⁻¹ * Ch03.olsResid X Y i ^ 2 := by
  have hError (i : ι) := (Ch03.theorem_3_7 hX (hLev i) Y).2
  refine ⟨fun i => by rw [hError i, div_eq_inv_mul], ?_⟩
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [hError i, mul_pow, inv_pow]

/-- ECON Result (28.11 AIC and BIC selection via likelihood ratio statistic).
Each criterion compares the likelihood ratio with its parameter-count penalty. -/
theorem result_28_11_aic_bic_selection_via (ell₁ ell₂ K₁ K₂ n : ℝ) :
    let lr := 2 * (ell₂ - ell₁)
    let r := K₂ - K₁
    (-2 * ell₁ + 2 * K₁ < -2 * ell₂ + 2 * K₂ ↔ lr < 2 * r) ∧
    (-2 * ell₁ + K₁ * Real.log n < -2 * ell₂ + K₂ * Real.log n ↔ lr < r * Real.log n) := by
  dsimp only
  constructor
  · constructor <;> intro h <;> linarith
  · rw [sub_mul]
    constructor <;> intro h <;> linarith

/-- ECON Assumption 28.1.
The observations are i.i.d., disturbances have conditional mean zero,
constant variance and bounded higher moments, the optimal conditional risk
diverges in probability, and candidate column sets are nested. -/
structure Assumption28_1 {Ω S : Type*} [MeasurableSpace Ω] [mS : MeasurableSpace S]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → S) (e : ℕ → Ω → ℝ)
    (mean : S → ℝ) (sigmaSq r B : ℝ) (optimalRisk : ℕ → Ω → ℝ) (columns : ℕ → ℕ → Finset ℕ) : Prop where
  measurable_observations : ∀ i, Measurable (fun ω => (Y i ω, X i ω))
  independent_observations : iIndepFun (fun i ω => (Y i ω, X i ω)) μ
  identical_observations : ∀ i, IdentDistrib (fun ω => (Y i ω, X i ω))
    (fun ω => (Y 0 ω, X 0 ω)) μ μ
  error_eq : ∀ i ω, e i ω = Y i ω - mean (X i ω)
  conditional_mean_zero : ∀ i, μ[e i | mS.comap (X i)] =ᵐ[μ] 0
  variance_positive : 0 < sigmaSq
  conditional_variance : ∀ i, μ[(fun ω => e i ω ^ 2) | mS.comap (X i)] =ᵐ[μ]
    fun _ => sigmaSq
  moment_order : 1 < r
  integrable_higher_moment : ∀ i, Integrable (fun ω => |e i ω| ^ (4 * r)) μ
  conditional_higher_moment : ∀ i,
    ∀ᵐ ω ∂μ, μ[(fun ζ => |e i ζ| ^ (4 * r)) | mS.comap (X i)] ω ≤ B
  optimal_risk_diverges : ∀ c : ℝ,
    Tendsto (fun n => μ {ω | optimalRisk n ω ≤ c}) atTop (𝓝 0)
  nested_models : ∀ n, Monotone (columns n)

end Hansen_METRICS.Ch28
