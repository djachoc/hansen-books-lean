import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.CondVar

/-!
ECON Chapter 2, Part A: Logarithms, Conditional Expectation, Best Prediction, and Conditional Variance.

Formalizes the results of Sections 2.4-2.15 of Bruce E. Hansen (2022),
*Econometrics*, Chapter 2:
* `result_2_4_logarithmic_approximation`, `result_2_4_percentage_differences_logarithms`,
  `result_2_4_geometric_mean_comparison`: Mercator remainder bounds for `log (1 + x)`, percentage
  differences versus log differences, and exact/approximate geometric-mean comparisons.
* `theorem_2_1`, `theorem_2_2`, `theorem_2_3`: Simple and general Laws of Iterated Expectations
  and the Conditioning Theorem.
* `theorem_2_4`, `theorem_2_5`, `theorem_2_6` (+ `theorem_2_6_subalgebra`): properties of the CEF
  error `e = Y - μ[Y | σ(X)]`, `L²` finiteness, and monotonicity of regression error variance
  across nested conditioning σ-algebras.
* `theorem_2_7`, `result_2_11_best_constant_predictor`: CEF optimality in `L²` (`eLpNorm` form,
  unconditional on predictor square-integrability) and unique constant-predictor optimality of the
  population mean.
* `theorem_2_8`, `result_2_12_average_conditional_error_variance`,
  `result_2_12_moments_rescaled_error`, `result_2_12_mean_variance_representation`: Law of Total
  Variance, expected conditional variance, `L²` integrability and conditional moments of the
  rescaled error `u = e / √(Var[Y | σ(X)])`, and the mean-variance representation.
* `result_2_15_regression_derivative_linear_cef`: continuous partial derivatives and binary
  discrete differences of a linear CEF `m(x) = x ⬝ᵥ β`.
-/

set_option autoImplicit false

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal Topology

namespace Hansen_METRICS.Ch02

/-! ### Section 2.4: Logarithms, Percentage Differences, and Geometric Means -/

/-- ECON Result (2.4 logarithmic approximation).
Analytic remainder bounds for `Real.log (1 + x)`:
(1) for `|x| < 1`, `|Real.log (1 + x) - x| ≤ x ^ 2 / (1 - |x|)`,
(2) for `-1 < x`, `Real.log (1 + x) ≤ x`, and
(3) for `|x| ≤ 1 / 10`, `|Real.log (1 + x) - x| ≤ 1 / 90`. -/
theorem result_2_4_logarithmic_approximation (x : ℝ) :
    (|x| < 1 → |Real.log (1 + x) - x| ≤ x ^ 2 / (1 - |x|)) ∧
      (-1 < x → Real.log (1 + x) ≤ x) ∧
      (|x| ≤ 1 / 10 → |Real.log (1 + x) - x| ≤ 1 / 90) := by
  have h1 : |x| < 1 → |Real.log (1 + x) - x| ≤ x ^ 2 / (1 - |x|) := by
    intro hx
    have hneg : |-x| < 1 := by rwa [abs_neg]
    have h := Real.abs_log_sub_add_sum_range_le hneg 1
    simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one,
      sub_neg_eq_add, abs_neg] at h
    rw [show (1 + 1 : ℕ) = 2 from rfl, sq_abs,
      show -x + Real.log (1 + x) = Real.log (1 + x) - x from by ring] at h
    exact h
  have h2 : -1 < x → Real.log (1 + x) ≤ x := by
    intro hx
    have hpos : 0 < 1 + x := by linarith
    linarith [Real.log_le_sub_one_of_pos hpos]
  refine ⟨h1, h2, fun hx10 => ?_⟩
  have hx1 : |x| < 1 := by linarith
  have hsq : x ^ 2 ≤ 1 / 100 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg x]
  have hden : 9 / 10 ≤ 1 - |x| := by linarith
  calc |Real.log (1 + x) - x|
      ≤ x ^ 2 / (1 - |x|) := h1 hx1
    _ ≤ (1 / 100) / (9 / 10) := div_le_div₀ (by norm_num) hsq (by norm_num) hden
    _ = 1 / 90 := by norm_num

/-- ECON Result (2.4 percentage differences and logarithms).
For `a > 0` and `b > 0` with percentage difference `p = 100 * (a - b) / b`,
`100 * (Real.log a - Real.log b) ≤ p`, and if `|p| ≤ 10`, then
`p - 100 * (Real.log a - Real.log b) ≤ 10 / 9`. -/
theorem result_2_4_percentage_differences_logarithms {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let p := 100 * (a - b) / b
    100 * (Real.log a - Real.log b) ≤ p ∧
      (|p| ≤ 10 → p - 100 * (Real.log a - Real.log b) ≤ 10 / 9) := by
  intro p
  set x : ℝ := (a - b) / b
  have hp_eq : p = 100 * x := by dsimp [p, x]; ring
  have h1x : 1 + x = a / b := by
    dsimp [x]
    field_simp [hb.ne']
    ring
  have hx_gt : -1 < x := by
    have : 0 < 1 + x := by rw [h1x]; exact div_pos ha hb
    linarith
  have hlog_eq : Real.log a - Real.log b = Real.log (1 + x) := by
    rw [h1x, Real.log_div ha.ne' hb.ne']
  obtain ⟨_, hle, h10⟩ := result_2_4_logarithmic_approximation x
  refine ⟨?_, fun hp10 => ?_⟩
  · rw [hlog_eq, hp_eq]
    linarith [hle hx_gt]
  · have hx10 : |x| ≤ 1 / 10 := by
      rw [hp_eq, abs_mul, show |(100 : ℝ)| = 100 from by norm_num] at hp10
      linarith
    have habs := h10 hx10
    rw [hlog_eq, hp_eq]
    have hdiff : x - Real.log (1 + x) ≤ |Real.log (1 + x) - x| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    linarith

/-- ECON Result (2.4 geometric mean comparison).
For positive random variables `X₁, X₂` (`∀ᵐ ω ∂μ, 0 < Xⱼ ω`) with integrable logs and geometric
means `θⱼ = Real.exp (∫ ω, Real.log (Xⱼ ω) ∂μ)`, the log geometric-mean difference equals the
expected log difference `∫ Real.log ∘ X₂ - ∫ Real.log ∘ X₁` (`= ∫ (Real.log ∘ X₂ - Real.log ∘ X₁)`),
and the exact relative difference satisfies
`(θ₂ - θ₁) / θ₁ = Real.exp (∫ Real.log ∘ X₂ - ∫ Real.log ∘ X₁) - 1`. -/
theorem result_2_4_geometric_mean_comparison
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X₁ X₂ : Ω → ℝ}
    (_hX₁_pos : ∀ᵐ ω ∂μ, 0 < X₁ ω) (_hX₂_pos : ∀ᵐ ω ∂μ, 0 < X₂ ω)
    (hX₁_int : Integrable (fun ω => Real.log (X₁ ω)) μ)
    (hX₂_int : Integrable (fun ω => Real.log (X₂ ω)) μ) :
    let θ₁ := Real.exp (∫ ω, Real.log (X₁ ω) ∂μ)
    let θ₂ := Real.exp (∫ ω, Real.log (X₂ ω) ∂μ)
    Real.log θ₂ - Real.log θ₁ =
        (∫ ω, Real.log (X₂ ω) ∂μ) - (∫ ω, Real.log (X₁ ω) ∂μ) ∧
      Real.log θ₂ - Real.log θ₁ =
        ∫ ω, (Real.log (X₂ ω) - Real.log (X₁ ω)) ∂μ ∧
      (θ₂ - θ₁) / θ₁ =
        Real.exp ((∫ ω, Real.log (X₂ ω) ∂μ) - (∫ ω, Real.log (X₁ ω) ∂μ)) - 1 := by
  intro θ₁ θ₂
  have hlog : Real.log θ₂ - Real.log θ₁ =
      (∫ ω, Real.log (X₂ ω) ∂μ) - (∫ ω, Real.log (X₁ ω) ∂μ) := by
    simp [θ₁, θ₂, Real.log_exp]
  refine ⟨hlog, ?_, ?_⟩
  · rw [hlog, integral_sub hX₂_int hX₁_int]
  · dsimp [θ₁, θ₂]
    rw [sub_div, div_self (Real.exp_ne_zero _), ← Real.exp_sub]

/-! ### Sections 2.7-2.10: Iterated Expectations, Conditioning Theorem, and CEF Error -/

/-- ECON Theorem 2.1.
Simple Law of Iterated Expectations: if `X` is measurable and `Y` is integrable, then
`∫ ω, μ[Y | σ(X)] ω ∂μ = ∫ ω, Y ω ∂μ`. -/
theorem theorem_2_1
    {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → β} (hX : Measurable X) {Y : Ω → ℝ} (_hY : Integrable Y μ) :
    (∫ ω, μ[Y | MeasurableSpace.comap X inferInstance] ω ∂μ) = ∫ ω, Y ω ∂μ :=
  integral_condExp hX.comap_le

/-- ECON Theorem 2.2.
Law of Iterated Expectations: for integrable `Y` and measurable `X₁, X₂`,
`μ[μ[Y | σ(X₁, X₂)] | σ(X₁)] =ᵐ[μ] μ[Y | σ(X₁)]`. -/
theorem theorem_2_2
    {Ω β₁ β₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace β₁] [MeasurableSpace β₂]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X₁ : Ω → β₁} {X₂ : Ω → β₂} {Y : Ω → ℝ}
    (_hY : Integrable Y μ) (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) :
    μ[μ[Y | MeasurableSpace.comap (fun ω => (X₁ ω, X₂ ω)) inferInstance] |
        MeasurableSpace.comap X₁ inferInstance] =ᵐ[μ]
      μ[Y | MeasurableSpace.comap X₁ inferInstance] := by
  have hle₁₂ : MeasurableSpace.comap X₁ inferInstance ≤
      MeasurableSpace.comap (fun ω => (X₁ ω, X₂ ω)) inferInstance := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨s ×ˢ Set.univ, hs.prod MeasurableSet.univ, by ext ω; simp⟩
  exact condExp_condExp_of_le hle₁₂ (hX₁.prodMk hX₂).comap_le

/-- ECON Theorem 2.3.
Conditioning Theorem: if `X` and `g` are measurable, `Y` is integrable, and `(g ∘ X) * Y` is
integrable, then `(2.7)` `μ[(g ∘ X) * Y | σ(X)] =ᵐ[μ] (g ∘ X) * μ[Y | σ(X)]` and `(2.8)`
`∫ ω, g (X ω) * Y ω ∂μ = ∫ ω, g (X ω) * μ[Y | σ(X)] ω ∂μ`. -/
theorem theorem_2_3
    {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → β} (hX : Measurable X) {g : β → ℝ} (hg : Measurable g)
    {Y : Ω → ℝ} (hY : Integrable Y μ)
    (hgXY : Integrable (fun ω => g (X ω) * Y ω) μ) :
    (μ[fun ω => g (X ω) * Y ω | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
        fun ω => g (X ω) * μ[Y | MeasurableSpace.comap X inferInstance] ω) ∧
      ((∫ ω, g (X ω) * Y ω ∂μ) =
        ∫ ω, g (X ω) * μ[Y | MeasurableSpace.comap X inferInstance] ω ∂μ) := by
  have hsm : StronglyMeasurable[MeasurableSpace.comap X inferInstance] (fun ω => g (X ω)) :=
    hg.stronglyMeasurable.comp_measurable (Measurable.of_comap_le le_rfl)
  have hpull : μ[fun ω => g (X ω) * Y ω | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
      fun ω => g (X ω) * μ[Y | MeasurableSpace.comap X inferInstance] ω :=
    condExp_mul_of_stronglyMeasurable_left hsm hgXY hY
  refine ⟨hpull, ?_⟩
  rw [← integral_condExp hX.comap_le (f := fun ω => g (X ω) * Y ω)]
  exact integral_congr_ae hpull

/-- ECON Theorem 2.4.
Properties of the CEF error `e = Y - μ[Y | σ(X)]` under `Integrable Y μ`:
(1) `μ[e | σ(X)] =ᵐ[μ] 0`,
(2) `∫ ω, e ω ∂μ = 0`,
(3) for `1 ≤ r`, `MemLp Y r μ → MemLp e r μ`, and
(4) for measurable `h` with `Integrable ((h ∘ X) * e) μ`, `∫ ω, h (X ω) * e ω ∂μ = 0`. -/
theorem theorem_2_4
    {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → β} (hX : Measurable X) {Y : Ω → ℝ} (hY : Integrable Y μ) :
    let e : Ω → ℝ := fun ω => Y ω - μ[Y | MeasurableSpace.comap X inferInstance] ω
    (μ[e | MeasurableSpace.comap X inferInstance] =ᵐ[μ] 0) ∧
      ((∫ ω, e ω ∂μ) = 0) ∧
      (∀ r : ℝ≥0∞, 1 ≤ r → MemLp Y r μ → MemLp e r μ) ∧
      (∀ h : β → ℝ, Measurable h → Integrable (fun ω => h (X ω) * e ω) μ →
        (∫ ω, h (X ω) * e ω ∂μ) = 0) := by
  intro e
  have hm_int : Integrable (μ[Y | MeasurableSpace.comap X inferInstance]) μ := integrable_condExp
  have he_int : Integrable e μ := hY.sub hm_int
  have h1 : μ[e | MeasurableSpace.comap X inferInstance] =ᵐ[μ] 0 := by
    have hsub : μ[e | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
        μ[Y | MeasurableSpace.comap X inferInstance] -
          μ[μ[Y | MeasurableSpace.comap X inferInstance] |
            MeasurableSpace.comap X inferInstance] :=
      condExp_sub hY hm_int (MeasurableSpace.comap X inferInstance)
    have hidem : μ[μ[Y | MeasurableSpace.comap X inferInstance] |
        MeasurableSpace.comap X inferInstance] =
        μ[Y | MeasurableSpace.comap X inferInstance] :=
      condExp_of_stronglyMeasurable hX.comap_le stronglyMeasurable_condExp hm_int
    refine hsub.trans ?_
    rw [hidem]
    exact Eventually.of_forall fun _ => sub_self _
  have h2 : (∫ ω, e ω ∂μ) = 0 := by
    change (∫ ω, (Y ω - μ[Y | MeasurableSpace.comap X inferInstance] ω) ∂μ) = 0
    rw [integral_sub hY hm_int, integral_condExp hX.comap_le, sub_self]
  have h3 : ∀ r : ℝ≥0∞, 1 ≤ r → MemLp Y r μ → MemLp e r μ := by
    intro r hr hYr
    exact hYr.sub (MemLp.condExp (m := MeasurableSpace.comap X inferInstance) hr hYr)
  have h4 : ∀ h : β → ℝ, Measurable h → Integrable (fun ω => h (X ω) * e ω) μ →
      (∫ ω, h (X ω) * e ω ∂μ) = 0 := by
    intro h hh hhe
    rw [(theorem_2_3 hX hh he_int hhe).2]
    have hae : (fun ω => h (X ω) * μ[e | MeasurableSpace.comap X inferInstance] ω) =ᵐ[μ]
        fun _ => (0 : ℝ) :=
      h1.mono fun ω hω => by simp [hω]
    rw [integral_congr_ae hae]
    simp
  exact ⟨h1, h2, h3, h4⟩

/-- ECON Theorem 2.5.
If `Y` has a finite second moment (`MemLp Y 2 μ`), then the CEF error `Y - μ[Y | σ(X)]` has a
finite second moment (`MemLp (Y - μ[Y | σ(X)]) 2 μ`). -/
theorem theorem_2_5
    {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → β} (_hX : Measurable X) {Y : Ω → ℝ} (hY : MemLp Y 2 μ) :
    MemLp (Y - μ[Y | MeasurableSpace.comap X inferInstance]) 2 μ :=
  hY.sub (MemLp.condExp (m := MeasurableSpace.comap X inferInstance) one_le_two hY)

private lemma variance_cef_error_add_variance_condExp
    {Ω : Type*} {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀)
    {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hY : MemLp Y 2 μ) :
    Var[Y - μ[Y | m]; μ] + Var[μ[Y | m]; μ] = Var[Y; μ] := by
  have he_L2 : MemLp (Y - μ[Y | m]) 2 μ :=
    hY.sub (MemLp.condExp (m := m) one_le_two hY)
  have he_mean : (∫ ω, (Y - μ[Y | m]) ω ∂μ) = 0 := by
    change (∫ ω, (Y ω - μ[Y | m] ω) ∂μ) = 0
    rw [integral_sub (hY.integrable one_le_two) integrable_condExp,
      integral_condExp hm, sub_self]
  have hvar_eq : Var[Y - μ[Y | m]; μ] = ∫ ω, Var[Y; μ | m] ω ∂μ := by
    rw [variance_eq_integral he_L2.aemeasurable, he_mean]
    simp only [Pi.sub_apply, sub_zero]
    have hset := ProbabilityTheory.setIntegral_condVar (m := m) (m₀ := m₀) (hm := hm)
      he_L2.integrable_sq (@MeasurableSet.univ Ω m)
    simpa [setIntegral_univ] using hset.symm
  rw [hvar_eq]
  exact ProbabilityTheory.integral_condVar_add_variance_condExp hm hY

/-- ECON Theorem 2.6.
Sub-σ-algebra monotonicity of CEF error variance: for `m₁ ≤ m₂ ≤ m₀` and `MemLp Y 2 μ`,
`Var[Y - μ[Y | m₁]; μ] ≤ Var[Y; μ]` and `Var[Y - μ[Y | m₂]; μ] ≤ Var[Y - μ[Y | m₁]; μ]`. -/
theorem theorem_2_6_subalgebra
    {Ω : Type*} {m₁ m₂ m₀ : MeasurableSpace Ω} (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀)
    {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hY : MemLp Y 2 μ) :
    Var[Y - μ[Y | m₁]; μ] ≤ Var[Y; μ] ∧
      Var[Y - μ[Y | m₂]; μ] ≤ Var[Y - μ[Y | m₁]; μ] := by
  have hm₁ : m₁ ≤ m₀ := hm₁₂.trans hm₂
  have hd₁ := variance_cef_error_add_variance_condExp hm₁ hY
  have hd₂ := variance_cef_error_add_variance_condExp hm₂ hY
  have hZ_L2 : MemLp (μ[Y | m₂]) 2 μ := MemLp.condExp (m := m₂) one_le_two hY
  have hd₁₂ := variance_cef_error_add_variance_condExp hm₁ hZ_L2
  have htower : μ[μ[Y | m₂] | m₁] =ᵐ[μ] μ[Y | m₁] :=
    condExp_condExp_of_le hm₁₂ hm₂
  rw [variance_congr htower] at hd₁₂
  refine ⟨?_, ?_⟩
  · linarith [variance_nonneg (μ[Y | m₁]) μ]
  · linarith [variance_nonneg (μ[Y | m₂] - μ[μ[Y | m₂] | m₁]) μ]

/-- ECON Theorem 2.6.
Monotonicity of regression error variance across nested conditioning sets `σ(X₁) ≤ σ(X₁, X₂)`:
for `MemLp Y 2 μ` and measurable `X₁, X₂`,
`Var[Y - μ[Y | σ(X₁)]; μ] ≤ Var[Y; μ]` and
`Var[Y - μ[Y | σ(X₁, X₂)]; μ] ≤ Var[Y - μ[Y | σ(X₁)]; μ]`. -/
theorem theorem_2_6
    {Ω β₁ β₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace β₁] [MeasurableSpace β₂]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X₁ : Ω → β₁} {X₂ : Ω → β₂} {Y : Ω → ℝ}
    (hY : MemLp Y 2 μ) (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) :
    Var[Y - μ[Y | MeasurableSpace.comap X₁ inferInstance]; μ] ≤ Var[Y; μ] ∧
      Var[Y - μ[Y | MeasurableSpace.comap (fun ω => (X₁ ω, X₂ ω)) inferInstance]; μ] ≤
        Var[Y - μ[Y | MeasurableSpace.comap X₁ inferInstance]; μ] := by
  have hle₁₂ : MeasurableSpace.comap X₁ inferInstance ≤
      MeasurableSpace.comap (fun ω => (X₁ ω, X₂ ω)) inferInstance := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨s ×ˢ Set.univ, hs.prod MeasurableSet.univ, by ext ω; simp⟩
  exact theorem_2_6_subalgebra hle₁₂ (hX₁.prodMk hX₂).comap_le hY

/-! ### Section 2.11: Conditional Expectation as Best Predictor -/

/-- ECON Theorem 2.7.
Conditional Expectation as Best Predictor (`L²` `eLpNorm` formulation, remaining valid even when
`g ∘ X ∉ L²(μ)`): for `MemLp Y 2 μ` and measurable `X` and `g`,
`eLpNorm (Y - μ[Y | σ(X)]) 2 μ ≤ eLpNorm (Y - g ∘ X) 2 μ`. -/
theorem theorem_2_7
    {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → β} (hX : Measurable X) {Y : Ω → ℝ} (hY : MemLp Y 2 μ)
    {g : β → ℝ} (hg : Measurable g) :
    eLpNorm (Y - μ[Y | MeasurableSpace.comap X inferInstance]) 2 μ ≤
      eLpNorm (Y - g ∘ X) 2 μ := by
  by_cases hYg : MemLp (Y - g ∘ X) 2 μ
  · have hgX : MemLp (g ∘ X) 2 μ := by
      have hgX_eq : g ∘ X = Y - (Y - g ∘ X) := by ext ω; simp
      rw [hgX_eq]
      exact hY.sub hYg
    let e : Ω → ℝ := Y - μ[Y | MeasurableSpace.comap X inferInstance]
    let d : Ω → ℝ := μ[Y | MeasurableSpace.comap X inferInstance] - g ∘ X
    have he_L2 : MemLp e 2 μ :=
      hY.sub (MemLp.condExp (m := MeasurableSpace.comap X inferInstance) one_le_two hY)
    have hd_L2 : MemLp d 2 μ :=
      (MemLp.condExp (m := MeasurableSpace.comap X inferInstance) one_le_two hY).sub hgX
    have hd_sm : StronglyMeasurable[MeasurableSpace.comap X inferInstance] d :=
      stronglyMeasurable_condExp.sub
        (hg.stronglyMeasurable.comp_measurable (Measurable.of_comap_le le_rfl))
    have hde_int : Integrable (fun ω => d ω * e ω) μ := hd_L2.integrable_mul he_L2
    have hde_pull : μ[fun ω => d ω * e ω | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
        fun ω => d ω * μ[e | MeasurableSpace.comap X inferInstance] ω :=
      condExp_mul_of_stronglyMeasurable_left hd_sm hde_int (he_L2.integrable one_le_two)
    have he_ce0 : μ[e | MeasurableSpace.comap X inferInstance] =ᵐ[μ] 0 :=
      (theorem_2_4 hX (hY.integrable one_le_two)).1
    have hde_zero : (∫ ω, d ω * e ω ∂μ) = 0 := by
      rw [← integral_condExp hX.comap_le (f := fun ω => d ω * e ω)]
      have hae0 : μ[fun ω => d ω * e ω | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
          fun _ => (0 : ℝ) :=
        hde_pull.trans (he_ce0.mono fun ω hω => by simp [hω])
      rw [integral_congr_ae hae0]
      simp
    have he2_int : Integrable (fun ω => (e ω) ^ 2) μ := he_L2.integrable_sq
    have hd2_int : Integrable (fun ω => (d ω) ^ 2) μ := hd_L2.integrable_sq
    have h2de_int : Integrable (fun ω => 2 * (d ω * e ω)) μ := hde_int.const_mul 2
    have he2_2de_int : Integrable (fun ω => (e ω) ^ 2 + 2 * (d ω * e ω)) μ :=
      he2_int.add h2de_int
    have hpyth : (∫ ω, ((Y - g ∘ X) ω) ^ 2 ∂μ) =
        (∫ ω, (e ω) ^ 2 ∂μ) + ∫ ω, (d ω) ^ 2 ∂μ := by
      have hid : ∀ ω, ((Y - g ∘ X) ω) ^ 2 =
          ((e ω) ^ 2 + 2 * (d ω * e ω)) + (d ω) ^ 2 := by
        intro ω
        dsimp [e, d]
        ring
      simp_rw [hid]
      rw [integral_add he2_2de_int hd2_int,
        integral_add he2_int h2de_int, integral_const_mul, hde_zero]
      ring
    have hsq_le : (∫ ω, (e ω) ^ 2 ∂μ) ≤ ∫ ω, ((Y - g ∘ X) ω) ^ 2 ∂μ := by
      rw [hpyth]
      have hd_nn : 0 ≤ ∫ ω, (d ω) ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg (d ω)
      linarith
    rw [he_L2.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
      hYg.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (integral_nonneg fun _ => sq_nonneg _) hsq_le (by norm_num))
  · have htop : eLpNorm (Y - g ∘ X) 2 μ = ⊤ :=
      eq_top_iff.mpr (not_lt.mp (memLp_iff.not.mp hYg))
    rw [htop]
    exact le_top

/-- ECON Result (2.11 best constant predictor).
For `MemLp Y 2 μ` and any constant `c : ℝ`, `Var[Y; μ] ≤ ∫ ω, (Y ω - c) ^ 2 ∂μ`, with equality if
and only if `c = ∫ ω, Y ω ∂μ`. -/
theorem result_2_11_best_constant_predictor
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hY : MemLp Y 2 μ) (c : ℝ) :
    Var[Y; μ] ≤ (∫ ω, (Y ω - c) ^ 2 ∂μ) ∧
      ((∫ ω, (Y ω - c) ^ 2 ∂μ) = Var[Y; μ] ↔ c = ∫ ω, Y ω ∂μ) := by
  set m := ∫ ω, Y ω ∂μ
  have hYc : MemLp (fun ω => Y ω - m) 2 μ := hY.sub (memLp_const m)
  have hY_int : Integrable Y μ := hY.integrable one_le_two
  have hm_int : Integrable (fun ω => Y ω - m) μ := hY_int.sub (integrable_const m)
  have hYc2_int : Integrable (fun ω => (Y ω - m) ^ 2) μ := hYc.integrable_sq
  have hlin_int : Integrable (fun ω => 2 * (m - c) * (Y ω - m)) μ :=
    hm_int.const_mul (2 * (m - c))
  have hYc2_lin_int : Integrable (fun ω => (Y ω - m) ^ 2 + 2 * (m - c) * (Y ω - m)) μ :=
    hYc2_int.add hlin_int
  have hdecomp : (∫ ω, (Y ω - c) ^ 2 ∂μ) = Var[Y; μ] + (m - c) ^ 2 := by
    have hid : ∀ ω, (Y ω - c) ^ 2 =
        ((Y ω - m) ^ 2 + 2 * (m - c) * (Y ω - m)) + (m - c) ^ 2 := fun _ => by ring
    simp_rw [hid]
    rw [integral_add hYc2_lin_int (integrable_const ((m - c) ^ 2)),
      integral_add hYc2_int hlin_int,
      integral_const_mul, integral_sub hY_int (integrable_const m),
      integral_const, integral_const, probReal_univ, smul_eq_mul, one_mul,
      ← variance_eq_integral hY.aemeasurable]
    ring
  rw [hdecomp]
  refine ⟨by linarith [sq_nonneg (m - c)], ?_⟩
  constructor
  · intro heq
    have hsq0 : (m - c) ^ 2 = 0 := by linarith
    linarith [sq_eq_zero_iff.mp hsq0]
  · intro hc
    rw [hc, sub_self, zero_pow two_ne_zero, add_zero]

/-! ### Section 2.12: Conditional Variance and Rescaled Error -/

/-- ECON Theorem 2.8.
Law of Total Variance: for `MemLp Y 2 μ` and measurable `X`,
`μ[Var[Y; μ | σ(X)]] + Var[μ[Y | σ(X)]; μ] = Var[Y; μ]`. -/
theorem theorem_2_8
    {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → β} (hX : Measurable X) {Y : Ω → ℝ} (hY : MemLp Y 2 μ) :
    μ[Var[Y; μ | MeasurableSpace.comap X inferInstance]] +
      Var[μ[Y | MeasurableSpace.comap X inferInstance]; μ] = Var[Y; μ] :=
  ProbabilityTheory.integral_condVar_add_variance_condExp hX.comap_le hY

/-- ECON Result (2.12 average conditional error variance).
For `MemLp Y 2 μ` and measurable `X`, the unconditional error second moment equals the expected
conditional variance: `∫ ω, (Y ω - μ[Y | σ(X)] ω) ^ 2 ∂μ = ∫ ω, Var[Y; μ | σ(X)] ω ∂μ`. -/
theorem result_2_12_average_conditional_error_variance
    {Ω β : Type*} [m₀ : MeasurableSpace Ω] [MeasurableSpace β]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → β} (hX : Measurable X) {Y : Ω → ℝ} (hY : MemLp Y 2 μ) :
    (∫ ω, (Y ω - μ[Y | MeasurableSpace.comap X inferInstance] ω) ^ 2 ∂μ) =
      ∫ ω, Var[Y; μ | MeasurableSpace.comap X inferInstance] ω ∂μ := by
  have he_L2 : MemLp (Y - μ[Y | MeasurableSpace.comap X inferInstance]) 2 μ :=
    hY.sub (MemLp.condExp (m := MeasurableSpace.comap X inferInstance) one_le_two hY)
  have h := ProbabilityTheory.setIntegral_condVar
    (m := MeasurableSpace.comap X inferInstance) (m₀ := m₀) (hm := hX.comap_le)
    he_L2.integrable_sq (@MeasurableSet.univ Ω (MeasurableSpace.comap X inferInstance))
  simpa [setIntegral_univ] using h.symm

/-- ECON Result (2.12 moments of the rescaled error).
Under `MemLp Y 2 μ` and `hpos : ∀ᵐ ω ∂μ, 0 < Var[Y; μ | σ(X)] ω`, the rescaled CEF error
`u = (Y - μ[Y | σ(X)]) / √(Var[Y; μ | σ(X)])` satisfies `μ[u | σ(X)] =ᵐ[μ] 0` and
`μ[u ^ 2 | σ(X)] =ᵐ[μ] 1`. -/
theorem result_2_12_moments_rescaled_error
    {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → β} (hX : Measurable X) {Y : Ω → ℝ} (hY : MemLp Y 2 μ)
    (hpos : ∀ᵐ ω ∂μ, 0 < Var[Y; μ | MeasurableSpace.comap X inferInstance] ω) :
    let u : Ω → ℝ := fun ω =>
      (Y ω - μ[Y | MeasurableSpace.comap X inferInstance] ω) /
        Real.sqrt (Var[Y; μ | MeasurableSpace.comap X inferInstance] ω)
    (μ[u | MeasurableSpace.comap X inferInstance] =ᵐ[μ] 0) ∧
      (μ[fun ω => (u ω) ^ 2 | MeasurableSpace.comap X inferInstance] =ᵐ[μ] 1) := by
  intro u
  let e : Ω → ℝ := fun ω => Y ω - μ[Y | MeasurableSpace.comap X inferInstance] ω
  let v : Ω → ℝ := Var[Y; μ | MeasurableSpace.comap X inferInstance]
  have he_L2 : MemLp e 2 μ :=
    hY.sub (MemLp.condExp (m := MeasurableSpace.comap X inferInstance) one_le_two hY)
  have he_int : Integrable e μ := he_L2.integrable one_le_two
  have he2_int : Integrable (fun ω => (e ω) ^ 2) μ := he_L2.integrable_sq
  have hv_meas_sub : Measurable[MeasurableSpace.comap X inferInstance] v :=
    stronglyMeasurable_condExp.measurable
  have hv_meas : Measurable v := hv_meas_sub.mono hX.comap_le le_rfl
  have hv_eq_ce : v = μ[fun ω => (e ω) ^ 2 | MeasurableSpace.comap X inferInstance] := rfl
  let w : ℕ → Ω → ℝ := fun n ω => (max (v ω) 0 + ((n : ℝ) + 1)⁻¹)⁻¹
  have hw_sm : ∀ n, StronglyMeasurable[MeasurableSpace.comap X inferInstance] (w n) := fun n =>
    (((hv_meas_sub.max measurable_const).add measurable_const).inv).stronglyMeasurable
  have hw_meas : ∀ n, Measurable (w n) := fun n =>
    (hw_sm n).measurable.mono hX.comap_le le_rfl
  have hw_bdd : ∀ n ω, 0 ≤ w n ω ∧ w n ω ≤ (n : ℝ) + 1 := by
    intro n ω
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hden_ge : ((n : ℝ) + 1)⁻¹ ≤ max (v ω) 0 + ((n : ℝ) + 1)⁻¹ :=
      le_add_of_nonneg_left (le_max_right _ _)
    refine ⟨inv_nonneg.mpr (lt_of_lt_of_le (inv_pos.mpr hn1) hden_ge).le, ?_⟩
    simpa using inv_anti₀ (inv_pos.mpr hn1) hden_ge
  have hwe2_int : ∀ n, Integrable (fun ω => w n ω * (e ω) ^ 2) μ := by
    intro n
    refine (he2_int.const_mul ((n : ℝ) + 1)).mono'
      ((hw_meas n).aestronglyMeasurable.mul he2_int.aestronglyMeasurable)
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hw_bdd n ω).1 (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hw_bdd n ω).2 (sq_nonneg _)
  have hwe2_le1 : ∀ n, (∫⁻ ω, ENNReal.ofReal (w n ω * (e ω) ^ 2) ∂μ) ≤ 1 := by
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal (hwe2_int n)
      (Eventually.of_forall fun ω => mul_nonneg (hw_bdd n ω).1 (sq_nonneg _))]
    have hpull : μ[fun ω => w n ω * (e ω) ^ 2 | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
        fun ω => w n ω * v ω := by
      rw [hv_eq_ce]
      exact condExp_mul_of_stronglyMeasurable_left (hw_sm n) (hwe2_int n) he2_int
    have hint_eq : (∫ ω, w n ω * (e ω) ^ 2 ∂μ) = ∫ ω, w n ω * v ω ∂μ := by
      rw [← integral_condExp hX.comap_le (f := fun ω => w n ω * (e ω) ^ 2)]
      exact integral_congr_ae hpull
    rw [hint_eq]
    have hwv_int : Integrable (fun ω => w n ω * v ω) μ :=
      integrable_condExp.congr hpull
    have hle1_int : (∫ ω, w n ω * v ω ∂μ) ≤ 1 := by
      calc (∫ ω, w n ω * v ω ∂μ)
          ≤ ∫ _ω, (1 : ℝ) ∂μ := by
            refine integral_mono_ae hwv_int (integrable_const 1) ?_
            filter_upwards [hpos] with ω hω
            dsimp [w]
            rw [max_eq_left hω.le, inv_mul_eq_div]
            exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (by positivity))
        _ = 1 := by simp
    simpa using ENNReal.ofReal_le_ofReal hle1_int
  have hu_mul_eq : u = fun ω => (Real.sqrt (v ω))⁻¹ * e ω := by
    ext ω; dsimp [u, e, v]; rw [div_eq_inv_mul]
  have hu_aem : AEStronglyMeasurable u μ := by
    rw [hu_mul_eq]
    exact hv_meas.sqrt.inv.aestronglyMeasurable.mul he_int.aestronglyMeasurable
  have hu2_lim : ∀ᵐ ω ∂μ,
      ENNReal.ofReal ((u ω) ^ 2) =
        Filter.liminf (fun n : ℕ => ENNReal.ofReal (w n ω * (e ω) ^ 2)) atTop := by
    filter_upwards [hpos] with ω hω
    have hinv_tend : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hw_tend : Tendsto (fun n : ℕ => w n ω) atTop (𝓝 ((v ω)⁻¹)) := by
      have hsum : Tendsto (fun n : ℕ => max (v ω) 0 + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (v ω + 0)) := by
        rw [max_eq_left hω.le]
        exact tendsto_const_nhds.add hinv_tend
      rw [add_zero] at hsum
      exact hsum.inv₀ hω.ne'
    have hprod_tend : Tendsto (fun n : ℕ => ENNReal.ofReal (w n ω * (e ω) ^ 2)) atTop
        (𝓝 (ENNReal.ofReal ((v ω)⁻¹ * (e ω) ^ 2))) :=
      ENNReal.continuous_ofReal.tendsto _ |>.comp (hw_tend.mul_const _)
    have hu2_eq : (u ω) ^ 2 = (v ω)⁻¹ * (e ω) ^ 2 := by
      dsimp [u, e, v]
      rw [div_pow, Real.sq_sqrt hω.le, div_eq_inv_mul]
    rw [hu2_eq, hprod_tend.liminf_eq]
  have hu2_lint_lt_top : (∫⁻ ω, ‖(u ω) ^ 2‖ₑ ∂μ) < ⊤ := by
    have hnorm_eq : ∀ ω, ‖(u ω) ^ 2‖ₑ = ENNReal.ofReal ((u ω) ^ 2) := fun ω => by
      rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
    simp_rw [hnorm_eq]
    have hmeas_seq : ∀ n, AEMeasurable (fun ω => ENNReal.ofReal (w n ω * (e ω) ^ 2)) μ :=
      fun n => (hwe2_int n).aemeasurable.ennreal_ofReal
    calc (∫⁻ ω, ENNReal.ofReal ((u ω) ^ 2) ∂μ)
        = ∫⁻ ω, Filter.liminf (fun n : ℕ => ENNReal.ofReal (w n ω * (e ω) ^ 2)) atTop ∂μ :=
          lintegral_congr_ae hu2_lim
      _ ≤ Filter.liminf (fun n : ℕ => ∫⁻ ω, ENNReal.ofReal (w n ω * (e ω) ^ 2) ∂μ) atTop :=
          lintegral_liminf_le' hmeas_seq
      _ ≤ 1 := (liminf_le_liminf (Eventually.of_forall hwe2_le1)).trans (by simp)
      _ < ⊤ := ENNReal.one_lt_top
  have hu2_int : Integrable (fun ω => (u ω) ^ 2) μ :=
    ⟨hu_aem.pow 2, hu2_lint_lt_top⟩
  have hu_L2 : MemLp u 2 μ := (memLp_two_iff_integrable_sq hu_aem).mpr hu2_int
  have hu_int : Integrable u μ := hu_L2.integrable one_le_two
  have hv_sqrt_inv_sm : StronglyMeasurable[MeasurableSpace.comap X inferInstance]
      (fun ω => (Real.sqrt (v ω))⁻¹) :=
    hv_meas_sub.sqrt.inv.stronglyMeasurable
  have hv_inv_sm : StronglyMeasurable[MeasurableSpace.comap X inferInstance]
      (fun ω => (v ω)⁻¹) :=
    hv_meas_sub.inv.stronglyMeasurable
  have h1 : μ[u | MeasurableSpace.comap X inferInstance] =ᵐ[μ] 0 := by
    have hmul_int : Integrable ((fun ω => (Real.sqrt (v ω))⁻¹) * e) μ := by
      have heq : ((fun ω => (Real.sqrt (v ω))⁻¹) * e) = u := by
        ext ω; exact (congrFun hu_mul_eq ω).symm
      rwa [heq]
    have hpull_u : μ[fun ω => (Real.sqrt (v ω))⁻¹ * e ω |
        MeasurableSpace.comap X inferInstance] =ᵐ[μ]
        fun ω => (Real.sqrt (v ω))⁻¹ * μ[e | MeasurableSpace.comap X inferInstance] ω :=
      condExp_mul_of_stronglyMeasurable_left hv_sqrt_inv_sm hmul_int he_int
    have he_ce0 : μ[e | MeasurableSpace.comap X inferInstance] =ᵐ[μ] 0 :=
      (theorem_2_4 hX (hY.integrable one_le_two)).1
    rw [hu_mul_eq]
    exact hpull_u.trans (he_ce0.mono fun ω hω => by simp [hω])
  have hu2_ae_eq : (fun ω => (u ω) ^ 2) =ᵐ[μ] fun ω => (v ω)⁻¹ * (e ω) ^ 2 := by
    filter_upwards [hpos] with ω hω
    dsimp [u, e, v]
    rw [div_pow, Real.sq_sqrt hω.le, div_eq_inv_mul]
  have h2 : μ[fun ω => (u ω) ^ 2 | MeasurableSpace.comap X inferInstance] =ᵐ[μ] 1 := by
    have hve2_int : Integrable (fun ω => (v ω)⁻¹ * (e ω) ^ 2) μ :=
      hu2_int.congr hu2_ae_eq
    have hpull_u2 : μ[fun ω => (v ω)⁻¹ * (e ω) ^ 2 |
        MeasurableSpace.comap X inferInstance] =ᵐ[μ]
        fun ω => (v ω)⁻¹ * v ω := by
      rw [hv_eq_ce]
      exact condExp_mul_of_stronglyMeasurable_left hv_inv_sm hve2_int he2_int
    exact (condExp_congr_ae hu2_ae_eq).trans
      (hpull_u2.trans (hpos.mono fun ω hω => inv_mul_cancel₀ hω.ne'))
  exact ⟨h1, h2⟩

/-- ECON Result (2.12 mean-variance representation).
Under `hpos : ∀ᵐ ω ∂μ, 0 < Var[Y; μ | σ(X)] ω`, with `u = (Y - μ[Y | σ(X)]) / √(Var[Y; μ | σ(X)])`,
`Y =ᵐ[μ] μ[Y | σ(X)] + √(Var[Y; μ | σ(X)]) * u`. -/
theorem result_2_12_mean_variance_representation
    {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {μ : Measure Ω}
    {X : Ω → β} {Y : Ω → ℝ}
    (hpos : ∀ᵐ ω ∂μ, 0 < Var[Y; μ | MeasurableSpace.comap X inferInstance] ω) :
    let u : Ω → ℝ := fun ω =>
      (Y ω - μ[Y | MeasurableSpace.comap X inferInstance] ω) /
        Real.sqrt (Var[Y; μ | MeasurableSpace.comap X inferInstance] ω)
    Y =ᵐ[μ] fun ω =>
      μ[Y | MeasurableSpace.comap X inferInstance] ω +
        Real.sqrt (Var[Y; μ | MeasurableSpace.comap X inferInstance] ω) * u ω := by
  intro u
  filter_upwards [hpos] with ω hω
  have hne : Real.sqrt (Var[Y; μ | MeasurableSpace.comap X inferInstance] ω) ≠ 0 :=
    (Real.sqrt_pos.mpr hω).ne'
  dsimp [u]
  field_simp [hne]
  ring

/-! ### Section 2.15: Regression Derivative of a Linear CEF -/

/-- ECON Result (2.15 regression derivative of a linear CEF).
For the linear conditional expectation function `m(x) = x ⬝ᵥ β` (`x, β : Fin k → ℝ`) and any
regressor coordinate `j : Fin k`, the partial derivative with respect to `x_j` at `x_j` is `β_j`,
and the binary discrete difference `m(update x j 1) - m(update x j 0)` also equals `β_j`. -/
theorem result_2_15_regression_derivative_linear_cef
    {k : ℕ} (β x : Fin k → ℝ) (j : Fin k) :
    let m : (Fin k → ℝ) → ℝ := fun z => z ⬝ᵥ β
    HasDerivAt (fun t : ℝ => m (Function.update x j t)) (β j) (x j) ∧
      m (Function.update x j 1) - m (Function.update x j 0) = β j := by
  intro m
  have hsplit : ∀ t : ℝ, m (Function.update x j t) =
      t * β j + ∑ i ∈ Finset.univ.erase j, x i * β i := by
    intro t
    dsimp [m, dotProduct]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  simp_rw [hsplit]
  refine ⟨?_, by ring⟩
  simpa using ((hasDerivAt_id (x j)).mul_const (β j)).add_const
    (∑ i ∈ Finset.univ.erase j, x i * β i)

/-! ### Result (2.4 logarithmic approximation) and Result (2.4 percentage differences and logarithms) -/

/-- ECON Result (2.4 logarithmic approximation).
Lower bound for `x ∈ (-1, 0]` and failure of the printed numerical claim: for `-1 < x ≤ 0`,
`x ^ 2 / 2 ≤ x - Real.log (1 + x)`. Hence at `x = -1/10` the error is at least `1/200`, and the
printed claim "within 0.001 for `|x| ≤ 0.1`" is false. -/
theorem result_2_4_logarithmic_approximation_lower_bound :
    (∀ x : ℝ, -1 < x → x ≤ 0 → x ^ 2 / 2 ≤ x - Real.log (1 + x)) ∧
      ¬ (∀ x : ℝ, |x| ≤ 1 / 10 → |Real.log (1 + x) - x| ≤ 1 / 1000) := by
  have hlow : ∀ x : ℝ, -1 < x → x ≤ 0 → x ^ 2 / 2 ≤ x - Real.log (1 + x) := by
    intro x hx1 hx0
    have hy0 : (0 : ℝ) ≤ -x := by linarith
    have hy : |(-x)| < 1 := by rw [abs_of_nonneg hy0]; linarith
    have hs := Real.hasSum_pow_div_log_of_abs_lt_one hy
    have hle := sum_le_hasSum (Finset.range 2)
      (fun i _ => div_nonneg (pow_nonneg hy0 _) (by positivity)) hs
    have key : -x + x ^ 2 / 2 ≤ -Real.log (1 - -x) := by
      refine le_trans (le_of_eq ?_) hle
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one]
      ring
    rw [show (1 : ℝ) - -x = 1 + x by ring] at key
    linarith
  refine ⟨hlow, fun h => ?_⟩
  have h1 : |Real.log (1 + (-1 / 10 : ℝ)) - (-1 / 10 : ℝ)| ≤ 1 / 1000 :=
    h (-1 / 10) (by rw [abs_le]; constructor <;> norm_num)
  have h2 : (-1 / 10 : ℝ) ^ 2 / 2 ≤ (-1 / 10 : ℝ) - Real.log (1 + (-1 / 10 : ℝ)) :=
    hlow (-1 / 10) (by norm_num) (by norm_num)
  have h3 : -(Real.log (1 + (-1 / 10 : ℝ)) - (-1 / 10 : ℝ)) ≤
      |Real.log (1 + (-1 / 10 : ℝ)) - (-1 / 10 : ℝ)| := neg_le_abs _
  have hx2 : (-1 / 10 : ℝ) ^ 2 / 2 = 1 / 200 := by norm_num
  linarith

/-- ECON Result (2.4 percentage differences and logarithms).
The printed claim "the approximation error is less than 0.1 percentage points for `|p| ≤ 10`" is
false: for `a = 9`, `b = 10` (so `p = -10`), `p - 100 * (Real.log a - Real.log b) ≥ 1/2`. -/
theorem result_2_4_percentage_differences_logarithms_printed_bound_false :
    let a : ℝ := 9
    let b : ℝ := 10
    let p := 100 * (a - b) / b
    |p| ≤ 10 ∧ 1 / 2 ≤ p - 100 * (Real.log a - Real.log b) := by
  intro a b p
  have hp : p = -10 := by show 100 * ((9 : ℝ) - 10) / 10 = -10; norm_num
  have hlog : Real.log a - Real.log b = Real.log (1 + (-1 / 10 : ℝ)) := by
    show Real.log 9 - Real.log 10 = _
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have h2 := result_2_4_logarithmic_approximation_lower_bound.1 (-1 / 10) (by norm_num) (by norm_num)
  have hx2 : (-1 / 10 : ℝ) ^ 2 / 2 = 1 / 200 := by norm_num
  refine ⟨by rw [hp]; norm_num, ?_⟩
  rw [hp, hlog]
  linarith

/-! ### Theorem 2.4 -/

/-- ECON Theorem 2.4.
Explicit norm bound behind part 3: for `1 ≤ r`,
`eLpNorm (Y - μ[Y | σ(X)]) r μ ≤ 2 * eLpNorm Y r μ`, i.e. `𝔼|e|^r ≤ 2^r 𝔼|Y|^r`. -/
theorem theorem_2_4_eLpNorm_le
    {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → β} {Y : Ω → ℝ} {r : ℝ≥0∞} (hr : 1 ≤ r) :
    eLpNorm (Y - μ[Y | MeasurableSpace.comap X inferInstance]) r μ ≤ 2 * eLpNorm Y r μ :=
  calc eLpNorm (Y - μ[Y | MeasurableSpace.comap X inferInstance]) r μ
      ≤ eLpNorm Y r μ + eLpNorm (μ[Y | MeasurableSpace.comap X inferInstance]) r μ :=
        eLpNorm_sub_le hr
    _ ≤ eLpNorm Y r μ + eLpNorm Y r μ := by
        gcongr
        exact eLpNorm_condExp_le_eLpNorm Y hr
    _ = 2 * eLpNorm Y r μ := (two_mul _).symm

/-! ### Theorem 2.6 -/

/-- ECON Theorem 2.6.
Variance decomposition (2.62) for a sub-σ-algebra `m ≤ m₀`: for `MemLp Y 2 μ`,
`Var[Y - μ[Y | m]; μ] + Var[μ[Y | m]; μ] = Var[Y; μ]`. -/
theorem theorem_2_6_subalgebra_variance_decomp
    {Ω : Type*} {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀)
    {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hY : MemLp Y 2 μ) :
    Var[Y - μ[Y | m]; μ] + Var[μ[Y | m]; μ] = Var[Y; μ] :=
  variance_cef_error_add_variance_condExp hm hY

/-- ECON Theorem 2.6.
Equality cases for nested sub-σ-algebras `m₁ ≤ m₂ ≤ m₀` and `MemLp Y 2 μ`:
`Var[Y - μ[Y | m₁]; μ] = Var[Y; μ]` iff `μ[Y | m₁] =ᵐ[μ] 𝔼[Y]`, and
`Var[Y - μ[Y | m₂]; μ] = Var[Y - μ[Y | m₁]; μ]` iff `μ[Y | m₂] =ᵐ[μ] μ[Y | m₁]`. -/
theorem theorem_2_6_subalgebra_eq_iff
    {Ω : Type*} {m₁ m₂ m₀ : MeasurableSpace Ω} (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀)
    {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hY : MemLp Y 2 μ) :
    (Var[Y - μ[Y | m₁]; μ] = Var[Y; μ] ↔ μ[Y | m₁] =ᵐ[μ] fun _ => ∫ ω, Y ω ∂μ) ∧
      (Var[Y - μ[Y | m₂]; μ] = Var[Y - μ[Y | m₁]; μ] ↔ μ[Y | m₂] =ᵐ[μ] μ[Y | m₁]) := by
  have hm₁ : m₁ ≤ m₀ := hm₁₂.trans hm₂
  have hd₁ := theorem_2_6_subalgebra_variance_decomp hm₁ hY
  have hd₂ := theorem_2_6_subalgebra_variance_decomp hm₂ hY
  have hB_L2 : MemLp (μ[Y | m₂]) 2 μ := MemLp.condExp (m := m₂) one_le_two hY
  have hA_L2 : MemLp (μ[Y | m₁]) 2 μ := MemLp.condExp (m := m₁) one_le_two hY
  have hd₁₂ := theorem_2_6_subalgebra_variance_decomp hm₁ hB_L2
  have htower : μ[μ[Y | m₂] | m₁] =ᵐ[μ] μ[Y | m₁] := condExp_condExp_of_le hm₁₂ hm₂
  rw [variance_congr htower] at hd₁₂
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have hvar0 : Var[μ[Y | m₁]; μ] = 0 := by linarith
    have hAint : (∫ ω, μ[Y | m₁] ω ∂μ) = ∫ ω, Y ω ∂μ := integral_condExp hm₁
    filter_upwards [ae_eq_integral_of_variance_eq_zero hA_L2 hvar0] with ω hω
    rw [hω, hAint]
  · have hc : (Y - μ[Y | m₁]) =ᵐ[μ] fun ω => Y ω - ∫ ω', Y ω' ∂μ := by
      filter_upwards [h] with ω hω
      simp [hω]
    rw [variance_congr hc, variance_sub_const hY.aestronglyMeasurable]
  · have hvarD : Var[μ[Y | m₂] - μ[μ[Y | m₂] | m₁]; μ] = 0 := by linarith
    have hD_L2 : MemLp (μ[Y | m₂] - μ[μ[Y | m₂] | m₁]) 2 μ :=
      hB_L2.sub (MemLp.condExp (m := m₁) one_le_two hB_L2)
    have hDint : (∫ ω, (μ[Y | m₂] - μ[μ[Y | m₂] | m₁]) ω ∂μ) = 0 := by
      change (∫ ω, (μ[Y | m₂] ω - μ[μ[Y | m₂] | m₁] ω) ∂μ) = 0
      rw [integral_sub integrable_condExp integrable_condExp, integral_condExp hm₁, sub_self]
    filter_upwards [ae_eq_integral_of_variance_eq_zero hD_L2 hvarD, htower] with ω hω ht
    rw [hDint, Pi.sub_apply] at hω
    rw [← ht]
    linarith
  · apply variance_congr
    filter_upwards [h] with ω hω
    simp [hω]

/-- ECON Theorem 2.6.
Equality cases for `σ(X₁) ≤ σ(X₁, X₂)` and `MemLp Y 2 μ`:
`Var[Y - μ[Y | σ(X₁)]; μ] = Var[Y; μ]` iff `μ[Y | σ(X₁)] =ᵐ[μ] 𝔼[Y]`, and
`Var[Y - μ[Y | σ(X₁, X₂)]; μ] = Var[Y - μ[Y | σ(X₁)]; μ]` iff
`μ[Y | σ(X₁, X₂)] =ᵐ[μ] μ[Y | σ(X₁)]`. -/
theorem theorem_2_6_eq_iff
    {Ω β₁ β₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace β₁] [MeasurableSpace β₂]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X₁ : Ω → β₁} {X₂ : Ω → β₂} {Y : Ω → ℝ}
    (hY : MemLp Y 2 μ) (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) :
    (Var[Y - μ[Y | MeasurableSpace.comap X₁ inferInstance]; μ] = Var[Y; μ] ↔
        μ[Y | MeasurableSpace.comap X₁ inferInstance] =ᵐ[μ] fun _ => ∫ ω, Y ω ∂μ) ∧
      (Var[Y - μ[Y | MeasurableSpace.comap (fun ω => (X₁ ω, X₂ ω)) inferInstance]; μ] =
          Var[Y - μ[Y | MeasurableSpace.comap X₁ inferInstance]; μ] ↔
        μ[Y | MeasurableSpace.comap (fun ω => (X₁ ω, X₂ ω)) inferInstance] =ᵐ[μ]
          μ[Y | MeasurableSpace.comap X₁ inferInstance]) := by
  have hle₁₂ : MeasurableSpace.comap X₁ inferInstance ≤
      MeasurableSpace.comap (fun ω => (X₁ ω, X₂ ω)) inferInstance := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨s ×ˢ Set.univ, hs.prod MeasurableSet.univ, by ext ω; simp⟩
  exact theorem_2_6_subalgebra_eq_iff hle₁₂ (hX₁.prodMk hX₂).comap_le hY

/-! ### Theorem 2.7 -/

/-- ECON Theorem 2.7.
Pythagorean decomposition in the printed proof, for `MemLp Y 2 μ` and `MemLp (g ∘ X) 2 μ`:
`∫ (Y - g ∘ X) ^ 2 = ∫ (Y - μ[Y | σ(X)]) ^ 2 + ∫ (μ[Y | σ(X)] - g ∘ X) ^ 2`. -/
theorem theorem_2_7_pythagoras
    {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → β} (hX : Measurable X) {Y : Ω → ℝ} (hY : MemLp Y 2 μ)
    {g : β → ℝ} (hg : Measurable g) (hgX : MemLp (g ∘ X) 2 μ) :
    (∫ ω, ((Y - g ∘ X) ω) ^ 2 ∂μ) =
      (∫ ω, ((Y - μ[Y | MeasurableSpace.comap X inferInstance]) ω) ^ 2 ∂μ) +
        ∫ ω, ((μ[Y | MeasurableSpace.comap X inferInstance] - g ∘ X) ω) ^ 2 ∂μ := by
  let e : Ω → ℝ := Y - μ[Y | MeasurableSpace.comap X inferInstance]
  let d : Ω → ℝ := μ[Y | MeasurableSpace.comap X inferInstance] - g ∘ X
  have he_L2 : MemLp e 2 μ :=
    hY.sub (MemLp.condExp (m := MeasurableSpace.comap X inferInstance) one_le_two hY)
  have hd_L2 : MemLp d 2 μ :=
    (MemLp.condExp (m := MeasurableSpace.comap X inferInstance) one_le_two hY).sub hgX
  have hd_sm : StronglyMeasurable[MeasurableSpace.comap X inferInstance] d :=
    stronglyMeasurable_condExp.sub
      (hg.stronglyMeasurable.comp_measurable (Measurable.of_comap_le le_rfl))
  have hde_int : Integrable (fun ω => d ω * e ω) μ := hd_L2.integrable_mul he_L2
  have hde_pull : μ[fun ω => d ω * e ω | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
      fun ω => d ω * μ[e | MeasurableSpace.comap X inferInstance] ω :=
    condExp_mul_of_stronglyMeasurable_left hd_sm hde_int (he_L2.integrable one_le_two)
  have he_ce0 : μ[e | MeasurableSpace.comap X inferInstance] =ᵐ[μ] 0 :=
    (theorem_2_4 hX (hY.integrable one_le_two)).1
  have hde_zero : (∫ ω, d ω * e ω ∂μ) = 0 := by
    rw [← integral_condExp hX.comap_le (f := fun ω => d ω * e ω)]
    have hae0 : μ[fun ω => d ω * e ω | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
        fun _ => (0 : ℝ) :=
      hde_pull.trans (he_ce0.mono fun ω hω => by simp [hω])
    rw [integral_congr_ae hae0]
    simp
  have he2_int : Integrable (fun ω => (e ω) ^ 2) μ := he_L2.integrable_sq
  have hd2_int : Integrable (fun ω => (d ω) ^ 2) μ := hd_L2.integrable_sq
  have h2de_int : Integrable (fun ω => 2 * (d ω * e ω)) μ := hde_int.const_mul 2
  have he2_2de_int : Integrable (fun ω => (e ω) ^ 2 + 2 * (d ω * e ω)) μ :=
    he2_int.add h2de_int
  have hpyth : (∫ ω, ((Y - g ∘ X) ω) ^ 2 ∂μ) =
      (∫ ω, (e ω) ^ 2 ∂μ) + ∫ ω, (d ω) ^ 2 ∂μ := by
    have hid : ∀ ω, ((Y - g ∘ X) ω) ^ 2 =
        ((e ω) ^ 2 + 2 * (d ω * e ω)) + (d ω) ^ 2 := by
      intro ω
      dsimp [e, d]
      ring
    simp_rw [hid]
    rw [integral_add he2_2de_int hd2_int,
      integral_add he2_int h2de_int, integral_const_mul, hde_zero]
    ring
  exact hpyth

/-- ECON Theorem 2.7.
Uniqueness of the best predictor: for `MemLp Y 2 μ` and measurable `X` and `g`,
`eLpNorm (Y - g ∘ X) 2 μ = eLpNorm (Y - μ[Y | σ(X)]) 2 μ` iff `g ∘ X =ᵐ[μ] μ[Y | σ(X)]`. -/
theorem theorem_2_7_eq_iff
    {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → β} (hX : Measurable X) {Y : Ω → ℝ} (hY : MemLp Y 2 μ)
    {g : β → ℝ} (hg : Measurable g) :
    eLpNorm (Y - g ∘ X) 2 μ = eLpNorm (Y - μ[Y | MeasurableSpace.comap X inferInstance]) 2 μ ↔
      g ∘ X =ᵐ[μ] μ[Y | MeasurableSpace.comap X inferInstance] := by
  have hm_L2 : MemLp (μ[Y | MeasurableSpace.comap X inferInstance]) 2 μ :=
    MemLp.condExp (m := MeasurableSpace.comap X inferInstance) one_le_two hY
  have he_L2 : MemLp (Y - μ[Y | MeasurableSpace.comap X inferInstance]) 2 μ := hY.sub hm_L2
  constructor
  · intro heq
    have hYg : MemLp (Y - g ∘ X) 2 μ := by
      rw [memLp_iff, heq]
      exact he_L2.eLpNorm_lt_top
    have hgX : MemLp (g ∘ X) 2 μ := by
      have hgX_eq : g ∘ X = Y - (Y - g ∘ X) := by ext ω; simp
      rw [hgX_eq]
      exact hY.sub hYg
    have hpyth := theorem_2_7_pythagoras hX hY hg hgX
    have hA : 0 ≤ ∫ ω, ((Y - g ∘ X) ω) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have hB : 0 ≤ ∫ ω, ((Y - μ[Y | MeasurableSpace.comap X inferInstance]) ω) ^ 2 ∂μ :=
      integral_nonneg fun _ => sq_nonneg _
    have hint : (∫ ω, ((Y - g ∘ X) ω) ^ 2 ∂μ) =
        ∫ ω, ((Y - μ[Y | MeasurableSpace.comap X inferInstance]) ω) ^ 2 ∂μ := by
      rw [hYg.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
        he_L2.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top] at heq
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at heq
      have h1 := (ENNReal.ofReal_eq_ofReal_iff (Real.rpow_nonneg hA _)
        (Real.rpow_nonneg hB _)).mp heq
      exact (Real.rpow_left_inj hA hB (by norm_num)).mp h1
    have hd0 : (∫ ω, ((μ[Y | MeasurableSpace.comap X inferInstance] - g ∘ X) ω) ^ 2 ∂μ) = 0 := by
      linarith
    have hd_int : Integrable
        (fun ω => ((μ[Y | MeasurableSpace.comap X inferInstance] - g ∘ X) ω) ^ 2) μ :=
      (hm_L2.sub hgX).integrable_sq
    have hae := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hd_int).mp hd0
    filter_upwards [hae] with ω hω
    simp only [Pi.zero_apply, Pi.sub_apply, Function.comp_apply] at hω
    have h0 := (pow_eq_zero_iff two_ne_zero).mp hω
    simp only [Function.comp_apply]
    linarith
  · intro h
    refine eLpNorm_congr_ae ?_
    filter_upwards [h] with ω hω
    simp only [Pi.sub_apply]
    rw [hω]

/-! ### Result (2.12 average conditional error variance) and Result (2.12 moments of the rescaled error) -/

/-- ECON Result (2.12 average conditional error variance).
Under `𝔼[e²] < ∞` alone, without `𝔼[Y²] < ∞` (here `MemLp e 2 μ` already forces
`Integrable Y μ`): `∫ ω, (Y ω - μ[Y | σ(X)] ω) ^ 2 ∂μ = ∫ ω, Var[Y; μ | σ(X)] ω ∂μ`. -/
theorem result_2_12_average_conditional_error_variance_of_memLp_error
    {Ω β : Type*} [m₀ : MeasurableSpace Ω] [MeasurableSpace β]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → β} (hX : Measurable X) {Y : Ω → ℝ}
    (he : MemLp (Y - μ[Y | MeasurableSpace.comap X inferInstance]) 2 μ) :
    (∫ ω, (Y ω - μ[Y | MeasurableSpace.comap X inferInstance] ω) ^ 2 ∂μ) =
      ∫ ω, Var[Y; μ | MeasurableSpace.comap X inferInstance] ω ∂μ := by
  have h := ProbabilityTheory.setIntegral_condVar
    (m := MeasurableSpace.comap X inferInstance) (m₀ := m₀) (hm := hX.comap_le)
    he.integrable_sq (@MeasurableSet.univ Ω (MeasurableSpace.comap X inferInstance))
  simpa [setIntegral_univ] using h.symm

/-- ECON Result (2.12 moments of the rescaled error).
Under `𝔼|Y| < ∞`, `𝔼[e²] < ∞` and `σ²(X) > 0` a.s. alone (no `𝔼[Y²] < ∞`),
the rescaled error `u = (Y - μ[Y | σ(X)]) / √(Var[Y; μ | σ(X)])` satisfies
`μ[u | σ(X)] =ᵐ[μ] 0` and `μ[u ^ 2 | σ(X)] =ᵐ[μ] 1`. -/
theorem result_2_12_moments_rescaled_error_of_memLp_error
    {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → β} (hX : Measurable X) {Y : Ω → ℝ} (hY : Integrable Y μ)
    (he : MemLp (Y - μ[Y | MeasurableSpace.comap X inferInstance]) 2 μ)
    (hpos : ∀ᵐ ω ∂μ, 0 < Var[Y; μ | MeasurableSpace.comap X inferInstance] ω) :
    let u : Ω → ℝ := fun ω =>
      (Y ω - μ[Y | MeasurableSpace.comap X inferInstance] ω) /
        Real.sqrt (Var[Y; μ | MeasurableSpace.comap X inferInstance] ω)
    (μ[u | MeasurableSpace.comap X inferInstance] =ᵐ[μ] 0) ∧
      (μ[fun ω => (u ω) ^ 2 | MeasurableSpace.comap X inferInstance] =ᵐ[μ] 1) := by
  intro u
  have he0 : μ[Y - μ[Y | MeasurableSpace.comap X inferInstance] |
      MeasurableSpace.comap X inferInstance] =ᵐ[μ] 0 := (theorem_2_4 hX hY).1
  have hv : Var[Y - μ[Y | MeasurableSpace.comap X inferInstance]; μ |
      MeasurableSpace.comap X inferInstance] =ᵐ[μ]
      Var[Y; μ | MeasurableSpace.comap X inferInstance] := by
    simp only [condVar]
    refine condExp_congr_ae ?_
    filter_upwards [he0] with ω hω
    simp [hω]
  have hpos' : ∀ᵐ ω ∂μ, 0 < Var[Y - μ[Y | MeasurableSpace.comap X inferInstance]; μ |
      MeasurableSpace.comap X inferInstance] ω := by
    filter_upwards [hpos, hv] with ω h1 h2
    rw [h2]
    exact h1
  let u' : Ω → ℝ := fun ω =>
    ((Y - μ[Y | MeasurableSpace.comap X inferInstance]) ω -
        μ[Y - μ[Y | MeasurableSpace.comap X inferInstance] |
          MeasurableSpace.comap X inferInstance] ω) /
      Real.sqrt (Var[Y - μ[Y | MeasurableSpace.comap X inferInstance]; μ |
        MeasurableSpace.comap X inferInstance] ω)
  have H : (μ[u' | MeasurableSpace.comap X inferInstance] =ᵐ[μ] 0) ∧
      (μ[fun ω => (u' ω) ^ 2 | MeasurableSpace.comap X inferInstance] =ᵐ[μ] 1) :=
    result_2_12_moments_rescaled_error hX he hpos'
  have hu : u' =ᵐ[μ] u := by
    filter_upwards [he0, hv] with ω h1 h2
    show ((Y - μ[Y | MeasurableSpace.comap X inferInstance]) ω -
        μ[Y - μ[Y | MeasurableSpace.comap X inferInstance] |
          MeasurableSpace.comap X inferInstance] ω) /
        Real.sqrt (Var[Y - μ[Y | MeasurableSpace.comap X inferInstance]; μ |
          MeasurableSpace.comap X inferInstance] ω) =
      (Y ω - μ[Y | MeasurableSpace.comap X inferInstance] ω) /
        Real.sqrt (Var[Y; μ | MeasurableSpace.comap X inferInstance] ω)
    rw [h1, h2]
    simp
  have hu2 : (fun ω => (u' ω) ^ 2) =ᵐ[μ] fun ω => (u ω) ^ 2 :=
    hu.mono fun ω h => by simp only [h]
  exact ⟨(condExp_congr_ae hu).symm.trans H.1, (condExp_congr_ae hu2).symm.trans H.2⟩

/-- ECON Result (2.12 moments of the rescaled error).
Integrability and conditional variance of the rescaled error: under the hypotheses of
`result_2_12_moments_rescaled_error`, `u ∈ L²(μ)`, `𝔼[u ^ 2] = 1`, and
`Var[u; μ | σ(X)] =ᵐ[μ] 1` (the book's `var[u | X] = 1`). -/
theorem result_2_12_moments_rescaled_error_memLp
    {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → β} (hX : Measurable X) {Y : Ω → ℝ} (hY : MemLp Y 2 μ)
    (hpos : ∀ᵐ ω ∂μ, 0 < Var[Y; μ | MeasurableSpace.comap X inferInstance] ω) :
    let u : Ω → ℝ := fun ω =>
      (Y ω - μ[Y | MeasurableSpace.comap X inferInstance] ω) /
        Real.sqrt (Var[Y; μ | MeasurableSpace.comap X inferInstance] ω)
    MemLp u 2 μ ∧ (∫ ω, (u ω) ^ 2 ∂μ) = 1 ∧
      Var[u; μ | MeasurableSpace.comap X inferInstance] =ᵐ[μ] 1 := by
  intro u
  have H : (μ[u | MeasurableSpace.comap X inferInstance] =ᵐ[μ] 0) ∧
      (μ[fun ω => (u ω) ^ 2 | MeasurableSpace.comap X inferInstance] =ᵐ[μ] 1) :=
    result_2_12_moments_rescaled_error hX hY hpos
  obtain ⟨h1, h2⟩ := H
  have hu2_int : Integrable (fun ω => (u ω) ^ 2) μ := by
    by_contra hni
    rw [condExp_of_not_integrable hni] at h2
    obtain ⟨ω, hω⟩ := Filter.Eventually.exists (f := ae μ) h2
    simp at hω
  have hm : Measurable (μ[Y | MeasurableSpace.comap X inferInstance]) :=
    stronglyMeasurable_condExp.measurable.mono hX.comap_le le_rfl
  have hv : Measurable (Var[Y; μ | MeasurableSpace.comap X inferInstance]) :=
    stronglyMeasurable_condVar.measurable.mono hX.comap_le le_rfl
  have hu_meas : AEStronglyMeasurable u μ :=
    ((hY.aestronglyMeasurable.aemeasurable.sub hm.aemeasurable).div
      hv.sqrt.aemeasurable).aestronglyMeasurable
  refine ⟨(memLp_two_iff_integrable_sq hu_meas).mpr hu2_int, ?_, ?_⟩
  · rw [← integral_condExp hX.comap_le (f := fun ω => (u ω) ^ 2), integral_congr_ae h2]
    simp
  · have hsq : (u - μ[u | MeasurableSpace.comap X inferInstance]) ^ 2 =ᵐ[μ]
        fun ω => (u ω) ^ 2 := by
      filter_upwards [h1] with ω hω
      simp [hω]
    exact (condExp_congr_ae hsq).trans h2

/-! ### Result (2.12 mean-variance representation) -/

/-- ECON Result (2.12 mean-variance representation).
Without `σ²(X) > 0`: if `𝔼[e²] < ∞`, then `e = 0` a.s. on the `σ(X)`-measurable set
`{Var[Y; μ | σ(X)] ≤ 0}`, so with the junk value `u = e / 0 = 0` there,
`Y =ᵐ[μ] μ[Y | σ(X)] + √(Var[Y; μ | σ(X)]) * u` still holds. -/
theorem result_2_12_mean_variance_representation_of_memLp_error
    {Ω β : Type*} [m₀ : MeasurableSpace Ω] [MeasurableSpace β]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → β} (hX : Measurable X) {Y : Ω → ℝ}
    (he : MemLp (Y - μ[Y | MeasurableSpace.comap X inferInstance]) 2 μ) :
    let u : Ω → ℝ := fun ω =>
      (Y ω - μ[Y | MeasurableSpace.comap X inferInstance] ω) /
        Real.sqrt (Var[Y; μ | MeasurableSpace.comap X inferInstance] ω)
    Y =ᵐ[μ] fun ω =>
      μ[Y | MeasurableSpace.comap X inferInstance] ω +
        Real.sqrt (Var[Y; μ | MeasurableSpace.comap X inferInstance] ω) * u ω := by
  intro u
  have hS : MeasurableSet[MeasurableSpace.comap X inferInstance]
      {ω | Var[Y; μ | MeasurableSpace.comap X inferInstance] ω ≤ 0} :=
    measurableSet_le stronglyMeasurable_condVar.measurable measurable_const
  have hset := ProbabilityTheory.setIntegral_condVar
    (m := MeasurableSpace.comap X inferInstance) (m₀ := m₀) (hm := hX.comap_le)
    he.integrable_sq hS
  have hle : (∫ ω in {ω | Var[Y; μ | MeasurableSpace.comap X inferInstance] ω ≤ 0},
      Var[Y; μ | MeasurableSpace.comap X inferInstance] ω ∂μ) ≤ 0 :=
    setIntegral_nonpos (hX.comap_le _ hS) fun ω hω => hω
  have hnn : 0 ≤ ∫ ω in {ω | Var[Y; μ | MeasurableSpace.comap X inferInstance] ω ≤ 0},
      (Y ω - μ[Y | MeasurableSpace.comap X inferInstance] ω) ^ 2 ∂μ :=
    setIntegral_nonneg (hX.comap_le _ hS) fun ω _ => sq_nonneg _
  have hzero : (∫ ω in {ω | Var[Y; μ | MeasurableSpace.comap X inferInstance] ω ≤ 0},
      (Y ω - μ[Y | MeasurableSpace.comap X inferInstance] ω) ^ 2 ∂μ) = 0 := by
    linarith
  have hae := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _)
    he.integrable_sq.integrableOn).mp hzero
  filter_upwards [(ae_restrict_iff' (hX.comap_le _ hS)).mp hae] with ω hω
  by_cases hv : 0 < Var[Y; μ | MeasurableSpace.comap X inferInstance] ω
  · have hne : Real.sqrt (Var[Y; μ | MeasurableSpace.comap X inferInstance] ω) ≠ 0 :=
      (Real.sqrt_pos.mpr hv).ne'
    dsimp [u]
    field_simp [hne]
    ring
  · have hv0 : Var[Y; μ | MeasurableSpace.comap X inferInstance] ω ≤ 0 := not_lt.mp hv
    have h0 : ((Y - μ[Y | MeasurableSpace.comap X inferInstance]) ω) ^ 2 = 0 := hω hv0
    have h1 : Y ω - μ[Y | MeasurableSpace.comap X inferInstance] ω = 0 :=
      (pow_eq_zero_iff two_ne_zero).mp h0
    dsimp [u]
    rw [Real.sqrt_eq_zero'.mpr hv0, zero_mul, add_zero]
    linarith

end Hansen_METRICS.Ch02
