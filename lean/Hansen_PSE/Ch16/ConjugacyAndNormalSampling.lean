import Hansen_PSE.Ch16.DecisionAndNormalGamma
import StatLean.Bayesian.Conjugacy.Criterion
import StatLean.Bayesian.Conjugacy.BetaBernoulli
import StatLean.Bayesian.Conjugacy.NormalNormal

/-!
Chapter 16: Conjugacy Criterion, Beta-Bernoulli, and Normal Sampling Posteriors.

Formalizes:
- `result_16_7_sufficient_conditions_conjugacy` (`PSE Result (16.7 sufficient conditions for conjugacy)`)
- `result_16_8_beta_posterior_bernoulli_sampling` (`PSE Result (16.8 beta posterior for Bernoulli sampling)`)
- `result_16_9_normal_likelihood_mean_precision` (`PSE Result (16.9 normal likelihood in mean and precision)`)
- `result_16_9_mean_known_precision` (`PSE Result (16.9 mean with known precision)`)
- `result_16_9_precision_zero_mean` (`PSE Result (16.9 precision with zero mean)`)
- `result_16_9_joint_posterior_mean_precision` (`PSE Result (16.9 joint posterior of mean and precision)`)
- `result_16_9_marginal_posteriors_normal` (`PSE Result (16.9 marginal posteriors under normal sampling)`)
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Real StatLean.Bayesian
open scoped ENNReal NNReal Topology

namespace Hansen_PSE.Ch16

/-! ### Result 16.7: Sufficient Conditions for Conjugacy -/

/-- PSE Result (16.7 sufficient conditions for conjugacy). If a dominated likelihood `L(θ, x)`
lies in a family of prior densities `π_pdf α` up to a finite data-dependent multiplier `c₁(x)`
(`L(·, x) =ᵐ c₁(x) · π_pdf(α_lik(x))`), and the family `π_pdf` is multiplicatively closed up to a
finite multiplier `c₂(α₁, α₂)` under hyperparameter composition `op`, then `π_pdf` is conjugate:
for predictive-a.e. `x`, the regular conditional posterior `(κ†π_{α₀}) x` equals
`μΘ.withDensity (π_pdf (op α₀ (α_lik x)))`. -/
theorem result_16_7_sufficient_conditions_conjugacy
    {Θ 𝓧 A : Type*} [MeasurableSpace Θ] [StandardBorelSpace Θ] [Nonempty Θ]
    [MeasurableSpace 𝓧] {μΘ : Measure Θ} {ν : Measure 𝓧} [SFinite ν]
    {κ : Kernel Θ 𝓧} [IsFiniteKernel κ]
    {L : Θ → 𝓧 → ℝ≥0∞} (hL_meas : Measurable (Function.uncurry L))
    (hκ : ∀ θ, κ θ = ν.withDensity (L θ))
    {π_pdf : A → Θ → ℝ≥0∞} (hπ_meas : ∀ a, Measurable (π_pdf a))
    (hπ_prob : ∀ a, IsProbabilityMeasure (μΘ.withDensity (π_pdf a)))
    (α₀ : A)
    {α_lik : 𝓧 → A} {c₁ : 𝓧 → ℝ≥0∞} (hc₁_top : ∀ x, c₁ x ≠ ∞)
    (h_cond1 : ∀ x, (fun θ => L θ x) =ᵐ[μΘ] fun θ => c₁ x * π_pdf (α_lik x) θ)
    {op : A → A → A} {c₂ : A → A → ℝ≥0∞} (hc₂_top : ∀ a₁ a₂, c₂ a₁ a₂ ≠ ∞)
    (h_cond2 : ∀ a₁ a₂,
      (fun θ => π_pdf a₁ θ * π_pdf a₂ θ) =ᵐ[μΘ] fun θ => c₂ a₁ a₂ * π_pdf (op a₁ a₂) θ) :
    ∀ᵐ x ∂(κ ∘ₘ μΘ.withDensity (π_pdf α₀)),
      (κ†(μΘ.withDensity (π_pdf α₀))) x = μΘ.withDensity (π_pdf (op α₀ (α_lik x))) := by
  have : IsProbabilityMeasure (μΘ.withDensity (π_pdf α₀)) := hπ_prob α₀
  refine posterior_ae_eq_of_withDensity_eq_smul hL_meas hκ
    (fun x => hπ_prob (op α₀ (α_lik x)))
    (c := fun x => c₁ x * c₂ α₀ (α_lik x)) ?_
  intro x
  have hLx_meas : Measurable (fun θ => L θ x) :=
    hL_meas.comp (measurable_id.prodMk measurable_const)
  have hctop : c₁ x * c₂ α₀ (α_lik x) ≠ ∞ := ENNReal.mul_ne_top (hc₁_top x) (hc₂_top _ _)
  rw [← withDensity_mul _ (hπ_meas α₀) hLx_meas,
    ← withDensity_smul' _ _ hctop]
  refine withDensity_congr_ae ?_
  filter_upwards [h_cond1 x, h_cond2 α₀ (α_lik x)] with θ h1 h2
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
  calc
    π_pdf α₀ θ * L θ x = π_pdf α₀ θ * (c₁ x * π_pdf (α_lik x) θ) := by rw [h1]
    _ = c₁ x * (π_pdf α₀ θ * π_pdf (α_lik x) θ) := by ring
    _ = c₁ x * (c₂ α₀ (α_lik x) * π_pdf (op α₀ (α_lik x)) θ) := by rw [h2]
    _ = (c₁ x * c₂ α₀ (α_lik x)) * π_pdf (op α₀ (α_lik x)) θ := by ring

/-- PSE Result (16.7 sufficient conditions for conjugacy).
Pointwise form of condition 2: closure of the prior family is required only for the pair
actually used, `π(·|α₀) · π(·|α_lik(x)) =ᵐ c₂(x) · π(·|α_post(x))` with `c₂(x) < ∞`, rather than
for every pair of hyperparameters. Then for predictive-a.e. `x` the posterior is
`μΘ.withDensity (π_pdf (α_post x))`. -/
theorem result_16_7_sufficient_conditions_conjugacy_pointwise
    {Θ 𝓧 A : Type*} [MeasurableSpace Θ] [StandardBorelSpace Θ] [Nonempty Θ]
    [MeasurableSpace 𝓧] {μΘ : Measure Θ} {ν : Measure 𝓧} [SFinite ν]
    {κ : Kernel Θ 𝓧} [IsFiniteKernel κ]
    {L : Θ → 𝓧 → ℝ≥0∞} (hL_meas : Measurable (Function.uncurry L))
    (hκ : ∀ θ, κ θ = ν.withDensity (L θ))
    {π_pdf : A → Θ → ℝ≥0∞} (hπ_meas : ∀ a, Measurable (π_pdf a))
    (hπ_prob : ∀ a, IsProbabilityMeasure (μΘ.withDensity (π_pdf a)))
    (α₀ : A)
    {α_lik : 𝓧 → A} {c₁ : 𝓧 → ℝ≥0∞} (hc₁_top : ∀ x, c₁ x ≠ ∞)
    (h_cond1 : ∀ x, (fun θ => L θ x) =ᵐ[μΘ] fun θ => c₁ x * π_pdf (α_lik x) θ)
    {α_post : 𝓧 → A} {c₂ : 𝓧 → ℝ≥0∞} (hc₂_top : ∀ x, c₂ x ≠ ∞)
    (h_cond2 : ∀ x,
      (fun θ => π_pdf α₀ θ * π_pdf (α_lik x) θ) =ᵐ[μΘ] fun θ => c₂ x * π_pdf (α_post x) θ) :
    ∀ᵐ x ∂(κ ∘ₘ μΘ.withDensity (π_pdf α₀)),
      (κ†(μΘ.withDensity (π_pdf α₀))) x = μΘ.withDensity (π_pdf (α_post x)) := by
  have : IsProbabilityMeasure (μΘ.withDensity (π_pdf α₀)) := hπ_prob α₀
  refine posterior_ae_eq_of_withDensity_eq_smul hL_meas hκ
    (fun x => hπ_prob (α_post x))
    (c := fun x => c₁ x * c₂ x) ?_
  intro x
  have hLx_meas : Measurable (fun θ => L θ x) :=
    hL_meas.comp (measurable_id.prodMk measurable_const)
  have hctop : c₁ x * c₂ x ≠ ∞ := ENNReal.mul_ne_top (hc₁_top x) (hc₂_top x)
  rw [← withDensity_mul _ (hπ_meas α₀) hLx_meas,
    ← withDensity_smul' _ _ hctop]
  refine withDensity_congr_ae ?_
  filter_upwards [h_cond1 x, h_cond2 x] with θ h1 h2
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
  calc
    π_pdf α₀ θ * L θ x = π_pdf α₀ θ * (c₁ x * π_pdf (α_lik x) θ) := by rw [h1]
    _ = c₁ x * (π_pdf α₀ θ * π_pdf (α_lik x) θ) := by ring
    _ = c₁ x * (c₂ x * π_pdf (α_post x) θ) := by rw [h2]
    _ = (c₁ x * c₂ x) * π_pdf (α_post x) θ := by ring

/-! ### Result 16.8: Beta Posterior for Bernoulli Sampling -/

/-- PSE Result (16.8 beta posterior for Bernoulli sampling). Under `p ~ Beta(α, β)` with
`α > 0`, `β > 0` and conditional i.i.d. `Bernoulli(p)` sampling of size `n`, the regular
conditional posterior given `y : Fin n → Bool` with `s = successes y` is
`Beta(α + s, β + n - s)` predictive-a.e., with posterior mean `(s + α) / (n + α + β)`. -/
theorem result_16_8_beta_posterior_bernoulli_sampling {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (n : ℕ) :
    have : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
    ∀ᵐ y ∂(iidKernel bernoulliKernel n ∘ₘ betaMeasure α β),
      ((iidKernel bernoulliKernel n)†(betaMeasure α β)) y =
        betaMeasure (α + (successes y : ℝ)) (β + (n : ℝ) - (successes y : ℝ)) ∧
      ∫ p, p ∂(((iidKernel bernoulliKernel n)†(betaMeasure α β)) y) =
        ((successes y : ℝ) + α) / ((n : ℝ) + α + β) := by
  have : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
  filter_upwards [beta_bernoulli_posterior_ae hα hβ n] with y hy
  have hle : successes y ≤ n := by
    rw [successes]
    calc ∑ i : Fin n, (y i).toNat ≤ ∑ _i : Fin n, 1 :=
          Finset.sum_le_sum fun i _ => by cases y i <;> simp
      _ = n := by simp
  have hsub : β + ((n - successes y : ℕ) : ℝ) = β + (n : ℝ) - (successes y : ℝ) := by
    rw [Nat.cast_sub hle]
    ring
  rw [hsub] at hy
  refine ⟨hy, ?_⟩
  rw [hy]
  have ha_pos : 0 < α + (successes y : ℝ) := by positivity
  have hb_pos : 0 < β + (n : ℝ) - (successes y : ℝ) := by
    rw [← hsub]; positivity
  rw [(Hansen_PSE.Ch03.result_3_20_beta_moments ha_pos hb_pos).1]
  congr 1 <;> ring

/-! ### Result 16.9 (a): Normal Likelihood in Mean and Precision -/

/-- PSE Result (16.9 normal likelihood in mean and precision). Orthogonal sum-of-squares
decomposition `∑ i, (x i - μ)² = ∑ i, (x i - x̄)² + n * (x̄ - μ)²` for `x̄ = n⁻¹ ∑ i, x i`. -/
lemma sum_sq_sub_eq_sum_sq_sub_mean {n : ℕ} (x : Fin n → ℝ) (μ : ℝ) :
    let x_bar := (n : ℝ)⁻¹ * ∑ i : Fin n, x i
    (∑ i : Fin n, (x i - μ) ^ 2) =
      (∑ i : Fin n, (x i - x_bar) ^ 2) + (n : ℝ) * (x_bar - μ) ^ 2 := by
  intro x_bar
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hsum_x : (∑ i : Fin n, x i) = (n : ℝ) * x_bar := by
      dsimp [x_bar]
      field_simp [hn_ne]
    have hexp_mu : ∀ i : Fin n, (x i - μ) ^ 2 = x i ^ 2 - 2 * μ * x i + μ ^ 2 :=
      fun _ => by ring
    have hexp_bar : ∀ i : Fin n, (x i - x_bar) ^ 2 = x i ^ 2 - 2 * x_bar * x i + x_bar ^ 2 :=
      fun _ => by ring
    simp_rw [hexp_mu, hexp_bar, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_x]
    ring

/-- PSE Result (16.9 normal likelihood in mean and precision). For `ν > 0` (variance `σ² = ν⁻¹`),
the i.i.d. normal sample density `∏ i, gaussianPDFReal μ ν⁻¹ (x i)` factors into sufficient
statistics as `ν^(n/2) (2π)^(-n/2) exp(-ν ∑(x_i - x̄)² / 2) exp(-n ν (x̄ - μ)² / 2)`. -/
theorem result_16_9_normal_likelihood_mean_precision {n : ℕ} (x : Fin n → ℝ) (μ : ℝ)
    {ν : ℝ} (hν : 0 < ν) :
    let x_bar := (n : ℝ)⁻¹ * ∑ i : Fin n, x i
    (∏ i : Fin n, gaussianPDFReal μ (ν⁻¹).toNNReal (x i)) =
      ν ^ ((n : ℝ) / 2) * (2 * Real.pi) ^ (-(n : ℝ) / 2) *
        Real.exp (-ν * (∑ i : Fin n, (x i - x_bar) ^ 2) / 2) *
        Real.exp (-(n : ℝ) * ν * (x_bar - μ) ^ 2 / 2) := by
  intro x_bar
  have hcoe : ((ν⁻¹).toNNReal : ℝ) = ν⁻¹ := Real.coe_toNNReal _ (inv_nonneg.mpr hν.le)
  have hpref_one : (Real.sqrt (2 * Real.pi * ν⁻¹))⁻¹ =
      ν ^ ((1 : ℝ) / 2) * (2 * Real.pi) ^ (-(1 : ℝ) / 2) := by
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hrew : 2 * Real.pi * ν⁻¹ = (2 * Real.pi) / ν := div_eq_mul_inv _ _
    have hinv_2pi : ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ = (2 * Real.pi) ^ (-(1 : ℝ) / 2) := by
      rw [neg_div, Real.rpow_neg h2pi.le]
    rw [hrew, Real.sqrt_div h2pi.le, inv_div, Real.sqrt_eq_rpow ν,
      Real.sqrt_eq_rpow (2 * Real.pi), div_eq_mul_inv, hinv_2pi]
  have hexp_one : ∀ i : Fin n, -(x i - μ) ^ 2 / (2 * ν⁻¹) = -ν * (x i - μ) ^ 2 / 2 := by
    intro i
    field_simp [hν.ne']
  have hpt : ∀ i : Fin n,
      gaussianPDFReal μ (ν⁻¹).toNNReal (x i) =
        (ν ^ ((1 : ℝ) / 2) * (2 * Real.pi) ^ (-(1 : ℝ) / 2)) *
          Real.exp (-ν * (x i - μ) ^ 2 / 2) := by
    intro i
    rw [gaussianPDFReal_def]
    dsimp only
    rw [hcoe, hpref_one, hexp_one i]
  simp_rw [hpt]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    mul_pow, ← Real.rpow_natCast (ν ^ ((1 : ℝ) / 2)) n, ← Real.rpow_mul hν.le,
    ← Real.rpow_natCast ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) n,
    ← Real.rpow_mul (by positivity : 0 ≤ 2 * Real.pi),
    show ((1 : ℝ) / 2) * (n : ℝ) = (n : ℝ) / 2 from by ring,
    show (-(1 : ℝ) / 2) * (n : ℝ) = -(n : ℝ) / 2 from by ring,
    ← Real.exp_sum]
  have hsum_exp : (∑ i : Fin n, -ν * (x i - μ) ^ 2 / 2) =
      (-ν * (∑ i : Fin n, (x i - x_bar) ^ 2) / 2) +
        (-(n : ℝ) * ν * (x_bar - μ) ^ 2 / 2) := by
    have hpull : (∑ i : Fin n, -ν * (x i - μ) ^ 2 / 2) =
        (-ν / 2) * ∑ i : Fin n, (x i - μ) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hpull, sum_sq_sub_eq_sum_sq_sub_mean x μ]
    dsimp [x_bar]
    ring
  rw [hsum_exp, Real.exp_add]
  ring

/-! ### Result 16.9 (b): Mean with Known Precision -/

/-- PSE Result (16.9 mean with known precision). Under normal prior `μ ~ N(μ̄, ν̄⁻¹)` (`ν̄ > 0`)
and i.i.d. normal sampling `X_i | μ ~ N(μ, ν⁻¹)` (`ν > 0`, `n ≥ 1`), the posterior distribution
of `μ | X` is `N((n ν X̄ + ν̄ μ̄) / (n ν + ν̄), (n ν + ν̄)⁻¹)` predictive-a.e., with posterior
mean `(n ν X̄ + ν̄ μ̄) / (n ν + ν̄)`. -/
theorem result_16_9_mean_known_precision {n : ℕ} (hn : 1 ≤ n)
    (μ_bar : ℝ) {ν ν_bar : ℝ} (hν : 0 < ν) (hν_bar : 0 < ν_bar) :
    let v : ℝ≥0 := (ν⁻¹).toNNReal
    let t₀ : ℝ≥0 := (ν_bar⁻¹).toNNReal
    have : IsMarkovKernel (gaussKernel v) := isMarkovKernel_gaussKernel (by
      rw [ne_eq, Real.toNNReal_eq_zero, not_le]; exact inv_pos.mpr hν)
    ∀ᵐ x ∂(iidKernel (gaussKernel v) n ∘ₘ gaussianReal μ_bar t₀),
      let x_bar := (n : ℝ)⁻¹ * ∑ i : Fin n, x i
      let μ_post := ((n : ℝ) * ν * x_bar + ν_bar * μ_bar) / ((n : ℝ) * ν + ν_bar)
      ((iidKernel (gaussKernel v) n)†(gaussianReal μ_bar t₀)) x =
        gaussianReal μ_post (1 / ((n : ℝ) * ν + ν_bar)).toNNReal ∧
      ∫ m, m ∂(((iidKernel (gaussKernel v) n)†(gaussianReal μ_bar t₀)) x) = μ_post := by
  intro v t₀
  have hv : v ≠ 0 := by
    change (ν⁻¹).toNNReal ≠ 0
    rw [ne_eq, Real.toNNReal_eq_zero, not_le]; exact inv_pos.mpr hν
  have ht₀ : t₀ ≠ 0 := by
    change (ν_bar⁻¹).toNNReal ≠ 0
    rw [ne_eq, Real.toNNReal_eq_zero, not_le]; exact inv_pos.mpr hν_bar
  have : IsMarkovKernel (gaussKernel v) := isMarkovKernel_gaussKernel hv
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hden_pos : 0 < (n : ℝ) * ν + ν_bar := by positivity
  have hv_coe : (v : ℝ) = ν⁻¹ := Real.coe_toNNReal _ (inv_nonneg.mpr hν.le)
  have ht₀_coe : (t₀ : ℝ) = ν_bar⁻¹ := Real.coe_toNNReal _ (inv_nonneg.mpr hν_bar.le)
  filter_upwards [normal_normal_posterior_ae (m₀ := μ_bar) ht₀ hv n] with x hx
  have hpv : postVar t₀ v n = (1 / ((n : ℝ) * ν + ν_bar)).toNNReal := by
    ext
    unfold postVar
    rw [NNReal.coe_inv, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_inv,
      NNReal.coe_natCast, hv_coe, ht₀_coe, inv_inv, inv_inv,
      Real.coe_toNNReal _ (by positivity)]
    field_simp [hden_pos.ne']
    ring
  have hpm : postMean μ_bar t₀ v x =
      ((n : ℝ) * ν * ((n : ℝ)⁻¹ * ∑ i : Fin n, x i) + ν_bar * μ_bar) / ((n : ℝ) * ν + ν_bar) := by
    unfold postMean
    rw [hpv, Real.coe_toNNReal _ (by positivity), hv_coe, ht₀_coe]
    field_simp [hν.ne', hν_bar.ne', hn_pos.ne', hden_pos.ne']
    ring
  rw [hpv, hpm] at hx
  refine ⟨hx, ?_⟩
  rw [hx, integral_id_gaussianReal]

/-! ### Result 16.9 (c): Precision with Zero Mean -/

private lemma gammaMeasure_withDensity_prod_zeroMean {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) {n : ℕ} (x : Fin n → ℝ) :
    let α_n := (n : ℝ) / 2 + α
    let β_n := (∑ i : Fin n, x i ^ 2) / 2 + β
    let c_real :=
      β ^ α * (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.Gamma α_n /
        (Real.Gamma α * β_n ^ α_n)
    0 < c_real ∧
      (gammaMeasure α β).withDensity (fun ν => ∏ i : Fin n, normalPrecDensity 0 1 ν (x i)) =
        ENNReal.ofReal c_real • gammaMeasure α_n β_n := by
  intro α_n β_n c_real
  have hα_n : 0 < α_n := by dsimp [α_n]; positivity
  have hβ_n : 0 < β_n := by
    have : (0 : ℝ) ≤ ∑ i : Fin n, x i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    dsimp [β_n]; positivity
  have hc_pos : 0 < c_real := by dsimp [c_real]; positivity
  refine ⟨hc_pos, ?_⟩
  have hg_meas : Measurable (gammaPDF α β) := (measurable_gammaPDFReal α β).ennreal_ofReal
  have hk_meas : Measurable (Function.uncurry (normalPrecDensity 0 1)) :=
    measurable_uncurry_normalPrecDensity 0 1
  have hprod_meas : Measurable (fun ν : ℝ => ∏ i : Fin n, normalPrecDensity 0 1 ν (x i)) :=
    Finset.measurable_prod _ fun i _ => hk_meas.comp (measurable_id.prodMk measurable_const)
  rw [gammaMeasure, gammaMeasure, ← withDensity_mul _ hg_meas hprod_meas,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  refine withDensity_congr_ae ?_
  have hae : ∀ᵐ ν : ℝ ∂volume, ν ≠ 0 := by
    rw [ae_iff]
    have : {a : ℝ | ¬ a ≠ 0} = {0} := by ext a; simp
    rw [this, Real.volume_singleton]
  filter_upwards [hae] with ν hν0
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  rcases lt_trichotomy ν 0 with hneg | heq | hpos
  · rw [gammaPDF_of_neg hneg, gammaPDF_of_neg hneg, zero_mul, mul_zero]
  · exact absurd heq hν0
  · have h1ν : 0 < 1 * ν := by linarith
    have htoNN : (1 / (1 * ν)).toNNReal = (ν⁻¹).toNNReal := by
      rw [one_mul, one_div]
    have hprod_eq : (∏ i : Fin n, normalPrecDensity 0 1 ν (x i)) =
        ENNReal.ofReal (∏ i : Fin n, gaussianPDFReal 0 (ν⁻¹).toNNReal (x i)) := by
      have hfac : ∀ i : Fin n, normalPrecDensity 0 1 ν (x i) =
          ENNReal.ofReal (gaussianPDFReal 0 (ν⁻¹).toNNReal (x i)) := by
        intro i
        rw [normalPrecDensity, ite_eq_left h1ν, htoNN, gaussianPDF]
      simp_rw [hfac]
      exact (ENNReal.ofReal_prod_of_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _).symm
    rw [hprod_eq, gammaPDF, gammaPDF,
      ← ENNReal.ofReal_mul (gammaPDFReal_nonneg hα hβ ν),
      ← ENNReal.ofReal_mul hc_pos.le]
    congr 1
    rw [gammaPDFReal, ite_eq_left hpos.le, gammaPDFReal, ite_eq_left hpos.le,
      result_16_9_normal_likelihood_mean_precision x 0 hpos]
    have hss : (∑ i : Fin n, (x i - (n : ℝ)⁻¹ * ∑ j : Fin n, x j) ^ 2) +
        (n : ℝ) * ((n : ℝ)⁻¹ * ∑ j : Fin n, x j - 0) ^ 2 = ∑ i : Fin n, x i ^ 2 := by
      have h := (sum_sq_sub_eq_sum_sq_sub_mean x 0).symm
      simpa using h
    have hexp_prod :
        Real.exp (-(β * ν)) *
          (Real.exp (-ν * (∑ i : Fin n, (x i - (n : ℝ)⁻¹ * ∑ j : Fin n, x j) ^ 2) / 2) *
            Real.exp (-(n : ℝ) * ν * ((n : ℝ)⁻¹ * ∑ j : Fin n, x j - 0) ^ 2 / 2)) =
          Real.exp (-(β_n * ν)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      have hlin : -ν * (∑ i : Fin n, (x i - (n : ℝ)⁻¹ * ∑ j : Fin n, x j) ^ 2) / 2 +
          -(n : ℝ) * ν * ((n : ℝ)⁻¹ * ∑ j : Fin n, x j - 0) ^ 2 / 2 =
          (-ν / 2) * ((∑ i : Fin n, (x i - (n : ℝ)⁻¹ * ∑ j : Fin n, x j) ^ 2) +
            (n : ℝ) * ((n : ℝ)⁻¹ * ∑ j : Fin n, x j - 0) ^ 2) := by ring
      rw [hlin, hss]
      dsimp [β_n]; ring
    have hpow_prod : ν ^ (α - 1) * ν ^ ((n : ℝ) / 2) = ν ^ (α_n - 1) := by
      rw [← Real.rpow_add hpos]
      congr 1
      dsimp [α_n]; ring
    dsimp [c_real]
    have hGα_ne : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
    have hGαn_ne : Real.Gamma α_n ≠ 0 := (Real.Gamma_pos_of_pos hα_n).ne'
    have hβn_pow_ne : β_n ^ α_n ≠ 0 := (Real.rpow_pos_of_pos hβ_n _).ne'
    calc
      β ^ α / Real.Gamma α * ν ^ (α - 1) * Real.exp (-(β * ν)) *
          (ν ^ ((n : ℝ) / 2) * (2 * Real.pi) ^ (-(n : ℝ) / 2) *
            Real.exp (-ν * (∑ i : Fin n, (x i - (n : ℝ)⁻¹ * ∑ j : Fin n, x j) ^ 2) / 2) *
            Real.exp (-(n : ℝ) * ν * ((n : ℝ)⁻¹ * ∑ j : Fin n, x j - 0) ^ 2 / 2))
        = (β ^ α * (2 * Real.pi) ^ (-(n : ℝ) / 2) / Real.Gamma α) *
            (ν ^ (α - 1) * ν ^ ((n : ℝ) / 2)) *
            (Real.exp (-(β * ν)) *
              (Real.exp (-ν * (∑ i : Fin n, (x i - (n : ℝ)⁻¹ * ∑ j : Fin n, x j) ^ 2) / 2) *
                Real.exp (-(n : ℝ) * ν * ((n : ℝ)⁻¹ * ∑ j : Fin n, x j - 0) ^ 2 / 2))) := by ring
      _ = (β ^ α * (2 * Real.pi) ^ (-(n : ℝ) / 2) / Real.Gamma α) *
            ν ^ (α_n - 1) * Real.exp (-(β_n * ν)) := by rw [hpow_prod, hexp_prod]
      _ = β ^ α * (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.Gamma α_n /
            (Real.Gamma α * β_n ^ α_n) *
            (β_n ^ α_n / Real.Gamma α_n * ν ^ (α_n - 1) * Real.exp (-(β_n * ν))) := by
          field_simp [hGα_ne, hGαn_ne, hβn_pow_ne]

/-- PSE Result (16.9 precision with zero mean). Under `ν ~ Gamma(α, β)` (`α > 0`, `β > 0`) and
i.i.d. `N(0, ν⁻¹)` sampling of size `n`, the generalized posterior at every `x : Fin n → ℝ`
and the predictive-a.e. regular conditional posterior `(κ†π) x` equal
`Gamma(n/2 + α, (∑ x_i²)/2 + β)` with posterior mean `(n + 2α) / (∑ x_i² + 2β)`. -/
theorem result_16_9_precision_zero_mean {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (n : ℕ) :
    have : IsProbabilityMeasure (gammaMeasure α β) := isProbabilityMeasure_gammaMeasure hα hβ
    (∀ x : Fin n → ℝ,
      generalizedPosterior (fun ν (y : Fin n → ℝ) => ∏ i : Fin n, normalPrecDensity 0 1 ν (y i))
        (gammaMeasure α β) x =
        gammaMeasure ((n : ℝ) / 2 + α) ((∑ i : Fin n, x i ^ 2) / 2 + β) ∧
      ∫ ν, ν ∂(gammaMeasure ((n : ℝ) / 2 + α) ((∑ i : Fin n, x i ^ 2) / 2 + β)) =
        ((n : ℝ) + 2 * α) / ((∑ i : Fin n, x i ^ 2) + 2 * β)) ∧
    (∀ᵐ x ∂(iidKernel (normalGammaKernel 0 1) n ∘ₘ gammaMeasure α β),
      ((iidKernel (normalGammaKernel 0 1) n)†(gammaMeasure α β)) x =
        gammaMeasure ((n : ℝ) / 2 + α) ((∑ i : Fin n, x i ^ 2) / 2 + β)) := by
  have : IsProbabilityMeasure (gammaMeasure α β) := isProbabilityMeasure_gammaMeasure hα hβ
  have hα_n : 0 < (n : ℝ) / 2 + α := by positivity
  have hβ_n : ∀ x : Fin n → ℝ, 0 < (∑ i : Fin n, x i ^ 2) / 2 + β := fun x => by
    have : (0 : ℝ) ≤ ∑ i : Fin n, x i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    positivity
  refine ⟨fun x => ?_, ?_⟩
  · obtain ⟨hc_pos, hsmul⟩ := gammaMeasure_withDensity_prod_zeroMean hα hβ x
    have : IsProbabilityMeasure
        (gammaMeasure ((n : ℝ) / 2 + α) ((∑ i : Fin n, x i ^ 2) / 2 + β)) :=
      isProbabilityMeasure_gammaMeasure hα_n (hβ_n x)
    refine ⟨generalizedPosterior_eq_of_withDensity_eq_smul
      (p := fun ν (y : Fin n → ℝ) => ∏ i : Fin n, normalPrecDensity 0 1 ν (y i))
      (ENNReal.ofReal_pos.mpr hc_pos).ne' ENNReal.ofReal_ne_top hsmul, ?_⟩
    rw [StatLean.MultipleTesting.integral_id_gammaMeasure hα_n (hβ_n x)]
    have hden_pos : 0 < (∑ i : Fin n, x i ^ 2) + 2 * β := by linarith [hβ_n x]
    field_simp [(hβ_n x).ne', hden_pos.ne']
  · have hk_meas := measurable_uncurry_normalPrecDensity 0 1
    have hκ : ∀ ν, normalGammaKernel 0 1 ν = volume.withDensity (normalPrecDensity 0 1 ν) := by
      intro ν
      rw [normalGammaKernel, Kernel.withDensity_apply _ hk_meas, Kernel.const_apply]
    exact posterior_ae_eq_of_withDensity_eq_smul
      (ν := Measure.pi fun _ : Fin n => (volume : Measure ℝ))
      (p := fun ν (y : Fin n → ℝ) => ∏ i : Fin n, normalPrecDensity 0 1 ν (y i))
      (ρ := fun x => gammaMeasure ((n : ℝ) / 2 + α) ((∑ i : Fin n, x i ^ 2) / 2 + β))
      (c := fun x => ENNReal.ofReal
        (β ^ α * (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2 + α) /
          (Real.Gamma α * ((∑ i : Fin n, x i ^ 2) / 2 + β) ^ ((n : ℝ) / 2 + α))))
      (measurable_uncurry_prod_likelihood hk_meas)
      (fun ν => iidKernel_withDensity hk_meas hκ n ν)
      (fun x => isProbabilityMeasure_gammaMeasure hα_n (hβ_n x))
      (fun x => (gammaMeasure_withDensity_prod_zeroMean hα hβ x).2)

/-! ### Result 16.9 (d) & (e): Joint and Marginal Posteriors of Mean and Precision -/

/-- PSE Result (16.9 joint posterior of mean and precision). Single-observation normal likelihood
density parameterized by `(μ, ν) : ℝ × ℝ` (`N(μ, ν⁻¹)` for `ν > 0`, extended measurably by
`N(μ, 1)` on the null set `ν ≤ 0`). -/
def normalMeanPrecDensity (p : ℝ × ℝ) (y : ℝ) : ℝ≥0∞ :=
  normalPrecDensity p.1 1 p.2 y

/-- PSE Result (16.9 joint posterior of mean and precision). Joint measurability of
`normalMeanPrecDensity`. -/
lemma measurable_uncurry_normalMeanPrecDensity :
    Measurable (Function.uncurry normalMeanPrecDensity) := by
  change Measurable (fun z : (ℝ × ℝ) × ℝ =>
    if 0 < 1 * z.1.2 then gaussianPDF z.1.1 (1 / (1 * z.1.2)).toNNReal z.2
    else gaussianPDF z.1.1 1 z.2)
  have hg : Measurable (fun q : ℝ × ℝ≥0 × ℝ => gaussianPDFReal q.1 q.2.1 q.2.2) :=
    measurable_uncurry_gaussianPDFReal
  refine Measurable.ite
    (measurableSet_lt measurable_const (measurable_const.mul (measurable_snd.comp measurable_fst)))
    ?_ ?_
  · refine Measurable.ennreal_ofReal ?_
    exact hg.comp ((measurable_fst.comp measurable_fst).prodMk
      (((measurable_const.div (measurable_const.mul (measurable_snd.comp measurable_fst))).real_toNNReal).prodMk
        measurable_snd))
  · refine Measurable.ennreal_ofReal ?_
    exact hg.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_const.prodMk measurable_snd))

/-- PSE Result (16.9 joint posterior of mean and precision). Markov kernel `(μ, ν) ↦ N(μ, ν⁻¹)`
for `ν > 0` (`N(μ, 1)` for `ν ≤ 0`). -/
def normalMeanPrecKernel : Kernel (ℝ × ℝ) ℝ :=
  Kernel.withDensity (Kernel.const (ℝ × ℝ) volume) normalMeanPrecDensity

/-- PSE Result (16.9 joint posterior of mean and precision). `normalMeanPrecKernel` is a Markov
kernel. -/
instance isMarkovKernel_normalMeanPrecKernel : IsMarkovKernel normalMeanPrecKernel := by
  refine ⟨fun p => ⟨?_⟩⟩
  rw [normalMeanPrecKernel, Kernel.withDensity_apply _ measurable_uncurry_normalMeanPrecDensity,
    Kernel.const_apply, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  unfold normalMeanPrecDensity normalPrecDensity
  split_ifs with hpos
  · have hv : (1 / (1 * p.2)).toNNReal ≠ 0 := by
      rw [ne_eq, Real.toNNReal_eq_zero, not_le]
      exact one_div_pos.mpr hpos
    exact lintegral_gaussianPDF_eq_one p.1 hv
  · exact lintegral_gaussianPDF_eq_one p.1 one_ne_zero

/-- PSE Result (16.9 joint posterior of mean and precision). Posterior location parameter
`μ̂ = (n X̄ + λ μ̄) / (n + λ)` under a `NormalGamma(μ̄, λ, α, β)` prior. -/
def normalGammaPostMean {n : ℕ} (μ_bar lam : ℝ) (x : Fin n → ℝ) : ℝ :=
  let x_bar := (n : ℝ)⁻¹ * ∑ i : Fin n, x i
  ((n : ℝ) * x_bar + lam * μ_bar) / ((n : ℝ) + lam)

/-- PSE Result (16.9 joint posterior of mean and precision). Posterior rate parameter
`β_n = β + ∑(X_i - X̄)² / 2 + n λ (X̄ - μ̄)² / (2(n + λ))` under a `NormalGamma(μ̄, λ, α, β)`
prior. -/
def normalGammaPostRate {n : ℕ} (μ_bar lam β : ℝ) (x : Fin n → ℝ) : ℝ :=
  let x_bar := (n : ℝ)⁻¹ * ∑ i : Fin n, x i
  β + (∑ i : Fin n, (x i - x_bar) ^ 2) / 2 +
    (n : ℝ) * lam * (x_bar - μ_bar) ^ 2 / (2 * ((n : ℝ) + lam))

private lemma normalGammaMeasure_withDensity_prod {μ_bar lam α β : ℝ}
    (hlam : 0 < lam) (hα : 0 < α) (hβ : 0 < β) {n : ℕ} (x : Fin n → ℝ) :
    let μ_hat := normalGammaPostMean μ_bar lam x
    let lam_n := (n : ℝ) + lam
    let α_n := (n : ℝ) / 2 + α
    let β_n := normalGammaPostRate μ_bar lam β x
    let c_ng :=
      (lam / lam_n) ^ ((1 : ℝ) / 2) * (2 * Real.pi) ^ (-(n : ℝ) / 2) *
        (β ^ α / β_n ^ α_n) * (Real.Gamma α_n / Real.Gamma α)
    0 < c_ng ∧
      (normalGammaMeasure μ_bar lam α β).withDensity
          (fun p => ∏ i : Fin n, normalMeanPrecDensity p (x i)) =
        ENNReal.ofReal c_ng • normalGammaMeasure μ_hat lam_n α_n β_n := by
  intro μ_hat lam_n α_n β_n c_ng
  have hlam_n : 0 < lam_n := by dsimp [lam_n]; positivity
  have hα_n : 0 < α_n := by dsimp [α_n]; positivity
  have hβ_n : 0 < β_n := by
    have hs1 : (0 : ℝ) ≤ ∑ i : Fin n, (x i - (n : ℝ)⁻¹ * ∑ j : Fin n, x j) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have hs2 : 0 ≤ (n : ℝ) * lam * ((n : ℝ)⁻¹ * ∑ j : Fin n, x j - μ_bar) ^ 2 /
        (2 * ((n : ℝ) + lam)) := by positivity
    dsimp [β_n, normalGammaPostRate]
    linarith
  have hc_pos : 0 < c_ng := by dsimp [c_ng]; positivity
  refine ⟨hc_pos, ?_⟩
  have hprior_meas : Measurable (normalGammaPDF μ_bar lam α β) :=
    measurable_normalGammaPDF μ_bar lam α β
  have hprod_meas : Measurable (fun p : ℝ × ℝ => ∏ i : Fin n, normalMeanPrecDensity p (x i)) :=
    Finset.measurable_prod _ fun i _ =>
      measurable_uncurry_normalMeanPrecDensity.comp (measurable_id.prodMk measurable_const)
  rw [normalGammaMeasure_eq_withDensity hlam hα hβ,
    normalGammaMeasure_eq_withDensity hlam_n hα_n hβ_n,
    ← withDensity_mul _ hprior_meas hprod_meas,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  refine withDensity_congr_ae (ae_of_all _ fun p => ?_)
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hp : 0 < p.2
  · have h1ν : 0 < 1 * p.2 := by linarith
    have htoNN : (1 / (1 * p.2)).toNNReal = (p.2⁻¹).toNNReal := by
      rw [one_mul, one_div]
    have hprod_eq : (∏ i : Fin n, normalMeanPrecDensity p (x i)) =
        ENNReal.ofReal (∏ i : Fin n, gaussianPDFReal p.1 (p.2⁻¹).toNNReal (x i)) := by
      have hfac : ∀ i : Fin n, normalMeanPrecDensity p (x i) =
          ENNReal.ofReal (gaussianPDFReal p.1 (p.2⁻¹).toNNReal (x i)) := by
        intro i
        rw [normalMeanPrecDensity, normalPrecDensity, ite_eq_left h1ν, htoNN, gaussianPDF]
      simp_rw [hfac]
      exact (ENNReal.ofReal_prod_of_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _).symm
    have hng_nn : 0 ≤ normalGammaPDFReal μ_bar lam α β p := by
      rw [normalGammaPDFReal, ite_eq_left hp]; positivity
    rw [hprod_eq, normalGammaPDF, normalGammaPDF,
      ← ENNReal.ofReal_mul hng_nn, ← ENNReal.ofReal_mul hc_pos.le]
    congr 1
    rw [normalGammaPDFReal, ite_eq_left hp, normalGammaPDFReal, ite_eq_left hp,
      result_16_9_normal_likelihood_mean_precision x p.1 hp]
    set x_bar : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, x i
    have hsq_comp :
        lam * (p.1 - μ_bar) ^ 2 / 2 + (n : ℝ) * (x_bar - p.1) ^ 2 / 2 =
          lam_n * (p.1 - μ_hat) ^ 2 / 2 +
            (n : ℝ) * lam * (x_bar - μ_bar) ^ 2 / (2 * ((n : ℝ) + lam)) := by
      dsimp [lam_n, μ_hat, normalGammaPostMean, x_bar]
      field_simp [hlam_n.ne']
      ring
    have hexp_eq :
        Real.exp (-p.2 * (β + lam * (p.1 - μ_bar) ^ 2 / 2)) *
          (Real.exp (-p.2 * (∑ i : Fin n, (x i - x_bar) ^ 2) / 2) *
            Real.exp (-(n : ℝ) * p.2 * (x_bar - p.1) ^ 2 / 2)) =
          Real.exp (-p.2 * (β_n + lam_n * (p.1 - μ_hat) ^ 2 / 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      have hlin :
          -p.2 * (β + lam * (p.1 - μ_bar) ^ 2 / 2) +
            (-p.2 * (∑ i : Fin n, (x i - x_bar) ^ 2) / 2 +
              -(n : ℝ) * p.2 * (x_bar - p.1) ^ 2 / 2) =
            -p.2 * (β + (∑ i : Fin n, (x i - x_bar) ^ 2) / 2 +
              (lam * (p.1 - μ_bar) ^ 2 / 2 + (n : ℝ) * (x_bar - p.1) ^ 2 / 2)) := by ring
      rw [hlin, hsq_comp]
      dsimp [β_n, normalGammaPostRate, x_bar]
      ring
    have hpow_eq : p.2 ^ (α - 1 / 2) * p.2 ^ ((n : ℝ) / 2) = p.2 ^ (α_n - 1 / 2) := by
      rw [← Real.rpow_add hp]
      congr 1
      dsimp [α_n]; ring
    have hlam_div : (lam / lam_n) ^ ((1 : ℝ) / 2) * lam_n ^ ((1 : ℝ) / 2) =
        lam ^ ((1 : ℝ) / 2) := by
      rw [← Real.mul_rpow (div_nonneg hlam.le hlam_n.le) hlam_n.le,
        div_mul_cancel₀ _ hlam_n.ne']
    dsimp [c_ng]
    have hGα_ne : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
    have hGαn_ne : Real.Gamma α_n ≠ 0 := (Real.Gamma_pos_of_pos hα_n).ne'
    have hβn_pow_ne : β_n ^ α_n ≠ 0 := (Real.rpow_pos_of_pos hβ_n _).ne'
    have hsqrt2pi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    calc
      lam ^ ((1 : ℝ) / 2) * β ^ α / (Real.Gamma α * Real.sqrt (2 * Real.pi)) *
          p.2 ^ (α - 1 / 2) * Real.exp (-p.2 * (β + lam * (p.1 - μ_bar) ^ 2 / 2)) *
          (p.2 ^ ((n : ℝ) / 2) * (2 * Real.pi) ^ (-(n : ℝ) / 2) *
            Real.exp (-p.2 * (∑ i : Fin n, (x i - x_bar) ^ 2) / 2) *
            Real.exp (-(n : ℝ) * p.2 * (x_bar - p.1) ^ 2 / 2))
        = (lam ^ ((1 : ℝ) / 2) * β ^ α * (2 * Real.pi) ^ (-(n : ℝ) / 2) /
            (Real.Gamma α * Real.sqrt (2 * Real.pi))) *
            (p.2 ^ (α - 1 / 2) * p.2 ^ ((n : ℝ) / 2)) *
            (Real.exp (-p.2 * (β + lam * (p.1 - μ_bar) ^ 2 / 2)) *
              (Real.exp (-p.2 * (∑ i : Fin n, (x i - x_bar) ^ 2) / 2) *
                Real.exp (-(n : ℝ) * p.2 * (x_bar - p.1) ^ 2 / 2))) := by ring
      _ = (lam ^ ((1 : ℝ) / 2) * β ^ α * (2 * Real.pi) ^ (-(n : ℝ) / 2) /
            (Real.Gamma α * Real.sqrt (2 * Real.pi))) *
            p.2 ^ (α_n - 1 / 2) * Real.exp (-p.2 * (β_n + lam_n * (p.1 - μ_hat) ^ 2 / 2)) := by
          rw [hpow_eq, hexp_eq]
      _ = (lam / lam_n) ^ ((1 : ℝ) / 2) * (2 * Real.pi) ^ (-(n : ℝ) / 2) *
            (β ^ α / β_n ^ α_n) * (Real.Gamma α_n / Real.Gamma α) *
            (lam_n ^ ((1 : ℝ) / 2) * β_n ^ α_n / (Real.Gamma α_n * Real.sqrt (2 * Real.pi)) *
              p.2 ^ (α_n - 1 / 2) * Real.exp (-p.2 * (β_n + lam_n * (p.1 - μ_hat) ^ 2 / 2))) := by
          rw [← hlam_div]
          field_simp [hGα_ne, hGαn_ne, hβn_pow_ne, hsqrt2pi_ne]
  · rw [normalGammaPDF, normalGammaPDFReal, ite_eq_right hp, ENNReal.ofReal_zero, zero_mul,
      normalGammaPDF, normalGammaPDFReal, ite_eq_right hp, ENNReal.ofReal_zero, mul_zero]

/-- PSE Result (16.9 joint posterior of mean and precision). Under `(μ, ν) ~ NormalGamma(μ̄, λ, α, β)`
(`λ > 0`, `α > 0`, `β > 0`) and i.i.d. `N(μ, ν⁻¹)` sampling of size `n ≥ 1`, both the generalized
posterior at every `x : Fin n → ℝ` and the predictive-a.e. regular conditional posterior equal
`NormalGamma(μ̂, n + λ, n/2 + α, β_n)` with posterior means `𝔼[μ | X] = μ̂` (well-defined since
`n ≥ 1` implies `n/2 + α > 1/2`) and `𝔼[ν | X] = (n/2 + α) / β_n`. -/
theorem result_16_9_joint_posterior_mean_precision
    {n : ℕ} (hn : 1 ≤ n) (μ_bar : ℝ) {lam α β : ℝ}
    (hlam : 0 < lam) (hα : 0 < α) (hβ : 0 < β) :
    have : IsProbabilityMeasure (normalGammaMeasure μ_bar lam α β) :=
      isProbabilityMeasure_normalGammaMeasure μ_bar lam hα hβ
    (∀ x : Fin n → ℝ,
      let μ_hat := normalGammaPostMean μ_bar lam x
      let α_n := (n : ℝ) / 2 + α
      let β_n := normalGammaPostRate μ_bar lam β x
      generalizedPosterior
        (fun p (y : Fin n → ℝ) => ∏ i : Fin n, normalMeanPrecDensity p (y i))
        (normalGammaMeasure μ_bar lam α β) x =
        normalGammaMeasure μ_hat ((n : ℝ) + lam) α_n β_n ∧
      ∫ p, p.1 ∂(normalGammaMeasure μ_hat ((n : ℝ) + lam) α_n β_n) = μ_hat ∧
      ∫ p, p.2 ∂(normalGammaMeasure μ_hat ((n : ℝ) + lam) α_n β_n) = α_n / β_n) ∧
    (∀ᵐ x ∂(iidKernel normalMeanPrecKernel n ∘ₘ normalGammaMeasure μ_bar lam α β),
      ((iidKernel normalMeanPrecKernel n)†(normalGammaMeasure μ_bar lam α β)) x =
        normalGammaMeasure (normalGammaPostMean μ_bar lam x) ((n : ℝ) + lam)
          ((n : ℝ) / 2 + α) (normalGammaPostRate μ_bar lam β x)) := by
  have : IsProbabilityMeasure (normalGammaMeasure μ_bar lam α β) :=
    isProbabilityMeasure_normalGammaMeasure μ_bar lam hα hβ
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlam_n : 0 < (n : ℝ) + lam := by linarith
  have hα_n : 0 < (n : ℝ) / 2 + α := by linarith
  have hα_n_half : 1 / 2 < (n : ℝ) / 2 + α := by linarith
  have hβ_n : ∀ x : Fin n → ℝ, 0 < normalGammaPostRate μ_bar lam β x := fun x => by
    have hs1 : (0 : ℝ) ≤ ∑ i : Fin n, (x i - (n : ℝ)⁻¹ * ∑ j : Fin n, x j) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have hs2 : 0 ≤ (n : ℝ) * lam * ((n : ℝ)⁻¹ * ∑ j : Fin n, x j - μ_bar) ^ 2 /
        (2 * ((n : ℝ) + lam)) := by positivity
    dsimp [normalGammaPostRate]
    linarith
  refine ⟨fun x => ?_, ?_⟩
  · dsimp only
    obtain ⟨hc_pos, hsmul⟩ := normalGammaMeasure_withDensity_prod (μ_bar := μ_bar) hlam hα hβ x
    have : IsProbabilityMeasure
        (normalGammaMeasure (normalGammaPostMean μ_bar lam x) ((n : ℝ) + lam)
          ((n : ℝ) / 2 + α) (normalGammaPostRate μ_bar lam β x)) :=
      isProbabilityMeasure_normalGammaMeasure _ _ hα_n (hβ_n x)
    have hgen := generalizedPosterior_eq_of_withDensity_eq_smul
      (p := fun p (y : Fin n → ℝ) => ∏ i : Fin n, normalMeanPrecDensity p (y i))
      (ENNReal.ofReal_pos.mpr hc_pos).ne' ENNReal.ofReal_ne_top hsmul
    obtain ⟨hm_ν, hm_μ⟩ := result_16_6_normal_gamma_means
      (normalGammaPostMean μ_bar lam x) hlam_n hα_n (hβ_n x)
    exact ⟨hgen, (hm_μ hα_n_half).2, hm_ν⟩
  · have hk_meas := measurable_uncurry_normalMeanPrecDensity
    have hκ : ∀ p, normalMeanPrecKernel p = volume.withDensity (normalMeanPrecDensity p) := by
      intro p
      rw [normalMeanPrecKernel, Kernel.withDensity_apply _ hk_meas, Kernel.const_apply]
    exact posterior_ae_eq_of_withDensity_eq_smul
      (ν := Measure.pi fun _ : Fin n => (volume : Measure ℝ))
      (p := fun p (y : Fin n → ℝ) => ∏ i : Fin n, normalMeanPrecDensity p (y i))
      (ρ := fun x => normalGammaMeasure (normalGammaPostMean μ_bar lam x) ((n : ℝ) + lam)
        ((n : ℝ) / 2 + α) (normalGammaPostRate μ_bar lam β x))
      (c := fun x => ENNReal.ofReal
        ((lam / ((n : ℝ) + lam)) ^ ((1 : ℝ) / 2) * (2 * Real.pi) ^ (-(n : ℝ) / 2) *
          (β ^ α / (normalGammaPostRate μ_bar lam β x) ^ ((n : ℝ) / 2 + α)) *
          (Real.Gamma ((n : ℝ) / 2 + α) / Real.Gamma α)))
      (measurable_uncurry_prod_likelihood hk_meas)
      (fun p => iidKernel_withDensity hk_meas hκ n p)
      (fun x => isProbabilityMeasure_normalGammaMeasure _ _ hα_n (hβ_n x))
      (fun x => (normalGammaMeasure_withDensity_prod (μ_bar := μ_bar) hlam hα hβ x).2)

/-- PSE Result (16.9 marginal posteriors under normal sampling). Under the posterior
`NormalGamma(μ̂, n + λ, n/2 + α, β_n)`, the marginal posterior of precision `ν` is
`Gamma(n/2 + α, β_n)` (equivalently `(chiSqReal (n + 2α)).map (· / (2 β_n))`, i.e.,
`2 β_n ν | X ~ χ²_{n + 2α}`), and the marginal posterior of the mean `μ` is the scaled Student t
distribution `(studentT (n + 2α)).map (fun t => μ̂ + √(β_n / ((n + λ)(n/2 + α))) * t)`. -/
theorem result_16_9_marginal_posteriors_normal
    {n : ℕ} (_hn : 1 ≤ n) (μ_bar : ℝ) {lam α β : ℝ}
    (hlam : 0 < lam) (hα : 0 < α) (hβ : 0 < β) (x : Fin n → ℝ) :
    let μ_hat := normalGammaPostMean μ_bar lam x
    let α_n := (n : ℝ) / 2 + α
    let β_n := normalGammaPostRate μ_bar lam β x
    let NG_post := normalGammaMeasure μ_hat ((n : ℝ) + lam) α_n β_n
    (NG_post.map Prod.snd = gammaMeasure α_n β_n) ∧
      (NG_post.map Prod.snd =
        (Hansen_PSE.Common.chiSqReal ((n : ℝ) + 2 * α)).map (fun q => q / (2 * β_n))) ∧
      (NG_post.map Prod.fst =
        (Hansen_PSE.Common.studentT ((n : ℝ) + 2 * α)).map
          (fun t => μ_hat + Real.sqrt (β_n / (((n : ℝ) + lam) * α_n)) * t)) := by
  intro μ_hat α_n β_n NG_post
  have hlam_n : 0 < (n : ℝ) + lam := by positivity
  have hα_n : 0 < α_n := by dsimp [α_n]; positivity
  have hβ_n : 0 < β_n := by
    have hs1 : (0 : ℝ) ≤ ∑ i : Fin n, (x i - (n : ℝ)⁻¹ * ∑ j : Fin n, x j) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have hs2 : 0 ≤ (n : ℝ) * lam * ((n : ℝ)⁻¹ * ∑ j : Fin n, x j - μ_bar) ^ 2 /
        (2 * ((n : ℝ) + lam)) := by positivity
    dsimp [β_n, normalGammaPostRate]
    linarith
  have hsnd : NG_post.map Prod.snd = gammaMeasure α_n β_n :=
    normalGammaMeasure_snd μ_hat ((n : ℝ) + lam) α_n β_n
  have h2αn : 2 * α_n = (n : ℝ) + 2 * α := by dsimp [α_n]; ring
  have hchisq : NG_post.map Prod.snd =
      (Hansen_PSE.Common.chiSqReal ((n : ℝ) + 2 * α)).map (fun q => q / (2 * β_n)) := by
    rw [hsnd, ← h2αn]
    exact ((Hansen_PSE.Ch03.result_3_17_gamma_special_cases_rescaling_part2 hα_n hβ_n).2).symm
  have hfst : NG_post.map Prod.fst =
      (Hansen_PSE.Common.studentT ((n : ℝ) + 2 * α)).map
        (fun t => μ_hat + Real.sqrt (β_n / (((n : ℝ) + lam) * α_n)) * t) := by
    rw [← h2αn]
    exact (result_16_6_scaled_t_marginal μ_hat hlam_n hα_n hβ_n).2
  exact ⟨hsnd, hchisq, hfst⟩

/-- PSE Result (16.9 marginal posteriors under normal sampling).
The marginals of the regular conditional posterior itself: for predictive-a.e. `x`, the
precision marginal of `(κ†π) x` is `Gamma(n/2 + α, β_n)` and the mean marginal is the scaled
Student t law `μ̂ + √(β_n / ((n + λ)(n/2 + α))) · t_{n + 2α}`. -/
theorem result_16_9_marginal_posteriors_normal_posterior
    {n : ℕ} (hn : 1 ≤ n) (μ_bar : ℝ) {lam α β : ℝ}
    (hlam : 0 < lam) (hα : 0 < α) (hβ : 0 < β) :
    have : IsProbabilityMeasure (normalGammaMeasure μ_bar lam α β) :=
      isProbabilityMeasure_normalGammaMeasure μ_bar lam hα hβ
    ∀ᵐ x ∂(iidKernel normalMeanPrecKernel n ∘ₘ normalGammaMeasure μ_bar lam α β),
      (((iidKernel normalMeanPrecKernel n)†(normalGammaMeasure μ_bar lam α β)) x).map
          Prod.snd = gammaMeasure ((n : ℝ) / 2 + α) (normalGammaPostRate μ_bar lam β x) ∧
        (((iidKernel normalMeanPrecKernel n)†(normalGammaMeasure μ_bar lam α β)) x).map
          Prod.fst =
          (Hansen_PSE.Common.studentT ((n : ℝ) + 2 * α)).map
            (fun t => normalGammaPostMean μ_bar lam x +
              Real.sqrt (normalGammaPostRate μ_bar lam β x /
                (((n : ℝ) + lam) * ((n : ℝ) / 2 + α))) * t) := by
  have : IsProbabilityMeasure (normalGammaMeasure μ_bar lam α β) :=
    isProbabilityMeasure_normalGammaMeasure μ_bar lam hα hβ
  exact (result_16_9_joint_posterior_mean_precision hn μ_bar hlam hα hβ).2.mono fun x hx => by
    obtain ⟨hsnd, -, hfst⟩ := result_16_9_marginal_posteriors_normal hn μ_bar hlam hα hβ x
    rw [hx]
    exact ⟨hsnd, hfst⟩

end Hansen_PSE.Ch16
