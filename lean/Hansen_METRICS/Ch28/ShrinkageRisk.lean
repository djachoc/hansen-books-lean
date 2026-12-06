import Hansen_PSE.Ch15.SteinAndJamesStein

/-! # ECON Chapter 28: Weighted Risk and Shrinkage -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open Hansen_PSE.Ch15
open scoped ProbabilityTheory NNReal ENNReal InnerProductSpace BigOperators Matrix Topology

noncomputable section

namespace Hansen_METRICS.Ch28

/-- ECON Result (28.2 WMSE under exclusion restriction).
The unbiased initial estimator has weighted risk equal to dimension. The
zero estimator incurs exactly the inverse-covariance norm of the parameter. -/
theorem result_28_2_wmse_exclusion_restriction
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℕ}
    {θ : EuclideanSpace ℝ (Fin K)} {V : Matrix (Fin K) (Fin K) ℝ}
    {θhat : Ω → EuclideanSpace ℝ (Fin K)} (hA : Assumption15_1 μ θ V θhat) :
    mse μ V θ θhat = (K : ℝ) ∧ mse μ V θ (fun _ => 0) = quadForm V θ := by
  refine ⟨theorem_15_1 hA, ?_⟩
  have h : quadForm V (-θ) = quadForm V θ := by
    have hNeg : (-θ) = (-1 : ℝ) • θ := (neg_one_smul ℝ θ).symm
    rw [hNeg, quadForm_smul]
    norm_num
  rw [mse, show (fun _ : Ω => wloss V θ 0) = (fun _ => quadForm V θ) from by
    funext ω
    change quadForm V (0 - θ) = _
    rw [zero_sub, h], integral_const, probReal_univ, one_smul]

/-- ECON Result (28.19 bias variance and WMSE of linear shrinkage estimator).
Fixed scalar shrinkage changes the mean and covariance by the stated factors,
and its weighted risk is the sum of variance and squared bias. -/
theorem result_28_19_bias_variance_wmse_linear
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℕ}
    {θ : EuclideanSpace ℝ (Fin K)} {V : Matrix (Fin K) (Fin K) ℝ}
    {θhat : Ω → EuclideanSpace ℝ (Fin K)} (hA : Assumption15_1 μ θ V θhat) (w : ℝ) :
    let θw := fun ω => (1 - w) • θhat ω
    (∫ ω, θw ω ∂μ) - θ = (-w) • θ ∧
    Matrix.of (fun i j => cov[(fun ω => θw ω i), (fun ω => θw ω j); μ]) = (1 - w) ^ 2 • V ∧
    mse μ V θ θw = (K : ℝ) * (1 - w) ^ 2 + w ^ 2 * quadForm V θ := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [integral_smul, hA.unbiased]
    apply PiLp.ext
    intro i
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · ext i j
    simp only [Matrix.of_apply, PiLp.smul_apply, smul_eq_mul, Matrix.smul_apply]
    rw [covariance_const_mul_left, covariance_const_mul_right, ← hA.cov_eq i j]
    ring
  · rw [result_15_3_fixed_weight_shrinkage_risk hA w, noncentrality]
    ring

/-- ECON Theorem 28.11.
The scalar shrinkage risk is strictly improved throughout the specified interval.
The balancing weight attains the stated minimum. -/
theorem theorem_28_11 (K lam : ℝ) (hK : 0 < K) (hLam : 0 ≤ lam) :
    let risk := fun w : ℝ => K * (1 - w) ^ 2 + w ^ 2 * lam
    let w₀ := K / (K + lam)
    (∀ w, 0 < w → w < 2 * K / (K + lam) → risk w < K) ∧
    (∀ w, risk w₀ ≤ risk w) ∧ risk w₀ = K * lam / (K + lam) := by
  let risk := fun w : ℝ => K * (1 - w) ^ 2 + w ^ 2 * lam
  let w₀ := K / (K + lam)
  have hp : 0 < K + lam := add_pos_of_pos_of_nonneg hK hLam
  have hSquare (w : ℝ) : risk w = risk w₀ + (K + lam) * (w - w₀) ^ 2 := by
    dsimp [risk, w₀]
    field_simp [hp.ne']
    ring
  change (∀ w, 0 < w → w < 2 * K / (K + lam) → risk w < K) ∧
    (∀ w, risk w₀ ≤ risk w) ∧ risk w₀ = K * lam / (K + lam)
  refine ⟨?_, fun w => hSquare w ▸ le_add_of_nonneg_right (mul_nonneg hp.le (sq_nonneg _)), ?_⟩
  · intro w hw hUp
    have ht : 0 < 2 * K - (K + lam) * w := by
      have h := (lt_div_iff₀ hp).mp hUp
      nlinarith
    have hprod := mul_pos hw ht
    dsimp [risk]
    nlinarith only [hprod]
  · dsimp [risk, w₀]
    field_simp [hp.ne']
    ring

/-- ECON Theorem 28.11.
Sharp form of parts 1 and 2: the scalar shrinkage risk is below `K` exactly when
`0 < w < 2K/(K+λ)`, and `w₀ = K/(K+λ)` is the unique minimizer over `ℝ`. -/
theorem theorem_28_11_iff_unique (K lam : ℝ) (hK : 0 < K) (hLam : 0 ≤ lam) :
    let risk := fun w : ℝ => K * (1 - w) ^ 2 + w ^ 2 * lam
    let w₀ := K / (K + lam)
    (∀ w, risk w < K ↔ 0 < w ∧ w < 2 * K / (K + lam)) ∧
    (∀ w, w ≠ w₀ → risk w₀ < risk w) := by
  intro risk w₀
  have hp : 0 < K + lam := add_pos_of_pos_of_nonneg hK hLam
  have hDiff (w : ℝ) : risk w - K = w * ((K + lam) * w - 2 * K) := by
    simp only [risk]; ring
  have hSquare (w : ℝ) : risk w = risk w₀ + (K + lam) * (w - w₀) ^ 2 := by
    simp only [risk, w₀]; field_simp; ring
  refine ⟨fun w => ?_, fun w hw => ?_⟩
  · rw [← sub_neg, hDiff, lt_div_iff₀ hp]
    constructor
    · intro h
      rcases mul_neg_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1, by linarith⟩
      · exfalso
        have := mul_neg_of_pos_of_neg hp h1
        linarith
    · rintro ⟨h1, h2⟩
      exact mul_neg_of_pos_of_neg h1 (by linarith)
  · rw [hSquare w]
    have hsq : 0 < (w - w₀) ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr hw)))
    nlinarith [mul_pos hp hsq]

/-- ECON Theorem 28.11.
Estimator form: for `θ̂ ~ (θ, V)` and `θ̃ = (1 - w) θ̂`, `wmse[θ̃] < wmse[θ̂]` iff
`0 < w < 2K/(K+λ)`, and `w₀ = K/(K+λ)` is the unique minimizer with value `Kλ/(K+λ)`. -/
theorem theorem_28_11_estimator
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℕ}
    (hK : 1 ≤ K) {θ : EuclideanSpace ℝ (Fin K)} {V : Matrix (Fin K) (Fin K) ℝ}
    {θhat : Ω → EuclideanSpace ℝ (Fin K)} (hA : Assumption15_1 μ θ V θhat) :
    let lam := quadForm V θ
    let θw := fun (w : ℝ) (ω : Ω) => (1 - w) • θhat ω
    let w₀ := (K : ℝ) / ((K : ℝ) + lam)
    (∀ w, mse μ V θ (θw w) < mse μ V θ θhat ↔ 0 < w ∧ w < 2 * (K : ℝ) / ((K : ℝ) + lam)) ∧
    (∀ w, mse μ V θ (θw w₀) ≤ mse μ V θ (θw w)) ∧
    (∀ w, w ≠ w₀ → mse μ V θ (θw w₀) < mse μ V θ (θw w)) ∧
    mse μ V θ (θw w₀) = (K : ℝ) * lam / ((K : ℝ) + lam) := by
  intro lam θw w₀
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hLam : 0 ≤ lam := quadForm_nonneg hA.posDef θ
  have hRisk (w : ℝ) : mse μ V θ (θw w) = (K : ℝ) * (1 - w) ^ 2 + w ^ 2 * lam := by
    have h := (result_28_19_bias_variance_wmse_linear hA w).2.2
    exact h
  have hBase : mse μ V θ θhat = (K : ℝ) := (result_28_2_wmse_exclusion_restriction hA).1
  obtain ⟨_, h2, h3⟩ := theorem_28_11 (K : ℝ) lam hKpos hLam
  obtain ⟨i1, i2⟩ := theorem_28_11_iff_unique (K : ℝ) lam hKpos hLam
  simp only [hRisk, hBase]
  exact ⟨i1, h2, i2, h3⟩

private lemma continuous_quad_form {K : ℕ} (V : Matrix (Fin K) (Fin K) ℝ) :
    Continuous (quadForm V) :=
  continuous_id.inner (Matrix.toEuclideanCLM (𝕜 := ℝ) V⁻¹).continuous

private lemma measurable_stein_loss {K : ℕ} (V : Matrix (Fin K) (Fin K) ℝ)
    (θ : EuclideanSpace ℝ (Fin K)) (c : ℝ) :
    Measurable (fun x => wloss V θ (stein V c x)) := by
  have hQU := (continuous_quad_form V).measurable
  have hStein : Measurable (stein V c) :=
    (measurable_const.sub (measurable_const.div hQU)).smul measurable_id
  exact hQU.comp (hStein.sub measurable_const)

/-- ECON Theorem 28.12.
Under a Gaussian initial estimator, the inverse-covariance Stein risk has the
free-coefficient formula involving the noncentral chi-square inverse moment.
The risk is improved on the stated interval and minimized at the James-Stein
coefficient. -/
theorem theorem_28_12
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℕ}
    (hK : 3 ≤ K) {V : Matrix (Fin K) (Fin K) ℝ} (hV : V.PosDef)
    (θ : EuclideanSpace ℝ (Fin K)) {θhat : Ω → EuclideanSpace ℝ (Fin K)}
    (hLaw : HasLaw θhat (multivariateGaussian θ V) μ) (c : ℝ) :
    let Q := StatLean.HypothesisTesting.noncentralChiSquared K (noncentrality V θ).toNNReal
    let J := ∫ q : ℝ, q⁻¹ ∂Q
    let risk := fun a => mse μ V θ (fun ω => stein V a (θhat ω))
    risk c = (K : ℝ) - c * (2 * ((K : ℝ) - 2) - c) * J ∧
    (0 < c → c < 2 * ((K : ℝ) - 2) → risk c < (K : ℝ)) ∧
    (∀ a, risk ((K : ℝ) - 2) ≤ risk a) ∧
    risk ((K : ℝ) - 2) = (K : ℝ) - ((K : ℝ) - 2) ^ 2 * J := by
  let N := multivariateGaussian θ V
  let Q := StatLean.HypothesisTesting.noncentralChiSquared K (noncentrality V θ).toNNReal
  let risk := fun a => mse μ V θ (fun ω => stein V a (θhat ω))
  have hQ : N.map (quadForm V) = Q :=
    StatLean.HypothesisTesting.multivariateGaussian_map_inner_inv_eq_noncentralChiSquared hV θ
  have hJ : (∫ q : ℝ, q⁻¹ ∂Q) = invQuadMoment V θ := by
    rw [← hQ]
    exact integral_map (continuous_quad_form V).measurable.aemeasurable
      (measurable_id.inv.aestronglyMeasurable)
  have hRisk (a : ℝ) : risk a = ∫ x, wloss V θ (stein V a x) ∂N :=
    hLaw.integral_comp (measurable_stein_loss V θ a).aestronglyMeasurable
  dsimp only
  rw [hJ]
  obtain ⟨_, hFormula, hImprove, hMin, hValue⟩ := theorem_15_3 hK hV θ c
  refine ⟨(hRisk c).trans hFormula, fun hc0 hc1 => (hRisk c).trans_lt (hImprove ⟨hc0, hc1⟩),
    ?_, ?_⟩
  · intro a
    exact (hRisk _).trans_le ((hMin a).trans_eq (hRisk a).symm)
  · exact (hRisk _).trans hValue

/-- ECON Theorem 28.12.
Sharp form: the Stein-rule risk is below `K` exactly when `0 < c < 2(K-2)`, and
`c = K - 2` is the unique minimizing shrinkage coefficient. -/
theorem theorem_28_12_iff_unique
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℕ}
    (hK : 3 ≤ K) {V : Matrix (Fin K) (Fin K) ℝ} (hV : V.PosDef)
    (θ : EuclideanSpace ℝ (Fin K)) {θhat : Ω → EuclideanSpace ℝ (Fin K)}
    (hLaw : HasLaw θhat (multivariateGaussian θ V) μ) :
    let risk := fun a => mse μ V θ (fun ω => stein V a (θhat ω))
    (∀ c, risk c < (K : ℝ) ↔ 0 < c ∧ c < 2 * ((K : ℝ) - 2)) ∧
    (∀ d, d ≠ (K : ℝ) - 2 → risk ((K : ℝ) - 2) < risk d) := by
  intro risk
  have hRisk (a : ℝ) : risk a = ∫ x, wloss V θ (stein V a x) ∂(multivariateGaussian θ V) :=
    hLaw.integral_comp (measurable_stein_loss V θ a).aestronglyMeasurable
  refine ⟨fun c => ?_, fun d hd => ?_⟩
  · rw [hRisk]
    exact theorem_15_3_part2_iff hK hV θ c
  · rw [hRisk, hRisk]
    exact theorem_15_3_part3_unique hK hV θ hd

/-- ECON Theorem 28.16.
The Poisson-mixture noncentral chi-square densities satisfy the size-weighted
recurrence with two and four extra degrees of freedom. -/
theorem theorem_28_16 {K : ℕ} (hK : 1 ≤ K) {lam x : ℝ} (hLam : 0 ≤ lam) (hx : 0 < x) :
    x * ncChiSqDensity K lam x =
      (K : ℝ) * ncChiSqDensity (K + 2) lam x + lam * ncChiSqDensity (K + 4) lam x := by
  rw [(result_15_9_noncentral_chi_square_density hK hLam hx).2]
  field_simp [hx.ne']

end Hansen_METRICS.Ch28
