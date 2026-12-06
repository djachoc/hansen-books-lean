import StatLean.Bayesian.ModelChoice.Basic
import StatLean.Bayesian.Cond.Odds
import Hansen_PSE.Ch06.HigherMomentsAndNormal

/-!
PSE Chapter 16, Part 3: HPD Credible Sets, Posterior Odds Model Selection, and Normal Sampling Properties
(Sections 16.10, 16.11, and 16.12).
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Real StatLean.Bayesian
open scoped ENNReal NNReal Topology

namespace Hansen_PSE.Ch16

/-! ### Section 16.10: Highest Posterior Density (HPD) Sets and Minimum Volume -/

/-- PSE Result (16.10 minimum length of HPD intervals).
Highest posterior density (HPD) set predicate (corrected Definition 16.2): a measurable set `C`
with posterior mass `∫ θ in C, f θ ∂μ = 1 - η` such that `f θ₂ ≤ f θ₁` for all `θ₁ ∈ C` and
`θ₂ ∉ C`. -/
def IsHPDSet {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (f : Θ → ℝ) (η : ℝ) (C : Set Θ) : Prop :=
  MeasurableSet C ∧ (∫ θ in C, f θ ∂μ = 1 - η) ∧
    ∀ θ₁ ∈ C, ∀ θ₂ ∉ C, f θ₂ ≤ f θ₁

/-- PSE Result (16.10 minimum length of HPD intervals).
General measure-space HPD optimality: if `f ≥ 0` integrates to `1` against `μ`, `0 < η < 1`, and
`C_star` is an HPD set of probability `1 - η`, then `μ C_star ≤ μ C` for every measurable set `C`
with `1 - η ≤ ∫ θ in C, f θ ∂μ`. -/
theorem hpd_measure_le {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    {f : Θ → ℝ} (hf_nn : ∀ θ, 0 ≤ f θ) (hf_int : Integrable f μ) (hf_one : ∫ θ, f θ ∂μ = 1)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    {C_star : Set Θ} (hC_star_meas : MeasurableSet C_star)
    (hC_star_prob : ∫ θ in C_star, f θ ∂μ = 1 - η)
    (h_hpd : ∀ a ∈ C_star, ∀ b ∉ C_star, f b ≤ f a)
    {C : Set Θ} (hC_meas : MeasurableSet C)
    (hC_prob : 1 - η ≤ ∫ θ in C, f θ ∂μ) :
    μ C_star ≤ μ C := by
  have hC_star_ne : C_star.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, setIntegral_empty] at hC_star_prob
    linarith
  set k : ℝ := sInf (f '' C_star)
  have hbdd : BddBelow (f '' C_star) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨a, _, rfl⟩
    exact hf_nn a
  have hk_le_in : ∀ a ∈ C_star, k ≤ f a := fun a ha => csInf_le hbdd ⟨a, ha, rfl⟩
  have hle_k_out : ∀ b ∉ C_star, f b ≤ k := by
    intro b hb
    refine le_csInf (hC_star_ne.image f) ?_
    rintro _ ⟨a, ha, rfl⟩
    exact h_hpd a ha b hb
  have hk_pos : 0 < k := by
    by_contra hk_le
    have hk_le' : k ≤ 0 := not_lt.mp hk_le
    have hzero_out : ∀ b ∈ C_starᶜ, f b = 0 := by
      intro b hb
      exact le_antisymm ((hle_k_out b hb).trans hk_le') (hf_nn b)
    have hint_compl : ∫ θ in C_starᶜ, f θ ∂μ = 0 := by
      rw [setIntegral_congr_fun hC_star_meas.compl (g := fun _ => 0)]
      · simp
      · intro b hb; exact hzero_out b hb
    have hsum := integral_add_compl hC_star_meas hf_int
    rw [hC_star_prob, hint_compl, add_zero, hf_one] at hsum
    linarith
  have hμ_star_lt_top : μ C_star < ⊤ := by
    have hmul_le : ENNReal.ofReal k * μ C_star ≤ ENNReal.ofReal (1 - η) := by
      calc
        ENNReal.ofReal k * μ C_star
          = ∫⁻ _ in C_star, ENNReal.ofReal k ∂μ := by
              rw [setLIntegral_const, mul_comm]
        _ ≤ ∫⁻ θ in C_star, ENNReal.ofReal (f θ) ∂μ := by
              refine setLIntegral_mono' hC_star_meas fun θ hθ => ?_
              exact ENNReal.ofReal_le_ofReal (hk_le_in θ hθ)
        _ = ENNReal.ofReal (∫ θ in C_star, f θ ∂μ) := by
              rw [ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn
                (ae_of_all _ hf_nn)]
        _ = ENNReal.ofReal (1 - η) := by rw [hC_star_prob]
    by_contra htop
    have htop_eq : μ C_star = ⊤ := eq_top_iff.mpr (not_lt.mp htop)
    rw [htop_eq, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hk_pos).ne'] at hmul_le
    exact (not_lt_of_ge hmul_le ENNReal.ofReal_lt_top)
  by_cases hC_top : μ C = ⊤
  · rw [hC_top]; exact le_top
  · have hC_lt_top : μ C < ⊤ := lt_top_iff_ne_top.mpr hC_top
    have h_sdiff1_lt : μ (C_star \ C) < ⊤ :=
      (measure_mono sdiff_subset).trans_lt hμ_star_lt_top
    have h_sdiff2_lt : μ (C \ C_star) < ⊤ :=
      (measure_mono sdiff_subset).trans_lt hC_lt_top
    have hu_star : C_star = (C_star ∩ C) ∪ (C_star \ C) := (inter_union_sdiff C_star C).symm
    have hu_C : C = (C_star ∩ C) ∪ (C \ C_star) := by
      rw [inter_comm]; exact (inter_union_sdiff C C_star).symm
    have hd_star : Disjoint (C_star ∩ C) (C_star \ C) := disjoint_inf_sdiff
    have hd_C : Disjoint (C_star ∩ C) (C \ C_star) :=
      disjoint_iff_inter_eq_empty.mpr (by ext x; simp; tauto)
    have hint_star : ∫ θ in C_star, f θ ∂μ =
        (∫ θ in C_star ∩ C, f θ ∂μ) + ∫ θ in C_star \ C, f θ ∂μ := by
      conv_lhs => rw [hu_star]
      exact setIntegral_union hd_star (hC_star_meas.diff hC_meas)
        hf_int.integrableOn hf_int.integrableOn
    have hint_C : ∫ θ in C, f θ ∂μ =
        (∫ θ in C_star ∩ C, f θ ∂μ) + ∫ θ in C \ C_star, f θ ∂μ := by
      conv_lhs => rw [hu_C]
      exact setIntegral_union hd_C (hC_meas.diff hC_star_meas)
        hf_int.integrableOn hf_int.integrableOn
    have hdiff_int_le : (∫ θ in C_star \ C, f θ ∂μ) ≤ ∫ θ in C \ C_star, f θ ∂μ := by
      linarith [hC_star_prob, hC_prob]
    have hlow : k * (μ (C_star \ C)).toReal ≤ ∫ θ in C_star \ C, f θ ∂μ := by
      have hconst_int : IntegrableOn (fun _ : Θ => k) (C_star \ C) μ :=
        integrableOn_const h_sdiff1_lt.ne
      have hmono := setIntegral_mono_on hconst_int hf_int.integrableOn
        (hC_star_meas.diff hC_meas) (fun θ hθ => hk_le_in θ hθ.1)
      rw [setIntegral_const, Measure.real, smul_eq_mul, mul_comm] at hmono
      exact hmono
    have hhigh : (∫ θ in C \ C_star, f θ ∂μ) ≤ k * (μ (C \ C_star)).toReal := by
      have hconst_int : IntegrableOn (fun _ : Θ => k) (C \ C_star) μ :=
        integrableOn_const h_sdiff2_lt.ne
      have hmono := setIntegral_mono_on hf_int.integrableOn hconst_int
        (hC_meas.diff hC_star_meas) (fun θ hθ => hle_k_out θ hθ.2)
      rw [setIntegral_const, Measure.real, smul_eq_mul, mul_comm] at hmono
      exact hmono
    have htoReal_le : (μ (C_star \ C)).toReal ≤ (μ (C \ C_star)).toReal :=
      le_of_mul_le_mul_left (hlow.trans (hdiff_int_le.trans hhigh)) hk_pos
    have hsdiff_le : μ (C_star \ C) ≤ μ (C \ C_star) :=
      (ENNReal.toReal_le_toReal h_sdiff1_lt.ne h_sdiff2_lt.ne).mp htoReal_le
    calc
      μ C_star = μ (C_star ∩ C) + μ (C_star \ C) := by
        conv_lhs => rw [hu_star]
        exact measure_union hd_star (hC_star_meas.diff hC_meas)
      _ ≤ μ (C_star ∩ C) + μ (C \ C_star) := by gcongr
      _ = μ C := by
        conv_rhs => rw [hu_C]
        exact (measure_union hd_C (hC_meas.diff hC_star_meas)).symm

/-- PSE Result (16.10 minimum length of HPD intervals).
An HPD credible set `C_star` on `ℝ` of posterior probability `1 - η` (`0 < η < 1`) has the
smallest Lebesgue measure (`volume C_star ≤ volume C`) among all measurable sets `C` with
posterior probability at least `1 - η`. -/
theorem result_16_10_minimum_length_hpd_intervals
    {f : ℝ → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f volume) (hf_one : ∫ x, f x = 1)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    {C_star : Set ℝ} (hC_star_meas : MeasurableSet C_star)
    (hC_star_prob : ∫ x in C_star, f x = 1 - η)
    (h_hpd : ∀ a ∈ C_star, ∀ b ∉ C_star, f b ≤ f a)
    {C : Set ℝ} (hC_meas : MeasurableSet C) (hC_prob : 1 - η ≤ ∫ x in C, f x) :
    volume C_star ≤ volume C :=
  hpd_measure_le volume hf_nn hf_int hf_one hη0 hη1 hC_star_meas hC_star_prob h_hpd hC_meas hC_prob

/-- PSE Result (16.10 minimum length of HPD intervals).
The same minimum-length conclusion stated through the HPD predicate `IsHPDSet` (corrected
Definition 16.2): every HPD set `C_star` of posterior probability `1 - η` has
`volume C_star ≤ volume C` for every measurable `C` of posterior probability at least `1 - η`. -/
theorem result_16_10_minimum_length_hpd_intervals_isHPDSet
    {f : ℝ → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f volume) (hf_one : ∫ x, f x = 1)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    {C_star : Set ℝ} (hC_star : IsHPDSet volume f η C_star)
    {C : Set ℝ} (hC_meas : MeasurableSet C) (hC_prob : 1 - η ≤ ∫ x in C, f x) :
    volume C_star ≤ volume C :=
  result_16_10_minimum_length_hpd_intervals hf_nn hf_int hf_one hη0 hη1 hC_star.1 hC_star.2.1
    hC_star.2.2 hC_meas hC_prob

/-! ### Section 16.11: Posterior Odds Decision Rule and Bayes Factors -/

/-- PSE Result (16.11 posterior odds decision rule).
Model-selection inequality equivalence in `ℝ≥0∞`: for `0 < π₁`, `0 < m₁ < ⊤`, and `m₂ < ⊤`,
`π₁ * m₁ < π₂ * m₂ ↔ 1 < (π₂ / π₁) * (m₂ / m₁)`, reducing under equal finite prior probabilities
(`π₁ = π₂ < ⊤`) to `1 < m₂ / m₁`. -/
theorem result_16_11_posterior_odds_decision_rule
    {π₁ π₂ m₁ m₂ : ℝ≥0∞} (hπ₁ : 0 < π₁) (hm₁0 : 0 < m₁) (hm₁_top : m₁ ≠ ⊤)
    (_hm₂_top : m₂ ≠ ⊤) :
    (π₁ * m₁ < π₂ * m₂ ↔ 1 < (π₂ / π₁) * (m₂ / m₁)) ∧
      (π₁ = π₂ → π₁ ≠ ⊤ → (π₁ * m₁ < π₂ * m₂ ↔ 1 < m₂ / m₁)) := by
  have hmain : π₁ * m₁ < π₂ * m₂ ↔ 1 < (π₂ / π₁) * (m₂ / m₁) := by
    by_cases hπ₁_top : π₁ = ⊤
    · subst hπ₁_top
      rw [ENNReal.top_mul hm₁0.ne', ENNReal.div_top, zero_mul]
      simp
    · have hprod0 : π₁ * m₁ ≠ 0 := mul_ne_zero hπ₁.ne' hm₁0.ne'
      have hprod_top : π₁ * m₁ ≠ ⊤ := ENNReal.mul_ne_top hπ₁_top hm₁_top
      have hdiv_eq : (π₂ / π₁) * (m₂ / m₁) = (π₂ * m₂) / (π₁ * m₁) :=
        (ENNReal.mul_div_mul_comm (Or.inl hπ₁.ne') (Or.inl hπ₁_top)).symm
      rw [hdiv_eq, ENNReal.lt_div_iff_mul_lt (Or.inl hprod0) (Or.inl hprod_top), one_mul]
  refine ⟨hmain, fun heq hπ₁_top => ?_⟩
  subst heq
  rw [hmain, ENNReal.div_self hπ₁.ne' hπ₁_top, one_mul]

/-- PSE Result (16.11 posterior odds decision rule).
Posterior model odds equal prior model odds times the Bayes factor in any dominated finite model
space (`StatLean.Bayesian.posteriorModelProb_div_eq_odds_mul`). -/
theorem result_16_11_posterior_odds_model_choice
    {𝓧 M : Type*} [MeasurableSpace 𝓧] [MeasurableSpace M]
    [Finite M] [MeasurableSingletonClass M] [Nonempty M]
    {Q : Kernel M 𝓧} [IsFiniteKernel Q] {ϖ : Measure M} [IsFiniteMeasure ϖ]
    {ν : Measure 𝓧} [SFinite ν] {q : M → 𝓧 → ℝ≥0∞}
    (hq : Measurable (Function.uncurry q))
    (hQ : ∀ m, Q m = ν.withDensity (q m)) (m₁ m₂ : M) (hm₁ : ϖ {m₁} ≠ 0) :
    ∀ᵐ x ∂(Q ∘ₘ ϖ),
      posteriorModelProb Q ϖ x m₂ / posteriorModelProb Q ϖ x m₁ =
        (ϖ {m₂} / ϖ {m₁}) * (q m₂ x / q m₁ x) := by
  have : Fintype M := Fintype.ofFinite M
  exact posteriorModelProb_div_eq_odds_mul hq hQ m₂ m₁ hm₁

/-- PSE Result (16.11 posterior odds decision rule).
Event-level posterior odds identity `posteriorOdds = priorOdds * bayesFactor`
(`StatLean.Bayesian.posteriorOdds_eq_priorOdds_mul_bayesFactor`). -/
theorem result_16_11_posterior_odds_events
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {s : Set Ω} (hs : MeasurableSet s) (d : Set Ω) :
    posteriorOdds μ s d = priorOdds μ s * bayesFactor μ s d :=
  posteriorOdds_eq_priorOdds_mul_bayesFactor μ hs d

/-! ### Section 16.12: Frequentist Sampling Properties of the Normal Bayes Mean Estimator -/

/-- PSE Theorem 16.1.
Under independent normal sampling `X_i ~ N(μ, v)` (`1 ≤ n`) and `0 ≤ lam`, the Bayes mean
estimator `μ̂_Bayes = (n X̄_n + lam μ̄) / (n + lam)` has expectation `(n μ + lam μ̄) / (n + lam)`,
bias `lam (μ̄ - μ) / (n + lam)`, frequentist variance `n v / (n + lam)²` (corrected parts 3-4),
and exact Gaussian sampling law `N((n μ + lam μ̄) / (n + lam), n v / (n + lam)²)`. -/
theorem theorem_16_1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} (hn : 1 ≤ n) {X : Fin n → Ω → ℝ} {μ μ_bar lam : ℝ} (hlam : 0 ≤ lam)
    {v : ℝ≥0} (hind : iIndepFun X P)
    (hX : ∀ i : Fin n, HasLaw (X i) (gaussianReal μ v) P) :
    let μ_hat : Ω → ℝ :=
      fun ω => ((n : ℝ) * Hansen_PSE.Ch06.sampleMean X ω + lam * μ_bar) / ((n : ℝ) + lam)
    let μ_sampling : ℝ := ((n : ℝ) * μ + lam * μ_bar) / ((n : ℝ) + lam)
    let v_sampling : ℝ≥0 := ⟨(n : ℝ) * (v : ℝ) / ((n : ℝ) + lam) ^ 2, by positivity⟩
    (∫ ω, μ_hat ω ∂P = μ_sampling) ∧
      (Hansen_PSE.Ch06.bias μ_hat μ P = lam * (μ_bar - μ) / ((n : ℝ) + lam)) ∧
      (Var[μ_hat; P] = (n : ℝ) * (v : ℝ) / ((n : ℝ) + lam) ^ 2) ∧
      HasLaw μ_hat (gaussianReal μ_sampling v_sampling) P := by
  intro μ_hat μ_sampling v_sampling
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hn0 : 0 < n := hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hden_pos : 0 < (n : ℝ) + lam := by linarith
  have hbar_law := Hansen_PSE.Ch06.theorem_6_11 P hn0 hind hX
  have hbar_aem : AEMeasurable (Hansen_PSE.Ch06.sampleMean X) P := by
    unfold Hansen_PSE.Ch06.sampleMean
    exact (Finset.aemeasurable_fun_sum _ fun i _ => (hX i).aemeasurable).const_mul _
  set a : ℝ := (n : ℝ) / ((n : ℝ) + lam)
  set b : ℝ := lam * μ_bar / ((n : ℝ) + lam)
  have hμ_hat_eq : μ_hat = ((fun y => y + b) ∘ (fun z => a * z)) ∘ Hansen_PSE.Ch06.sampleMean X := by
    ext ω
    dsimp [μ_hat, a, b]
    ring
  have hμ_hat_aem : AEMeasurable μ_hat P := by
    rw [hμ_hat_eq]
    exact ((measurable_add_const b).comp (measurable_const_mul a)).comp_aemeasurable hbar_aem
  have hmap : P.map μ_hat = gaussianReal μ_sampling v_sampling := by
    rw [hμ_hat_eq,
      ← AEMeasurable.map_map_of_aemeasurable
        ((measurable_add_const b).comp (measurable_const_mul a)).aemeasurable hbar_aem,
      hbar_law,
      ← Measure.map_map (measurable_add_const b) (measurable_const_mul a),
      gaussianReal_map_const_mul, gaussianReal_map_add_const]
    congr 1
    · dsimp [μ_sampling, a, b]
      ring
    · ext
      change a ^ 2 * ((v : ℝ) / (n : ℝ)) = (n : ℝ) * (v : ℝ) / ((n : ℝ) + lam) ^ 2
      dsimp [a]
      field_simp [hn_pos.ne', hden_pos.ne']
  have hlaw : HasLaw μ_hat (gaussianReal μ_sampling v_sampling) P := ⟨hμ_hat_aem, hmap⟩
  have hmean : ∫ ω, μ_hat ω ∂P = μ_sampling := by
    refine (integral_map hμ_hat_aem aestronglyMeasurable_id).symm.trans ?_
    simp only [id_eq]
    rw [hmap, integral_id_gaussianReal]
  have hbias : Hansen_PSE.Ch06.bias μ_hat μ P = lam * (μ_bar - μ) / ((n : ℝ) + lam) := by
    unfold Hansen_PSE.Ch06.bias
    rw [hmean]
    dsimp [μ_sampling]
    field_simp [hden_pos.ne']
    ring
  have hvar : Var[μ_hat; P] = (n : ℝ) * (v : ℝ) / ((n : ℝ) + lam) ^ 2 := by
    rw [← variance_id_map hμ_hat_aem, hmap, variance_id_gaussianReal]
    rfl
  exact ⟨hmean, hbias, hvar, hlaw⟩

end Hansen_PSE.Ch16
