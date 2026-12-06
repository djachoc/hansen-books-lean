import Hansen_PSE.Ch13.SizePowerAndExactT
import Hansen_PSE.Common.TendstoInMeasure
import StatLean.HypothesisTesting.LikelihoodMethods.TrinityChiSquared
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
PSE Chapter 13: Hypothesis Testing, Likelihood Ratio Tests and Asymptotic Equivalence.

Formalizes three Chapter 13 results:
* `theorem_13_6` (+ `hessianWaldStatistic`): Theorem 13.6 (Wilks likelihood ratio asymptotics:
  `LR_n - n (θ̂ - θ₀)ᵀ Ĥ_n (θ̂ - θ₀) →p 0`, `LR_n ⇝ χ²_m`, and asymptotic size `α`).
* `theorem_13_7` (+ `AsymptoticallyEquivalentTests`): Theorem 13.7 (scalar `m = 1` asymptotic
  equivalence of `1{LR_n > c²}` and `1{|T_n| > c}` for `c > 0`).
* `theorem_13_8` (+ `normalLogLik`, `normalLRStat`, `normalLogLik_le_restricted`,
  `normalLogLik_le_unrestricted`): Theorem 13.8 (exact finite-sample identity
  `LR_n = n log(1 + T² / (n - 1))` a.s. and exact size `α` for normal mean testing).
-/

set_option autoImplicit false

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Real
open AsymptoticStatistics AsymptoticStatistics.AsymptoticRepresentation
open StatLean.HypothesisTesting
open scoped ENNReal NNReal Topology RealInnerProductSpace Matrix

namespace Hansen_PSE.Ch13

/-- PSE Theorem 13.6.
Plug-in Hessian / covariance quadratic-form Wald statistic
`n * (θ̂_n - θ₀)ᵀ Ĥ_n (θ̂_n - θ₀)` on Euclidean parameter space `ℝ^m`. -/
def hessianWaldStatistic {𝓧 : Type*} {m : ℕ}
    (H_hat : ∀ n, (Fin n → 𝓧) → Matrix (Fin m) (Fin m) ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin m))
    (est : ∀ n, (Fin n → 𝓧) → EuclideanSpace ℝ (Fin m))
    (n : ℕ) (ω : Fin n → 𝓧) : ℝ :=
  (n : ℝ) * ⟪est n ω - θ₀, mulVecE (H_hat n ω) (est n ω - θ₀)⟫

/-- PSE Theorem 13.7.
Two sequences of tests `φ₁ n, φ₂ n : 𝓧 n → ℝ` are asymptotically equivalent under `P n` if the
probability that they disagree converges to `0`: `(P n).real {ω | φ₁ n ω ≠ φ₂ n ω} → 0`. -/
def AsymptoticallyEquivalentTests {𝓧 : ℕ → Type*} [∀ n, MeasurableSpace (𝓧 n)]
    (P : ∀ n, Measure (𝓧 n)) (φ₁ φ₂ : ∀ n, 𝓧 n → ℝ) : Prop :=
  Tendsto (fun n => (P n).real {ω | φ₁ n ω ≠ φ₂ n ω}) atTop (𝓝 0)

private lemma tendsto_probReal_of_weakConverges_null_frontier
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    {T : ∀ n, Ω n → ℝ} (hTm : ∀ n, Measurable (T n))
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hwc : WeakConverges (fun n => (P n).map (T n)) ν)
    {E : Set ℝ} (hEm : MeasurableSet E) (hbdry : ν (frontier E) = 0) :
    Tendsto (fun n => (P n).real (T n ⁻¹' E)) atTop (𝓝 (ν.real E)) := by
  let μs : ℕ → ProbabilityMeasure ℝ := fun n =>
    ⟨(P n).map (T n), ⟨by rw [Measure.map_apply (hTm n) MeasurableSet.univ, preimage_univ, measure_univ]⟩⟩
  let μ_lim : ProbabilityMeasure ℝ := ⟨ν, inferInstance⟩
  have hpm_lim : Tendsto μs atTop (𝓝 μ_lim) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    exact hwc f
  have hpm := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hpm_lim hbdry
  have hreal := (ENNReal.tendsto_toReal (measure_ne_top ν E)).comp hpm
  refine hreal.congr fun n => ?_
  change (((P n).map (T n)) E).toReal = (P n).real (T n ⁻¹' E)
  rw [Measure.map_apply (hTm n) hEm, measureReal_def]

private lemma exists_pos_quadratic_lower_bound {m : ℕ} (hm : 0 < m)
    {J : Matrix (Fin m) (Fin m) ℝ} (hJ_pd : J.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : EuclideanSpace ℝ (Fin m), c * ‖u‖ ^ 2 ≤ ⟪u, mulVecE J u⟫ := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let S : Set (EuclideanSpace ℝ (Fin m)) := Metric.sphere 0 1
  have hS_ne : S.Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  have hS_comp : IsCompact S := isCompact_sphere 0 1
  let q : EuclideanSpace ℝ (Fin m) → ℝ := fun u => ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) J u⟫
  have hq_cont : Continuous q :=
    continuous_id.inner (Matrix.toEuclideanCLM (𝕜 := ℝ) J).continuous
  obtain ⟨u₀, hu₀S, hmin⟩ := hS_comp.exists_isMinOn hS_ne hq_cont.continuousOn
  have hu₀_norm : ‖u₀‖ = 1 := by simpa [S] using hu₀S
  have hu₀_ne : u₀.ofLp ≠ 0 := by
    intro h0
    have : u₀ = 0 := by ext i; exact congrFun h0 i
    rw [this, norm_zero] at hu₀_norm
    norm_num at hu₀_norm
  have hqu₀_eq : q u₀ = dotProduct (star u₀.ofLp) (J.mulVec u₀.ofLp) := by
    change ⟪u₀, (WithLp.equiv 2 _).symm (J.mulVec u₀.ofLp)⟫ = _
    rw [PiLp.inner_apply]
    simp [dotProduct, mul_comm]
  have hc_pos : 0 < q u₀ := by
    rw [hqu₀_eq]
    exact hJ_pd.dotProduct_mulVec_pos hu₀_ne
  refine ⟨q u₀, hc_pos, fun u => ?_⟩
  by_cases hu : u = 0
  · subst hu; simp [q]
  · have hn_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hunit : ‖u‖⁻¹ • u ∈ S := by
      simp [S, norm_smul, inv_mul_cancel₀ hn_pos.ne']
    have hle : q u₀ ≤ q (‖u‖⁻¹ • u) := hmin hunit
    have hscale : q (‖u‖⁻¹ • u) = (‖u‖⁻¹) ^ 2 * ⟪u, mulVecE J u⟫ := by
      dsimp [q]
      rw [map_smul, real_inner_smul_left, real_inner_smul_right]
      change ‖u‖⁻¹ * (‖u‖⁻¹ * ⟪u, mulVecE J u⟫) = _
      ring
    rw [hscale] at hle
    have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖u‖)
    have hinv_cancel : (‖u‖⁻¹) ^ 2 * ‖u‖ ^ 2 = 1 := by
      rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hn_pos.ne')]
    have hrhs : (‖u‖⁻¹) ^ 2 * ⟪u, mulVecE J u⟫ * ‖u‖ ^ 2 = ⟪u, mulVecE J u⟫ := by
      calc (‖u‖⁻¹) ^ 2 * ⟪u, mulVecE J u⟫ * ‖u‖ ^ 2
          = ((‖u‖⁻¹) ^ 2 * ‖u‖ ^ 2) * ⟪u, mulVecE J u⟫ := by ring
        _ = ⟪u, mulVecE J u⟫ := by rw [hinv_cancel, one_mul]
    rwa [hrhs] at hmul

/-- PSE Theorem 13.6.
Wilks likelihood ratio asymptotics under differentiable-in-quadratic-mean regularity, positive
definite Fisher information `J`, local two-point log-likelihood envelope, asymptotically linear
efficient estimator `est`, and consistent sample Hessian `H_hat →p J`:
1. `LR_n - n (est_n - θ₀)ᵀ H_hat_n (est_n - θ₀) →p 0`,
2. `LR_n ⇝ χ²_m` (`WeakConverges` to `Hansen_PSE.Common.chiSquared m`),
3. `P_{θ₀}^n(LR_n > q_{1-α}(χ²_m)) → α` for every `α ∈ (0, 1)`. -/
theorem theorem_13_6 {𝓧 : Type*} [MeasurableSpace 𝓧] {m : ℕ}
    (M : ParametricFamily 𝓧 (EuclideanSpace ℝ (Fin m))) (μ : Measure 𝓧) [SigmaFinite μ]
    (hPDF : IsPDFOf M μ)
    (hjoint : Measurable (Function.uncurry M.density))
    (hm : 0 < m)
    (θ₀ : EuclideanSpace ℝ (Fin m))
    (ℓ : 𝓧 → EuclideanSpace ℝ (Fin m)) (hℓ : Measurable ℓ)
    (hDQM : DifferentiableQuadraticMean M μ θ₀ ℓ)
    (J : Matrix (Fin m) (Fin m) ℝ) (hJ_pd : J.PosDef)
    (hJ : ∀ u v : EuclideanSpace ℝ (Fin m), fisherInformation M μ θ₀ ℓ u v = ⟪u, mulVecE J v⟫)
    (est : ∀ n, (Fin n → 𝓧) → EuclideanSpace ℝ (Fin m)) (hest : ∀ n, Measurable (est n))
    (hlin : IsAsymptoticallyLinear M μ θ₀ ℓ J est)
    (Menv : 𝓧 → ℝ) (hMenv_meas : Measurable Menv)
    (hMenv_int : Integrable Menv (μ.withDensity fun x => ENNReal.ofReal (M.density θ₀ x)))
    (δ : ℝ) (hδ : 0 < δ)
    (henv : ∀ θ θ' : EuclideanSpace ℝ (Fin m), ‖θ - θ₀‖ ≤ δ → ‖θ' - θ₀‖ ≤ δ → ∀ x : 𝓧,
      |Real.log (M.density θ x / M.density θ₀ x)
          - Real.log (M.density θ' x / M.density θ₀ x) - ⟪θ - θ', ℓ x⟫|
        ≤ Menv x * (‖θ - θ₀‖ + ‖θ' - θ₀‖) * ‖θ - θ'‖)
    (H_hat : ∀ n, (Fin n → 𝓧) → Matrix (Fin m) (Fin m) ℝ)
    (hH : ∀ (i j : Fin m) (ε : ℝ), 0 < ε →
      Tendsto (fun n : ℕ => (productMeasure M μ θ₀ n).real
        {ω : Fin n → 𝓧 | ε ≤ |H_hat n ω i j - J i j|}) atTop (𝓝 0))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let LR := fun n => logLRStatistic M est (fun _ _ => θ₀) n
    let W_hat := fun n => hessianWaldStatistic H_hat θ₀ est n
    let q := StatLean.HypothesisTesting.quantile
      (⇑(ProbabilityTheory.cdf (Hansen_PSE.Common.chiSquared m))) (1 - α)
    (∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => (productMeasure M μ θ₀ n).real
        {ω : Fin n → 𝓧 | ε ≤ |LR n ω - W_hat n ω|}) atTop (𝓝 0)) ∧
      WeakConverges (fun n => (productMeasure M μ θ₀ n).map (LR n))
        (Hansen_PSE.Common.chiSquared m) ∧
      Tendsto (fun n : ℕ => (productMeasure M μ θ₀ n).real
        {ω : Fin n → 𝓧 | q < LR n ω}) atTop (𝓝 α) := by
  dsimp only
  have : ∀ (θ : EuclideanSpace ℝ (Fin m)) (n : ℕ),
      IsProbabilityMeasure (productMeasure M μ θ n) :=
    fun θ n => productMeasure_isProbabilityMeasure M μ hPDF θ n
  have : NeZero m := ⟨hm.ne'⟩
  have hchi_eq : StatLean.MultipleTesting.chiSquared m = Hansen_PSE.Common.chiSquared m := rfl
  have hLR_wc : WeakConverges
      (fun n => (productMeasure M μ θ₀ n).map (logLRStatistic M est (fun _ _ => θ₀) n))
      (Hansen_PSE.Common.chiSquared m) := by
    rw [← hchi_eq]
    exact logLR_tendsto_chiSquared M μ hPDF hjoint hm θ₀ ℓ hℓ hDQM J hJ_pd hJ est hest hlin
      Menv hMenv_meas hMenv_int δ hδ henv
  have hLR_meas : ∀ n, Measurable (logLRStatistic M est (fun _ _ => θ₀) n) := by
    intro n
    unfold logLRStatistic
    refine Measurable.const_mul (Finset.univ.measurable_sum fun i _ => ?_) 2
    refine Measurable.log (Measurable.div ?_ ?_)
    · exact hjoint.comp ((hest n).prodMk (measurable_pi_apply i))
    · exact hjoint.comp (measurable_const.prodMk (measurable_pi_apply i))
  have hWald_meas : ∀ n, Measurable (waldStatistic J θ₀ est n) := by
    intro n
    unfold waldStatistic
    have hsub : Measurable (fun ω : Fin n → 𝓧 => est n ω - θ₀) := (hest n).sub measurable_const
    have hact : Continuous (fun v : EuclideanSpace ℝ (Fin m) => mulVecE J v) :=
      (Matrix.toEuclideanCLM (𝕜 := ℝ) J).continuous
    exact measurable_const.mul (hsub.inner (hact.measurable.comp hsub))
  have htrinity := trinity_asymptotically_equivalent M μ hPDF θ₀ ℓ hℓ hDQM J hJ_pd hJ
    est hest hlin Menv hMenv_meas hMenv_int δ hδ henv
  have hLR_wald : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => (productMeasure M μ θ₀ n).real
        {ω : Fin n → 𝓧 | ε ≤ |logLRStatistic M est (fun _ _ => θ₀) n ω -
          waldStatistic J θ₀ est n ω|}) atTop (𝓝 0) := by
    intro ε hε
    have h1 := htrinity.2 (ε / 2) (by positivity)
    have h2 := htrinity.1 (ε / 2) (by positivity)
    have hsum := h1.add h2
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => measureReal_nonneg) fun n => ?_
    refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
    simp only [Set.mem_ofPred_eq, mem_union] at hω ⊢
    by_contra hnot
    have hlt1 : |logLRStatistic M est (fun _ _ => θ₀) n ω - scoreStatistic J ℓ n ω| < ε / 2 :=
      not_le.mp fun h => hnot (Or.inl h)
    have hlt2 : |waldStatistic J θ₀ est n ω - scoreStatistic J ℓ n ω| < ε / 2 :=
      not_le.mp fun h => hnot (Or.inr h)
    have htri : |logLRStatistic M est (fun _ _ => θ₀) n ω - waldStatistic J θ₀ est n ω| ≤
        |logLRStatistic M est (fun _ _ => θ₀) n ω - scoreStatistic J ℓ n ω| +
          |waldStatistic J θ₀ est n ω - scoreStatistic J ℓ n ω| := by
      have : logLRStatistic M est (fun _ _ => θ₀) n ω - waldStatistic J θ₀ est n ω =
          (logLRStatistic M est (fun _ _ => θ₀) n ω - scoreStatistic J ℓ n ω) -
            (waldStatistic J θ₀ est n ω - scoreStatistic J ℓ n ω) := by ring
      rw [this]
      exact abs_sub _ _
    linarith
  obtain ⟨c_min, hc_min_pos, hc_min_le⟩ := exists_pos_quadratic_lower_bound hm hJ_pd
  have hWald_wc : WeakConverges
      (fun n => (productMeasure M μ θ₀ n).map (waldStatistic J θ₀ est n))
      (Hansen_PSE.Common.chiSquared m) := by
    rw [← hchi_eq]
    exact wald_tendsto_chiSquared M μ hPDF hm θ₀ ℓ hℓ hDQM J hJ_pd hJ est hest hlin
  have hWhat_wald : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => (productMeasure M μ θ₀ n).real
        {ω : Fin n → 𝓧 | ε ≤ |hessianWaldStatistic H_hat θ₀ est n ω -
          waldStatistic J θ₀ est n ω|}) atTop (𝓝 0) := by
    intro ε hε
    rw [Metric.tendsto_nhds]
    intro η hη
    have hcdf_top := ProbabilityTheory.tendsto_cdf_atTop (Hansen_PSE.Common.chiSquared m)
    obtain ⟨R, hR⟩ := eventually_atTop.mp
      (hcdf_top.eventually_const_lt (show 1 - η / 3 < 1 by linarith))
    set K : ℝ := max 1 (R / c_min + 1)
    have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hcK_gt : R ≤ c_min * K := by
      have h1 : R / c_min + 1 ≤ K := le_max_right _ _
      have h2 := mul_le_mul_of_nonneg_left h1 hc_min_pos.le
      rw [mul_add, mul_div_cancel₀ _ hc_min_pos.ne', mul_one] at h2
      linarith
    have htail_lt : (Hansen_PSE.Common.chiSquared m).real (Ioi (c_min * K)) < η / 3 := by
      have hRc := hR (c_min * K) hcK_gt
      rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic,
        ← ProbabilityTheory.cdf_eq_real]
      linarith
    have hbdry_K : (Hansen_PSE.Common.chiSquared m) (frontier (Ioi (c_min * K))) = 0 := by
      rw [frontier_Ioi]; exact measure_singleton _
    have hW_tail := tendsto_probReal_of_weakConverges_null_frontier
      (fun n => productMeasure M μ θ₀ n) hWald_meas hWald_wc measurableSet_Ioi hbdry_K
    have hev_W : ∀ᶠ n in atTop,
        (productMeasure M μ θ₀ n).real {ω | c_min * K < waldStatistic J θ₀ est n ω} < η / 2 :=
      hW_tail.eventually_lt_const (by linarith)
    set m_card : ℝ := (m : ℝ) ^ 2
    have hm_card_pos : 0 < m_card := by
      dsimp [m_card]; positivity
    set δ_entry : ℝ := ε / (K * m_card)
    have hδ_entry_pos : 0 < δ_entry := div_pos hε (mul_pos hK_pos hm_card_pos)
    have hsum_entry : Tendsto (fun n : ℕ =>
        ∑ i : Fin m, ∑ j : Fin m,
          (productMeasure M μ θ₀ n).real {ω | δ_entry ≤ |H_hat n ω i j - J i j|})
        atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∑ _i : Fin m, ∑ _j : Fin m, (0 : ℝ) := by simp
      rw [h0]
      exact tendsto_finsetSum Finset.univ fun i _ =>
        tendsto_finsetSum Finset.univ fun j _ => hH i j δ_entry hδ_entry_pos
    have hev_H : ∀ᶠ n in atTop,
        (∑ i : Fin m, ∑ j : Fin m,
          (productMeasure M μ θ₀ n).real {ω | δ_entry ≤ |H_hat n ω i j - J i j|}) < η / 2 :=
      hsum_entry.eventually_lt_const (by positivity)
    filter_upwards [hev_W, hev_H] with n hnW hnH
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    let B_bad : Set (Fin n → 𝓧) :=
      {ω | c_min * K < waldStatistic J θ₀ est n ω} ∪
        ⋃ i : Fin m, ⋃ j : Fin m, {ω | δ_entry ≤ |H_hat n ω i j - J i j|}
    have hsub : {ω : Fin n → 𝓧 |
        ε ≤ |hessianWaldStatistic H_hat θ₀ est n ω - waldStatistic J θ₀ est n ω|} ⊆ B_bad := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω
      by_contra hnot
      simp only [B_bad, mem_union, mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_le] at hnot
      obtain ⟨hW_le_neg, hH_lt⟩ := hnot
      have hW_le : waldStatistic J θ₀ est n ω ≤ c_min * K := not_lt.mp hW_le_neg
      let U : EuclideanSpace ℝ (Fin m) := Real.sqrt n • (est n ω - θ₀)
      have hW_quad : waldStatistic J θ₀ est n ω = ⟪U, mulVecE J U⟫ := by
        unfold waldStatistic U
        have hsmul : mulVecE J (Real.sqrt n • (est n ω - θ₀)) =
            Real.sqrt n • mulVecE J (est n ω - θ₀) :=
          (Matrix.toEuclideanCLM (𝕜 := ℝ) J).map_smul _ _
        rw [hsmul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
          Real.mul_self_sqrt (Nat.cast_nonneg n)]
      have hWhat_quad : hessianWaldStatistic H_hat θ₀ est n ω = ⟪U, mulVecE (H_hat n ω) U⟫ := by
        unfold hessianWaldStatistic U
        have hsmul : mulVecE (H_hat n ω) (Real.sqrt n • (est n ω - θ₀)) =
            Real.sqrt n • mulVecE (H_hat n ω) (est n ω - θ₀) :=
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (H_hat n ω)).map_smul _ _
        rw [hsmul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
          Real.mul_self_sqrt (Nat.cast_nonneg n)]
      have hU_sq_le : ‖U‖ ^ 2 ≤ K := by
        have h1 := hc_min_le U
        rw [← hW_quad] at h1
        exact le_of_mul_le_mul_left (h1.trans hW_le) hc_min_pos
      have hdiff_eq : hessianWaldStatistic H_hat θ₀ est n ω - waldStatistic J θ₀ est n ω =
          ∑ i : Fin m, ∑ j : Fin m, U i * (H_hat n ω i j - J i j) * U j := by
        rw [hWhat_quad, hW_quad]
        have hsub_map : mulVecE (H_hat n ω) U - mulVecE J U = mulVecE (H_hat n ω - J) U := by
          change Matrix.toEuclideanCLM (𝕜 := ℝ) (H_hat n ω) U -
              Matrix.toEuclideanCLM (𝕜 := ℝ) J U =
            Matrix.toEuclideanCLM (𝕜 := ℝ) (H_hat n ω - J) U
          rw [map_sub, sub_apply]
        rw [← inner_sub_right, hsub_map, PiLp.inner_apply]
        simp only [mulVecE, WithLp.equiv_symm_apply, WithLp.equiv_apply, Matrix.mulVec,
          dotProduct, Matrix.sub_apply, RCLike.inner_apply, conj_trivial]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        change (H_hat n ω i j - J i j) * U j * U i = U i * (H_hat n ω i j - J i j) * U j
        ring
      have hcoord_le : ∀ i : Fin m, |U i| ≤ ‖U‖ := fun i => by
        rw [← Real.norm_eq_abs]
        exact PiLp.norm_apply_le U i
      have habs_lt : |hessianWaldStatistic H_hat θ₀ est n ω - waldStatistic J θ₀ est n ω| < ε := by
        rw [hdiff_eq]
        have hsum_le :
            |∑ i : Fin m, ∑ j : Fin m, U i * (H_hat n ω i j - J i j) * U j| ≤
              ∑ i : Fin m, ∑ j : Fin m, |U i| * |H_hat n ω i j - J i j| * |U j| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [abs_mul, abs_mul]
        have hterm_le :
            (∑ i : Fin m, ∑ j : Fin m, |U i| * |H_hat n ω i j - J i j| * |U j|) <
              ∑ _i : Fin m, ∑ _j : Fin m, δ_entry * K := by
          refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ?_
          refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => ?_
          have hij : |H_hat n ω i j - J i j| < δ_entry := hH_lt i j
          have hUiUj : |U i| * |U j| ≤ K := by
            calc |U i| * |U j| ≤ ‖U‖ * ‖U‖ :=
                  mul_le_mul (hcoord_le i) (hcoord_le j) (abs_nonneg _) (norm_nonneg _)
              _ = ‖U‖ ^ 2 := (sq ‖U‖).symm
              _ ≤ K := hU_sq_le
          by_cases hU0 : |U i| * |U j| = 0
          · have : |U i| * |H_hat n ω i j - J i j| * |U j| = 0 := by
              have : |U i| * |H_hat n ω i j - J i j| * |U j| =
                  (|U i| * |U j|) * |H_hat n ω i j - J i j| := by ring
              rw [this, hU0, zero_mul]
            rw [this]
            positivity
          · have hU_pos : 0 < |U i| * |U j| :=
              lt_of_le_of_ne (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Ne.symm hU0)
            calc |U i| * |H_hat n ω i j - J i j| * |U j|
                = |H_hat n ω i j - J i j| * (|U i| * |U j|) := by ring
              _ < δ_entry * (|U i| * |U j|) := mul_lt_mul_of_pos_right hij hU_pos
              _ ≤ δ_entry * K := mul_le_mul_of_nonneg_left hUiUj hδ_entry_pos.le
        have hrhs : (∑ _i : Fin m, ∑ _j : Fin m, δ_entry * K) = ε := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            δ_entry, m_card]
          field_simp [hK_pos.ne', hm_card_pos.ne']
        linarith
      exact not_lt_of_ge hω habs_lt
    have hiU : (productMeasure M μ θ₀ n).real
        (⋃ i : Fin m, ⋃ j : Fin m, {ω | δ_entry ≤ |H_hat n ω i j - J i j|}) ≤
        ∑ i : Fin m, ∑ j : Fin m,
          (productMeasure M μ θ₀ n).real {ω | δ_entry ≤ |H_hat n ω i j - J i j|} := by
      refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun i _ => ?_)
      exact measureReal_iUnion_fintype_le _
    have hB_le : (productMeasure M μ θ₀ n).real B_bad ≤
        (productMeasure M μ θ₀ n).real {ω | c_min * K < waldStatistic J θ₀ est n ω} +
          ∑ i : Fin m, ∑ j : Fin m,
            (productMeasure M μ θ₀ n).real {ω | δ_entry ≤ |H_hat n ω i j - J i j|} := by
      have hu := measureReal_union_le (μ := productMeasure M μ θ₀ n)
        {ω | c_min * K < waldStatistic J θ₀ est n ω}
        (⋃ i : Fin m, ⋃ j : Fin m, {ω | δ_entry ≤ |H_hat n ω i j - J i j|})
      linarith
    calc (productMeasure M μ θ₀ n).real
          {ω | ε ≤ |hessianWaldStatistic H_hat θ₀ est n ω - waldStatistic J θ₀ est n ω|}
        ≤ (productMeasure M μ θ₀ n).real B_bad := measureReal_mono hsub
      _ < η / 2 + η / 2 := lt_of_le_of_lt hB_le (add_lt_add hnW hnH)
      _ = η := add_halves η
  have hpart1 : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => (productMeasure M μ θ₀ n).real
        {ω : Fin n → 𝓧 | ε ≤ |logLRStatistic M est (fun _ _ => θ₀) n ω -
          hessianWaldStatistic H_hat θ₀ est n ω|}) atTop (𝓝 0) := by
    intro ε hε
    have h1 := hLR_wald (ε / 2) (by positivity)
    have h2 := hWhat_wald (ε / 2) (by positivity)
    have hsum := h1.add h2
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => measureReal_nonneg) fun n => ?_
    refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
    simp only [Set.mem_ofPred_eq, mem_union] at hω ⊢
    by_contra hnot
    have hlt1 : |logLRStatistic M est (fun _ _ => θ₀) n ω - waldStatistic J θ₀ est n ω| < ε / 2 :=
      not_le.mp fun h => hnot (Or.inl h)
    have hlt2 : |hessianWaldStatistic H_hat θ₀ est n ω - waldStatistic J θ₀ est n ω| < ε / 2 :=
      not_le.mp fun h => hnot (Or.inr h)
    have htri : |logLRStatistic M est (fun _ _ => θ₀) n ω -
        hessianWaldStatistic H_hat θ₀ est n ω| ≤
        |logLRStatistic M est (fun _ _ => θ₀) n ω - waldStatistic J θ₀ est n ω| +
          |hessianWaldStatistic H_hat θ₀ est n ω - waldStatistic J θ₀ est n ω| := by
      have : logLRStatistic M est (fun _ _ => θ₀) n ω - hessianWaldStatistic H_hat θ₀ est n ω =
          (logLRStatistic M est (fun _ _ => θ₀) n ω - waldStatistic J θ₀ est n ω) -
            (hessianWaldStatistic H_hat θ₀ est n ω - waldStatistic J θ₀ est n ω) := by ring
      rw [this]
      exact abs_sub _ _
    linarith
  set q : ℝ := StatLean.HypothesisTesting.quantile
    (⇑(ProbabilityTheory.cdf (Hansen_PSE.Common.chiSquared m))) (1 - α)
  have hbdry_q : (Hansen_PSE.Common.chiSquared m) (frontier (Ioi q)) = 0 := by
    rw [frontier_Ioi]; exact measure_singleton q
  have hport := tendsto_probReal_of_weakConverges_null_frontier
    (fun n => productMeasure M μ θ₀ n) hLR_meas hLR_wc measurableSet_Ioi hbdry_q
  have hchi_tail : (Hansen_PSE.Common.chiSquared m).real (Ioi q) = α := by
    have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hcont : Continuous (ProbabilityTheory.cdf (Hansen_PSE.Common.chiSquared m)) :=
      Hansen_PSE.Common.continuous_cdf_chiSqReal hm_r
    exact (theorem_13_1 (Hansen_PSE.Common.chiSquared m) hα0 hα1).2.2 hcont.continuousAt
  rw [hchi_tail] at hport
  exact ⟨hpart1, hLR_wc, hport⟩

private lemma asymptoticallyEquivalent_indicator_gt_of_sub_tendstoInMeasure
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    {A B : ∀ n, Ω n → ℝ} (hBm : ∀ n, Measurable (B n))
    {ν : Measure ℝ} [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (hB_wc : WeakConverges (fun n => (P n).map (B n)) ν)
    (hAB : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => (P n).real {ω | ε ≤ |A n ω - B n ω|}) atTop (𝓝 0))
    (t : ℝ) :
    AsymptoticallyEquivalentTests P
      (fun n => Set.indicator {ω | t < A n ω} (1 : Ω n → ℝ))
      (fun n => Set.indicator {ω | t < B n ω} (1 : Ω n → ℝ)) := by
  unfold AsymptoticallyEquivalentTests
  rw [Metric.tendsto_nhds]
  intro η hη
  let I_seq : ℕ → Set ℝ := fun m => Ioo (t - ((m : ℝ) + 1)⁻¹) (t + ((m : ℝ) + 1)⁻¹)
  have hanti : Antitone I_seq := by
    intro m₁ m₂ hm x hx
    have hinv : ((m₂ : ℝ) + 1)⁻¹ ≤ ((m₁ : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hinter : (⋂ m : ℕ, I_seq m) = {t} := by
    ext x
    simp only [mem_iInter, I_seq, mem_Ioo, mem_singleton_iff]
    constructor
    · intro hx
      by_contra hne
      have habs : 0 < |x - t| := abs_pos.mpr (sub_ne_zero.mpr hne)
      obtain ⟨m, hm⟩ := exists_nat_gt (|x - t|⁻¹)
      have hpos_m : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hinv_lt : ((m : ℝ) + 1)⁻¹ < |x - t| := by
        rw [inv_lt_comm₀ hpos_m habs]
        linarith
      have hxm := hx m
      have habs_lt : |x - t| < ((m : ℝ) + 1)⁻¹ := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
      linarith
    · rintro rfl m
      have hp : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
      exact ⟨by linarith, by linarith⟩
  have htend_I : Tendsto (fun m => (ν (I_seq m)).toReal) atTop (𝓝 0) := by
    have h1 := tendsto_measure_iInter_atTop (fun m => measurableSet_Ioo.nullMeasurableSet)
      hanti ⟨0, measure_ne_top ν _⟩
    rw [hinter, measure_singleton] at h1
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    rw [ENNReal.toReal_zero] at h2
    exact h2.congr fun _ => rfl
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp (htend_I.eventually_lt_const (u := η / 3) (by positivity))
  set r : ℝ := ((m₀ : ℝ) + 1)⁻¹
  have hr_pos : 0 < r := by positivity
  have hν_Ioo : ν.real (Ioo (t - r) (t + r)) < η / 3 := hm₀ m₀ le_rfl
  have hbdry : ν (frontier (Ioo (t - r) (t + r))) = 0 := by
    have hsub : frontier (Ioo (t - r) (t + r)) ⊆ {t - r} ∪ {t + r} := by
      intro x hx
      rw [frontier, Set.mem_sdiff, isOpen_Ioo.interior_eq, closure_Ioo (by linarith : t - r ≠ t + r)] at hx
      rcases eq_or_lt_of_le hx.1.1 with h1 | h1
      · exact Or.inl h1.symm
      · rcases eq_or_lt_of_le hx.1.2 with h2 | h2
        · exact Or.inr h2
        · exfalso; exact hx.2 ⟨h1, h2⟩
    refine measure_mono_null hsub (le_antisymm ?_ zero_le)
    calc ν ({t - r} ∪ {t + r}) ≤ ν {t - r} + ν {t + r} := measure_union_le _ _
      _ = 0 := by simp
  have hport := tendsto_probReal_of_weakConverges_null_frontier P hBm hB_wc measurableSet_Ioo hbdry
  have hev_B : ∀ᶠ n in atTop, (P n).real (B n ⁻¹' Ioo (t - r) (t + r)) < η / 2 :=
    hport.eventually_lt_const (by linarith)
  have hev_AB : ∀ᶠ n in atTop, (P n).real {ω | r / 2 ≤ |A n ω - B n ω|} < η / 2 :=
    (hAB (r / 2) (by positivity)).eventually_lt_const (by positivity)
  filter_upwards [hev_AB, hev_B] with n hnAB hnB
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hsub : {ω | Set.indicator {ω' | t < A n ω'} (1 : Ω n → ℝ) ω ≠
      Set.indicator {ω' | t < B n ω'} (1 : Ω n → ℝ) ω} ⊆
      {ω | r / 2 ≤ |A n ω - B n ω|} ∪ B n ⁻¹' Ioo (t - r) (t + r) := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    by_contra hnot
    simp only [mem_union, Set.mem_ofPred_eq, mem_preimage, mem_Ioo, not_or, not_le] at hnot
    obtain ⟨hdiff_lt, hnot_Ioo⟩ := hnot
    have habs := abs_lt.mp hdiff_lt
    by_cases hA : t < A n ω
    · by_cases hB : t < B n ω
      · have h1 : Set.indicator {ω' | t < A n ω'} (1 : Ω n → ℝ) ω = 1 := Set.indicator_of_mem hA 1
        have h2 : Set.indicator {ω' | t < B n ω'} (1 : Ω n → ℝ) ω = 1 := Set.indicator_of_mem hB 1
        exact hω (h1.trans h2.symm)
      · have hBle : B n ω ≤ t := not_lt.mp hB
        exact hnot_Ioo ⟨by linarith, by linarith⟩
    · by_cases hB : t < B n ω
      · have hAle : A n ω ≤ t := not_lt.mp hA
        exact hnot_Ioo ⟨by linarith, by linarith⟩
      · have h1 : Set.indicator {ω' | t < A n ω'} (1 : Ω n → ℝ) ω = 0 := Set.indicator_of_notMem hA 1
        have h2 : Set.indicator {ω' | t < B n ω'} (1 : Ω n → ℝ) ω = 0 := Set.indicator_of_notMem hB 1
        exact hω (h1.trans h2.symm)
  calc (P n).real {ω | Set.indicator {ω' | t < A n ω'} (1 : Ω n → ℝ) ω ≠
        Set.indicator {ω' | t < B n ω'} (1 : Ω n → ℝ) ω}
      ≤ (P n).real ({ω | r / 2 ≤ |A n ω - B n ω|} ∪ B n ⁻¹' Ioo (t - r) (t + r)) :=
        measureReal_mono hsub
    _ ≤ (P n).real {ω | r / 2 ≤ |A n ω - B n ω|} +
        (P n).real (B n ⁻¹' Ioo (t - r) (t + r)) := measureReal_union_le _ _
    _ < η / 2 + η / 2 := add_lt_add hnAB hnB
    _ = η := add_halves η

/-- PSE Theorem 13.7.
Asymptotic equivalence of the scalar (`m = 1`) likelihood ratio test `1{LR_n > c²}` and two-sided
t-test `1{|T_n| > c}` (`c > 0`, `T_n = (θ̂_n - θ₀) / √V̂_n` with `n * V̂_n →p J(θ₀)⁻¹`): under the
regularity conditions of Theorem 13.6, `P_{θ₀}^n(1{LR_n > c²} ≠ 1{|T_n| > c}) → 0`. -/
theorem theorem_13_7 {𝓧 : Type*} [MeasurableSpace 𝓧]
    (M : ParametricFamily 𝓧 (EuclideanSpace ℝ (Fin 1))) (μ : Measure 𝓧) [SigmaFinite μ]
    (hPDF : IsPDFOf M μ)
    (hjoint : Measurable (Function.uncurry M.density))
    (θ₀ : EuclideanSpace ℝ (Fin 1))
    (ℓ : 𝓧 → EuclideanSpace ℝ (Fin 1)) (hℓ : Measurable ℓ)
    (hDQM : DifferentiableQuadraticMean M μ θ₀ ℓ)
    (J : Matrix (Fin 1) (Fin 1) ℝ) (hJ_pd : J.PosDef)
    (hJ : ∀ u v : EuclideanSpace ℝ (Fin 1), fisherInformation M μ θ₀ ℓ u v = ⟪u, mulVecE J v⟫)
    (est : ∀ n, (Fin n → 𝓧) → EuclideanSpace ℝ (Fin 1)) (hest : ∀ n, Measurable (est n))
    (hlin : IsAsymptoticallyLinear M μ θ₀ ℓ J est)
    (Menv : 𝓧 → ℝ) (hMenv_meas : Measurable Menv)
    (hMenv_int : Integrable Menv (μ.withDensity fun x => ENNReal.ofReal (M.density θ₀ x)))
    (δ : ℝ) (hδ : 0 < δ)
    (henv : ∀ θ θ' : EuclideanSpace ℝ (Fin 1), ‖θ - θ₀‖ ≤ δ → ‖θ' - θ₀‖ ≤ δ → ∀ x : 𝓧,
      |Real.log (M.density θ x / M.density θ₀ x)
          - Real.log (M.density θ' x / M.density θ₀ x) - ⟪θ - θ', ℓ x⟫|
        ≤ Menv x * (‖θ - θ₀‖ + ‖θ' - θ₀‖) * ‖θ - θ'‖)
    (V_hat : ∀ n, (Fin n → 𝓧) → ℝ) (_hV_meas : ∀ n, Measurable (V_hat n))
    (hV : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => (productMeasure M μ θ₀ n).real
        {ω : Fin n → 𝓧 | ε ≤ |(n : ℝ) * V_hat n ω - (J 0 0)⁻¹|}) atTop (𝓝 0))
    {c : ℝ} (hc : 0 < c) :
    let LR := fun n => logLRStatistic M est (fun _ _ => θ₀) n
    let T_n := fun n (ω : Fin n → 𝓧) => (est n ω 0 - θ₀ 0) / Real.sqrt (V_hat n ω)
    AsymptoticallyEquivalentTests
      (fun n => productMeasure M μ θ₀ n)
      (fun n => Set.indicator {ω | c ^ 2 < LR n ω} (1 : (Fin n → 𝓧) → ℝ))
      (fun n => Set.indicator {ω | c < |T_n n ω|} (1 : (Fin n → 𝓧) → ℝ)) := by
  dsimp only
  have : ∀ (θ : EuclideanSpace ℝ (Fin 1)) (n : ℕ),
      IsProbabilityMeasure (productMeasure M μ θ n) :=
    fun θ n => productMeasure_isProbabilityMeasure M μ hPDF θ n
  have hJ00_pos : 0 < J 0 0 := by
    let e0 : Fin 1 → ℝ := fun _ => 1
    have he0_ne : e0 ≠ 0 := fun h => by have := congrFun h 0; norm_num [e0] at this
    have hp := hJ_pd.dotProduct_mulVec_pos he0_ne
    simpa [e0, dotProduct, Matrix.mulVec] using hp
  let H_hat : ∀ n, (Fin n → 𝓧) → Matrix (Fin 1) (Fin 1) ℝ :=
    fun n ω _ _ => ((n : ℝ) * V_hat n ω)⁻¹
  have hH_cons : ∀ (i j : Fin 1) (ε : ℝ), 0 < ε →
      Tendsto (fun n : ℕ => (productMeasure M μ θ₀ n).real
        {ω : Fin n → 𝓧 | ε ≤ |H_hat n ω i j - J i j|}) atTop (𝓝 0) := by
    intro i j ε hε
    fin_cases i; fin_cases j
    set v₀ : ℝ := (J 0 0)⁻¹
    have hv₀_pos : 0 < v₀ := inv_pos.mpr hJ00_pos
    have hcont_inv : ContinuousAt Inv.inv v₀ := continuousAt_inv₀ hv₀_pos.ne'
    obtain ⟨η, hη_pos, hball⟩ := Metric.continuousAt_iff.mp hcont_inv (ε / 2) (by positivity)
    have hev := hV (min (η / 2) (v₀ / 2)) (lt_min (by positivity) (by positivity))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hev
      (fun _ => measureReal_nonneg) fun n => measureReal_mono fun ω hω => ?_
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hlt
    have hdist_lt : |(n : ℝ) * V_hat n ω - v₀| < η := by
      have h1 := not_le.mp hlt
      have h2 : min (η / 2) (v₀ / 2) ≤ η / 2 := min_le_left _ _
      linarith
    have hd : dist ((n : ℝ) * V_hat n ω) v₀ < η := by
      rwa [Real.dist_eq]
    have hinv_lt : |((n : ℝ) * V_hat n ω)⁻¹ - v₀⁻¹| < ε / 2 := by
      have hb := hball hd
      rwa [Real.dist_eq] at hb
    rw [show v₀⁻¹ = J 0 0 from inv_inv (J 0 0)] at hinv_lt
    dsimp [H_hat] at hω
    linarith
  obtain ⟨hLR_What, hLR_wc, _⟩ := theorem_13_6 M μ hPDF hjoint Nat.one_pos θ₀ ℓ hℓ hDQM J hJ_pd hJ
    est hest hlin Menv hMenv_meas hMenv_int δ hδ henv H_hat hH_cons
    (α := 1 / 2) (by norm_num) (by norm_num)
  let T_sq : ∀ n, (Fin n → 𝓧) → ℝ :=
    fun n ω => ((est n ω 0 - θ₀ 0) / Real.sqrt (V_hat n ω)) ^ 2
  have hTsq_What : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => (productMeasure M μ θ₀ n).real
        {ω : Fin n → 𝓧 | ε ≤ |T_sq n ω - hessianWaldStatistic H_hat θ₀ est n ω|})
        atTop (𝓝 0) := by
    intro ε _hε
    set v₀ : ℝ := (J 0 0)⁻¹
    have hv₀_pos : 0 < v₀ := inv_pos.mpr hJ00_pos
    have hev := hV (v₀ / 2) (by positivity)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hev
      (fun _ => measureReal_nonneg) fun n => measureReal_mono fun ω hω => ?_
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hlt
    have habs := abs_lt.mp (not_le.mp hlt)
    have hnV_pos : 0 < (n : ℝ) * V_hat n ω := by linarith
    have hn_pos : (0 : ℝ) < n := by
      by_contra hn0
      have h0 : (n : ℝ) = 0 := le_antisymm (not_lt.mp hn0) (Nat.cast_nonneg n)
      rw [h0, zero_mul] at hnV_pos
      exact lt_irrefl 0 hnV_pos
    have hV_pos : 0 < V_hat n ω := pos_of_mul_pos_right hnV_pos hn_pos.le
    have hWhat_eq : hessianWaldStatistic H_hat θ₀ est n ω = T_sq n ω := by
      unfold hessianWaldStatistic T_sq H_hat
      rw [PiLp.inner_apply]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        mulVecE, WithLp.equiv_symm_apply, WithLp.equiv_apply, Matrix.mulVec, dotProduct,
        RCLike.inner_apply, conj_trivial]
      change (n : ℝ) * ((((n : ℝ) * V_hat n ω)⁻¹ * (est n ω 0 - θ₀ 0)) * (est n ω 0 - θ₀ 0)) =
        ((est n ω 0 - θ₀ 0) / Real.sqrt (V_hat n ω)) ^ 2
      rw [div_pow, Real.sq_sqrt hV_pos.le]
      field_simp [hn_pos.ne', hV_pos.ne']
    rw [hWhat_eq, sub_self, abs_zero] at hω
    linarith
  have hLR_Tsq : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => (productMeasure M μ θ₀ n).real
        {ω : Fin n → 𝓧 | ε ≤ |T_sq n ω - logLRStatistic M est (fun _ _ => θ₀) n ω|})
        atTop (𝓝 0) := by
    intro ε hε
    have h1 := hTsq_What (ε / 2) (by positivity)
    have h2 := hLR_What (ε / 2) (by positivity)
    have hsum := h1.add h2
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => measureReal_nonneg) fun n => ?_
    refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
    simp only [Set.mem_ofPred_eq, mem_union] at hω ⊢
    by_contra hnot
    have hlt1 : |T_sq n ω - hessianWaldStatistic H_hat θ₀ est n ω| < ε / 2 :=
      not_le.mp fun h => hnot (Or.inl h)
    have hlt2 : |logLRStatistic M est (fun _ _ => θ₀) n ω -
        hessianWaldStatistic H_hat θ₀ est n ω| < ε / 2 :=
      not_le.mp fun h => hnot (Or.inr h)
    have htri : |T_sq n ω - logLRStatistic M est (fun _ _ => θ₀) n ω| ≤
        |T_sq n ω - hessianWaldStatistic H_hat θ₀ est n ω| +
          |logLRStatistic M est (fun _ _ => θ₀) n ω - hessianWaldStatistic H_hat θ₀ est n ω| := by
      have : T_sq n ω - logLRStatistic M est (fun _ _ => θ₀) n ω =
          (T_sq n ω - hessianWaldStatistic H_hat θ₀ est n ω) -
            (logLRStatistic M est (fun _ _ => θ₀) n ω - hessianWaldStatistic H_hat θ₀ est n ω) := by
        ring
      rw [this]
      exact abs_sub _ _
    linarith
  have hLR_meas : ∀ n, Measurable (logLRStatistic M est (fun _ _ => θ₀) n) := by
    intro n
    unfold logLRStatistic
    refine Measurable.const_mul (Finset.univ.measurable_sum fun i _ => ?_) 2
    refine Measurable.log (Measurable.div ?_ ?_)
    · exact hjoint.comp ((hest n).prodMk (measurable_pi_apply i))
    · exact hjoint.comp (measurable_const.prodMk (measurable_pi_apply i))
  have hequiv := asymptoticallyEquivalent_indicator_gt_of_sub_tendstoInMeasure
    (fun n => productMeasure M μ θ₀ n) hLR_meas hLR_wc hLR_Tsq (c ^ 2)
  have hset_eq : ∀ n, {ω : Fin n → 𝓧 | c ^ 2 < T_sq n ω} =
      {ω : Fin n → 𝓧 | c < |(est n ω 0 - θ₀ 0) / Real.sqrt (V_hat n ω)|} := by
    intro n
    ext ω
    simp only [Set.mem_ofPred_eq, T_sq]
    rw [sq_lt_sq, abs_of_pos hc]
  unfold AsymptoticallyEquivalentTests at hequiv ⊢
  refine hequiv.congr fun n => ?_
  dsimp only
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, hset_eq n]
  exact ne_comm

/-- PSE Theorem 13.8.
Gaussian log-likelihood `-(n / 2) log(2 π σ²) - (1 / (2 σ²)) ∑_{i=1}^n (x_i - μ)²` for an i.i.d.
normal sample `x : Fin n → ℝ`. -/
def normalLogLik {n : ℕ} (x : Fin n → ℝ) (μ s2 : ℝ) : ℝ :=
  -((n : ℝ) / 2) * Real.log (2 * Real.pi * s2) -
    (1 / (2 * s2)) * ∑ i : Fin n, (x i - μ) ^ 2

/-- PSE Theorem 13.8.
Normal-mean likelihood ratio statistic `2 (ℓ_n(X̄_n, σ̂²) - ℓ_n(μ₀, σ̃²))`, where `σ̂²` is the
unrestricted MLE (`pluginSampleVar`) and `σ̃²` is the restricted MLE (`knownMeanSampleVar X μ₀`). -/
def normalLRStat {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (μ₀ : ℝ) (ω : Ω) : ℝ :=
  2 * (normalLogLik (fun i => X i ω) (Hansen_PSE.Ch06.sampleMean X ω)
        (Hansen_PSE.Ch06.pluginSampleVar X ω) -
      normalLogLik (fun i => X i ω) μ₀ (Hansen_PSE.Ch06.knownMeanSampleVar X μ₀ ω))

/-- PSE Theorem 13.8.
Exact maximization of the restricted Gaussian log-likelihood `s2 ↦ normalLogLik x μ₀ s2` over
`s2 > 0` at `σ̃² = knownMeanSampleVar x μ₀` whenever `σ̃² > 0`. -/
theorem normalLogLik_le_restricted {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (μ₀ : ℝ)
    {s2 : ℝ} (hs2 : 0 < s2)
    (hσ_tilde : 0 < Hansen_PSE.Ch06.knownMeanSampleVar (fun i y => y i) μ₀ x) :
    normalLogLik x μ₀ s2 ≤
      normalLogLik x μ₀ (Hansen_PSE.Ch06.knownMeanSampleVar (fun i y => y i) μ₀ x) := by
  set s_tilde := Hansen_PSE.Ch06.knownMeanSampleVar (fun i y => y i) μ₀ x
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum_eq : (∑ i : Fin n, (x i - μ₀) ^ 2) = (n : ℝ) * s_tilde := by
    dsimp [s_tilde, Hansen_PSE.Ch06.knownMeanSampleVar]
    field_simp [hn_pos.ne']
  have hlog_sub : Real.log (2 * Real.pi * s_tilde) - Real.log (2 * Real.pi * s2) =
      Real.log (s_tilde / s2) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp [Real.pi_pos.ne', hs2.ne']
  have hdiff : normalLogLik x μ₀ s2 - normalLogLik x μ₀ s_tilde =
      ((n : ℝ) / 2) * (Real.log (s_tilde / s2) - (s_tilde / s2 - 1)) := by
    unfold normalLogLik
    rw [hsum_eq]
    have h1 : -((n : ℝ) / 2) * Real.log (2 * Real.pi * s2) - 1 / (2 * s2) * ((n : ℝ) * s_tilde) -
        (-((n : ℝ) / 2) * Real.log (2 * Real.pi * s_tilde) -
          1 / (2 * s_tilde) * ((n : ℝ) * s_tilde)) =
        ((n : ℝ) / 2) * (Real.log (2 * Real.pi * s_tilde) - Real.log (2 * Real.pi * s2)) +
          ((n : ℝ) / 2) * (1 - s_tilde / s2) := by
      field_simp [hs2.ne', hσ_tilde.ne']
      ring
    rw [h1, hlog_sub]
    ring
  have hlog_ineq : Real.log (s_tilde / s2) ≤ s_tilde / s2 - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hσ_tilde hs2)
  nlinarith

/-- PSE Theorem 13.8.
Exact joint maximization of the unrestricted Gaussian log-likelihood `(μ, s2) ↦ normalLogLik x μ s2`
over `μ ∈ ℝ` and `s2 > 0` at `(X̄_n, σ̂²)` whenever `σ̂² > 0`. -/
theorem normalLogLik_le_unrestricted {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (μ : ℝ)
    {s2 : ℝ} (hs2 : 0 < s2)
    (hσ_hat : 0 < Hansen_PSE.Ch06.pluginSampleVar (fun i y => y i) x) :
    normalLogLik x μ s2 ≤
      normalLogLik x (Hansen_PSE.Ch06.sampleMean (fun i y => y i) x)
        (Hansen_PSE.Ch06.pluginSampleVar (fun i y => y i) x) := by
  set xbar := Hansen_PSE.Ch06.sampleMean (fun i y => y i) x
  have hstep1 : normalLogLik x μ s2 ≤ normalLogLik x xbar s2 := by
    unfold normalLogLik
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hid := Hansen_PSE.Ch06.pluginSampleVar_eq_sub hn (fun i y => y i) μ x
    unfold Hansen_PSE.Ch06.pluginSampleVar Hansen_PSE.Ch06.knownMeanSampleVar at hid
    have hsum_ge : (∑ i : Fin n, (x i - xbar) ^ 2) ≤ ∑ i : Fin n, (x i - μ) ^ 2 := by
      have hm := congrArg ((n : ℝ) * ·) hid
      field_simp [hn_pos.ne'] at hm
      have hsq : 0 ≤ (n : ℝ) * (xbar - μ) ^ 2 := by positivity
      linarith
    have h1 : (1 / (2 * s2)) * ∑ i : Fin n, (x i - xbar) ^ 2 ≤
        (1 / (2 * s2)) * ∑ i : Fin n, (x i - μ) ^ 2 :=
      mul_le_mul_of_nonneg_left hsum_ge (by positivity)
    linarith
  have hhat_eq : Hansen_PSE.Ch06.pluginSampleVar (fun i y => y i) x =
      Hansen_PSE.Ch06.knownMeanSampleVar (fun i y => y i) xbar x := rfl
  exact hstep1.trans (hhat_eq ▸ normalLogLik_le_restricted hn x xbar hs2 (hhat_eq ▸ hσ_hat))

/-- PSE Theorem 13.8.
Exact finite-sample normal likelihood ratio test: for `n ≥ 2` and i.i.d. `X_i ~ N(μ₀, σ²)`
(`v = σ² > 0`), with `T = tStat X μ₀`, `q = quantile (cdf (studentT (n - 1))) (1 - α / 2)`, and
`c_α = n log(1 + q² / (n - 1))`:
1. `normalLRStat X μ₀ = n * log(1 + T² / (n - 1))` almost surely under `P`,
2. `{normalLRStat X μ₀ > c_α}` coincides almost surely with `{|T| > q}`,
3. the exact finite-sample rejection probability `P.real {ω | c_α < normalLRStat X μ₀ ω}` equals `α`
   for every `v > 0`. -/
theorem theorem_13_8 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → ℝ} (hm : ∀ i : Fin n, Measurable (X i))
    {μ₀ : ℝ} {v : ℝ≥0} (hv : 0 < v)
    (hind : iIndepFun X P) (hX : ∀ i : Fin n, HasLaw (X i) (gaussianReal μ₀ v) P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let T := tStat X μ₀
    let q := StatLean.HypothesisTesting.quantile
      (⇑(ProbabilityTheory.cdf (Hansen_PSE.Common.studentT ((n : ℝ) - 1)))) (1 - α / 2)
    let c_α := (n : ℝ) * Real.log (1 + q ^ 2 / ((n : ℝ) - 1))
    (∀ᵐ ω ∂P, normalLRStat X μ₀ ω = (n : ℝ) * Real.log (1 + T ω ^ 2 / ((n : ℝ) - 1))) ∧
      (∀ᵐ ω ∂P, (c_α < normalLRStat X μ₀ ω ↔ q < |T ω|)) ∧
      P.real {ω | c_α < normalLRStat X μ₀ ω} = α := by
  dsimp only
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hn_pos : 0 < n := by omega
  have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hv_real : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  obtain ⟨_, hchi_law, _⟩ := Hansen_PSE.Ch06.theorem_6_12 P hn hm hv hind hX
  let Q_stat : Ω → ℝ := fun ω => ((n : ℝ) - 1) * Hansen_PSE.Ch06.sampleVar X ω / (v : ℝ)
  have hQ_meas : Measurable Q_stat :=
    ((Hansen_PSE.Ch06.measurable_sampleVar hm).const_mul ((n : ℝ) - 1)).div_const (v : ℝ)
  have hs_pos_ae : ∀ᵐ ω ∂P, 0 < Hansen_PSE.Ch06.sampleVar X ω := by
    have h0 : P (Q_stat ⁻¹' Iic 0) = 0 := by
      rw [← Measure.map_apply hQ_meas measurableSet_Iic, hchi_law]
      have hk_pos : 0 < (n - 1 : ℕ) := by omega
      exact Hansen_PSE.Common.chiSqReal_Iic_zero (Nat.cast_pos.mpr hk_pos)
    refine ae_iff.mpr (measure_mono_null (fun ω hω => ?_) h0)
    simp only [Set.mem_ofPred_eq, mem_preimage, mem_Iic] at hω ⊢
    have hs_le : Hansen_PSE.Ch06.sampleVar X ω ≤ 0 := not_lt.mp hω
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hn1_pos.le hs_le) hv_real.le
  set T : Ω → ℝ := tStat X μ₀
  have hLR_ae : ∀ᵐ ω ∂P,
      normalLRStat X μ₀ ω = (n : ℝ) * Real.log (1 + T ω ^ 2 / ((n : ℝ) - 1)) := by
    filter_upwards [hs_pos_ae] with ω hs_pos
    set s2 := Hansen_PSE.Ch06.sampleVar X ω
    set shat2 := Hansen_PSE.Ch06.pluginSampleVar X ω
    set stilde2 := Hansen_PSE.Ch06.knownMeanSampleVar X μ₀ ω
    have hshat_eq : shat2 = ((n : ℝ) - 1) / (n : ℝ) * s2 := by
      dsimp [shat2, s2, Hansen_PSE.Ch06.pluginSampleVar, Hansen_PSE.Ch06.sampleVar]
      field_simp [hn_rpos.ne', hn1_pos.ne']
    have hshat_pos : 0 < shat2 := by rw [hshat_eq]; positivity
    have hid_var := Hansen_PSE.Ch06.pluginSampleVar_eq_sub hn_pos X μ₀ ω
    have hstilde_eq : stilde2 = shat2 + (Hansen_PSE.Ch06.sampleMean X ω - μ₀) ^ 2 := by
      dsimp [stilde2, shat2] at *
      linarith
    have hstilde_pos : 0 < stilde2 := by
      rw [hstilde_eq]
      nlinarith [sq_nonneg (Hansen_PSE.Ch06.sampleMean X ω - μ₀)]
    have hsum_hat : (∑ i : Fin n, (X i ω - Hansen_PSE.Ch06.sampleMean X ω) ^ 2) = (n : ℝ) * shat2 := by
      dsimp [shat2, Hansen_PSE.Ch06.pluginSampleVar]
      field_simp [hn_rpos.ne']
    have hsum_tilde : (∑ i : Fin n, (X i ω - μ₀) ^ 2) = (n : ℝ) * stilde2 := by
      dsimp [stilde2, Hansen_PSE.Ch06.knownMeanSampleVar]
      field_simp [hn_rpos.ne']
    have hLR_ratio : normalLRStat X μ₀ ω = (n : ℝ) * Real.log (stilde2 / shat2) := by
      unfold normalLRStat normalLogLik
      change 2 * (-((n : ℝ) / 2) * Real.log (2 * Real.pi * shat2) -
          1 / (2 * shat2) * ∑ i : Fin n, (X i ω - Hansen_PSE.Ch06.sampleMean X ω) ^ 2 -
        (-((n : ℝ) / 2) * Real.log (2 * Real.pi * stilde2) -
          1 / (2 * stilde2) * ∑ i : Fin n, (X i ω - μ₀) ^ 2)) = _
      rw [hsum_hat, hsum_tilde]
      have hsimp :
          2 * (-((n : ℝ) / 2) * Real.log (2 * Real.pi * shat2) - 1 / (2 * shat2) * ((n : ℝ) * shat2) -
            (-((n : ℝ) / 2) * Real.log (2 * Real.pi * stilde2) -
              1 / (2 * stilde2) * ((n : ℝ) * stilde2))) =
          (n : ℝ) * (Real.log (2 * Real.pi * stilde2) - Real.log (2 * Real.pi * shat2)) := by
        field_simp [hshat_pos.ne', hstilde_pos.ne']
        ring
      rw [hsimp, ← Real.log_div (by positivity) (by positivity)]
      congr 2
      field_simp [Real.pi_pos.ne', hshat_pos.ne']
    have hratio_T : stilde2 / shat2 = 1 + T ω ^ 2 / ((n : ℝ) - 1) := by
      dsimp [T, tStat, Hansen_PSE.Ch06.sampleStdDev]
      rw [div_pow, mul_pow, Real.sq_sqrt hn_rpos.le, Real.sq_sqrt hs_pos.le, hstilde_eq, hshat_eq]
      field_simp [hn_rpos.ne', hn1_pos.ne', hs_pos.ne']
    rw [hLR_ratio, hratio_T]
  set r_df : ℝ := (n : ℝ) - 1
  set μT : Measure ℝ := Hansen_PSE.Common.studentT r_df
  have : IsProbabilityMeasure μT := Hansen_PSE.Common.isProbabilityMeasure_studentT hn1_pos
  set q : ℝ := StatLean.HypothesisTesting.quantile (⇑(ProbabilityTheory.cdf μT)) (1 - α / 2)
  have hq_nonneg : 0 ≤ q :=
    (result_13_6_two_sided_critical_value μT (Hansen_PSE.Common.studentT_map_neg r_df) hα0 hα1).1
  set c_α : ℝ := (n : ℝ) * Real.log (1 + q ^ 2 / ((n : ℝ) - 1))
  have hevent_ae : ∀ᵐ ω ∂P, (c_α < normalLRStat X μ₀ ω ↔ q < |T ω|) := by
    filter_upwards [hLR_ae] with ω hLRω
    rw [hLRω]
    dsimp [c_α]
    rw [mul_lt_mul_iff_right₀ hn_rpos,
      Real.log_lt_log_iff (by positivity) (by positivity),
      add_lt_add_iff_left, div_lt_div_iff_of_pos_right hn1_pos,
      sq_lt_sq, abs_of_nonneg hq_nonneg]
  have hprob_eq : P.real {ω | c_α < normalLRStat X μ₀ ω} = P.real {ω | q < |T ω|} := by
    rw [measureReal_def, measureReal_def]
    congr 1
    exact measure_congr (Filter.eventuallyEqSet_iff.mpr hevent_ae)
  refine ⟨hLR_ae, hevent_ae, ?_⟩
  rw [hprob_eq]
  exact (theorem_13_2 P hn hm hv hind hX hα0 hα1).2.2

end Hansen_PSE.Ch13
