import Hansen_PSE.Ch14.LikelihoodRatioExpansion

/-!
PSE Chapter 14: Likelihood-Ratio Confidence Interval (Result 14.8).

Proves `result_14_8_likelihood_ratio_confidence` and its `ContDiffAt ℝ 1` convenience wrapper
`result_14_8_likelihood_ratio_confidence_contDiffAt` for smooth scalar functionals `θ = h(β)` with
nonzero derivative at an interior true parameter `β₀` in Hansen (2022), *Probability and Statistics
for Economists*, Chapter 14 (Confidence Intervals).
-/

set_option autoImplicit false

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Real
open AsymptoticStatistics AsymptoticStatistics.AsymptoticRepresentation
open StatLean.HypothesisTesting
open scoped ENNReal NNReal Topology RealInnerProductSpace Matrix

namespace Hansen_PSE.Ch14

private lemma profileLRStat_prob_tendsto
    {𝓧 : Type*} [MeasurableSpace 𝓧] {k : ℕ}
    (M : ParametricFamily 𝓧 (EuclideanSpace ℝ (Fin k))) (μ : Measure 𝓧) [SigmaFinite μ]
    (hPDF : IsPDFOf M μ)
    (B_set : Set (EuclideanSpace ℝ (Fin k)))
    (β₀ : EuclideanSpace ℝ (Fin k))
    (h : EuclideanSpace ℝ (Fin k) → ℝ)
    (hsupp : ∀ (β : EuclideanSpace ℝ (Fin k)) (x : 𝓧),
      M.density β₀ x ≠ 0 → M.density β x ≠ 0)
    (β_hat β_tilde : ∀ n, (Fin n → 𝓧) → EuclideanSpace ℝ (Fin k))
    {q lim_val : ℝ}
    (hprob_lr : Tendsto (fun n => (productMeasure M μ β₀ n).real
      {ω | logLRStatistic M β_hat β_tilde n ω ≤ q}) atTop (𝓝 lim_val))
    (hmax_wpa1 : Tendsto (fun n => (productMeasure M μ β₀ n).real
      {ω | ¬ (β_hat n ω ∈ B_set ∧ IsMaxOn (sampleLogLik M n ω) B_set (β_hat n ω) ∧
        β_tilde n ω ∈ B_set ∧ h (β_tilde n ω) = h β₀ ∧
        IsMaxOn (sampleLogLik M n ω) {β ∈ B_set | h β = h β₀} (β_tilde n ω))})
      atTop (𝓝 0)) :
    Tendsto (fun n => (productMeasure M μ β₀ n).real
      {ω | profileLRStat M B_set h n (h β₀) ω ≤ q}) atTop (𝓝 lim_val) := by
  have : ∀ n : ℕ, IsProbabilityMeasure (productMeasure M μ β₀ n) :=
    fun n => productMeasure_isProbabilityMeasure M μ hPDF β₀ n
  have hdiff_prof : Tendsto (fun n =>
      (productMeasure M μ β₀ n).real {ω | profileLRStat M B_set h n (h β₀) ω ≤ q} -
        (productMeasure M μ β₀ n).real {ω | logLRStatistic M β_hat β_tilde n ω ≤ q})
      atTop (𝓝 0) := by
    refine squeeze_zero_norm ?_ hmax_wpa1
    intro n
    set S_prof : Set (Fin n → 𝓧) := {ω | profileLRStat M B_set h n (h β₀) ω ≤ q}
    set S_lr : Set (Fin n → 𝓧) := {ω | logLRStatistic M β_hat β_tilde n ω ≤ q}
    set G_max : Set (Fin n → 𝓧) :=
      {ω | β_hat n ω ∈ B_set ∧ IsMaxOn (sampleLogLik M n ω) B_set (β_hat n ω) ∧
        β_tilde n ω ∈ B_set ∧ h (β_tilde n ω) = h β₀ ∧
        IsMaxOn (sampleLogLik M n ω) {β ∈ B_set | h β = h β₀} (β_tilde n ω)}
    set G_pos : Set (Fin n → 𝓧) := {ω | ∀ i : Fin n, M.density β₀ (ω i) ≠ 0}
    have hG_pos_null : (productMeasure M μ β₀ n).real G_posᶜ = 0 :=
      productMeasure_compl_density_ne_zero_measureReal M μ β₀ n
    have h_eq_on : ∀ ω : Fin n → 𝓧, ω ∈ G_max → ω ∈ G_pos →
        profileLRStat M B_set h n (h β₀) ω = logLRStatistic M β_hat β_tilde n ω := by
      intro ω ⟨hb_mem, hb_max, hbt_mem, hbt_eq, hbt_max⟩ hpos
      have hsup1 : sSup (sampleLogLik M n ω '' B_set) = sampleLogLik M n ω (β_hat n ω) := by
        refine IsGreatest.csSup_eq ⟨mem_image_of_mem _ hb_mem, ?_⟩
        rintro _ ⟨β, hβ, rfl⟩
        exact hb_max hβ
      have hsup2 : sSup (sampleLogLik M n ω '' {β ∈ B_set | h β = h β₀}) =
          sampleLogLik M n ω (β_tilde n ω) := by
        refine IsGreatest.csSup_eq ⟨mem_image_of_mem _ ⟨hbt_mem, hbt_eq⟩, ?_⟩
        rintro _ ⟨β, hβ, rfl⟩
        exact hbt_max hβ
      unfold profileLRStat
      rw [hsup1, hsup2]
      unfold sampleLogLik logLRStatistic
      rw [← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have h0 := hpos i
      exact (Real.log_div (hsupp (β_hat n ω) (ω i) h0) (hsupp (β_tilde n ω) (ω i) h0)).symm
    have hsub1 : S_prof ⊆ S_lr ∪ G_maxᶜ ∪ G_posᶜ := fun ω hω => by
      by_cases hm : ω ∈ G_max
      · by_cases hp : ω ∈ G_pos
        · refine Or.inl (Or.inl ?_)
          change logLRStatistic M β_hat β_tilde n ω ≤ q
          rw [← h_eq_on ω hm hp]
          exact hω
        · exact Or.inr hp
      · exact Or.inl (Or.inr hm)
    have hsub2 : S_lr ⊆ S_prof ∪ G_maxᶜ ∪ G_posᶜ := fun ω hω => by
      by_cases hm : ω ∈ G_max
      · by_cases hp : ω ∈ G_pos
        · refine Or.inl (Or.inl ?_)
          change profileLRStat M B_set h n (h β₀) ω ≤ q
          rw [h_eq_on ω hm hp]
          exact hω
        · exact Or.inr hp
      · exact Or.inl (Or.inr hm)
    have hle1 : (productMeasure M μ β₀ n).real S_prof ≤
        (productMeasure M μ β₀ n).real S_lr + (productMeasure M μ β₀ n).real G_maxᶜ := by
      have hu1 := (measureReal_mono (μ := productMeasure M μ β₀ n) hsub1
        (measure_ne_top (productMeasure M μ β₀ n) _)).trans
        (measureReal_union_le (S_lr ∪ G_maxᶜ) G_posᶜ)
      have hu2 := measureReal_union_le (μ := productMeasure M μ β₀ n) S_lr G_maxᶜ
      rw [hG_pos_null, add_zero] at hu1
      linarith
    have hle2 : (productMeasure M μ β₀ n).real S_lr ≤
        (productMeasure M μ β₀ n).real S_prof + (productMeasure M μ β₀ n).real G_maxᶜ := by
      have hu1 := (measureReal_mono (μ := productMeasure M μ β₀ n) hsub2
        (measure_ne_top (productMeasure M μ β₀ n) _)).trans
        (measureReal_union_le (S_prof ∪ G_maxᶜ) G_posᶜ)
      have hu2 := measureReal_union_le (μ := productMeasure M μ β₀ n) S_prof G_maxᶜ
      rw [hG_pos_null, add_zero] at hu1
      linarith
    have hGmax_compl : G_maxᶜ =
        {ω | ¬ (β_hat n ω ∈ B_set ∧ IsMaxOn (sampleLogLik M n ω) B_set (β_hat n ω) ∧
          β_tilde n ω ∈ B_set ∧ h (β_tilde n ω) = h β₀ ∧
          IsMaxOn (sampleLogLik M n ω) {β ∈ B_set | h β = h β₀} (β_tilde n ω))} := rfl
    rw [← hGmax_compl, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hfin := hprob_lr.add hdiff_prof
  rw [add_zero] at hfin
  exact hfin.congr fun n => by ring

/-- PSE Result (14.8 likelihood-ratio confidence interval).
Likelihood-ratio confidence interval for a smooth scalar functional `θ = h(β)` (`β₀ ∈ interior B_set`,
`HasStrictFDerivAt h h' β₀` with `h' ≠ 0`, DQM at `β₀` with positive-definite Fisher information `J`,
two-point log-likelihood envelope, efficient unrestricted estimator `β_hat` and constrained-efficient
restricted estimator `β_tilde`, `α ∈ (0, 1)`, `q = quantile (cdf (chiSquared 1)) (1 - α)`):
1. `logLRStatistic M β_hat β_tilde n ⇝ χ²_1` under `P_{β₀}^n`,
2. `(P_{β₀}^n).real {ω | logLRStatistic M β_hat β_tilde n ω ≤ q} → 1 - α`,
3. if `β_hat n` maximizes `sampleLogLik` on `B_set` w.p.a. 1 and `β_tilde n` maximizes `sampleLogLik`
   on `{β ∈ B_set | h β = h β₀}` w.p.a. 1, then
   `(P_{β₀}^n).real {ω | profileLRStat M B_set h n (h β₀) ω ≤ q} → 1 - α`. -/
theorem result_14_8_likelihood_ratio_confidence
    {𝓧 : Type*} [MeasurableSpace 𝓧] {k : ℕ}
    (M : ParametricFamily 𝓧 (EuclideanSpace ℝ (Fin k))) (μ : Measure 𝓧) [SigmaFinite μ]
    (hPDF : IsPDFOf M μ)
    (hjoint : Measurable (Function.uncurry M.density))
    (B_set : Set (EuclideanSpace ℝ (Fin k)))
    (β₀ : EuclideanSpace ℝ (Fin k)) (hβ₀_int : β₀ ∈ interior B_set)
    (h : EuclideanSpace ℝ (Fin k) → ℝ)
    (h' : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ)
    (hh_deriv : HasStrictFDerivAt h h' β₀) (hh'_ne : h' ≠ 0)
    (hsupp : ∀ (β : EuclideanSpace ℝ (Fin k)) (x : 𝓧),
      M.density β₀ x ≠ 0 → M.density β x ≠ 0)
    (ℓ : 𝓧 → EuclideanSpace ℝ (Fin k)) (hℓ : Measurable ℓ)
    (hDQM : DifferentiableQuadraticMean M μ β₀ ℓ)
    (J : Matrix (Fin k) (Fin k) ℝ) (hJ_pd : J.PosDef)
    (hJ : ∀ u v : EuclideanSpace ℝ (Fin k),
      fisherInformation M μ β₀ ℓ u v = ⟪u, mulVecE J v⟫)
    (β_hat : ∀ n, (Fin n → 𝓧) → EuclideanSpace ℝ (Fin k)) (hβ_hat_meas : ∀ n, Measurable (β_hat n))
    (hβ_hat_eff : IsAsymptoticallyLinear M μ β₀ ℓ J β_hat)
    (β_tilde : ∀ n, (Fin n → 𝓧) → EuclideanSpace ℝ (Fin k))
    (hβ_tilde_meas : ∀ n, Measurable (β_tilde n))
    (hβ_tilde_eff : IsRestrictedAsymptoticallyLinear M μ β₀ ℓ J h' β_tilde)
    (Menv : 𝓧 → ℝ) (hMenv_meas : Measurable Menv)
    (hMenv_int : Integrable Menv (μ.withDensity fun x => ENNReal.ofReal (M.density β₀ x)))
    (δ : ℝ) (hδ : 0 < δ)
    (henv : ∀ β β' : EuclideanSpace ℝ (Fin k), ‖β - β₀‖ ≤ δ → ‖β' - β₀‖ ≤ δ → ∀ x : 𝓧,
      |Real.log (M.density β x / M.density β₀ x)
          - Real.log (M.density β' x / M.density β₀ x) - ⟪β - β', ℓ x⟫|
        ≤ Menv x * (‖β - β₀‖ + ‖β' - β₀‖) * ‖β - β'‖)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let LR := fun n => logLRStatistic M β_hat β_tilde n
    let q := StatLean.HypothesisTesting.quantile
      (⇑(ProbabilityTheory.cdf (Hansen_PSE.Common.chiSquared 1))) (1 - α)
    WeakConverges (fun n => (productMeasure M μ β₀ n).map (LR n))
        (Hansen_PSE.Common.chiSquared 1) ∧
      Tendsto (fun n => (productMeasure M μ β₀ n).real {ω | LR n ω ≤ q})
        atTop (𝓝 (1 - α)) ∧
      (Tendsto (fun n => (productMeasure M μ β₀ n).real
          {ω | ¬ (β_hat n ω ∈ B_set ∧ IsMaxOn (sampleLogLik M n ω) B_set (β_hat n ω) ∧
            β_tilde n ω ∈ B_set ∧ h (β_tilde n ω) = h β₀ ∧
            IsMaxOn (sampleLogLik M n ω) {β ∈ B_set | h β = h β₀} (β_tilde n ω))})
          atTop (𝓝 0) →
        Tendsto (fun n => (productMeasure M μ β₀ n).real
            {ω | profileLRStat M B_set h n (h β₀) ω ≤ q}) atTop (𝓝 (1 - α))) := by
  dsimp only
  have hk_pos : 0 < k := pos_of_clm_euclidean_ne_zero hh'_ne
  have hdim : (k - 1) + 1 = k := by omega
  have : ∀ (β : EuclideanSpace ℝ (Fin k)) (n : ℕ),
      IsProbabilityMeasure (productMeasure M μ β n) :=
    fun β n => productMeasure_isProbabilityMeasure M μ hPDF β n
  obtain ⟨B, _φ, hB_iso, hB_range, _hφ0, _hφ_deriv, _hφ_ev, _hsurj_ev⟩ :=
    exists_implicit_null_chart hβ₀_int hh_deriv hh'_ne
  let m : ℕ := k - 1
  have hB_inj : Function.Injective B := hB_iso.injective
  let ℓB : 𝓧 → EuclideanSpace ℝ (Fin m) := fun x => ContinuousLinearMap.adjoint B (ℓ x)
  let e_m : Fin m → EuclideanSpace ℝ (Fin m) := fun i => WithLp.toLp 2 (Pi.single i 1)
  let JB : Matrix (Fin m) (Fin m) ℝ :=
    fun i j => ⟪B (e_m i), mulVecE J (B (e_m j))⟫
  have hJB_rel : ∀ u v : EuclideanSpace ℝ (Fin m), ⟪u, mulVecE JB v⟫ = ⟪B u, mulVecE J (B v)⟫ := by
    intro u v
    have hu_sum : u = ∑ i : Fin m, u i • e_m i := by
      ext j; simp [e_m, Finset.sum_apply, Pi.single_apply]
    have hv_sum : v = ∑ j : Fin m, v j • e_m j := by
      ext i; simp [e_m, Finset.sum_apply, Pi.single_apply]
    have hlhs : ⟪u, mulVecE JB v⟫ = ∑ i : Fin m, ∑ j : Fin m, u i * v j * JB i j := by
      change ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) JB v⟫ = _
      rw [Matrix.inner_toEuclideanCLM, dotProduct]
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change u i * (JB i j * v j) = u i * v j * JB i j
      ring
    have hrhs : ⟪B u, mulVecE J (B v)⟫ = ∑ i : Fin m, ∑ j : Fin m, u i * v j * JB i j := by
      conv_lhs => rw [hu_sum, hv_sum]
      rw [map_sum, map_sum,
        show mulVecE J (∑ x : Fin m, B (v x • e_m x)) =
          ∑ x : Fin m, mulVecE J (B (v x • e_m x)) from
          map_sum (Matrix.toEuclideanCLM (𝕜 := ℝ) J) _ _,
        inner_sum]
      refine (Finset.sum_congr rfl fun j _ => ?_).trans Finset.sum_comm
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, map_smul,
        show mulVecE J (v j • B (e_m j)) = v j • mulVecE J (B (e_m j)) from
          map_smul (Matrix.toEuclideanCLM (𝕜 := ℝ) J) _ _,
        real_inner_smul_left, real_inner_smul_right]
      dsimp [JB]; ring
    rw [hlhs, hrhs]
  have hJB : ∀ u v : EuclideanSpace ℝ (Fin m),
      fisherInformation (restrictFamily M β₀ B) μ 0 ℓB u v = ⟪u, mulVecE JB v⟫ := by
    intro u v
    rw [hJB_rel u v, ← hJ (B u) (B v)]
    unfold fisherInformation
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have h1 : ⟪u, ℓB x⟫ = ⟪B u, ℓ x⟫ := by
      dsimp [ℓB]; rw [real_inner_comm, ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
    have h2 : ⟪v, ℓB x⟫ = ⟪B v, ℓ x⟫ := by
      dsimp [ℓB]; rw [real_inner_comm, ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
    have hd : (restrictFamily M β₀ B).density 0 x = M.density β₀ x := by simp [restrictFamily]
    dsimp only
    rw [h1, h2, hd]
  let γ_hat : ∀ n, (Fin n → 𝓧) → EuclideanSpace ℝ (Fin m) :=
    fun n ω => ContinuousLinearMap.adjoint B (β_tilde n ω - β₀)
  have hγ_hat_meas : ∀ n, Measurable (γ_hat n) :=
    fun n => (ContinuousLinearMap.adjoint B).continuous.measurable.comp
      ((hβ_tilde_meas n).sub measurable_const)
  have hscoreB : ∀ (n : ℕ) (ω : Fin n → 𝓧),
      scoreSum ℓB n ω = ContinuousLinearMap.adjoint B (scoreSum ℓ n ω) := by
    intro n ω; unfold scoreSum ℓB; rw [map_smul, map_sum]
  have hPDF_B : IsPDFOf (restrictFamily M β₀ B) μ :=
    ⟨fun _ => hPDF.density_integral_eq_one _, fun _ => hPDF.density_integrable _⟩
  have : ∀ (γ : EuclideanSpace ℝ (Fin m)) (n : ℕ),
      IsProbabilityMeasure (productMeasure (restrictFamily M β₀ B) μ γ n) :=
    fun γ n => productMeasure_isProbabilityMeasure (restrictFamily M β₀ B) μ hPDF_B γ n
  have hprod_eq : ∀ n : ℕ, productMeasure (restrictFamily M β₀ B) μ 0 n = productMeasure M μ β₀ n := by
    intro n; simp [productMeasure, restrictFamily]
  have hγ_hat_eff : IsAsymptoticallyLinear (restrictFamily M β₀ B) μ 0 ℓB JB γ_hat := by
    intro ε hε
    by_cases hnormB : ‖ContinuousLinearMap.adjoint B‖ = 0
    · refine tendsto_const_nhds.congr fun n => ?_
      have hB0 : ContinuousLinearMap.adjoint B = 0 := norm_eq_zero.mp hnormB
      have hempty : {ω : Fin n → 𝓧 |
          ε ≤ ‖Real.sqrt n • (γ_hat n ω - 0) - mulVecE JB⁻¹ (scoreSum ℓB n ω)‖} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
        have h1 : γ_hat n ω = 0 := by simp [γ_hat, hB0]
        have h2 : scoreSum ℓB n ω = 0 := by rw [hscoreB, hB0]; simp
        have h3 : mulVecE JB⁻¹ (0 : EuclideanSpace ℝ (Fin m)) = 0 :=
          map_zero (Matrix.toEuclideanCLM (𝕜 := ℝ) JB⁻¹)
        simp [h1, h2, h3, hε]
      rw [hempty, measureReal_empty]
    · have hnorm_pos : 0 < ‖ContinuousLinearMap.adjoint B‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm hnormB)
      have hbase := hβ_tilde_eff (ε / ‖ContinuousLinearMap.adjoint B‖) (div_pos hε hnorm_pos)
      refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) hbase
      rw [hprod_eq n]
      refine measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)
      simp only [Set.mem_ofPred_eq] at hω ⊢
      obtain ⟨hw_eq, hBB_eq⟩ := restrictedScoreTransform_eq_B_JB_inv hJ_pd hh'_ne hB_iso
        hB_range hJB_rel (scoreSum ℓ n ω)
      have hmap_diff :
          Real.sqrt n • (γ_hat n ω - 0) - mulVecE JB⁻¹ (scoreSum ℓB n ω) =
            ContinuousLinearMap.adjoint B
              (Real.sqrt n • (β_tilde n ω - β₀) -
                restrictedScoreTransform J h' (scoreSum ℓ n ω)) := by
        rw [sub_zero, hscoreB n ω, hw_eq, map_sub, map_smul, hBB_eq]
      have hle_op : ‖Real.sqrt n • (γ_hat n ω - 0) - mulVecE JB⁻¹ (scoreSum ℓB n ω)‖ ≤
          ‖ContinuousLinearMap.adjoint B‖ *
            ‖Real.sqrt n • (β_tilde n ω - β₀) -
              restrictedScoreTransform J h' (scoreSum ℓ n ω)‖ := by
        rw [hmap_diff]
        exact (ContinuousLinearMap.adjoint B).le_opNorm _
      exact (div_le_iff₀' hnorm_pos).mpr (hω.trans hle_op)
  obtain ⟨hwc_aff, _⟩ := result_14_8_likelihood_ratio_confidence_affine M μ hPDF hjoint
    hdim β₀ B hB_inj 0 β₀ (by simp) hsupp ℓ hℓ hDQM J hJ_pd hJ ℓB rfl JB hJB
    β_hat hβ_hat_meas hβ_hat_eff γ_hat hγ_hat_meas hγ_hat_eff
    Menv hMenv_meas hMenv_int δ hδ henv hα0 hα1
  have hLR_nl_meas : ∀ n, Measurable (logLRStatistic M β_hat β_tilde n) := by
    intro n; unfold logLRStatistic
    refine Measurable.const_mul (Finset.univ.measurable_sum fun i _ => ?_) 2
    refine Measurable.log (Measurable.div ?_ ?_)
    · exact hjoint.comp ((hβ_hat_meas n).prodMk (measurable_pi_apply i))
    · exact hjoint.comp ((hβ_tilde_meas n).prodMk (measurable_pi_apply i))
  have hLR_aff_meas : ∀ n, Measurable
      (logLRStatistic M β_hat (fun n ω => β₀ + B (γ_hat n ω)) n) := by
    intro n; unfold logLRStatistic
    refine Measurable.const_mul (Finset.univ.measurable_sum fun i _ => ?_) 2
    refine Measurable.log (Measurable.div ?_ ?_)
    · exact hjoint.comp ((hβ_hat_meas n).prodMk (measurable_pi_apply i))
    · exact hjoint.comp (((B.continuous.measurable.comp (hγ_hat_meas n)).const_add β₀).prodMk
        (measurable_pi_apply i))
  have hwc_nl : WeakConverges
      (fun n => (productMeasure M μ β₀ n).map (logLRStatistic M β_hat β_tilde n))
      (Hansen_PSE.Common.chiSquared 1) := by
    refine WeakConverges.slutsky_of_tendstoInMeasure_dist
      (X := fun n => logLRStatistic M β_hat (fun n ω => β₀ + B (γ_hat n ω)) n)
      (Y := fun n => logLRStatistic M β_hat β_tilde n)
      (fun n => (hLR_aff_meas n).aemeasurable)
      (fun n => (hLR_nl_meas n).aemeasurable)
      hwc_aff ?_
    intro ε hε
    have hd := logLR_nonlinear_sub_affine_oP M μ hPDF β₀ h' hh'_ne hsupp ℓ hℓ hDQM J hJ_pd hJ
      B hB_iso hB_range JB hJB_rel β_hat β_tilde hβ_tilde_eff Menv hMenv_meas hMenv_int δ hδ henv hε
    refine hd.congr fun n => ?_
    congr 1; ext ω
    dsimp only [γ_hat]
    simp only [Set.mem_ofPred_eq, Real.dist_eq, abs_sub_comm]
  have hprob_nl := tendsto_probReal_Iic_chiSquared_one
    (fun n => productMeasure M μ β₀ n) hLR_nl_meas hwc_nl hα0 hα1
  exact ⟨hwc_nl, hprob_nl,
    fun hmax => profileLRStat_prob_tendsto M μ hPDF B_set β₀ h hsupp β_hat β_tilde hprob_nl hmax⟩

/-- PSE Result (14.8 likelihood-ratio confidence interval).
`ContDiffAt ℝ 1` convenience wrapper for `result_14_8_likelihood_ratio_confidence`: if `h` is `C¹`
at `β₀ ∈ interior B_set` with `fderiv ℝ h β₀ ≠ 0`, the likelihood ratio confidence interval has
limiting coverage `1 - α`. -/
theorem result_14_8_likelihood_ratio_confidence_contDiffAt
    {𝓧 : Type*} [MeasurableSpace 𝓧] {k : ℕ}
    (M : ParametricFamily 𝓧 (EuclideanSpace ℝ (Fin k))) (μ : Measure 𝓧) [SigmaFinite μ]
    (hPDF : IsPDFOf M μ)
    (hjoint : Measurable (Function.uncurry M.density))
    (B_set : Set (EuclideanSpace ℝ (Fin k)))
    (β₀ : EuclideanSpace ℝ (Fin k)) (hβ₀_int : β₀ ∈ interior B_set)
    (h : EuclideanSpace ℝ (Fin k) → ℝ)
    (hh_c1 : ContDiffAt ℝ 1 h β₀) (hh'_ne : fderiv ℝ h β₀ ≠ 0)
    (hsupp : ∀ (β : EuclideanSpace ℝ (Fin k)) (x : 𝓧),
      M.density β₀ x ≠ 0 → M.density β x ≠ 0)
    (ℓ : 𝓧 → EuclideanSpace ℝ (Fin k)) (hℓ : Measurable ℓ)
    (hDQM : DifferentiableQuadraticMean M μ β₀ ℓ)
    (J : Matrix (Fin k) (Fin k) ℝ) (hJ_pd : J.PosDef)
    (hJ : ∀ u v : EuclideanSpace ℝ (Fin k),
      fisherInformation M μ β₀ ℓ u v = ⟪u, mulVecE J v⟫)
    (β_hat : ∀ n, (Fin n → 𝓧) → EuclideanSpace ℝ (Fin k)) (hβ_hat_meas : ∀ n, Measurable (β_hat n))
    (hβ_hat_eff : IsAsymptoticallyLinear M μ β₀ ℓ J β_hat)
    (β_tilde : ∀ n, (Fin n → 𝓧) → EuclideanSpace ℝ (Fin k))
    (hβ_tilde_meas : ∀ n, Measurable (β_tilde n))
    (hβ_tilde_eff : IsRestrictedAsymptoticallyLinear M μ β₀ ℓ J (fderiv ℝ h β₀) β_tilde)
    (Menv : 𝓧 → ℝ) (hMenv_meas : Measurable Menv)
    (hMenv_int : Integrable Menv (μ.withDensity fun x => ENNReal.ofReal (M.density β₀ x)))
    (δ : ℝ) (hδ : 0 < δ)
    (henv : ∀ β β' : EuclideanSpace ℝ (Fin k), ‖β - β₀‖ ≤ δ → ‖β' - β₀‖ ≤ δ → ∀ x : 𝓧,
      |Real.log (M.density β x / M.density β₀ x)
          - Real.log (M.density β' x / M.density β₀ x) - ⟪β - β', ℓ x⟫|
        ≤ Menv x * (‖β - β₀‖ + ‖β' - β₀‖) * ‖β - β'‖)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let LR := fun n => logLRStatistic M β_hat β_tilde n
    let q := StatLean.HypothesisTesting.quantile
      (⇑(ProbabilityTheory.cdf (Hansen_PSE.Common.chiSquared 1))) (1 - α)
    WeakConverges (fun n => (productMeasure M μ β₀ n).map (LR n))
        (Hansen_PSE.Common.chiSquared 1) ∧
      Tendsto (fun n => (productMeasure M μ β₀ n).real {ω | LR n ω ≤ q})
        atTop (𝓝 (1 - α)) := by
  have hstrict : HasStrictFDerivAt h (fderiv ℝ h β₀) β₀ :=
    hh_c1.hasStrictFDerivAt one_ne_zero
  obtain ⟨h1, h2, _⟩ := result_14_8_likelihood_ratio_confidence M μ hPDF hjoint
    B_set β₀ hβ₀_int h (fderiv ℝ h β₀) hstrict hh'_ne hsupp ℓ hℓ hDQM J hJ_pd hJ
    β_hat hβ_hat_meas hβ_hat_eff β_tilde hβ_tilde_meas hβ_tilde_eff
    Menv hMenv_meas hMenv_int δ hδ henv hα0 hα1
  exact ⟨h1, h2⟩

end Hansen_PSE.Ch14
