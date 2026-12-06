import Hansen_PSE.Ch10.ConsistencyAndClassical
import Hansen_PSE.Ch10.KullbackLeibler
import StatLean.AsymptoticStatistics.EmpiricalProcess.ZEstimatorNormality
import Mathlib.Analysis.Normed.Ring.Units

/-!
Chapter 10, Sections 10.13-10.15 & 10.18-10.19: Asymptotic Normality, Efficiency, and Variance Estimation.

Formalizes `Theorem 10.16`, `Theorem 10.9`, `Definition 10.10` (`IsAsymptoticallyCREfficient`),
`Theorem 10.10`, `Theorem 10.17`, and `Theorem 10.11` of Hansen (2022),
*Probability and Statistics for Economists*.
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Matrix Finset
open scoped Classical ENNReal NNReal Topology RealInnerProductSpace Matrix.Norms.L2Operator

namespace Hansen_PSE.Ch10

open Hansen_PSE.Common Hansen_PSE.Ch08 AsymptoticStatistics

/-! ### Empirical-Process Asymptotic Normality of QMLE and MLE (`Theorem 10.16` & `Theorem 10.9`) -/

/-- PSE Theorem 10.16.
Asymptotic normality of the Quasi-Maximum Likelihood Estimator under potential model
mis-specification: under the compact consistency conditions of `Result 10.18` (`IsCompact Θ`,
unique maximizer `θ_star ∈ interior Θ`), finite second score moment `MemLp (obsScore f θ_star) 2 Q`,
local `L²(Q)` Lipschitz score on `ball θ_star r` (`r > 0`), and positive definite expected Hessian
`H = expectedHessian f Q θ_star > 0` (without requiring `I = H` or correct specification),
`√n • (θ_hat_n - θ_star) ⇝ N(0, H⁻¹ * I * H⁻¹)`. -/
theorem theorem_10_16
    {𝒳 : Type} [MeasurableSpace 𝒳] {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Q : Measure 𝒳}
    {X : ℕ → Ω → 𝒳} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hQ : P.map (X 0) = Q)
    {m : ℕ} (M : ParametricFamily 𝒳 (EuclideanSpace ℝ (Fin m)))
    (hf_joint : Measurable (Function.uncurry M.density))
    {Θ : Set (EuclideanSpace ℝ (Fin m))} (hΘ_comp : IsCompact Θ)
    {θ_star : EuclideanSpace ℝ (Fin m)} (hθ_star_int : θ_star ∈ interior Θ)
    (hf_pos : ∀ θ x, 0 < M.density θ x)
    (hcont : ∀ᵐ x ∂Q, ContinuousOn (fun θ => Real.log (M.density θ x)) Θ)
    {G_log : 𝒳 → ℝ} (hG_log_int : Integrable G_log Q)
    (hG_log_bd : ∀ᵐ x ∂Q, ∀ θ ∈ Θ, |Real.log (M.density θ x)| ≤ G_log x)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ_star →
      expectedLogLik M.density Q θ < expectedLogLik M.density Q θ_star)
    {r : ℝ} (hr : 0 < r)
    (hdiff : ∀ᵐ x ∂Q, DifferentiableOn ℝ (fun θ => Real.log (M.density θ x)) (Metric.ball θ_star r))
    (hs_L2 : MemLp (obsScore M.density θ_star) 2 Q)
    (_hH_cont : ContinuousOn (expectedHessianFunc M.density Q) (Metric.ball θ_star r))
    {B : 𝒳 → ℝ} (hB_L2 : MemLp B 2 Q)
    (hLip : ∀ᵐ x ∂Q, ∀ θ₁ ∈ Metric.ball θ_star r, ∀ θ₂ ∈ Metric.ball θ_star r,
      ‖obsScore M.density θ₁ x - obsScore M.density θ₂ x‖ ≤ B x * ‖θ₁ - θ₂‖)
    (hH_pos : (expectedHessian M.density Q θ_star).PosDef)
    (θ_hat : ∀ n, (Fin n → 𝒳) → EuclideanSpace ℝ (Fin m))
    (hθ_meas : ∀ n, Measurable (θ_hat n))
    (hθ_mem : ∀ n (x : Fin n → 𝒳), θ_hat n x ∈ Θ)
    (hmax : ∀ n : ℕ, ∀ᵐ ω ∂P,
      IsMaxOn (fun θ => (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (M.density θ (X i.val ω)))
        Θ (θ_hat n (fun i : Fin n => X i.val ω)))
    {Z : Ω' → EuclideanSpace ℝ (Fin m)}
    (hZ : HasLaw Z
      (multivariateGaussian 0
        ((expectedHessian M.density Q θ_star)⁻¹ * fisherInfo M.density θ_star Q *
          (expectedHessian M.density Q θ_star)⁻¹)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω =>
        Real.sqrt (n : ℝ) • (θ_hat n (fun i : Fin n => X i.val ω) - θ_star))
      atTop Z (fun _ => P) P' := by
  have hθ_star_Θ : θ_star ∈ Θ := interior_subset hθ_star_int
  have hX0_aem : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
  have : IsProbabilityMeasure Q := by
    rw [← hQ]; exact isProbabilityMeasure_map_of_aemeasurable hX0_aem
  -- Shrunk open ball `U₁ = ball θ_star r₁ ⊆ interior Θ ∩ ball θ_star r`:
  obtain ⟨r_int, hr_int_pos, hr_int_sub⟩ :=
    Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hθ_star_int)
  set r₁ : ℝ := min r r_int
  have hr₁_pos : 0 < r₁ := lt_min hr hr_int_pos
  have hU₁_sub_r : Metric.ball θ_star r₁ ⊆ Metric.ball θ_star r :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hU₁_sub_int : Metric.ball θ_star r₁ ⊆ interior Θ :=
    fun θ hθ => hr_int_sub (Metric.ball_subset_ball (min_le_right _ _) hθ)
  -- Consistency `θ_hat n (X_0, ..., X_{n-1}) →_p θ_star` on `(Ω, P)`:
  have hmax_P : ∀ n, ∀ᵐ ω ∂P, IsMaxOn (sampleAvgLogLik M.density X n ω) Θ
      (θ_hat n (fun i : Fin n => X i.val ω)) := by
    intro n
    filter_upwards [hmax n] with ω hω θ hθ
    change sampleAvgLogLik M.density X n ω θ ≤
      sampleAvgLogLik M.density X n ω (θ_hat n (fun i : Fin n => X i.val ω))
    have hm : (n : ℝ)⁻¹ * (∑ i : Fin n, Real.log (M.density θ (X i.val ω))) ≤
        (n : ℝ)⁻¹ * (∑ i : Fin n,
          Real.log (M.density (θ_hat n (fun j : Fin n => X j.val ω)) (X i.val ω))) :=
      hω hθ
    have havg : ∀ u : EuclideanSpace ℝ (Fin m),
        (n : ℝ)⁻¹ * (∑ i : Fin n, Real.log (M.density u (X i.val ω))) =
          sampleAvgLogLik M.density X n ω u := by
      intro u
      unfold sampleAvgLogLik sampleLogLik
      rw [Fin.sum_univ_eq_sum_range (fun j => Real.log (M.density u (X j ω))) n]
    rwa [havg θ, havg (θ_hat n (fun i : Fin n => X i.val ω))] at hm
  have hθ_consist_P : TendstoInMeasure P
      (fun (n : ℕ) ω => θ_hat n (fun i : Fin n => X i.val ω)) atTop (fun _ => θ_star) :=
    result_10_18_consistency_pseudo_true_parameter hindep hident hQ M hΘ_comp hθ_star_Θ hf_pos
      hcont hG_log_int hG_log_bd huniq (fun n ω => hθ_mem n _) hmax_P
  -- Canonical measurable sequence space `(ℕ → 𝒳, μ₀ = P.map Φ)`:
  let X' : ℕ → Ω → 𝒳 := fun i => (hident i).aemeasurable_fst.mk (X i)
  have hX'_meas : ∀ i, Measurable (X' i) := fun i => (hident i).aemeasurable_fst.measurable_mk
  have hX'_ae : ∀ i, X i =ᵐ[P] X' i := fun i => (hident i).aemeasurable_fst.ae_eq_mk
  have hX'_all_ae : ∀ᵐ ω ∂P, ∀ i : ℕ, X i ω = X' i ω := ae_all_iff.mpr hX'_ae
  let Φ : Ω → (ℕ → 𝒳) := fun ω i => X' i ω
  have hΦ_meas : Measurable Φ := measurable_pi_iff.mpr hX'_meas
  let μ₀ : Measure (ℕ → 𝒳) := P.map Φ
  have : IsProbabilityMeasure μ₀ := isProbabilityMeasure_map_of_aemeasurable hΦ_meas.aemeasurable
  let X₀ : ℕ → (ℕ → 𝒳) → 𝒳 := fun i y => y i
  have hX₀_meas : ∀ i, Measurable (X₀ i) := measurable_pi_apply
  have hX₀_map : ∀ i, μ₀.map (X₀ i) = Q := by
    intro i
    change (P.map Φ).map (X₀ i) = Q
    rw [Measure.map_map (hX₀_meas i) hΦ_meas]
    have hcomp : X₀ i ∘ Φ = X' i := rfl
    rw [hcomp, ← Measure.map_congr (hX'_ae i), (hident i).map_eq, hQ]
  have hX₀_id : ∀ i, IdentDistrib (X₀ i) (X₀ 0) μ₀ μ₀ := fun i =>
    ⟨(hX₀_meas i).aemeasurable, (hX₀_meas 0).aemeasurable, by rw [hX₀_map i, hX₀_map 0]⟩
  have hX'_indep : iIndepFun X' P := hindep.congr hX'_ae
  have hX₀_indep : iIndepFun X₀ μ₀ := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro s sets hsets
    have h1 : μ₀ (⋂ i ∈ s, X₀ i ⁻¹' sets i) = P (⋂ i ∈ s, X' i ⁻¹' sets i) := by
      dsimp only [μ₀]
      rw [Measure.map_apply hΦ_meas
        (Finset.measurableSet_biInter s fun i hi => (hsets i hi).preimage (hX₀_meas i))]
      congr 1; ext ω; simp [X₀, Φ]
    have h2 : ∀ i ∈ s, μ₀ (X₀ i ⁻¹' sets i) = P (X' i ⁻¹' sets i) := by
      intro i hi
      dsimp only [μ₀]
      rw [Measure.map_apply hΦ_meas ((hsets i hi).preimage (hX₀_meas i))]
      rfl
    rw [h1, Finset.prod_congr rfl h2]
    exact (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hX'_indep) s hsets
  have htup_meas : ∀ n : ℕ, Measurable (fun y : ℕ → 𝒳 => fun j : Fin n => X₀ j.val y) :=
    fun n => measurable_pi_iff.mpr fun j : Fin n => hX₀_meas j.val
  have hθhat_μ₀_meas : ∀ n : ℕ, Measurable
      (fun y : ℕ → 𝒳 => θ_hat n (fun j : Fin n => X₀ j.val y)) :=
    fun n => (hθ_meas n).comp (htup_meas n)
  have h_consist_μ₀ : ∀ ε : ℝ, 0 < ε → Tendsto
      (fun n => μ₀ {y | ε < ‖θ_hat n (fun j : Fin n => X₀ j.val y) - θ_star‖}) atTop (𝓝 0) := by
    intro ε hε
    have htail_P := (tendstoInMeasure_iff_norm.mp hθ_consist_P) ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htail_P
      (fun _ => zero_le) fun n => ?_
    have hmeas_set : MeasurableSet
        {y : ℕ → 𝒳 | ε < ‖θ_hat n (fun j : Fin n => X₀ j.val y) - θ_star‖} :=
      measurableSet_lt measurable_const ((hθhat_μ₀_meas n).sub_const θ_star).norm
    rw [Measure.map_apply hΦ_meas hmeas_set]
    refine measure_mono_ae ?_
    filter_upwards [hX'_all_ae] with ω hω hmem
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Φ, X₀] at hmem ⊢
    have hfun : (fun j : Fin n => X' j.val ω) = fun j : Fin n => X j.val ω :=
      funext fun j => (hω j.val).symm
    rw [hfun] at hmem
    exact hmem.le
  -- Measurable null superset `N_meas` on `(𝒳, Q)` outside which differentiability and Lipschitz hold:
  let B_mk : 𝒳 → ℝ := hB_L2.aemeasurable.mk B
  have hB_mk_meas : Measurable B_mk := hB_L2.aemeasurable.measurable_mk
  have hB_mk_ae : B =ᵐ[Q] B_mk := hB_L2.aemeasurable.ae_eq_mk
  let m_lip : 𝒳 → ℝ := fun x => max (B_mk x) 0
  have hm_lip_meas : Measurable m_lip := hB_mk_meas.max measurable_const
  have hm_lip_L2 : MemLp m_lip 2 Q := (hB_L2.ae_eq hB_mk_ae).sup (memLp_const 0)
  have hgood_Q : ∀ᵐ x ∂Q,
      DifferentiableOn ℝ (fun θ => Real.log (M.density θ x)) (Metric.ball θ_star r) ∧
      (∀ θ₁ ∈ Metric.ball θ_star r, ∀ θ₂ ∈ Metric.ball θ_star r,
        ‖obsScore M.density θ₁ x - obsScore M.density θ₂ x‖ ≤ B x * ‖θ₁ - θ₂‖) ∧
      B x = B_mk x :=
    hdiff.and (hLip.and hB_mk_ae)
  obtain ⟨N_meas, hN_sub, hN_meas, hN_null⟩ :=
    exists_measurable_superset_of_null (mem_ae_iff.mp hgood_Q)
  -- Estimating function `ψ` masked to `0` on `N_meas`:
  let ψ : EuclideanSpace ℝ (Fin m) → Fin m → (𝒳 → ℝ) :=
    fun θ j x => if x ∈ N_meas then 0 else (scoreMod M.density θ x).ofLp j
  have hψ_meas : ∀ (θ : EuclideanSpace ℝ (Fin m)) (j : Fin m), Measurable (ψ θ j) := by
    intro θ j
    have hfn : ψ θ j = N_meas.piecewise (fun _ => 0)
        (fun x => (scoreMod M.density θ x).ofLp j) := by
      ext x
      by_cases hx : x ∈ N_meas <;> simp [ψ, Set.piecewise, hx]
    rw [hfn]
    exact Measurable.piecewise hN_meas measurable_const
      ((PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) j).measurable.comp
        (measurable_scoreMod M.density_meas θ))
  have hψ_joint : ∀ (n : ℕ) (h : Fin m), Measurable
      (fun p : (ℕ → 𝒳) × 𝒳 => ψ (θ_hat n (fun i : Fin n => X₀ i.val p.1)) h p.2) := by
    intro n h
    have hfn : (fun p : (ℕ → 𝒳) × 𝒳 => ψ (θ_hat n (fun i : Fin n => X₀ i.val p.1)) h p.2) =
        (Prod.snd ⁻¹' N_meas).piecewise (fun _ => 0)
          (fun p => (Function.uncurry (scoreMod M.density)
            (θ_hat n (fun i : Fin n => X₀ i.val p.1), p.2)).ofLp h) := by
      ext p
      by_cases hp : p.2 ∈ N_meas <;> simp [ψ, Set.piecewise, Function.uncurry, hp]
    rw [hfn]
    refine Measurable.piecewise (measurable_snd hN_meas) measurable_const ?_
    exact ((PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) h).measurable.comp
      (measurable_uncurry_scoreMod hf_joint)).comp
      (((hθhat_μ₀_meas n).comp measurable_fst).prodMk measurable_snd)
  have hLip_ψ : ∀ θ₁ : EuclideanSpace ℝ (Fin m), ‖θ₁ - θ_star‖ < r₁ →
      ∀ θ₂ : EuclideanSpace ℝ (Fin m), ‖θ₂ - θ_star‖ < r₁ →
      ∀ (j : Fin m) (x : 𝒳), |ψ θ₁ j x - ψ θ₂ j x| ≤ m_lip x * ‖θ₁ - θ₂‖ := by
    intro θ₁ h₁ θ₂ h₂ j x
    by_cases hxN : x ∈ N_meas
    · simp only [ψ, hxN, ite_true, sub_self, abs_zero]
      exact mul_nonneg (le_max_right _ _) (norm_nonneg _)
    · have hxg : DifferentiableOn ℝ (fun θ => Real.log (M.density θ x)) (Metric.ball θ_star r) ∧
          (∀ u₁ ∈ Metric.ball θ_star r, ∀ u₂ ∈ Metric.ball θ_star r,
            ‖obsScore M.density u₁ x - obsScore M.density u₂ x‖ ≤ B x * ‖u₁ - u₂‖) ∧
          B x = B_mk x := by
        by_contra hnot
        exact hxN (hN_sub hnot)
      have hb₁ : θ₁ ∈ Metric.ball θ_star r :=
        hU₁_sub_r (by rwa [Metric.mem_ball, dist_eq_norm])
      have hb₂ : θ₂ ∈ Metric.ball θ_star r :=
        hU₁_sub_r (by rwa [Metric.mem_ball, dist_eq_norm])
      have hd₁ : DifferentiableAt ℝ (fun θ => Real.log (M.density θ x)) θ₁ :=
        (hxg.1 θ₁ hb₁).differentiableAt (Metric.isOpen_ball.mem_nhds hb₁)
      have hd₂ : DifferentiableAt ℝ (fun θ => Real.log (M.density θ x)) θ₂ :=
        (hxg.1 θ₂ hb₂).differentiableAt (Metric.isOpen_ball.mem_nhds hb₂)
      simp only [ψ, hxN, ite_false, scoreMod_eq_obsScore hd₁, scoreMod_eq_obsScore hd₂]
      calc |(obsScore M.density θ₁ x).ofLp j - (obsScore M.density θ₂ x).ofLp j|
          = ‖(obsScore M.density θ₁ x - obsScore M.density θ₂ x).ofLp j‖ := by
            simp [Real.norm_eq_abs]
        _ ≤ ‖obsScore M.density θ₁ x - obsScore M.density θ₂ x‖ :=
            PiLp.norm_apply_le _ j
        _ ≤ B x * ‖θ₁ - θ₂‖ := hxg.2.1 θ₁ hb₁ θ₂ hb₂
        _ ≤ m_lip x * ‖θ₁ - θ₂‖ := by
            dsimp [m_lip]
            rw [← hxg.2.2]
            exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  -- Dominated differentiation of `expectedLogLik` on `U₁`:
  have hψ_ae_obs : ∀ θ ∈ Metric.ball θ_star r₁, ∀ h : Fin m,
      ψ θ h =ᵐ[Q] fun x => (obsScore M.density θ x).ofLp h := by
    intro θ hθ h
    have hnot_N : ∀ᵐ x ∂Q, x ∉ N_meas := by
      rw [ae_iff]; exact measure_mono_null (fun x hx => by simpa using hx) hN_null
    filter_upwards [hnot_N] with x hxN
    have hxg : DifferentiableOn ℝ (fun u => Real.log (M.density u x)) (Metric.ball θ_star r) := by
      by_contra hnot
      exact hxN (hN_sub (fun hall => hnot hall.1))
    have hd : DifferentiableAt ℝ (fun u => Real.log (M.density u x)) θ :=
      (hxg θ (hU₁_sub_r hθ)).differentiableAt (Metric.isOpen_ball.mem_nhds (hU₁_sub_r hθ))
    simp [ψ, hxN, scoreMod_eq_obsScore hd]
  let M₁_env : 𝒳 → ℝ := fun x => ‖obsScore M.density θ_star x‖ + r * m_lip x
  have hM₁_int : Integrable M₁_env Q :=
    (hs_L2.integrable one_le_two).norm.add ((hm_lip_L2.integrable one_le_two).const_mul r)
  have hae_fd_U₁ : ∀ᵐ x ∂Q, ∀ w ∈ Metric.ball θ_star r₁,
      HasFDerivAt (fun u => Real.log (M.density u x))
        (fderiv ℝ (fun u => Real.log (M.density u x)) w) w ∧
      ‖fderiv ℝ (fun u => Real.log (M.density u x)) w‖ ≤ M₁_env x := by
    filter_upwards [hgood_Q] with x ⟨hdx, hLipx, hBx⟩ w hw
    have hwr : w ∈ Metric.ball θ_star r := hU₁_sub_r hw
    have hdw : DifferentiableAt ℝ (fun u => Real.log (M.density u x)) w :=
      (hdx w hwr).differentiableAt (Metric.isOpen_ball.mem_nhds hwr)
    refine ⟨hdw.hasFDerivAt, ?_⟩
    have hnorm_eq : ∀ z : EuclideanSpace ℝ (Fin m),
        ‖fderiv ℝ (fun u => Real.log (M.density u x)) z‖ = ‖obsScore M.density z x‖ := by
      intro z
      dsimp [obsScore, gradient]
      exact (LinearIsometryEquiv.norm_map _ _).symm
    rw [hnorm_eq w]
    have htri := norm_le_insert' (obsScore M.density w x) (obsScore M.density θ_star x)
    have hlip_w := hLipx w hwr θ_star (Metric.mem_ball_self hr)
    have hdist_le : ‖w - θ_star‖ ≤ r := (Metric.mem_ball.mp hwr).le
    have hB_le : B x * ‖w - θ_star‖ ≤ r * m_lip x := by
      calc B x * ‖w - θ_star‖ ≤ m_lip x * ‖w - θ_star‖ := by
            dsimp [m_lip]; rw [← hBx]
            exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
        _ ≤ m_lip x * r := mul_le_mul_of_nonneg_left hdist_le (le_max_right _ _)
        _ = r * m_lip x := mul_comm _ _
    dsimp [M₁_env]
    linarith
  have hℓ_fderiv : ∀ w ∈ Metric.ball θ_star r₁,
      HasFDerivAt (expectedLogLik M.density Q)
        (∫ x, fderiv ℝ (fun u => Real.log (M.density u x)) w ∂Q) w ∧
      ∀ h : Fin m,
        fderiv ℝ (expectedLogLik M.density Q) w (EuclideanSpace.single h 1) =
          ∫ x, ψ w h x ∂Q := by
    intro w hw
    have hw_Θ : w ∈ Θ := interior_subset (hU₁_sub_int hw)
    have hlog_w_int : Integrable (fun x => Real.log (M.density w x)) Q :=
      hG_log_int.mono' (Real.measurable_log.comp (M.density_meas w)).aestronglyMeasurable
        (hG_log_bd.mono fun x hx => by simpa [Real.norm_eq_abs] using hx w hw_Θ)
    obtain ⟨rw_pos, hrw, _⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball w hw
    have hfd_aesm : AEStronglyMeasurable
        (fun x => fderiv ℝ (fun u => Real.log (M.density u x)) w) Q :=
      aestronglyMeasurable_fderiv_of_hasFDerivAt (θ₀ := w) hrw
        (fun z _ => (Real.measurable_log.comp (M.density_meas z)).aemeasurable)
        (hae_fd_U₁.mono fun x hx => (hx w hw).1)
    have hfd_int : Integrable (fun x => fderiv ℝ (fun u => Real.log (M.density u x)) w) Q :=
      hM₁_int.mono' hfd_aesm (hae_fd_U₁.mono fun x hx => (hx w hw).2)
    have hd_w := hasFDerivAt_integral_of_dominated_of_fderiv_le
      (Metric.isOpen_ball.mem_nhds hw)
      (Eventually.of_forall fun z =>
        (Real.measurable_log.comp (M.density_meas z)).aestronglyMeasurable)
      hlog_w_int hfd_aesm
      (hae_fd_U₁.mono fun x hx z hz => (hx z hz).2)
      hM₁_int
      (hae_fd_U₁.mono fun x hx z hz => (hx z hz).1)
    refine ⟨hd_w, fun h => ?_⟩
    have hfd_w_eq : fderiv ℝ (expectedLogLik M.density Q) w =
        ∫ x, fderiv ℝ (fun u => Real.log (M.density u x)) w ∂Q := hd_w.fderiv
    rw [hfd_w_eq]
    let ev_h : (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single h 1)
    have hcomm := (ev_h.integral_comp_comm hfd_int).symm
    change ev_h (∫ x, fderiv ℝ (fun u => Real.log (M.density u x)) w ∂Q) = _
    rw [hcomm, integral_congr_ae (hψ_ae_obs w hw h)]
    refine integral_congr_ae (ae_of_all Q fun x => ?_)
    dsimp [ev_h, obsScore]
    have h1 : ⟪gradient (fun u => Real.log (M.density u x)) w, EuclideanSpace.single h 1⟫ =
        fderiv ℝ (fun u => Real.log (M.density u x)) w (EuclideanSpace.single h 1) := by
      rw [gradient, InnerProductSpace.toDual_symm_apply]
    have h2 : ⟪gradient (fun u => Real.log (M.density u x)) w, EuclideanSpace.single h 1⟫ =
        (gradient (fun u => Real.log (M.density u x)) w).ofLp h := by
      rw [PiLp.inner_apply]; simp
    linarith
  -- `hPθ₀_zero`: `θ_star ∈ interior Θ` maximizes `expectedLogLik` on `Θ`:
  have hℓ_max : IsMaxOn (expectedLogLik M.density Q) Θ θ_star := by
    intro θ hθ
    change expectedLogLik M.density Q θ ≤ expectedLogLik M.density Q θ_star
    rcases eq_or_ne θ θ_star with rfl | hne
    · exact le_rfl
    · exact (huniq θ hθ hne).le
  have hfd_ℓ_zero : fderiv ℝ (expectedLogLik M.density Q) θ_star = 0 := by
    have hd_star := (hℓ_fderiv θ_star (Metric.mem_ball_self hr₁_pos)).1
    rw [hd_star.fderiv]
    exact result_10_7_score_at_interior_maximum hθ_star_int hℓ_max hd_star
  have hPθ₀_zero : ∀ h : Fin m, ∫ x, ψ θ_star h x ∂Q = 0 := by
    intro h
    rw [← (hℓ_fderiv θ_star (Metric.mem_ball_self hr₁_pos)).2 h, hfd_ℓ_zero, _root_.zero_apply]
  -- `V := -expectedHessian M.density Q θ_star` is nonsingular, symmetric, and gives `hfrechet`:
  set H := expectedHessian M.density Q θ_star
  set V : Matrix (Fin m) (Fin m) ℝ := -H
  have hH_sym : Hᵀ = H := by
    have hh := hH_pos.isHermitian
    rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at hh
  have hV_unit : IsUnit V.det := by
    dsimp [V]
    rw [Matrix.det_neg, Fintype.card_fin]
    exact IsUnit.mul (IsUnit.pow m isUnit_one.neg) (isUnit_iff_ne_zero.mpr hH_pos.det_pos.ne')
  have hfrechet : ∀ ε > 0, ∃ δ > 0, ∀ θ : EuclideanSpace ℝ (Fin m),
      0 < ‖θ - θ_star‖ → ‖θ - θ_star‖ < δ →
      (⨆ h : Fin m, ENNReal.ofReal
          |∫ x, ψ θ h x ∂Q - ∫ x, ψ θ_star h x ∂Q -
            AsymptoticStatistics.EmpiricalProcess.Vlin V (θ - θ_star) h|)
        ≤ ENNReal.ofReal (ε * ‖θ - θ_star‖) := by
    intro ε hε
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · refine ⟨r₁, hr₁_pos, fun θ _ _ => ?_⟩
      simp
    · -- `H.PosDef` with `m ≥ 1` forces `fderiv ℝ (fderiv ℝ ℓ) θ_star ≠ 0`, hence `DifferentiableAt`:
      let i0 : Fin m := ⟨0, hm_pos⟩
      let e0 : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i0 1
      have he0_ne : e0.ofLp ≠ 0 := by
        intro hz
        have h1 : (1 : ℝ) = 0 := by simpa [e0] using congrFun hz i0
        norm_num at h1
      have hH00_pos : 0 < H i0 i0 := by
        have hp := hH_pos.dotProduct_mulVec_pos he0_ne
        have hquad : e0.ofLp ⬝ᵥ H *ᵥ e0.ofLp = H i0 i0 := by
          simp only [e0, dotProduct, mulVec, PiLp.single_apply]
          rw [Finset.sum_eq_single i0]
          · simp
          · intro k _ hki0; simp [hki0]
          · intro hi0; exact False.elim (hi0 (Finset.mem_univ i0))
        rwa [star_trivial, hquad] at hp
      have hfd2_ne : fderiv ℝ (fderiv ℝ (expectedLogLik M.density Q)) θ_star ≠ 0 := by
        intro hz
        have h00 : H i0 i0 = 0 := by
          dsimp [H, expectedHessian, expectedHessianFunc, hessianMatrix]
          rw [hz]; simp
        linarith
      have hfd_ℓ_diff : DifferentiableAt ℝ (fderiv ℝ (expectedLogLik M.density Q)) θ_star := by
        by_contra hnot
        exact hfd2_ne (fderiv_zero_of_not_differentiableAt hnot)
      have ho := hfd_ℓ_diff.hasFDerivAt.isLittleO.bound hε
      obtain ⟨δ₁, hδ₁_pos, hδ₁_bd⟩ := Metric.eventually_nhds_iff_ball.mp ho
      refine ⟨min δ₁ r₁, lt_min hδ₁_pos hr₁_pos, fun θ _hpos hlt => ?_⟩
      have hlt_δ₁ : θ ∈ Metric.ball θ_star δ₁ :=
        Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hlt.trans_le (min_le_left _ _))
      have hlt_r₁ : θ ∈ Metric.ball θ_star r₁ :=
        Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hlt.trans_le (min_le_right _ _))
      have hnorm_bd := hδ₁_bd θ hlt_δ₁
      refine iSup_le fun h => ENNReal.ofReal_le_ofReal ?_
      rw [← (hℓ_fderiv θ hlt_r₁).2 h, ← (hℓ_fderiv θ_star (Metric.mem_ball_self hr₁_pos)).2 h]
      have hVlin_eq : AsymptoticStatistics.EmpiricalProcess.Vlin V (θ - θ_star) h =
          fderiv ℝ (fderiv ℝ (expectedLogLik M.density Q)) θ_star (θ - θ_star)
            (EuclideanSpace.single h 1) := by
        dsimp [AsymptoticStatistics.EmpiricalProcess.Vlin, V]
        set d := θ - θ_star
        have hd_sum : d = ∑ j : Fin m, d.ofLp j • EuclideanSpace.single j 1 := by
          ext a; simp [Pi.single_apply]
        conv_rhs => rw [hd_sum]
        rw [map_sum, _root_.sum_apply]
        simp only [mulVec, dotProduct, Matrix.neg_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, _root_.smul_apply, smul_eq_mul]
        have hH_hj : -H h j =
            fderiv ℝ (fderiv ℝ (expectedLogLik M.density Q)) θ_star
              (EuclideanSpace.single j 1) (EuclideanSpace.single h 1) := by
          have hsym_jh : H h j = H j h := by
            conv_lhs => rw [← hH_sym]
            rfl
          rw [hsym_jh]
          dsimp [H, expectedHessian, expectedHessianFunc, hessianMatrix]
          ring
        rw [hH_hj, mul_comm]
        rfl
      rw [hVlin_eq]
      let rem : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
        fderiv ℝ (expectedLogLik M.density Q) θ -
          fderiv ℝ (expectedLogLik M.density Q) θ_star -
          fderiv ℝ (fderiv ℝ (expectedLogLik M.density Q)) θ_star (θ - θ_star)
      have heval_rem :
          fderiv ℝ (expectedLogLik M.density Q) θ (EuclideanSpace.single h 1) -
            fderiv ℝ (expectedLogLik M.density Q) θ_star (EuclideanSpace.single h 1) -
            fderiv ℝ (fderiv ℝ (expectedLogLik M.density Q)) θ_star (θ - θ_star)
              (EuclideanSpace.single h 1) =
          rem (EuclideanSpace.single h 1) := rfl
      rw [heval_rem, ← Real.norm_eq_abs]
      have heh_norm : ‖(EuclideanSpace.single h (1 : ℝ) : EuclideanSpace ℝ (Fin m))‖ ≤ 1 := by simp
      calc ‖rem (EuclideanSpace.single h 1)‖
          ≤ ‖rem‖ * ‖(EuclideanSpace.single h (1 : ℝ) : EuclideanSpace ℝ (Fin m))‖ :=
            rem.le_opNorm _
        _ ≤ ‖rem‖ * 1 := mul_le_mul_of_nonneg_left heh_norm (norm_nonneg _)
        _ ≤ ε * ‖θ - θ_star‖ := by rw [mul_one]; exact hnorm_bd
  -- `hψ_L2`: `MemLp (psiVec ψ θ_star) 2 Q`:
  have hψ_L2 : MemLp (AsymptoticStatistics.EmpiricalProcess.psiVec ψ θ_star) 2 Q := by
    have hae_vec : AsymptoticStatistics.EmpiricalProcess.psiVec ψ θ_star =ᵐ[Q]
        obsScore M.density θ_star := by
      have hall := ae_all_iff.mpr fun j : Fin m =>
        hψ_ae_obs θ_star (Metric.mem_ball_self hr₁_pos) j
      filter_upwards [hall] with x hx
      ext j
      simpa [AsymptoticStatistics.EmpiricalProcess.psiVec] using hx j
    exact hs_L2.ae_eq hae_vec.symm
  have hmax₀ (n : ℕ) : ∀ᵐ y ∂μ₀,
      IsMaxOn (fun θ => (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (M.density θ (X₀ i.val y)))
        Θ (θ_hat n (fun i : Fin n => X₀ i.val y)) := by
    obtain ⟨D, hDcount, hDsub, hDdense⟩ := TopologicalSpace.exists_countable_dense_subset Θ
    let f := fun (y : ℕ → 𝒳) θ =>
      (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (M.density θ (X₀ i.val y))
    let estimate := fun y => θ_hat n (fun i : Fin n => X₀ i.val y)
    have hmeas (g : (ℕ → 𝒳) → EuclideanSpace ℝ (Fin m)) (hg : Measurable g) :
        Measurable (fun y => f y (g y)) :=
      Measurable.const_mul (Finset.measurable_sum _ fun i _ =>
        Real.measurable_log.comp (hf_joint.comp (hg.prodMk (hX₀_meas i.val)))) _
    have hDmax (θ : D) : ∀ᵐ y ∂μ₀, f y θ ≤ f y (estimate y) := by
      apply (ae_map_iff hΦ_meas.aemeasurable
        (measurableSet_le (hmeas _ measurable_const) (hmeas _ (hθhat_μ₀_meas n)))).2
      filter_upwards [hX'_all_ae, hmax n] with ω hω h
      have hBound : (n : ℝ)⁻¹ * (∑ i : Fin n, Real.log (M.density θ (X i.val ω))) ≤
          (n : ℝ)⁻¹ * ∑ i : Fin n,
            Real.log (M.density (θ_hat n (fun j : Fin n => X j.val ω)) (X i.val ω)) :=
        h (hDsub θ.property)
      simpa only [f, estimate, X₀, Φ, ← hω] using hBound
    let _ : Countable D := hDcount.to_subtype
    have hcont₀ (i : Fin n) : ∀ᵐ y ∂μ₀,
        ContinuousOn (fun θ => Real.log (M.density θ (X₀ i.val y))) Θ := by
      exact ae_of_ae_map
        (p := fun x => ContinuousOn (fun θ => Real.log (M.density θ x)) Θ)
        (hX₀_meas i.val).aemeasurable (by rwa [hX₀_map])
    filter_upwards [ae_all_iff.mpr hDmax, ae_all_iff.mpr hcont₀] with y hy hc θ hθ
    have hf : ContinuousOn (f y) Θ :=
      (continuousOn_finsetSum _ fun i _ => hc i).const_mul _
    have hclosed : IsClosed {θ ∈ Θ | f y θ ≤ f y (estimate y)} :=
      hΘ_comp.isClosed.isClosed_le hf continuousOn_const
    have hsubset : D ⊆ {θ ∈ Θ | f y θ ≤ f y (estimate y)} :=
      fun θ hθ => ⟨hDsub hθ, hy ⟨θ, hθ⟩⟩
    exact (closure_minimal hsubset hclosed (hDdense hθ)).2
  -- `h_est_eq`: exact first-order optimality on `{θ_hat ∈ ball θ_star r₁} ∩ {∀ i < n, X₀ i ∉ N_meas}`:
  have h_est_eq : AsymptoticStatistics.EmpiricalProcess.TendstoZeroInOuterProbSup μ₀
      (fun n y h =>
        Real.sqrt n * AsymptoticStatistics.EmpiricalProcess.empiricalAvg
          (ψ (θ_hat n (fun i : Fin n => X₀ i.val y)) h) n (fun i : Fin n => X₀ i.val y)) := by
    intro ε hε
    let E_bad : ℕ → Set (ℕ → 𝒳) := fun n =>
      {y | r₁ / 2 < ‖θ_hat n (fun i : Fin n => X₀ i.val y) - θ_star‖} ∪
        ⋃ i ∈ Finset.range n, X₀ i ⁻¹' N_meas
    have hE_meas : ∀ n, MeasurableSet (E_bad n) := fun n =>
      (measurableSet_lt measurable_const ((hθhat_μ₀_meas n).sub_const θ_star).norm).union
        (Finset.measurableSet_biUnion _ fun i _ => (hX₀_meas i) hN_meas)
    have hN_μ₀_zero : ∀ i : ℕ, μ₀ (X₀ i ⁻¹' N_meas) = 0 := by
      intro i
      rw [← Measure.map_apply (hX₀_meas i) hN_meas, hX₀_map i]
      exact hN_null
    have hE_tendsto : Tendsto (fun n => μ₀ (E_bad n)) atTop (𝓝 0) := by
      have ht_ball := h_consist_μ₀ (r₁ / 2) (half_pos hr₁_pos)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_ball
        (fun _ => zero_le) fun n => ?_
      have hunion_null : μ₀ (⋃ i ∈ Finset.range n, X₀ i ⁻¹' N_meas) = 0 :=
        measure_biUnion_null_iff (Finset.countable_toSet _) |>.mpr fun i _ => hN_μ₀_zero i
      calc μ₀ (E_bad n)
          ≤ μ₀ {y | r₁ / 2 < ‖θ_hat n (fun i : Fin n => X₀ i.val y) - θ_star‖} +
              μ₀ (⋃ i ∈ Finset.range n, X₀ i ⁻¹' N_meas) := measure_union_le _ _
        _ = μ₀ {y | r₁ / 2 < ‖θ_hat n (fun i : Fin n => X₀ i.val y) - θ_star‖} := by
            rw [hunion_null, add_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hE_tendsto
      (fun _ => zero_le) fun n => ?_
    refine (AsymptoticStatistics.EmpiricalProcess.outerMeasureStar_le_measure μ₀ _).trans ?_
    apply measure_mono_ae
    filter_upwards [hmax₀ n] with y hmax_y hy
    obtain ⟨h, hh⟩ := hy
    by_contra hnot_bad
    rcases not_or.mp hnot_bad with ⟨hnorm_le, hnot_N_all⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp only [Nat.cast_zero, Real.sqrt_zero, zero_mul, abs_zero] at hh
      linarith
    · have hn_real_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      have hθ_in_r₁ : θ_hat n (fun i : Fin n => X₀ i.val y) ∈ Metric.ball θ_star r₁ := by
        rw [Metric.mem_ball, dist_eq_norm]
        exact (not_lt.mp hnorm_le).trans_lt (half_lt_self hr₁_pos)
      have hθ_int : θ_hat n (fun i : Fin n => X₀ i.val y) ∈ interior Θ :=
        hU₁_sub_int hθ_in_r₁
      have hθ_r : θ_hat n (fun i : Fin n => X₀ i.val y) ∈ Metric.ball θ_star r :=
        hU₁_sub_r hθ_in_r₁
      have hx_good : ∀ i : Fin n,
          DifferentiableAt ℝ (fun u => Real.log (M.density u (X₀ i.val y)))
            (θ_hat n (fun j : Fin n => X₀ j.val y)) ∧
          X₀ i.val y ∉ N_meas := by
        intro i
        have hi_notN : X₀ i.val y ∉ N_meas := by
          intro hmem
          exact hnot_N_all (Set.mem_biUnion (Finset.mem_range.mpr i.isLt) hmem)
        have hdiff_on : DifferentiableOn ℝ (fun u => Real.log (M.density u (X₀ i.val y)))
            (Metric.ball θ_star r) := by
          by_contra hnd
          exact hi_notN (hN_sub (fun hall => hnd hall.1))
        exact ⟨(hdiff_on _ hθ_r).differentiableAt (Metric.isOpen_ball.mem_nhds hθ_r), hi_notN⟩
      let g_y : EuclideanSpace ℝ (Fin m) → ℝ :=
        fun u => (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (M.density u (X₀ i.val y))
      have hgy_deriv : HasFDerivAt g_y
          ((n : ℝ)⁻¹ • ∑ i : Fin n,
            fderiv ℝ (fun u => Real.log (M.density u (X₀ i.val y)))
              (θ_hat n (fun j : Fin n => X₀ j.val y)))
          (θ_hat n (fun j : Fin n => X₀ j.val y)) :=
        (HasFDerivAt.fun_sum fun i _ => (hx_good i).1.hasFDerivAt).const_mul (n : ℝ)⁻¹
      have hgy_zero := result_10_7_score_at_interior_maximum hθ_int
        hmax_y hgy_deriv
      have heval_zero : ((n : ℝ)⁻¹ • ∑ i : Fin n,
          fderiv ℝ (fun u => Real.log (M.density u (X₀ i.val y)))
            (θ_hat n (fun j : Fin n => X₀ j.val y))) (EuclideanSpace.single h 1) = 0 := by
        rw [hgy_zero, _root_.zero_apply]
      have hemp_eq : AsymptoticStatistics.EmpiricalProcess.empiricalAvg
          (ψ (θ_hat n (fun i : Fin n => X₀ i.val y)) h) n (fun i : Fin n => X₀ i.val y) = 0 := by
        dsimp [AsymptoticStatistics.EmpiricalProcess.empiricalAvg]
        rw [_root_.smul_apply, _root_.sum_apply, smul_eq_mul] at heval_zero
        rw [← heval_zero]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        obtain ⟨hdi, hni⟩ := hx_good i
        simp only [ψ, hni, ite_false, scoreMod_eq_obsScore hdi, obsScore]
        have h1 : ⟪gradient (fun u => Real.log (M.density u (X₀ i.val y)))
            (θ_hat n (fun j : Fin n => X₀ j.val y)), EuclideanSpace.single h 1⟫ =
            fderiv ℝ (fun u => Real.log (M.density u (X₀ i.val y)))
              (θ_hat n (fun j : Fin n => X₀ j.val y)) (EuclideanSpace.single h 1) := by
          rw [gradient, InnerProductSpace.toDual_symm_apply]
        have h2 : ⟪gradient (fun u => Real.log (M.density u (X₀ i.val y)))
            (θ_hat n (fun j : Fin n => X₀ j.val y)), EuclideanSpace.single h 1⟫ =
            (gradient (fun u => Real.log (M.density u (X₀ i.val y)))
              (θ_hat n (fun j : Fin n => X₀ j.val y))).ofLp h := by
          rw [PiLp.inner_apply]; simp
        linarith
      rw [hemp_eq, mul_zero, abs_zero] at hh
      linarith
  -- Invoke `StatLean`'s `zEstimator_asymptotic_normality`:
  have hwc := AsymptoticStatistics.EmpiricalProcess.zEstimator_asymptotic_normality
    Q ψ θ_star V hV_unit r₁ hr₁_pos m_lip hm_lip_L2 hm_lip_meas hLip_ψ hψ_meas hPθ₀_zero
    hfrechet hψ_L2 θ_hat μ₀ X₀ hX₀_meas hX₀_indep hX₀_id (hX₀_map 0) hθhat_μ₀_meas
    hψ_joint h_consist_μ₀ h_est_eq
  -- Identify `V⁻¹ * psiCov Q ψ θ_star * (V⁻¹)ᵀ = H⁻¹ * I * H⁻¹`:
  have hcov_eq : AsymptoticStatistics.EmpiricalProcess.psiCov Q ψ θ_star =
      fisherInfo M.density θ_star Q := by
    ext a b
    dsimp [AsymptoticStatistics.EmpiricalProcess.psiCov, fisherInfo]
    refine integral_congr_ae ?_
    filter_upwards [hψ_ae_obs θ_star (Metric.mem_ball_self hr₁_pos) a,
      hψ_ae_obs θ_star (Metric.mem_ball_self hr₁_pos) b] with x ha hb
    rw [ha, hb]
  have hVinv : V⁻¹ = -H⁻¹ := by
    have hHdet_unit : IsUnit H.det := isUnit_iff_ne_zero.mpr hH_pos.det_pos.ne'
    have hleft : (-H⁻¹) * V = 1 := by
      dsimp [V]
      rw [neg_mul_neg]
      exact Matrix.nonsing_inv_mul H hHdet_unit
    exact Matrix.inv_eq_left_inv hleft
  have hHinv_sym : (H⁻¹)ᵀ = H⁻¹ := by
    have hh := hH_pos.inv.isHermitian
    rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at hh
  have hsand_eq : V⁻¹ * AsymptoticStatistics.EmpiricalProcess.psiCov Q ψ θ_star * (V⁻¹)ᵀ =
      H⁻¹ * fisherInfo M.density θ_star Q * H⁻¹ := by
    rw [hcov_eq, hVinv, transpose_neg, hHinv_sym]
    simp [neg_mul, mul_neg]
  rw [hsand_eq, ← hZ.map_eq] at hwc
  -- Transfer pushforward weak convergence from `(ℕ → 𝒳, μ₀)` back to `(Ω, P)`:
  have hmap_seq : ∀ n : ℕ,
      μ₀.map (fun y => Real.sqrt (n : ℝ) • (θ_hat n (fun i : Fin n => X₀ i.val y) - θ_star)) =
      P.map (fun ω => Real.sqrt (n : ℝ) • (θ_hat n (fun i : Fin n => X i.val ω) - θ_star)) := by
    intro n
    change (P.map Φ).map _ = _
    have hfn_m : Measurable
        (fun y : ℕ → 𝒳 => Real.sqrt (n : ℝ) • (θ_hat n (fun i : Fin n => X₀ i.val y) - θ_star)) :=
      (continuous_const_smul (Real.sqrt (n : ℝ))).measurable.comp
        ((hθhat_μ₀_meas n).sub_const θ_star)
    rw [Measure.map_map hfn_m hΦ_meas]
    refine Measure.map_congr ?_
    filter_upwards [hX'_all_ae] with ω hω
    dsimp [Φ, X₀]
    have htup : (fun i : Fin n => X' i.val ω) = fun i : Fin n => X i.val ω :=
      funext fun i => (hω i.val).symm
    rw [htup]
  have hsrc_aem : ∀ n : ℕ, AEMeasurable
      (fun ω => Real.sqrt (n : ℝ) • (θ_hat n (fun i : Fin n => X i.val ω) - θ_star)) P := by
    intro n
    have htup_aem : AEMeasurable (fun ω => fun i : Fin n => X i.val ω) P := by
      refine ⟨fun ω i => X' i.val ω,
        measurable_pi_iff.mpr fun i : Fin n => hX'_meas i.val, ?_⟩
      filter_upwards [hX'_all_ae] with ω hω
      exact funext fun i => hω i.val
    exact (continuous_const_smul (Real.sqrt (n : ℝ))).measurable.comp_aemeasurable
      (((hθ_meas n).comp_aemeasurable htup_aem).sub_const θ_star)
  have hwc_P : AsymptoticStatistics.WeakConverges
      (fun n => P.map (fun ω =>
        Real.sqrt (n : ℝ) • (θ_hat n (fun i : Fin n => X i.val ω) - θ_star)))
      (P'.map Z) := by
    intro f
    simpa only [hmap_seq] using hwc f
  exact (tendstoInDistribution_iff_weakConverges hsrc_aem hZ.aemeasurable).mpr hwc_P

/-- PSE Theorem 10.9.
Asymptotic normality of the Maximum Likelihood Estimator: under the hypotheses of `Theorem 10.16`
together with Assumption 6 (`fisherInfo f θ₀ Q = expectedHessian f Q θ₀`, i.e., `I = H`),
`√n • (θ_hat_n - θ₀) ⇝ N(0, I⁻¹)`. -/
theorem theorem_10_9
    {𝒳 : Type} [MeasurableSpace 𝒳] {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Q : Measure 𝒳}
    {X : ℕ → Ω → 𝒳} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hQ : P.map (X 0) = Q)
    {m : ℕ} (M : ParametricFamily 𝒳 (EuclideanSpace ℝ (Fin m)))
    (hf_joint : Measurable (Function.uncurry M.density))
    {Θ : Set (EuclideanSpace ℝ (Fin m))} (hΘ_comp : IsCompact Θ)
    {θ₀ : EuclideanSpace ℝ (Fin m)} (hθ₀_int : θ₀ ∈ interior Θ)
    (hf_pos : ∀ θ x, 0 < M.density θ x)
    (hcont : ∀ᵐ x ∂Q, ContinuousOn (fun θ => Real.log (M.density θ x)) Θ)
    {G_log : 𝒳 → ℝ} (hG_log_int : Integrable G_log Q)
    (hG_log_bd : ∀ᵐ x ∂Q, ∀ θ ∈ Θ, |Real.log (M.density θ x)| ≤ G_log x)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ₀ →
      expectedLogLik M.density Q θ < expectedLogLik M.density Q θ₀)
    {r : ℝ} (hr : 0 < r)
    (hdiff : ∀ᵐ x ∂Q, DifferentiableOn ℝ (fun θ => Real.log (M.density θ x)) (Metric.ball θ₀ r))
    (hs_L2 : MemLp (obsScore M.density θ₀) 2 Q)
    (hH_cont : ContinuousOn (expectedHessianFunc M.density Q) (Metric.ball θ₀ r))
    {B : 𝒳 → ℝ} (hB_L2 : MemLp B 2 Q)
    (hLip : ∀ᵐ x ∂Q, ∀ θ₁ ∈ Metric.ball θ₀ r, ∀ θ₂ ∈ Metric.ball θ₀ r,
      ‖obsScore M.density θ₁ x - obsScore M.density θ₂ x‖ ≤ B x * ‖θ₁ - θ₂‖)
    (hH_pos : (expectedHessian M.density Q θ₀).PosDef)
    (hIH : fisherInfo M.density θ₀ Q = expectedHessian M.density Q θ₀)
    (θ_hat : ∀ n, (Fin n → 𝒳) → EuclideanSpace ℝ (Fin m))
    (hθ_meas : ∀ n, Measurable (θ_hat n))
    (hθ_mem : ∀ n (x : Fin n → 𝒳), θ_hat n x ∈ Θ)
    (hmax : ∀ n : ℕ, ∀ᵐ ω ∂P,
      IsMaxOn (fun θ => (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (M.density θ (X i.val ω)))
        Θ (θ_hat n (fun i : Fin n => X i.val ω)))
    {Z : Ω' → EuclideanSpace ℝ (Fin m)}
    (hZ : HasLaw Z (multivariateGaussian 0 (fisherInfo M.density θ₀ Q)⁻¹) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω =>
        Real.sqrt (n : ℝ) • (θ_hat n (fun i : Fin n => X i.val ω) - θ₀))
      atTop Z (fun _ => P) P' := by
  have hcollapse :
      (expectedHessian M.density Q θ₀)⁻¹ * fisherInfo M.density θ₀ Q *
          (expectedHessian M.density Q θ₀)⁻¹ =
        (fisherInfo M.density θ₀ Q)⁻¹ := by
    rw [hIH]
    have hunit : IsUnit (expectedHessian M.density Q θ₀).det :=
      isUnit_iff_ne_zero.mpr hH_pos.det_pos.ne'
    rw [Matrix.nonsing_inv_mul _ hunit, one_mul]
  have hZ_sand : HasLaw Z
      (multivariateGaussian 0
        ((expectedHessian M.density Q θ₀)⁻¹ * fisherInfo M.density θ₀ Q *
          (expectedHessian M.density Q θ₀)⁻¹)) P' := by
    rwa [hcollapse]
  exact theorem_10_16 hindep hident hQ M hf_joint hΘ_comp hθ₀_int hf_pos hcont hG_log_int
    hG_log_bd huniq hr hdiff hs_L2 hH_cont hB_L2 hLip hH_pos θ_hat hθ_meas hθ_mem hmax hZ_sand

/-! ### Asymptotic Cramér-Rao Efficiency (`Definition 10.10` & `Theorem 10.10`) -/

/-- PSE Theorem 10.10.
Definition 10.10: An estimator sequence `T_n` is asymptotically Cramér-Rao efficient at `θ₀` if
`I = fisherInfo f θ₀ Q` is positive definite and there exists a square-integrable limiting random
vector `Z` (`MemLp Z 2 P'`) such that `√n • (T_n - θ₀) ⇝ Z` with `E[Z] = 0` and `covMatrix Z P' = I⁻¹`. -/
def IsAsymptoticallyCREfficient
    {𝒳 Ω Ω' : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (P' : Measure Ω') [IsProbabilityMeasure P']
    (Q : Measure 𝒳) {m : ℕ} (M : ParametricFamily 𝒳 (EuclideanSpace ℝ (Fin m)))
    (θ₀ : EuclideanSpace ℝ (Fin m))
    (T : ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (Z : Ω' → EuclideanSpace ℝ (Fin m)) : Prop :=
  let I := fisherInfo M.density θ₀ Q
  I.PosDef ∧ MemLp Z 2 P' ∧
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (T n ω - θ₀)) atTop Z
      (fun _ => P) P' ∧
    (∫ ω', Z ω' ∂P') = 0 ∧
    covMatrix Z P' = I⁻¹

/-- PSE Theorem 10.10.
Under the conditions of `Theorem 10.9`, the Maximum Likelihood Estimator is asymptotically
Cramér-Rao efficient (`√n • (θ_hat_n - θ₀) ⇝ Z ~ N(0, I⁻¹)` with `Z ∈ L²(P')`, `E[Z] = 0`, and
`covMatrix Z P' = I⁻¹`). -/
theorem theorem_10_10
    {𝒳 : Type} [MeasurableSpace 𝒳] {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Q : Measure 𝒳}
    {X : ℕ → Ω → 𝒳} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hQ : P.map (X 0) = Q)
    {m : ℕ} (M : ParametricFamily 𝒳 (EuclideanSpace ℝ (Fin m)))
    (hf_joint : Measurable (Function.uncurry M.density))
    {Θ : Set (EuclideanSpace ℝ (Fin m))} (hΘ_comp : IsCompact Θ)
    {θ₀ : EuclideanSpace ℝ (Fin m)} (hθ₀_int : θ₀ ∈ interior Θ)
    (hf_pos : ∀ θ x, 0 < M.density θ x)
    (hcont : ∀ᵐ x ∂Q, ContinuousOn (fun θ => Real.log (M.density θ x)) Θ)
    {G_log : 𝒳 → ℝ} (hG_log_int : Integrable G_log Q)
    (hG_log_bd : ∀ᵐ x ∂Q, ∀ θ ∈ Θ, |Real.log (M.density θ x)| ≤ G_log x)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ₀ →
      expectedLogLik M.density Q θ < expectedLogLik M.density Q θ₀)
    {r : ℝ} (hr : 0 < r)
    (hdiff : ∀ᵐ x ∂Q, DifferentiableOn ℝ (fun θ => Real.log (M.density θ x)) (Metric.ball θ₀ r))
    (hs_L2 : MemLp (obsScore M.density θ₀) 2 Q)
    (hH_cont : ContinuousOn (expectedHessianFunc M.density Q) (Metric.ball θ₀ r))
    {B : 𝒳 → ℝ} (hB_L2 : MemLp B 2 Q)
    (hLip : ∀ᵐ x ∂Q, ∀ θ₁ ∈ Metric.ball θ₀ r, ∀ θ₂ ∈ Metric.ball θ₀ r,
      ‖obsScore M.density θ₁ x - obsScore M.density θ₂ x‖ ≤ B x * ‖θ₁ - θ₂‖)
    (hH_pos : (expectedHessian M.density Q θ₀).PosDef)
    (hIH : fisherInfo M.density θ₀ Q = expectedHessian M.density Q θ₀)
    (θ_hat : ∀ n, (Fin n → 𝒳) → EuclideanSpace ℝ (Fin m))
    (hθ_meas : ∀ n, Measurable (θ_hat n))
    (hθ_mem : ∀ n (x : Fin n → 𝒳), θ_hat n x ∈ Θ)
    (hmax : ∀ n : ℕ, ∀ᵐ ω ∂P,
      IsMaxOn (fun θ => (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (M.density θ (X i.val ω)))
        Θ (θ_hat n (fun i : Fin n => X i.val ω)))
    {Z : Ω' → EuclideanSpace ℝ (Fin m)}
    (hZ : HasLaw Z (multivariateGaussian 0 (fisherInfo M.density θ₀ Q)⁻¹) P') :
    IsAsymptoticallyCREfficient P P' Q M θ₀
      (fun n ω => θ_hat n (fun i : Fin n => X i.val ω)) Z := by
  set I := fisherInfo M.density θ₀ Q
  have hI_pos : I.PosDef := by rwa [hIH]
  have hIinv_psd : I⁻¹.PosSemidef := hI_pos.inv.posSemidef
  have hconv := theorem_10_9 hindep hident hQ M hf_joint hΘ_comp hθ₀_int hf_pos hcont hG_log_int
    hG_log_bd huniq hr hdiff hs_L2 hH_cont hB_L2 hLip hH_pos hIH θ_hat hθ_meas hθ_mem hmax hZ
  have hZ_L2 : MemLp Z 2 P' := by
    have hm : MemLp (id : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) 2 (P'.map Z) := by
      rw [hZ.map_eq]
      exact IsGaussian.memLp_two_id
    exact (memLp_map_measure_iff aestronglyMeasurable_id hZ.aemeasurable).mp hm
  have hZ_mean : (∫ ω', Z ω' ∂P') = 0 := by
    have hm : (∫ y, y ∂(P'.map Z)) = ∫ ω', Z ω' ∂P' :=
      integral_map hZ.aemeasurable aestronglyMeasurable_id
    rw [← hm, hZ.map_eq]
    exact integral_id_multivariateGaussian
  have hZ_cov : covMatrix Z P' = I⁻¹ := by
    ext a b
    dsimp [covMatrix]
    have hmap_cov := covariance_map
      (PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) a).aestronglyMeasurable
      (PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) b).aestronglyMeasurable
      hZ.aemeasurable
    change cov[(fun f : EuclideanSpace ℝ (Fin m) => f.ofLp a) ∘ Z,
      (fun f : EuclideanSpace ℝ (Fin m) => f.ofLp b) ∘ Z; P'] = I⁻¹ a b
    rw [← hmap_cov, hZ.map_eq]
    exact covariance_eval_multivariateGaussian hIinv_psd a b
  exact ⟨hI_pos, hZ_L2, hconv, hZ_mean, hZ_cov⟩

/-! ### Variance Estimators and Consistency (`Theorem 10.17` & `Theorem 10.11`) -/

/-- PSE Theorem 10.11.
Definition (10.15 expected Hessian estimator): `V̂₀ = (H(θ̂_n))⁻¹`. -/
def expectedHessianVarEst {𝒳 Ω : Type*} [MeasurableSpace 𝒳] {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → 𝒳 → ℝ) (Q : Measure 𝒳)
    (θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (n : ℕ) (ω : Ω) :
    Matrix (Fin m) (Fin m) ℝ :=
  (expectedHessianFunc f Q (θ_hat n ω))⁻¹

/-- PSE Theorem 10.11.
Definition (10.15 sample Hessian estimator): observed information matrix
`Ĥ₁ = -n⁻¹ ∑_{i<n} ∇²_θ log f(θ̂_n, X_i)`. -/
def sampleHessianEst {𝒳 Ω : Type*} {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → 𝒳 → ℝ) (X : ℕ → Ω → 𝒳)
    (θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (n : ℕ) (ω : Ω) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun a b =>
    -(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      hessianMatrix (fun u => Real.log (f u (X i ω))) (θ_hat n ω) a b

/-- PSE Theorem 10.11.
Definition (10.15 sample Hessian estimator): `V̂₁ = Ĥ₁⁻¹`. -/
def sampleHessianVarEst {𝒳 Ω : Type*} {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → 𝒳 → ℝ) (X : ℕ → Ω → 𝒳)
    (θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (n : ℕ) (ω : Ω) :
    Matrix (Fin m) (Fin m) ℝ :=
  (sampleHessianEst f X θ_hat n ω)⁻¹

/-- PSE Theorem 10.11.
Definition (10.15 outer product estimator): BHHH / OPG information estimator
`Î = n⁻¹ ∑_{i<n} s(θ̂_n, X_i) s(θ̂_n, X_i)ᵀ`. -/
def opgInfoEst {𝒳 Ω : Type*} {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → 𝒳 → ℝ) (X : ℕ → Ω → 𝒳)
    (θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (n : ℕ) (ω : Ω) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun a b =>
    (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      (obsScore f (θ_hat n ω) (X i ω)).ofLp a * (obsScore f (θ_hat n ω) (X i ω)).ofLp b

/-- PSE Theorem 10.11.
Definition (10.15 outer product estimator): `V̂₂ = Î⁻¹`. -/
def opgVarEst {𝒳 Ω : Type*} {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → 𝒳 → ℝ) (X : ℕ → Ω → 𝒳)
    (θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (n : ℕ) (ω : Ω) :
    Matrix (Fin m) (Fin m) ℝ :=
  (opgInfoEst f X θ_hat n ω)⁻¹

/-- PSE Theorem 10.17.
Definition (10.19 robust covariance estimator): Huber-White QMLE sandwich variance estimator
`V̂ = Ĥ₁⁻¹ * Î * Ĥ₁⁻¹`. -/
def robustSandwichVarEst {𝒳 Ω : Type*} {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → 𝒳 → ℝ) (X : ℕ → Ω → 𝒳)
    (θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (n : ℕ) (ω : Ω) :
    Matrix (Fin m) (Fin m) ℝ :=
  (sampleHessianEst f X θ_hat n ω)⁻¹ * opgInfoEst f X θ_hat n ω *
    (sampleHessianEst f X θ_hat n ω)⁻¹

/-- PSE Theorem 10.11.
Inversion in probability in any complete `NormedRing` at a unit `u : Rˣ`. -/
lemma tendstoInMeasure_normedRing_inverse
    {Ω ι R : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [NormedRing R] [CompleteSpace R]
    {l : Filter ι} {Z : ι → Ω → R} {u : Rˣ}
    (hZ : TendstoInMeasure μ Z l (fun _ => (u : R))) :
    TendstoInMeasure μ (fun n ω => Ring.inverse (Z n ω)) l (fun _ => (↑u⁻¹ : R)) := by
  have hc := NormedRing.inverse_continuousAt u
  have heq : Ring.inverse (u : R) = (↑u⁻¹ : R) := Ring.inverse_unit u
  simpa only [heq] using tendstoInMeasure_comp_continuousAt_const hc hZ

/-- PSE Theorem 10.11.
Matrix inversion in probability `Z_n⁻¹ →_p M₀⁻¹` when `IsUnit M₀.det` (avoiding unfolding
`Matrix.instL2OpMetricSpace`). -/
lemma tendstoInMeasure_matrix_inv
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m : ℕ}
    {l : Filter ι} {Z : ι → Ω → Matrix (Fin m) (Fin m) ℝ}
    {M₀ : Matrix (Fin m) (Fin m) ℝ} (hdet : IsUnit M₀.det)
    (hZ : TendstoInMeasure μ Z l (fun _ => M₀)) :
    TendstoInMeasure μ (fun n ω => (Z n ω)⁻¹) l (fun _ => M₀⁻¹) := by
  have hu : IsUnit M₀ := (M₀.isUnit_iff_isUnit_det).mpr hdet
  have hZ' : TendstoInMeasure μ Z l (fun _ => (hu.unit : Matrix (Fin m) (Fin m) ℝ)) := by
    rwa [IsUnit.unit_spec]
  have hinv := tendstoInMeasure_normedRing_inverse hZ'
  have hfn : (fun n ω => (Z n ω)⁻¹) = fun n ω => Ring.inverse (Z n ω) :=
    funext fun n => funext fun ω => Matrix.nonsing_inv_eq_ringInverse (Z n ω)
  have hlim : M₀⁻¹ = (↑hu.unit⁻¹ : Matrix (Fin m) (Fin m) ℝ) := by
    rw [Matrix.nonsing_inv_eq_ringInverse]
    conv_lhs => rw [← hu.unit_spec]
    exact Ring.inverse_unit hu.unit
  rwa [hfn, hlim]

/-- PSE Theorem 10.17.
Product `A_n * B_n →_p A₀ * B₀` in probability in any `NormedRing` (proved directly from
`tendstoInMeasure_iff_norm` without `Prod` metric-topology unfolding). -/
lemma tendstoInMeasure_normedRing_mul
    {Ω ι R : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [NormedRing R]
    {l : Filter ι} {A B : ι → Ω → R} {A₀ B₀ : R}
    (hA : TendstoInMeasure μ A l (fun _ => A₀))
    (hB : TendstoInMeasure μ B l (fun _ => B₀)) :
    TendstoInMeasure μ (fun n ω => A n ω * B n ω) l (fun _ => A₀ * B₀) := by
  rw [tendstoInMeasure_iff_norm] at hA hB ⊢
  intro ε hε
  let M_bd : ℝ := ‖A₀‖ + ‖B₀‖ + 2
  have hM_pos : 0 < M_bd := by dsimp [M_bd]; positivity
  let δ : ℝ := min 1 (ε / (3 * M_bd))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  have ht : Tendsto (fun n => μ {ω | δ ≤ ‖A n ω - A₀‖} + μ {ω | δ ≤ ‖B n ω - B₀‖}) l (𝓝 0) := by
    rw [show (0 : ℝ≥0∞) = 0 + 0 from (zero_add 0).symm]
    exact (hA δ hδ_pos).add (hB δ hδ_pos)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => zero_le) fun n => ?_
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  by_contra hnot
  rcases not_or.mp hnot with ⟨hA_lt, hB_lt⟩
  have hA_d : ‖A n ω - A₀‖ < δ := not_le.mp hA_lt
  have hB_d : ‖B n ω - B₀‖ < δ := not_le.mp hB_lt
  have hδ_le_one : δ ≤ 1 := min_le_left _ _
  have hδ_le_eps : δ * M_bd ≤ ε / 3 := by
    have h1 : δ ≤ ε / (3 * M_bd) := min_le_right _ _
    calc δ * M_bd ≤ (ε / (3 * M_bd)) * M_bd := mul_le_mul_of_nonneg_right h1 hM_pos.le
      _ = ε / 3 := by field_simp [hM_pos.ne']
  have hdecomp : A n ω * B n ω - A₀ * B₀ =
      (A n ω - A₀) * (B n ω - B₀) + (A n ω - A₀) * B₀ + A₀ * (B n ω - B₀) := by
    simp only [sub_mul, mul_sub]
    abel
  have h1 : ‖(A n ω - A₀) * (B n ω - B₀)‖ < ε / 3 := by
    calc ‖(A n ω - A₀) * (B n ω - B₀)‖
        ≤ ‖A n ω - A₀‖ * ‖B n ω - B₀‖ := norm_mul_le _ _
      _ ≤ δ * δ := mul_le_mul hA_d.le hB_d.le (norm_nonneg _) hδ_pos.le
      _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hδ_le_one hδ_pos.le
      _ < δ * M_bd := mul_lt_mul_of_pos_left
          (by dsimp [M_bd]; linarith [norm_nonneg A₀, norm_nonneg B₀]) hδ_pos
      _ ≤ ε / 3 := hδ_le_eps
  have h2 : ‖(A n ω - A₀) * B₀‖ ≤ ε / 3 := by
    calc ‖(A n ω - A₀) * B₀‖
        ≤ ‖A n ω - A₀‖ * ‖B₀‖ := norm_mul_le _ _
      _ ≤ δ * M_bd := by
          refine mul_le_mul hA_d.le ?_ (norm_nonneg _) hδ_pos.le
          dsimp [M_bd]; linarith [norm_nonneg A₀]
      _ ≤ ε / 3 := hδ_le_eps
  have h3 : ‖A₀ * (B n ω - B₀)‖ ≤ ε / 3 := by
    calc ‖A₀ * (B n ω - B₀)‖
        ≤ ‖A₀‖ * ‖B n ω - B₀‖ := norm_mul_le _ _
      _ ≤ M_bd * δ := by
          refine mul_le_mul ?_ hB_d.le (norm_nonneg _) hM_pos.le
          dsimp [M_bd]; linarith [norm_nonneg B₀]
      _ = δ * M_bd := mul_comm _ _
      _ ≤ ε / 3 := hδ_le_eps
  have htot : ‖A n ω * B n ω - A₀ * B₀‖ < ε := by
    rw [hdecomp]
    have htri1 := norm_add_le ((A n ω - A₀) * (B n ω - B₀) + (A n ω - A₀) * B₀)
      (A₀ * (B n ω - B₀))
    have htri2 := norm_add_le ((A n ω - A₀) * (B n ω - B₀)) ((A n ω - A₀) * B₀)
    linarith
  change ε ≤ ‖A n ω * B n ω - A₀ * B₀‖ at hω
  linarith

/-- PSE Theorem 10.17.
Sandwich product `A_n * B_n * A_n →_p A₀ * B₀ * A₀` in probability in any `NormedRing`. -/
lemma tendstoInMeasure_normedRing_sandwich
    {Ω ι R : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [NormedRing R]
    {l : Filter ι} {A B : ι → Ω → R} {A₀ B₀ : R}
    (hA : TendstoInMeasure μ A l (fun _ => A₀))
    (hB : TendstoInMeasure μ B l (fun _ => B₀)) :
    TendstoInMeasure μ (fun n ω => A n ω * B n ω * A n ω) l (fun _ => A₀ * B₀ * A₀) :=
  tendstoInMeasure_normedRing_mul (tendstoInMeasure_normedRing_mul hA hB) hA

/-- PSE Theorem 10.17.
Consistency of the outer-product-of-gradients information estimator `opgInfoEst →_p I` for any
consistent estimator `θ_hat →_p θ_star` under `MemLp (obsScore f θ_star) 2 Q` and local `L²(Q)`
Lipschitz score on `ball θ_star r` (`r > 0`). -/
lemma opgInfoEst_tendstoInMeasure
    {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure 𝒳}
    {X : ℕ → Ω → 𝒳} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hQ : P.map (X 0) = Q)
    {m : ℕ} (M : ParametricFamily 𝒳 (EuclideanSpace ℝ (Fin m)))
    {θ_star : EuclideanSpace ℝ (Fin m)} {r : ℝ} (hr : 0 < r)
    (hdiff : ∀ᵐ x ∂Q, DifferentiableOn ℝ (fun θ => Real.log (M.density θ x)) (Metric.ball θ_star r))
    (hs_L2 : MemLp (obsScore M.density θ_star) 2 Q)
    {B : 𝒳 → ℝ} (hB_L2 : MemLp B 2 Q)
    (hLip : ∀ᵐ x ∂Q, ∀ θ₁ ∈ Metric.ball θ_star r, ∀ θ₂ ∈ Metric.ball θ_star r,
      ‖obsScore M.density θ₁ x - obsScore M.density θ₂ x‖ ≤ B x * ‖θ₁ - θ₂‖)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hθ_consist : TendstoInMeasure P θ_hat atTop (fun _ => θ_star)) :
    TendstoInMeasure P (opgInfoEst M.density X θ_hat) atTop
      (fun _ => fisherInfo M.density θ_star Q) := by
  have hX0_aem : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
  have : IsProbabilityMeasure Q := by
    rw [← hQ]; exact isProbabilityMeasure_map_of_aemeasurable hX0_aem
  set r₀ : ℝ := r / 2
  have hr₀_pos : 0 < r₀ := half_pos hr
  set B₀ : Set (EuclideanSpace ℝ (Fin m)) := Metric.closedBall θ_star r₀
  have hB₀_sub : B₀ ⊆ Metric.ball θ_star r := fun θ hθ =>
    Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hθ).trans_lt (half_lt_self hr))
  let S_env : 𝒳 → ℝ := fun x => ‖obsScore M.density θ_star x‖ + r₀ * max (B x) 0
  have hS_env_L2 : MemLp S_env 2 Q :=
    hs_L2.norm.add ((hB_L2.sup (memLp_const 0)).const_mul r₀)
  have hS2_int : Integrable (fun x => S_env x * S_env x) Q :=
    hS_env_L2.integrable_mul hS_env_L2
  rw [tendstoInMeasure_matrix_iff_entry]
  intro a b
  let g_ab : EuclideanSpace ℝ (Fin m) → 𝒳 → ℝ :=
    fun θ x => (scoreMod M.density θ x).ofLp a * (scoreMod M.density θ x).ofLp b
  have hgab_meas : ∀ θ ∈ B₀, Measurable (g_ab θ) := fun θ _ =>
    ((PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) a).measurable.comp
      (measurable_scoreMod M.density_meas θ)).mul
    ((PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) b).measurable.comp
      (measurable_scoreMod M.density_meas θ))
  have hgab_cont : ∀ᵐ x ∂Q, ContinuousOn (fun θ => g_ab θ x) B₀ := by
    filter_upwards [hdiff, hLip] with x hdx hLipx
    have hs_cont : ContinuousOn (fun θ => obsScore M.density θ x) B₀ := by
      rw [Metric.continuousOn_iff]
      intro θ₁ hθ₁ ε hε
      let K_x : ℝ := max (B x) 0 + 1
      have hKx_pos : 0 < K_x := by dsimp [K_x]; linarith [le_max_right (B x) 0]
      refine ⟨ε / K_x, div_pos hε hKx_pos, fun θ₂ hθ₂ hd => ?_⟩
      rw [dist_eq_norm]
      calc ‖obsScore M.density θ₂ x - obsScore M.density θ₁ x‖
          ≤ B x * ‖θ₂ - θ₁‖ := hLipx θ₂ (hB₀_sub hθ₂) θ₁ (hB₀_sub hθ₁)
        _ ≤ K_x * ‖θ₂ - θ₁‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            dsimp [K_x]; linarith [le_max_left (B x) 0]
        _ < K_x * (ε / K_x) :=
            mul_lt_mul_of_pos_left (by rwa [← dist_eq_norm]) hKx_pos
        _ = ε := mul_div_cancel₀ ε hKx_pos.ne'
    have hprod_cont : ContinuousOn
        (fun θ => (obsScore M.density θ x).ofLp a * (obsScore M.density θ x).ofLp b) B₀ :=
      ((PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) a).comp_continuousOn hs_cont).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) b).comp_continuousOn hs_cont)
    refine hprod_cont.congr fun θ hθ => ?_
    have hd : DifferentiableAt ℝ (fun u => Real.log (M.density u x)) θ :=
      (hdx θ (hB₀_sub hθ)).differentiableAt (Metric.isOpen_ball.mem_nhds (hB₀_sub hθ))
    simp [g_ab, scoreMod_eq_obsScore hd]
  have hgab_bd : ∀ᵐ x ∂Q, ∀ θ ∈ B₀, |g_ab θ x| ≤ S_env x * S_env x := by
    filter_upwards [hdiff, hLip] with x hdx hLipx θ hθ
    have hd : DifferentiableAt ℝ (fun u => Real.log (M.density u x)) θ :=
      (hdx θ (hB₀_sub hθ)).differentiableAt (Metric.isOpen_ball.mem_nhds (hB₀_sub hθ))
    simp only [g_ab, scoreMod_eq_obsScore hd, abs_mul]
    have hnorm_le : ‖obsScore M.density θ x‖ ≤ S_env x := by
      have htri := norm_le_insert' (obsScore M.density θ x) (obsScore M.density θ_star x)
      have hlip_θ := hLipx θ (hB₀_sub hθ) θ_star (Metric.mem_ball_self hr)
      have hdist_le : ‖θ - θ_star‖ ≤ r₀ := Metric.mem_closedBall.mp hθ
      have hm : B x * ‖θ - θ_star‖ ≤ r₀ * max (B x) 0 := by
        calc B x * ‖θ - θ_star‖ ≤ max (B x) 0 * ‖θ - θ_star‖ :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
          _ ≤ max (B x) 0 * r₀ := mul_le_mul_of_nonneg_left hdist_le (le_max_right _ _)
          _ = r₀ * max (B x) 0 := mul_comm _ _
      dsimp [S_env]; linarith
    have ha : |(obsScore M.density θ x).ofLp a| ≤ S_env x :=
      ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le _ a)).trans hnorm_le
    have hb : |(obsScore M.density θ x).ofLp b| ≤ S_env x :=
      ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le _ b)).trans hnorm_le
    exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  obtain ⟨_, _, hmod_inm⟩ := tendstoInMeasure_plugin_closedBall hindep hident hQ hr₀_pos
    hgab_meas hgab_cont hS2_int hgab_bd hθ_consist
  have hint_θ_star : (∫ x, g_ab θ_star x ∂Q) = fisherInfo M.density θ_star Q a b := by
    dsimp [fisherInfo]
    refine integral_congr_ae (hdiff.mono fun x hdx => ?_)
    have hd : DifferentiableAt ℝ (fun u => Real.log (M.density u x)) θ_star :=
      (hdx θ_star (Metric.mem_ball_self hr)).differentiableAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
    simp [g_ab, scoreMod_eq_obsScore hd]
  rw [hint_θ_star] at hmod_inm
  -- Transfer from `scoreMod` to `obsScore` on `{dist (θ_hat n ω) θ_star < r₀}`:
  have hdiff_map : ∀ᵐ x ∂(P.map (X 0)),
      DifferentiableOn ℝ (fun θ => Real.log (M.density θ x)) (Metric.ball θ_star r) := by
    rwa [hQ]
  have hdiff_all := ae_forall_iid_of_ae_map hident hdiff_map
  have hnull_bad : P {ω | ¬ (∀ i : ℕ,
      DifferentiableOn ℝ (fun θ => Real.log (M.density θ (X i ω))) (Metric.ball θ_star r))} = 0 :=
    mem_ae_iff.mp hdiff_all
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have ht_mod := (tendstoInMeasure_iff_norm.mp hmod_inm) ε hε
  have ht_ball := (tendstoInMeasure_iff_dist.mp hθ_consist) r₀ hr₀_pos
  have ht_sum : Tendsto (fun n =>
      P {ω | r₀ ≤ dist (θ_hat n ω) θ_star} +
      P {ω | ε ≤ ‖(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g_ab (θ_hat n ω) (X i ω) -
        fisherInfo M.density θ_star Q a b‖}) atTop (𝓝 0) := by
    rw [show (0 : ℝ≥0∞) = 0 + 0 from (zero_add 0).symm]
    exact ht_ball.add ht_mod
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_sum
    (fun _ => zero_le) fun n => ?_
  have hsub : {ω : Ω | ε ≤ ‖opgInfoEst M.density X θ_hat n ω a b -
      fisherInfo M.density θ_star Q a b‖} ⊆
      {ω | ¬ (∀ i : ℕ,
        DifferentiableOn ℝ (fun θ => Real.log (M.density θ (X i ω))) (Metric.ball θ_star r))} ∪
      ({ω | r₀ ≤ dist (θ_hat n ω) θ_star} ∪
        {ω | ε ≤ ‖(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g_ab (θ_hat n ω) (X i ω) -
          fisherInfo M.density θ_star Q a b‖}) := by
    intro ω hω
    by_contra hnot
    rcases not_or.mp hnot with ⟨hgood_ω, hrest⟩
    rcases not_or.mp hrest with ⟨hd_lt, hmod_lt⟩
    simp only [Set.mem_ofPred_eq, not_not] at hgood_ω
    have hθ_in_r : θ_hat n ω ∈ Metric.ball θ_star r :=
      hB₀_sub (Metric.mem_closedBall.mpr (not_le.mp hd_lt).le)
    have heq_sum : opgInfoEst M.density X θ_hat n ω a b =
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g_ab (θ_hat n ω) (X i ω) := by
      dsimp [opgInfoEst, g_ab]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have hd : DifferentiableAt ℝ (fun u => Real.log (M.density u (X i ω))) (θ_hat n ω) :=
        (hgood_ω i (θ_hat n ω) hθ_in_r).differentiableAt (Metric.isOpen_ball.mem_nhds hθ_in_r)
      rw [scoreMod_eq_obsScore hd]
    change ε ≤ ‖opgInfoEst M.density X θ_hat n ω a b - fisherInfo M.density θ_star Q a b‖ at hω
    rw [heq_sum] at hω
    exact hmod_lt hω
  calc P {ω : Ω | ε ≤ ‖opgInfoEst M.density X θ_hat n ω a b -
        fisherInfo M.density θ_star Q a b‖}
      ≤ P {ω | ¬ (∀ i : ℕ,
          DifferentiableOn ℝ (fun θ => Real.log (M.density θ (X i ω))) (Metric.ball θ_star r))} +
        (P {ω | r₀ ≤ dist (θ_hat n ω) θ_star} +
          P {ω | ε ≤ ‖(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g_ab (θ_hat n ω) (X i ω) -
            fisherInfo M.density θ_star Q a b‖}) :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans
          (add_le_add le_rfl (measure_union_le _ _)))
    _ = P {ω | r₀ ≤ dist (θ_hat n ω) θ_star} +
          P {ω | ε ≤ ‖(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g_ab (θ_hat n ω) (X i ω) -
            fisherInfo M.density θ_star Q a b‖} := by
        rw [hnull_bad, zero_add]

/-- PSE Theorem 10.17.
Borel-measurable negative `(a, b)` log-Hessian entry helper for `sampleHessianEst_tendstoInMeasure`. -/
def negLogHessianEntry {𝒳 : Type*} {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → 𝒳 → ℝ) (a b : Fin m)
    (θ : EuclideanSpace ℝ (Fin m)) (x : 𝒳) : ℝ :=
  -logHessianMod f θ x a b

/-- PSE Theorem 10.17.
Consistency of the sample Hessian estimator `sampleHessianEst →_p H` for any consistent estimator
`θ_hat →_p θ_star` under local `C²` regularity of `log f` on `ball θ_star r_c` (`r_c > 0`),
`Integrable (log ∘ f θ_star) Q`, `Integrable ‖obsScore f θ_star ·‖ Q`, and an integrable Hessian
envelope `G_H ∈ L¹(Q)`. -/
lemma sampleHessianEst_tendstoInMeasure
    {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure 𝒳}
    {X : ℕ → Ω → 𝒳} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hQ : P.map (X 0) = Q)
    {m : ℕ} (M : ParametricFamily 𝒳 (EuclideanSpace ℝ (Fin m)))
    {θ_star : EuclideanSpace ℝ (Fin m)} {r_c : ℝ} (hr_c : 0 < r_c)
    (hlog_int : Integrable (fun x => Real.log (M.density θ_star x)) Q)
    (hs_int : Integrable (fun x => ‖obsScore M.density θ_star x‖) Q)
    (hC2 : ∀ᵐ x ∂Q, ContDiffOn ℝ 2 (fun u => Real.log (M.density u x)) (Metric.ball θ_star r_c))
    {G_H : 𝒳 → ℝ} (hGH_int : Integrable G_H Q)
    (hGH_bd : ∀ᵐ x ∂Q, ∀ θ ∈ Metric.ball θ_star r_c,
      ‖hessianMatrix (fun u => Real.log (M.density u x)) θ‖ ≤ G_H x)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hθ_consist : TendstoInMeasure P θ_hat atTop (fun _ => θ_star)) :
    TendstoInMeasure P (sampleHessianEst M.density X θ_hat) atTop
      (fun _ => expectedHessian M.density Q θ_star) := by
  have hX0_aem : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
  have : IsProbabilityMeasure Q := by
    rw [← hQ]; exact isProbabilityMeasure_map_of_aemeasurable hX0_aem
  have hH_eq := result_10_7_expected_single_observation M hr_c hlog_int hs_int hC2 hGH_int hGH_bd
  set r₀ : ℝ := r_c / 2
  have hr₀_pos : 0 < r₀ := half_pos hr_c
  set B₀ : Set (EuclideanSpace ℝ (Fin m)) := Metric.closedBall θ_star r₀
  have hB₀_sub : B₀ ⊆ Metric.ball θ_star r_c := fun θ hθ =>
    Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hθ).trans_lt (half_lt_self hr_c))
  have hGH_max_int : Integrable (fun x => max (G_H x) 0) Q := hGH_int.sup (integrable_const 0)
  rw [tendstoInMeasure_matrix_iff_entry]
  intro a b
  have hgab_meas : ∀ θ ∈ B₀, Measurable (negLogHessianEntry M.density a b θ) :=
    fun θ _ => (measurable_logHessianMod_entry M.density_meas θ a b).neg
  have hgab_cont : ∀ᵐ x ∂Q, ContinuousOn (fun θ => negLogHessianEntry M.density a b θ x) B₀ := by
    filter_upwards [hC2] with x hx
    have hcont_rc : ContinuousOn
        (fun θ => -hessianMatrix (fun u => Real.log (M.density u x)) θ a b)
        (Metric.ball θ_star r_c) := by
      have hf2_cont : ContinuousOn
          (fderiv ℝ (fderiv ℝ (fun u => Real.log (M.density u x)))) (Metric.ball θ_star r_c) :=
        fun w hw =>
          ((((hx.contDiffAt (Metric.isOpen_ball.mem_nhds hw)).fderiv_right (m := 1)
            (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt).continuousWithinAt
      let ev_ab : (EuclideanSpace ℝ (Fin m) →L[ℝ] (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)) →L[ℝ] ℝ :=
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b 1)).comp
          (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single a 1))
      exact (ev_ab.continuous.comp_continuousOn hf2_cont).neg
    refine (hcont_rc.mono hB₀_sub).congr fun θ hθ => ?_
    dsimp [negLogHessianEntry]
    rw [logHessianMod_eq_hessianMatrix Metric.isOpen_ball (hB₀_sub hθ) hx]
  have hgab_bd : ∀ᵐ x ∂Q, ∀ θ ∈ B₀, |negLogHessianEntry M.density a b θ x| ≤ max (G_H x) 0 := by
    filter_upwards [hC2, hGH_bd] with x hxC2 hxG θ hθ
    dsimp [negLogHessianEntry]
    rw [abs_neg, logHessianMod_eq_hessianMatrix Metric.isOpen_ball (hB₀_sub hθ) hxC2]
    exact (entry_abs_le_opNorm _ a b).trans ((hxG θ (hB₀_sub hθ)).trans (le_max_left _ _))
  obtain ⟨_, _, hmod_inm⟩ := tendstoInMeasure_plugin_closedBall hindep hident hQ hr₀_pos
    hgab_meas hgab_cont hGH_max_int hgab_bd hθ_consist
  have hint_θ_star : (∫ x, negLogHessianEntry M.density a b θ_star x ∂Q) =
      expectedHessian M.density Q θ_star a b := by
    have hae_0 : negLogHessianEntry M.density a b θ_star =ᵐ[Q]
        fun x => -hessianMatrix (fun u => Real.log (M.density u x)) θ_star a b := by
      filter_upwards [hC2] with x hx
      dsimp [negLogHessianEntry]
      rw [logHessianMod_eq_hessianMatrix Metric.isOpen_ball (Metric.mem_ball_self hr_c) hx]
    rw [integral_congr_ae hae_0, integral_neg, hH_eq]
    simp only [Matrix.neg_apply, of_apply]
  rw [hint_θ_star] at hmod_inm
  have hC2_map : ∀ᵐ x ∂(P.map (X 0)),
      ContDiffOn ℝ 2 (fun u => Real.log (M.density u x)) (Metric.ball θ_star r_c) := by rwa [hQ]
  have hC2_all := ae_forall_iid_of_ae_map hident hC2_map
  have hnull_bad : P {ω | ¬ (∀ i : ℕ,
      ContDiffOn ℝ 2 (fun u => Real.log (M.density u (X i ω))) (Metric.ball θ_star r_c))} = 0 :=
    mem_ae_iff.mp hC2_all
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have ht_mod := (tendstoInMeasure_iff_norm.mp hmod_inm) ε hε
  have ht_ball := (tendstoInMeasure_iff_dist.mp hθ_consist) r₀ hr₀_pos
  have ht_sum : Tendsto (fun n =>
      P {ω | r₀ ≤ dist (θ_hat n ω) θ_star} +
      P {ω | ε ≤ ‖(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        negLogHessianEntry M.density a b (θ_hat n ω) (X i ω) -
        expectedHessian M.density Q θ_star a b‖}) atTop (𝓝 0) := by
    rw [show (0 : ℝ≥0∞) = 0 + 0 from (zero_add 0).symm]
    exact ht_ball.add ht_mod
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_sum
    (fun _ => zero_le) fun n => ?_
  have hsub : {ω : Ω | ε ≤ ‖sampleHessianEst M.density X θ_hat n ω a b -
      expectedHessian M.density Q θ_star a b‖} ⊆
      {ω | ¬ (∀ i : ℕ,
        ContDiffOn ℝ 2 (fun u => Real.log (M.density u (X i ω))) (Metric.ball θ_star r_c))} ∪
      ({ω | r₀ ≤ dist (θ_hat n ω) θ_star} ∪
        {ω | ε ≤ ‖(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          negLogHessianEntry M.density a b (θ_hat n ω) (X i ω) -
          expectedHessian M.density Q θ_star a b‖}) := by
    intro ω hω
    by_contra hnot
    rcases not_or.mp hnot with ⟨hgood_ω, hrest⟩
    rcases not_or.mp hrest with ⟨hd_lt, hmod_lt⟩
    simp only [Set.mem_ofPred_eq, not_not] at hgood_ω
    have hθ_rc : θ_hat n ω ∈ Metric.ball θ_star r_c :=
      hB₀_sub (Metric.mem_closedBall.mpr (not_le.mp hd_lt).le)
    have heq_sum : sampleHessianEst M.density X θ_hat n ω a b =
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, negLogHessianEntry M.density a b (θ_hat n ω) (X i ω) := by
      have hcongr : (∑ i ∈ Finset.range n,
          negLogHessianEntry M.density a b (θ_hat n ω) (X i ω)) =
          -(∑ i ∈ Finset.range n,
            hessianMatrix (fun u => Real.log (M.density u (X i ω))) (θ_hat n ω) a b) := by
        simp only [negLogHessianEntry, Finset.sum_neg_distrib]
        congr 1
        exact Finset.sum_congr rfl fun i _ =>
          congrArg (fun A => A a b)
            (logHessianMod_eq_hessianMatrix Metric.isOpen_ball hθ_rc (hgood_ω i))
      simp only [sampleHessianEst, of_apply]
      rw [hcongr]
      ring
    change ε ≤ ‖sampleHessianEst M.density X θ_hat n ω a b -
      expectedHessian M.density Q θ_star a b‖ at hω
    rw [heq_sum] at hω
    exact hmod_lt hω
  calc P {ω : Ω | ε ≤ ‖sampleHessianEst M.density X θ_hat n ω a b -
        expectedHessian M.density Q θ_star a b‖}
      ≤ P {ω | ¬ (∀ i : ℕ,
          ContDiffOn ℝ 2 (fun u => Real.log (M.density u (X i ω))) (Metric.ball θ_star r_c))} +
        (P {ω | r₀ ≤ dist (θ_hat n ω) θ_star} +
          P {ω | ε ≤ ‖(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
            negLogHessianEntry M.density a b (θ_hat n ω) (X i ω) -
            expectedHessian M.density Q θ_star a b‖}) :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans
          (add_le_add le_rfl (measure_union_le _ _)))
    _ = P {ω | r₀ ≤ dist (θ_hat n ω) θ_star} +
          P {ω | ε ≤ ‖(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
            negLogHessianEntry M.density a b (θ_hat n ω) (X i ω) -
            expectedHessian M.density Q θ_star a b‖} := by
        rw [hnull_bad, zero_add]

/-- PSE Theorem 10.17.
Consistency of the Huber-White QMLE sandwich covariance estimator `Ĥ⁻¹ Î Ĥ⁻¹ →_p H⁻¹ I H⁻¹`
under the conditions of `Theorem 10.16` together with local `C²` log-likelihood and an integrable
Hessian envelope `G_H ∈ L¹(Q)` on `ball θ_star r_c` (`r_c > 0`). -/
theorem theorem_10_17
    {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure 𝒳}
    {X : ℕ → Ω → 𝒳} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hQ : P.map (X 0) = Q)
    {m : ℕ} (M : ParametricFamily 𝒳 (EuclideanSpace ℝ (Fin m)))
    {Θ : Set (EuclideanSpace ℝ (Fin m))} (hΘ_comp : IsCompact Θ)
    {θ_star : EuclideanSpace ℝ (Fin m)} (hθ_star_int : θ_star ∈ interior Θ)
    (hf_pos : ∀ θ x, 0 < M.density θ x)
    (hcont : ∀ᵐ x ∂Q, ContinuousOn (fun θ => Real.log (M.density θ x)) Θ)
    {G_log : 𝒳 → ℝ} (hG_log_int : Integrable G_log Q)
    (hG_log_bd : ∀ᵐ x ∂Q, ∀ θ ∈ Θ, |Real.log (M.density θ x)| ≤ G_log x)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ_star →
      expectedLogLik M.density Q θ < expectedLogLik M.density Q θ_star)
    {r : ℝ} (hr : 0 < r)
    (hdiff : ∀ᵐ x ∂Q, DifferentiableOn ℝ (fun θ => Real.log (M.density θ x)) (Metric.ball θ_star r))
    (hs_L2 : MemLp (obsScore M.density θ_star) 2 Q)
    (_hH_cont : ContinuousOn (expectedHessianFunc M.density Q) (Metric.ball θ_star r))
    {B : 𝒳 → ℝ} (hB_L2 : MemLp B 2 Q)
    (hLip : ∀ᵐ x ∂Q, ∀ θ₁ ∈ Metric.ball θ_star r, ∀ θ₂ ∈ Metric.ball θ_star r,
      ‖obsScore M.density θ₁ x - obsScore M.density θ₂ x‖ ≤ B x * ‖θ₁ - θ₂‖)
    (hH_pos : (expectedHessian M.density Q θ_star).PosDef)
    {r_c : ℝ} (hr_c : 0 < r_c)
    (hC2 : ∀ᵐ x ∂Q, ContDiffOn ℝ 2 (fun u => Real.log (M.density u x)) (Metric.ball θ_star r_c))
    {G_H : 𝒳 → ℝ} (hGH_int : Integrable G_H Q)
    (hGH_bd : ∀ᵐ x ∂Q, ∀ θ ∈ Metric.ball θ_star r_c,
      ‖hessianMatrix (fun u => Real.log (M.density u x)) θ‖ ≤ G_H x)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hθ_mem : ∀ n ω, θ_hat n ω ∈ Θ)
    (hmax : ∀ n ω, IsMaxOn (sampleAvgLogLik M.density X n ω) Θ (θ_hat n ω)) :
    let H := expectedHessian M.density Q θ_star
    let I := fisherInfo M.density θ_star Q
    TendstoInMeasure P (robustSandwichVarEst M.density X θ_hat) atTop
      (fun _ => H⁻¹ * I * H⁻¹) := by
  intro H I
  have hθ_star_Θ : θ_star ∈ Θ := interior_subset hθ_star_int
  have hX0_aem : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
  have : IsProbabilityMeasure Q := by
    rw [← hQ]; exact isProbabilityMeasure_map_of_aemeasurable hX0_aem
  have hθ_consist := result_10_18_consistency_pseudo_true_parameter hindep hident hQ M hΘ_comp
    hθ_star_Θ hf_pos hcont hG_log_int hG_log_bd huniq hθ_mem (fun n => Eventually.of_forall (hmax n))
  have hlog_int : Integrable (fun x => Real.log (M.density θ_star x)) Q :=
    hG_log_int.mono' (Real.measurable_log.comp (M.density_meas θ_star)).aestronglyMeasurable
      (hG_log_bd.mono fun x hx => by simpa [Real.norm_eq_abs] using hx θ_star hθ_star_Θ)
  have hs_norm_int : Integrable (fun x => ‖obsScore M.density θ_star x‖) Q :=
    (hs_L2.integrable one_le_two).norm
  have hI_hat := opgInfoEst_tendstoInMeasure hindep hident hQ M hr hdiff hs_L2 hB_L2 hLip hθ_consist
  have hH_hat := sampleHessianEst_tendstoInMeasure hindep hident hQ M hr_c hlog_int hs_norm_int
    hC2 hGH_int hGH_bd hθ_consist
  have hHinv_hat := tendstoInMeasure_matrix_inv (isUnit_iff_ne_zero.mpr hH_pos.det_pos.ne') hH_hat
  dsimp only [robustSandwichVarEst, H, I]
  exact tendstoInMeasure_normedRing_sandwich hHinv_hat hI_hat

/-- PSE Theorem 10.11.
Part (a): Consistency of the expected Hessian variance estimator `V̂₀ = (H(θ̂_n))⁻¹ →_p I⁻¹`. -/
theorem theorem_10_11_part_a
    {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω]
    {P : Measure Ω} {Q : Measure 𝒳}
    {m : ℕ} (M : ParametricFamily 𝒳 (EuclideanSpace ℝ (Fin m)))
    {θ₀ : EuclideanSpace ℝ (Fin m)} {r : ℝ} (hr : 0 < r)
    (hH_cont : ContinuousOn (expectedHessianFunc M.density Q) (Metric.ball θ₀ r))
    (hH_pos : (expectedHessian M.density Q θ₀).PosDef)
    (hIH : fisherInfo M.density θ₀ Q = expectedHessian M.density Q θ₀)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hθ_consist : TendstoInMeasure P θ_hat atTop (fun _ => θ₀)) :
    TendstoInMeasure P (expectedHessianVarEst M.density Q θ_hat) atTop
      (fun _ => (fisherInfo M.density θ₀ Q)⁻¹) := by
  have hH_inm : TendstoInMeasure P
      (fun n ω => expectedHessianFunc M.density Q (θ_hat n ω)) atTop
      (fun _ => expectedHessianFunc M.density Q θ₀) := by
    rw [tendstoInMeasure_matrix_iff_entry]
    intro a b
    have hab_cont : ContinuousAt (fun θ => expectedHessianFunc M.density Q θ a b) θ₀ :=
      (((continuous_apply_apply a b :
          Continuous (fun A : Matrix (Fin m) (Fin m) ℝ => A a b)).comp_continuousOn
        hH_cont)).continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
    exact tendstoInMeasure_comp_continuousAt_const
      (h := fun θ => expectedHessianFunc M.density Q θ a b) hab_cont hθ_consist
  have hdet : IsUnit (expectedHessianFunc M.density Q θ₀).det :=
    isUnit_iff_ne_zero.mpr hH_pos.det_pos.ne'
  have hV0 := tendstoInMeasure_matrix_inv hdet hH_inm
  rwa [show expectedHessianFunc M.density Q θ₀ = expectedHessian M.density Q θ₀ from rfl,
    ← hIH] at hV0

/-- PSE Theorem 10.11.
Part (b): Consistency of the OPG / BHHH variance estimator `V̂₂ = Î⁻¹ →_p I⁻¹`. -/
theorem theorem_10_11_part_b
    {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure 𝒳}
    {X : ℕ → Ω → 𝒳} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hQ : P.map (X 0) = Q)
    {m : ℕ} (M : ParametricFamily 𝒳 (EuclideanSpace ℝ (Fin m)))
    {θ₀ : EuclideanSpace ℝ (Fin m)} {r : ℝ} (hr : 0 < r)
    (hdiff : ∀ᵐ x ∂Q, DifferentiableOn ℝ (fun θ => Real.log (M.density θ x)) (Metric.ball θ₀ r))
    (hs_L2 : MemLp (obsScore M.density θ₀) 2 Q)
    {B : 𝒳 → ℝ} (hB_L2 : MemLp B 2 Q)
    (hLip : ∀ᵐ x ∂Q, ∀ θ₁ ∈ Metric.ball θ₀ r, ∀ θ₂ ∈ Metric.ball θ₀ r,
      ‖obsScore M.density θ₁ x - obsScore M.density θ₂ x‖ ≤ B x * ‖θ₁ - θ₂‖)
    (hH_pos : (expectedHessian M.density Q θ₀).PosDef)
    (hIH : fisherInfo M.density θ₀ Q = expectedHessian M.density Q θ₀)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hθ_consist : TendstoInMeasure P θ_hat atTop (fun _ => θ₀)) :
    TendstoInMeasure P (opgVarEst M.density X θ_hat) atTop
      (fun _ => (fisherInfo M.density θ₀ Q)⁻¹) := by
  have hI_pos : (fisherInfo M.density θ₀ Q).PosDef := by rwa [hIH]
  have hI_hat := opgInfoEst_tendstoInMeasure hindep hident hQ M hr hdiff hs_L2 hB_L2 hLip hθ_consist
  exact tendstoInMeasure_matrix_inv (isUnit_iff_ne_zero.mpr hI_pos.det_pos.ne') hI_hat

/-- PSE Theorem 10.11.
Part (c): Consistency of the sample Hessian variance estimator `V̂₁ = Ĥ₁⁻¹ →_p I⁻¹` under local
`C²` log-likelihood with an integrable Hessian envelope on `ball θ₀ r_c` (`r_c > 0`). -/
theorem theorem_10_11_part_c
    {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure 𝒳}
    {X : ℕ → Ω → 𝒳} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hQ : P.map (X 0) = Q)
    {m : ℕ} (M : ParametricFamily 𝒳 (EuclideanSpace ℝ (Fin m)))
    {θ₀ : EuclideanSpace ℝ (Fin m)}
    (hlog_int : Integrable (fun x => Real.log (M.density θ₀ x)) Q)
    (hs_L2 : MemLp (obsScore M.density θ₀) 2 Q)
    (hH_pos : (expectedHessian M.density Q θ₀).PosDef)
    (hIH : fisherInfo M.density θ₀ Q = expectedHessian M.density Q θ₀)
    {r_c : ℝ} (hr_c : 0 < r_c)
    (hC2 : ∀ᵐ x ∂Q, ContDiffOn ℝ 2 (fun u => Real.log (M.density u x)) (Metric.ball θ₀ r_c))
    {G_H : 𝒳 → ℝ} (hGH_int : Integrable G_H Q)
    (hGH_bd : ∀ᵐ x ∂Q, ∀ θ ∈ Metric.ball θ₀ r_c,
      ‖hessianMatrix (fun u => Real.log (M.density u x)) θ‖ ≤ G_H x)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hθ_consist : TendstoInMeasure P θ_hat atTop (fun _ => θ₀)) :
    TendstoInMeasure P (sampleHessianVarEst M.density X θ_hat) atTop
      (fun _ => (fisherInfo M.density θ₀ Q)⁻¹) := by
  have hX0_aem : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
  have : IsProbabilityMeasure Q := by
    rw [← hQ]; exact isProbabilityMeasure_map_of_aemeasurable hX0_aem
  have hs_norm_int : Integrable (fun x => ‖obsScore M.density θ₀ x‖) Q :=
    (hs_L2.integrable one_le_two).norm
  have hH_hat := sampleHessianEst_tendstoInMeasure hindep hident hQ M hr_c hlog_int hs_norm_int
    hC2 hGH_int hGH_bd hθ_consist
  have hV1 := tendstoInMeasure_matrix_inv (isUnit_iff_ne_zero.mpr hH_pos.det_pos.ne') hH_hat
  rwa [← hIH] at hV1

/-- PSE Theorem 10.11.
Consistency in probability of all three MLE asymptotic variance estimators for `V = I⁻¹ = H⁻¹`
under the conditions of `Theorem 10.9`:
(a) `V̂₀ = (H(θ̂_n))⁻¹ →_p I⁻¹`.
(b) `V̂₂ = Î⁻¹ →_p I⁻¹`.
(c) under local `C²` log-likelihood with an integrable Hessian envelope on `ball θ₀ r_c` (`r_c > 0`),
`V̂₁ = Ĥ₁⁻¹ →_p I⁻¹`. -/
theorem theorem_10_11
    {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure 𝒳}
    {X : ℕ → Ω → 𝒳} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hQ : P.map (X 0) = Q)
    {m : ℕ} (M : ParametricFamily 𝒳 (EuclideanSpace ℝ (Fin m)))
    {Θ : Set (EuclideanSpace ℝ (Fin m))} (hΘ_comp : IsCompact Θ)
    {θ₀ : EuclideanSpace ℝ (Fin m)} (hθ₀_int : θ₀ ∈ interior Θ)
    (hf_pos : ∀ θ x, 0 < M.density θ x)
    (hcont : ∀ᵐ x ∂Q, ContinuousOn (fun θ => Real.log (M.density θ x)) Θ)
    {G_log : 𝒳 → ℝ} (hG_log_int : Integrable G_log Q)
    (hG_log_bd : ∀ᵐ x ∂Q, ∀ θ ∈ Θ, |Real.log (M.density θ x)| ≤ G_log x)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ₀ →
      expectedLogLik M.density Q θ < expectedLogLik M.density Q θ₀)
    {r : ℝ} (hr : 0 < r)
    (hdiff : ∀ᵐ x ∂Q, DifferentiableOn ℝ (fun θ => Real.log (M.density θ x)) (Metric.ball θ₀ r))
    (hs_L2 : MemLp (obsScore M.density θ₀) 2 Q)
    (hH_cont : ContinuousOn (expectedHessianFunc M.density Q) (Metric.ball θ₀ r))
    {B : 𝒳 → ℝ} (hB_L2 : MemLp B 2 Q)
    (hLip : ∀ᵐ x ∂Q, ∀ θ₁ ∈ Metric.ball θ₀ r, ∀ θ₂ ∈ Metric.ball θ₀ r,
      ‖obsScore M.density θ₁ x - obsScore M.density θ₂ x‖ ≤ B x * ‖θ₁ - θ₂‖)
    (hH_pos : (expectedHessian M.density Q θ₀).PosDef)
    (hIH : fisherInfo M.density θ₀ Q = expectedHessian M.density Q θ₀)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hθ_mem : ∀ n ω, θ_hat n ω ∈ Θ)
    (hmax : ∀ n ω, IsMaxOn (sampleAvgLogLik M.density X n ω) Θ (θ_hat n ω)) :
    let V := (fisherInfo M.density θ₀ Q)⁻¹
    TendstoInMeasure P (expectedHessianVarEst M.density Q θ_hat) atTop (fun _ => V) ∧
    TendstoInMeasure P (opgVarEst M.density X θ_hat) atTop (fun _ => V) ∧
    (∀ {r_c : ℝ}, 0 < r_c →
      (∀ᵐ x ∂Q, ContDiffOn ℝ 2 (fun u => Real.log (M.density u x)) (Metric.ball θ₀ r_c)) →
      ∀ {G_H : 𝒳 → ℝ}, Integrable G_H Q →
      (∀ᵐ x ∂Q, ∀ θ ∈ Metric.ball θ₀ r_c,
        ‖hessianMatrix (fun u => Real.log (M.density u x)) θ‖ ≤ G_H x) →
      TendstoInMeasure P (sampleHessianVarEst M.density X θ_hat) atTop (fun _ => V)) := by
  intro V
  have hθ₀_Θ : θ₀ ∈ Θ := interior_subset hθ₀_int
  have hX0_aem : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
  have : IsProbabilityMeasure Q := by
    rw [← hQ]; exact isProbabilityMeasure_map_of_aemeasurable hX0_aem
  have hθ_consist := result_10_18_consistency_pseudo_true_parameter hindep hident hQ M hΘ_comp
    hθ₀_Θ hf_pos hcont hG_log_int hG_log_bd huniq hθ_mem (fun n => Eventually.of_forall (hmax n))
  have hlog_int : Integrable (fun x => Real.log (M.density θ₀ x)) Q :=
    hG_log_int.mono' (Real.measurable_log.comp (M.density_meas θ₀)).aestronglyMeasurable
      (hG_log_bd.mono fun x hx => by simpa [Real.norm_eq_abs] using hx θ₀ hθ₀_Θ)
  refine ⟨theorem_10_11_part_a M hr hH_cont hH_pos hIH hθ_consist,
    theorem_10_11_part_b hindep hident hQ M hr hdiff hs_L2 hB_L2 hLip hH_pos hIH hθ_consist,
    fun {r_c} hr_c hC2 {G_H} hGH_int hGH_bd =>
      theorem_10_11_part_c hindep hident hQ M hlog_int hs_L2 hH_pos hIH hr_c hC2 hGH_int hGH_bd
        hθ_consist⟩

/-! ### Versions without the full-support hypothesis (`Theorem 10.9`-`10.11`, `10.16`, `10.17`) -/

/-- PSE Theorem 10.16.
Strictly positive companion family `θ x ↦ exp (log (f θ x))`. Because `Real.log 0 = 0`, it equals
`f` where `f > 0`, equals `1` where `f = 0`, and has the same log-density as `f` everywhere. It is
used to drop the full-support hypothesis `∀ θ x, 0 < f θ x`. -/
def ch10_7_expLogFamily {𝒳 Θ : Type*} [MeasurableSpace 𝒳] (M : ParametricFamily 𝒳 Θ) :
    ParametricFamily 𝒳 Θ where
  density θ x := Real.exp (Real.log (M.density θ x))
  density_meas θ := Real.measurable_exp.comp (Real.measurable_log.comp (M.density_meas θ))
  density_nonneg _ _ := (Real.exp_pos _).le

/-- PSE Theorem 10.16.
The family `ch10_7_expLogFamily M` is strictly positive. -/
theorem ch10_7_expLogFamily_density_pos {𝒳 Θ : Type*} [MeasurableSpace 𝒳]
    (M : ParametricFamily 𝒳 Θ) (θ : Θ) (x : 𝒳) :
    0 < (ch10_7_expLogFamily M).density θ x :=
  Real.exp_pos _

/-- PSE Theorem 10.16.
The family `ch10_7_expLogFamily M` has the same log-density as `M`. -/
theorem ch10_7_log_expLogFamily_density {𝒳 Θ : Type*} [MeasurableSpace 𝒳]
    (M : ParametricFamily 𝒳 Θ) (θ : Θ) (x : 𝒳) :
    Real.log ((ch10_7_expLogFamily M).density θ x) = Real.log (M.density θ x) :=
  Real.log_exp _

/-- PSE Theorem 10.16.
The expected log-likelihood of `ch10_7_expLogFamily M` equals that of `M`. -/
theorem ch10_7_expectedLogLik_eq {𝒳 Θ : Type*} [MeasurableSpace 𝒳]
    (M : ParametricFamily 𝒳 Θ) (Q : Measure 𝒳) :
    expectedLogLik (ch10_7_expLogFamily M).density Q = expectedLogLik M.density Q := by
  funext θ
  unfold expectedLogLik
  simp only [ch10_7_log_expLogFamily_density]

/-- PSE Theorem 10.16.
The observed score of `ch10_7_expLogFamily M` equals that of `M`. -/
theorem ch10_7_obsScore_eq {𝒳 : Type*} [MeasurableSpace 𝒳] {m : ℕ}
    (M : ParametricFamily 𝒳 (EuclideanSpace ℝ (Fin m))) :
    obsScore (ch10_7_expLogFamily M).density = obsScore M.density := by
  funext θ x
  unfold obsScore
  simp only [ch10_7_log_expLogFamily_density]

/-- PSE Theorem 10.16.
The expected Hessian function of `ch10_7_expLogFamily M` equals that of `M`. -/
theorem ch10_7_expectedHessianFunc_eq {𝒳 : Type*} [MeasurableSpace 𝒳] {m : ℕ}
    (M : ParametricFamily 𝒳 (EuclideanSpace ℝ (Fin m))) (Q : Measure 𝒳) :
    expectedHessianFunc (ch10_7_expLogFamily M).density Q = expectedHessianFunc M.density Q := by
  funext θ
  unfold expectedHessianFunc
  rw [ch10_7_expectedLogLik_eq]

/-- PSE Theorem 10.16.
The expected Hessian of `ch10_7_expLogFamily M` equals that of `M`. -/
theorem ch10_7_expectedHessian_eq {𝒳 : Type*} [MeasurableSpace 𝒳] {m : ℕ}
    (M : ParametricFamily 𝒳 (EuclideanSpace ℝ (Fin m))) (Q : Measure 𝒳) :
    expectedHessian (ch10_7_expLogFamily M).density Q = expectedHessian M.density Q := by
  funext θ
  unfold expectedHessian
  rw [ch10_7_expectedHessianFunc_eq]

/-- PSE Theorem 10.16.
The Fisher information of `ch10_7_expLogFamily M` equals that of `M`. -/
theorem ch10_7_fisherInfo_eq {𝒳 : Type*} [MeasurableSpace 𝒳] {m : ℕ}
    (M : ParametricFamily 𝒳 (EuclideanSpace ℝ (Fin m))) :
    fisherInfo (ch10_7_expLogFamily M).density = fisherInfo M.density := by
  funext θ Q
  unfold fisherInfo
  rw [ch10_7_obsScore_eq]

/-- PSE Theorem 10.16.
QMLE asymptotic normality with positivity throughout the parameter set on a common conull set.
The family `exp ∘ log ∘ f` gives the same log-density, score, expected Hessian and Fisher
information, and the empirical maximization hypothesis holds almost surely. -/
theorem theorem_10_16_of_nonneg
    {𝒳 : Type} [MeasurableSpace 𝒳] {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Q : Measure 𝒳}
    {X : ℕ → Ω → 𝒳} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hQ : P.map (X 0) = Q)
    {m : ℕ} (M : ParametricFamily 𝒳 (EuclideanSpace ℝ (Fin m)))
    (hf_joint : Measurable (Function.uncurry M.density))
    {Θ : Set (EuclideanSpace ℝ (Fin m))} (hΘ_comp : IsCompact Θ)
    {θ_star : EuclideanSpace ℝ (Fin m)} (hθ_star_int : θ_star ∈ interior Θ)
    (hpos_Q : ∀ᵐ x ∂Q, ∀ θ ∈ Θ, 0 < M.density θ x)
    (hcont : ∀ᵐ x ∂Q, ContinuousOn (fun θ => Real.log (M.density θ x)) Θ)
    {G_log : 𝒳 → ℝ} (hG_log_int : Integrable G_log Q)
    (hG_log_bd : ∀ᵐ x ∂Q, ∀ θ ∈ Θ, |Real.log (M.density θ x)| ≤ G_log x)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ_star →
      expectedLogLik M.density Q θ < expectedLogLik M.density Q θ_star)
    {r : ℝ} (hr : 0 < r)
    (hdiff : ∀ᵐ x ∂Q, DifferentiableOn ℝ (fun θ => Real.log (M.density θ x)) (Metric.ball θ_star r))
    (hs_L2 : MemLp (obsScore M.density θ_star) 2 Q)
    (hH_cont : ContinuousOn (expectedHessianFunc M.density Q) (Metric.ball θ_star r))
    {B : 𝒳 → ℝ} (hB_L2 : MemLp B 2 Q)
    (hLip : ∀ᵐ x ∂Q, ∀ θ₁ ∈ Metric.ball θ_star r, ∀ θ₂ ∈ Metric.ball θ_star r,
      ‖obsScore M.density θ₁ x - obsScore M.density θ₂ x‖ ≤ B x * ‖θ₁ - θ₂‖)
    (hH_pos : (expectedHessian M.density Q θ_star).PosDef)
    (θ_hat : ∀ n, (Fin n → 𝒳) → EuclideanSpace ℝ (Fin m))
    (hθ_meas : ∀ n, Measurable (θ_hat n))
    (hθ_mem : ∀ n (x : Fin n → 𝒳), θ_hat n x ∈ Θ)
    (hmax : ∀ n : ℕ, ∀ᵐ ω ∂P,
      IsMaxOn (fun θ => (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (M.density θ (X i.val ω)))
        Θ (θ_hat n (fun i : Fin n => X i.val ω)))
    {Z : Ω' → EuclideanSpace ℝ (Fin m)}
    (hZ : HasLaw Z
      (multivariateGaussian 0
        ((expectedHessian M.density Q θ_star)⁻¹ * fisherInfo M.density θ_star Q *
          (expectedHessian M.density Q θ_star)⁻¹)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω =>
        Real.sqrt (n : ℝ) • (θ_hat n (fun i : Fin n => X i.val ω) - θ_star))
      atTop Z (fun _ => P) P' := by
  have hlog := ch10_7_log_expLogFamily_density M
  refine theorem_10_16 hindep hident hQ (ch10_7_expLogFamily M) ?_ hΘ_comp hθ_star_int
    (ch10_7_expLogFamily_density_pos M) ?_ hG_log_int ?_ ?_ hr ?_ ?_ ?_ hB_L2 ?_ ?_ θ_hat
    hθ_meas hθ_mem ?_ ?_
  · exact Real.measurable_exp.comp (Real.measurable_log.comp hf_joint)
  · filter_upwards [hpos_Q, hcont] with x hx hc
    exact hc.congr fun θ hθ => by
      change Real.log (Real.exp (Real.log (M.density θ x))) = Real.log (M.density θ x)
      rw [Real.exp_log (hx θ hθ)]
  · simpa only [hlog] using hG_log_bd
  · rwa [ch10_7_expectedLogLik_eq]
  · simpa only [hlog] using hdiff
  · rwa [ch10_7_obsScore_eq]
  · rwa [ch10_7_expectedHessianFunc_eq]
  · rwa [ch10_7_obsScore_eq]
  · rwa [ch10_7_expectedHessian_eq]
  · simpa only [hlog] using hmax
  · rwa [ch10_7_expectedHessian_eq, ch10_7_fisherInfo_eq]

/-- PSE Theorem 10.9.
MLE asymptotic normality `√n • (θ̂_n - θ₀) ⇝ N(0, I⁻¹)` without the full-support hypothesis
`∀ θ x, 0 < f θ x` (via `theorem_10_16_of_nonneg`). -/
theorem theorem_10_9_of_nonneg
    {𝒳 : Type} [MeasurableSpace 𝒳] {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Q : Measure 𝒳}
    {X : ℕ → Ω → 𝒳} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hQ : P.map (X 0) = Q)
    {m : ℕ} (M : ParametricFamily 𝒳 (EuclideanSpace ℝ (Fin m)))
    (hf_joint : Measurable (Function.uncurry M.density))
    {Θ : Set (EuclideanSpace ℝ (Fin m))} (hΘ_comp : IsCompact Θ)
    {θ₀ : EuclideanSpace ℝ (Fin m)} (hθ₀_int : θ₀ ∈ interior Θ)
    (hpos_Q : ∀ᵐ x ∂Q, ∀ θ ∈ Θ, 0 < M.density θ x)
    (hcont : ∀ᵐ x ∂Q, ContinuousOn (fun θ => Real.log (M.density θ x)) Θ)
    {G_log : 𝒳 → ℝ} (hG_log_int : Integrable G_log Q)
    (hG_log_bd : ∀ᵐ x ∂Q, ∀ θ ∈ Θ, |Real.log (M.density θ x)| ≤ G_log x)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ₀ →
      expectedLogLik M.density Q θ < expectedLogLik M.density Q θ₀)
    {r : ℝ} (hr : 0 < r)
    (hdiff : ∀ᵐ x ∂Q, DifferentiableOn ℝ (fun θ => Real.log (M.density θ x)) (Metric.ball θ₀ r))
    (hs_L2 : MemLp (obsScore M.density θ₀) 2 Q)
    (hH_cont : ContinuousOn (expectedHessianFunc M.density Q) (Metric.ball θ₀ r))
    {B : 𝒳 → ℝ} (hB_L2 : MemLp B 2 Q)
    (hLip : ∀ᵐ x ∂Q, ∀ θ₁ ∈ Metric.ball θ₀ r, ∀ θ₂ ∈ Metric.ball θ₀ r,
      ‖obsScore M.density θ₁ x - obsScore M.density θ₂ x‖ ≤ B x * ‖θ₁ - θ₂‖)
    (hH_pos : (expectedHessian M.density Q θ₀).PosDef)
    (hIH : fisherInfo M.density θ₀ Q = expectedHessian M.density Q θ₀)
    (θ_hat : ∀ n, (Fin n → 𝒳) → EuclideanSpace ℝ (Fin m))
    (hθ_meas : ∀ n, Measurable (θ_hat n))
    (hθ_mem : ∀ n (x : Fin n → 𝒳), θ_hat n x ∈ Θ)
    (hmax : ∀ n : ℕ, ∀ᵐ ω ∂P,
      IsMaxOn (fun θ => (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (M.density θ (X i.val ω)))
        Θ (θ_hat n (fun i : Fin n => X i.val ω)))
    {Z : Ω' → EuclideanSpace ℝ (Fin m)}
    (hZ : HasLaw Z (multivariateGaussian 0 (fisherInfo M.density θ₀ Q)⁻¹) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω =>
        Real.sqrt (n : ℝ) • (θ_hat n (fun i : Fin n => X i.val ω) - θ₀))
      atTop Z (fun _ => P) P' := by
  have hcollapse :
      (expectedHessian M.density Q θ₀)⁻¹ * fisherInfo M.density θ₀ Q *
          (expectedHessian M.density Q θ₀)⁻¹ =
        (fisherInfo M.density θ₀ Q)⁻¹ := by
    rw [hIH]
    have hunit : IsUnit (expectedHessian M.density Q θ₀).det :=
      isUnit_iff_ne_zero.mpr hH_pos.det_pos.ne'
    rw [Matrix.nonsing_inv_mul _ hunit, one_mul]
  have hZ_sand : HasLaw Z
      (multivariateGaussian 0
        ((expectedHessian M.density Q θ₀)⁻¹ * fisherInfo M.density θ₀ Q *
          (expectedHessian M.density Q θ₀)⁻¹)) P' := by
    rwa [hcollapse]
  exact theorem_10_16_of_nonneg hindep hident hQ M hf_joint hΘ_comp hθ₀_int hpos_Q hcont hG_log_int
    hG_log_bd huniq hr hdiff hs_L2 hH_cont hB_L2 hLip hH_pos θ_hat hθ_meas hθ_mem hmax hZ_sand

/-- PSE Theorem 10.10.
Asymptotic Cramér-Rao efficiency of the MLE without the full-support hypothesis
`∀ θ x, 0 < f θ x` (via `theorem_10_9_of_nonneg`). -/
theorem theorem_10_10_of_nonneg
    {𝒳 : Type} [MeasurableSpace 𝒳] {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Q : Measure 𝒳}
    {X : ℕ → Ω → 𝒳} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hQ : P.map (X 0) = Q)
    {m : ℕ} (M : ParametricFamily 𝒳 (EuclideanSpace ℝ (Fin m)))
    (hf_joint : Measurable (Function.uncurry M.density))
    {Θ : Set (EuclideanSpace ℝ (Fin m))} (hΘ_comp : IsCompact Θ)
    {θ₀ : EuclideanSpace ℝ (Fin m)} (hθ₀_int : θ₀ ∈ interior Θ)
    (hpos_Q : ∀ᵐ x ∂Q, ∀ θ ∈ Θ, 0 < M.density θ x)
    (hcont : ∀ᵐ x ∂Q, ContinuousOn (fun θ => Real.log (M.density θ x)) Θ)
    {G_log : 𝒳 → ℝ} (hG_log_int : Integrable G_log Q)
    (hG_log_bd : ∀ᵐ x ∂Q, ∀ θ ∈ Θ, |Real.log (M.density θ x)| ≤ G_log x)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ₀ →
      expectedLogLik M.density Q θ < expectedLogLik M.density Q θ₀)
    {r : ℝ} (hr : 0 < r)
    (hdiff : ∀ᵐ x ∂Q, DifferentiableOn ℝ (fun θ => Real.log (M.density θ x)) (Metric.ball θ₀ r))
    (hs_L2 : MemLp (obsScore M.density θ₀) 2 Q)
    (hH_cont : ContinuousOn (expectedHessianFunc M.density Q) (Metric.ball θ₀ r))
    {B : 𝒳 → ℝ} (hB_L2 : MemLp B 2 Q)
    (hLip : ∀ᵐ x ∂Q, ∀ θ₁ ∈ Metric.ball θ₀ r, ∀ θ₂ ∈ Metric.ball θ₀ r,
      ‖obsScore M.density θ₁ x - obsScore M.density θ₂ x‖ ≤ B x * ‖θ₁ - θ₂‖)
    (hH_pos : (expectedHessian M.density Q θ₀).PosDef)
    (hIH : fisherInfo M.density θ₀ Q = expectedHessian M.density Q θ₀)
    (θ_hat : ∀ n, (Fin n → 𝒳) → EuclideanSpace ℝ (Fin m))
    (hθ_meas : ∀ n, Measurable (θ_hat n))
    (hθ_mem : ∀ n (x : Fin n → 𝒳), θ_hat n x ∈ Θ)
    (hmax : ∀ n : ℕ, ∀ᵐ ω ∂P,
      IsMaxOn (fun θ => (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (M.density θ (X i.val ω)))
        Θ (θ_hat n (fun i : Fin n => X i.val ω)))
    {Z : Ω' → EuclideanSpace ℝ (Fin m)}
    (hZ : HasLaw Z (multivariateGaussian 0 (fisherInfo M.density θ₀ Q)⁻¹) P') :
    IsAsymptoticallyCREfficient P P' Q M θ₀
      (fun n ω => θ_hat n (fun i : Fin n => X i.val ω)) Z := by
  set I := fisherInfo M.density θ₀ Q
  have hI_pos : I.PosDef := by rwa [hIH]
  have hIinv_psd : I⁻¹.PosSemidef := hI_pos.inv.posSemidef
  have hconv := theorem_10_9_of_nonneg hindep hident hQ M hf_joint hΘ_comp hθ₀_int hpos_Q hcont
    hG_log_int hG_log_bd huniq hr hdiff hs_L2 hH_cont hB_L2 hLip hH_pos hIH θ_hat hθ_meas hθ_mem
    hmax hZ
  have hZ_L2 : MemLp Z 2 P' := by
    have hm : MemLp (id : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) 2 (P'.map Z) := by
      rw [hZ.map_eq]
      exact IsGaussian.memLp_two_id
    exact (memLp_map_measure_iff aestronglyMeasurable_id hZ.aemeasurable).mp hm
  have hZ_mean : (∫ ω', Z ω' ∂P') = 0 := by
    have hm : (∫ y, y ∂(P'.map Z)) = ∫ ω', Z ω' ∂P' :=
      integral_map hZ.aemeasurable aestronglyMeasurable_id
    rw [← hm, hZ.map_eq]
    exact integral_id_multivariateGaussian
  have hZ_cov : covMatrix Z P' = I⁻¹ := by
    ext a b
    dsimp [covMatrix]
    have hmap_cov := covariance_map
      (PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) a).aestronglyMeasurable
      (PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) b).aestronglyMeasurable
      hZ.aemeasurable
    change cov[(fun f : EuclideanSpace ℝ (Fin m) => f.ofLp a) ∘ Z,
      (fun f : EuclideanSpace ℝ (Fin m) => f.ofLp b) ∘ Z; P'] = I⁻¹ a b
    rw [← hmap_cov, hZ.map_eq]
    exact covariance_eval_multivariateGaussian hIinv_psd a b
  exact ⟨hI_pos, hZ_L2, hconv, hZ_mean, hZ_cov⟩

/-- PSE Theorem 10.17.
Consistency of the Huber-White sandwich estimator `Ĥ⁻¹ Î Ĥ⁻¹ →_p H⁻¹ I H⁻¹` without the
full-support hypothesis `∀ θ x, 0 < f θ x` (consistency of `θ̂` comes from
`result_10_18_consistency_pseudo_true_parameter_of_nonneg`). -/
theorem theorem_10_17_of_nonneg
    {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure 𝒳}
    {X : ℕ → Ω → 𝒳} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hQ : P.map (X 0) = Q)
    {m : ℕ} (M : ParametricFamily 𝒳 (EuclideanSpace ℝ (Fin m)))
    {Θ : Set (EuclideanSpace ℝ (Fin m))} (hΘ_comp : IsCompact Θ)
    {θ_star : EuclideanSpace ℝ (Fin m)} (hθ_star_int : θ_star ∈ interior Θ)
    (hpos_Q : ∀ᵐ x ∂Q, ∀ θ ∈ Θ, 0 < M.density θ x)
    (hcont : ∀ᵐ x ∂Q, ContinuousOn (fun θ => Real.log (M.density θ x)) Θ)
    {G_log : 𝒳 → ℝ} (hG_log_int : Integrable G_log Q)
    (hG_log_bd : ∀ᵐ x ∂Q, ∀ θ ∈ Θ, |Real.log (M.density θ x)| ≤ G_log x)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ_star →
      expectedLogLik M.density Q θ < expectedLogLik M.density Q θ_star)
    {r : ℝ} (hr : 0 < r)
    (hdiff : ∀ᵐ x ∂Q, DifferentiableOn ℝ (fun θ => Real.log (M.density θ x)) (Metric.ball θ_star r))
    (hs_L2 : MemLp (obsScore M.density θ_star) 2 Q)
    (_hH_cont : ContinuousOn (expectedHessianFunc M.density Q) (Metric.ball θ_star r))
    {B : 𝒳 → ℝ} (hB_L2 : MemLp B 2 Q)
    (hLip : ∀ᵐ x ∂Q, ∀ θ₁ ∈ Metric.ball θ_star r, ∀ θ₂ ∈ Metric.ball θ_star r,
      ‖obsScore M.density θ₁ x - obsScore M.density θ₂ x‖ ≤ B x * ‖θ₁ - θ₂‖)
    (hH_pos : (expectedHessian M.density Q θ_star).PosDef)
    {r_c : ℝ} (hr_c : 0 < r_c)
    (hC2 : ∀ᵐ x ∂Q, ContDiffOn ℝ 2 (fun u => Real.log (M.density u x)) (Metric.ball θ_star r_c))
    {G_H : 𝒳 → ℝ} (hGH_int : Integrable G_H Q)
    (hGH_bd : ∀ᵐ x ∂Q, ∀ θ ∈ Metric.ball θ_star r_c,
      ‖hessianMatrix (fun u => Real.log (M.density u x)) θ‖ ≤ G_H x)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hθ_mem : ∀ n ω, θ_hat n ω ∈ Θ)
    (hmax : ∀ n, ∀ᵐ ω ∂P, IsMaxOn (sampleAvgLogLik M.density X n ω) Θ (θ_hat n ω)) :
    let H := expectedHessian M.density Q θ_star
    let I := fisherInfo M.density θ_star Q
    TendstoInMeasure P (robustSandwichVarEst M.density X θ_hat) atTop
      (fun _ => H⁻¹ * I * H⁻¹) := by
  intro H I
  have hθ_star_Θ : θ_star ∈ Θ := interior_subset hθ_star_int
  have hX0_aem : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
  have : IsProbabilityMeasure Q := by
    rw [← hQ]; exact isProbabilityMeasure_map_of_aemeasurable hX0_aem
  have hθ_consist := result_10_18_consistency_pseudo_true_parameter_of_nonneg hindep hident hQ M
    hΘ_comp hθ_star_Θ hpos_Q hcont hG_log_int hG_log_bd huniq hθ_mem hmax
  have hlog_int : Integrable (fun x => Real.log (M.density θ_star x)) Q :=
    hG_log_int.mono' (Real.measurable_log.comp (M.density_meas θ_star)).aestronglyMeasurable
      (hG_log_bd.mono fun x hx => by simpa [Real.norm_eq_abs] using hx θ_star hθ_star_Θ)
  have hs_norm_int : Integrable (fun x => ‖obsScore M.density θ_star x‖) Q :=
    (hs_L2.integrable one_le_two).norm
  have hI_hat := opgInfoEst_tendstoInMeasure hindep hident hQ M hr hdiff hs_L2 hB_L2 hLip hθ_consist
  have hH_hat := sampleHessianEst_tendstoInMeasure hindep hident hQ M hr_c hlog_int hs_norm_int
    hC2 hGH_int hGH_bd hθ_consist
  have hHinv_hat := tendstoInMeasure_matrix_inv (isUnit_iff_ne_zero.mpr hH_pos.det_pos.ne') hH_hat
  dsimp only [robustSandwichVarEst, H, I]
  exact tendstoInMeasure_normedRing_sandwich hHinv_hat hI_hat

/-- PSE Theorem 10.11.
Consistency of the three MLE variance estimators `V̂₀`, `V̂₂` and (under the extra local `C²`
condition) `V̂₁` for `V = I⁻¹` without the full-support hypothesis `∀ θ x, 0 < f θ x`
(consistency of `θ̂` comes from `result_10_18_consistency_pseudo_true_parameter_of_nonneg`). -/
theorem theorem_10_11_of_nonneg
    {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure 𝒳}
    {X : ℕ → Ω → 𝒳} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hQ : P.map (X 0) = Q)
    {m : ℕ} (M : ParametricFamily 𝒳 (EuclideanSpace ℝ (Fin m)))
    {Θ : Set (EuclideanSpace ℝ (Fin m))} (hΘ_comp : IsCompact Θ)
    {θ₀ : EuclideanSpace ℝ (Fin m)} (hθ₀_int : θ₀ ∈ interior Θ)
    (hpos_Q : ∀ᵐ x ∂Q, ∀ θ ∈ Θ, 0 < M.density θ x)
    (hcont : ∀ᵐ x ∂Q, ContinuousOn (fun θ => Real.log (M.density θ x)) Θ)
    {G_log : 𝒳 → ℝ} (hG_log_int : Integrable G_log Q)
    (hG_log_bd : ∀ᵐ x ∂Q, ∀ θ ∈ Θ, |Real.log (M.density θ x)| ≤ G_log x)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ₀ →
      expectedLogLik M.density Q θ < expectedLogLik M.density Q θ₀)
    {r : ℝ} (hr : 0 < r)
    (hdiff : ∀ᵐ x ∂Q, DifferentiableOn ℝ (fun θ => Real.log (M.density θ x)) (Metric.ball θ₀ r))
    (hs_L2 : MemLp (obsScore M.density θ₀) 2 Q)
    (hH_cont : ContinuousOn (expectedHessianFunc M.density Q) (Metric.ball θ₀ r))
    {B : 𝒳 → ℝ} (hB_L2 : MemLp B 2 Q)
    (hLip : ∀ᵐ x ∂Q, ∀ θ₁ ∈ Metric.ball θ₀ r, ∀ θ₂ ∈ Metric.ball θ₀ r,
      ‖obsScore M.density θ₁ x - obsScore M.density θ₂ x‖ ≤ B x * ‖θ₁ - θ₂‖)
    (hH_pos : (expectedHessian M.density Q θ₀).PosDef)
    (hIH : fisherInfo M.density θ₀ Q = expectedHessian M.density Q θ₀)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hθ_mem : ∀ n ω, θ_hat n ω ∈ Θ)
    (hmax : ∀ n, ∀ᵐ ω ∂P, IsMaxOn (sampleAvgLogLik M.density X n ω) Θ (θ_hat n ω)) :
    let V := (fisherInfo M.density θ₀ Q)⁻¹
    TendstoInMeasure P (expectedHessianVarEst M.density Q θ_hat) atTop (fun _ => V) ∧
    TendstoInMeasure P (opgVarEst M.density X θ_hat) atTop (fun _ => V) ∧
    (∀ {r_c : ℝ}, 0 < r_c →
      (∀ᵐ x ∂Q, ContDiffOn ℝ 2 (fun u => Real.log (M.density u x)) (Metric.ball θ₀ r_c)) →
      ∀ {G_H : 𝒳 → ℝ}, Integrable G_H Q →
      (∀ᵐ x ∂Q, ∀ θ ∈ Metric.ball θ₀ r_c,
        ‖hessianMatrix (fun u => Real.log (M.density u x)) θ‖ ≤ G_H x) →
      TendstoInMeasure P (sampleHessianVarEst M.density X θ_hat) atTop (fun _ => V)) := by
  intro V
  have hθ₀_Θ : θ₀ ∈ Θ := interior_subset hθ₀_int
  have hX0_aem : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
  have : IsProbabilityMeasure Q := by
    rw [← hQ]; exact isProbabilityMeasure_map_of_aemeasurable hX0_aem
  have hθ_consist := result_10_18_consistency_pseudo_true_parameter_of_nonneg hindep hident hQ M
    hΘ_comp hθ₀_Θ hpos_Q hcont hG_log_int hG_log_bd huniq hθ_mem hmax
  have hlog_int : Integrable (fun x => Real.log (M.density θ₀ x)) Q :=
    hG_log_int.mono' (Real.measurable_log.comp (M.density_meas θ₀)).aestronglyMeasurable
      (hG_log_bd.mono fun x hx => by simpa [Real.norm_eq_abs] using hx θ₀ hθ₀_Θ)
  refine ⟨theorem_10_11_part_a M hr hH_cont hH_pos hIH hθ_consist,
    theorem_10_11_part_b hindep hident hQ M hr hdiff hs_L2 hB_L2 hLip hH_pos hIH hθ_consist,
    fun {r_c} hr_c hC2 {G_H} hGH_int hGH_bd =>
      theorem_10_11_part_c hindep hident hQ M hlog_int hs_L2 hH_pos hIH hr_c hC2 hGH_int hGH_bd
        hθ_consist⟩

end Hansen_PSE.Ch10
