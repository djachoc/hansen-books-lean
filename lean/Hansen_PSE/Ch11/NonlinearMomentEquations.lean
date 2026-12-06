import Hansen_PSE.Ch08.DeltaMethodAndPlugin
import Hansen_PSE.Common.UniformLLN
import StatLean.AsymptoticStatistics.EmpiricalProcess.ZEstimatorNormality
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
Chapter 11, Sections 11.7-11.10: Parametric and Nonlinear Moment Equations.

Formalizes `Result 11.7`, `Theorem 11.3`, and `Theorem 11.4` (including the expected-Jacobian
bridge `Q = Jᵀ`) of Hansen (2022), *Probability and Statistics for Economists*.
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Hansen_PSE.Ch11

open Hansen_PSE.Common

/-! ### Section 11.7: Parametric Method of Moments (`Result 11.7`) -/

private lemma measurable_indicator_open_continuousOn
    {E F : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F] [Zero F]
    {W : Set E} (hW : IsOpen W) {f : E → F} (hf : ContinuousOn f W) :
    Measurable (W.indicator f) := by
  refine measurable_of_isOpen fun U hU => ?_
  obtain ⟨T, hT_open, hTW⟩ := continuousOn_iff'.mp hf U hU
  have hmem_W : ∀ {x : E}, x ∈ W → (f x ∈ U ↔ x ∈ T) := by
    intro x hx
    constructor
    · intro hfx
      have hmem : x ∈ f ⁻¹' U ∩ W := ⟨hfx, hx⟩
      rw [hTW] at hmem
      exact hmem.1
    · intro hTx
      have hmem : x ∈ T ∩ W := ⟨hTx, hx⟩
      rw [← hTW] at hmem
      exact hmem.1
  by_cases h0 : (0 : F) ∈ U
  · have hpre : (W.indicator f) ⁻¹' U = (T ∩ W) ∪ Wᶜ := by
      ext x
      by_cases hx : x ∈ W
      · simp only [Set.mem_preimage, Set.indicator_of_mem hx, Set.mem_union, Set.mem_inter_iff,
          Set.mem_compl_iff, hx, not_true_eq_false, or_false, and_true]
        exact hmem_W hx
      · simp only [Set.mem_preimage, Set.indicator_of_notMem hx, Set.mem_union,
          Set.mem_compl_iff, hx, not_false_eq_true, or_true, iff_true]
        exact h0
    rw [hpre]
    exact (hT_open.inter hW).measurableSet.union hW.isClosed_compl.measurableSet
  · have hpre : (W.indicator f) ⁻¹' U = T ∩ W := by
      ext x
      by_cases hx : x ∈ W
      · simp only [Set.mem_preimage, Set.indicator_of_mem hx, Set.mem_inter_iff, hx, and_true]
        exact hmem_W hx
      · simp only [Set.mem_preimage, Set.indicator_of_notMem hx, Set.mem_inter_iff, hx,
          and_false, iff_false]
        exact h0
    rw [hpre]
    exact (hT_open.inter hW).measurableSet

private lemma clmToMatrix_comp {m : ℕ}
    (L₁ L₂ : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    clmToMatrix L₁ * clmToMatrix L₂ = clmToMatrix (L₁.comp L₂) := by
  rw [← clmToMatrix_matrixToEuclideanCLMRect (clmToMatrix L₁ * clmToMatrix L₂)]
  congr 1
  ext x i
  have hmat := ProbabilityTheory.ofLp_matrixToEuclideanCLMRect (clmToMatrix L₁ * clmToMatrix L₂) x
  have h1 : clmToMatrix L₁ *ᵥ (L₂ x).ofLp = (L₁ (L₂ x)).ofLp := by
    rw [← ProbabilityTheory.ofLp_matrixToEuclideanCLMRect, matrixToEuclideanCLMRect_clmToMatrix]
  have h2 : clmToMatrix L₂ *ᵥ x.ofLp = (L₂ x).ofLp := by
    rw [← ProbabilityTheory.ofLp_matrixToEuclideanCLMRect, matrixToEuclideanCLMRect_clmToMatrix]
  have hmul : (clmToMatrix L₁ * clmToMatrix L₂) *ᵥ x.ofLp = (L₁ (L₂ x)).ofLp := by
    rw [← Matrix.mulVec_mulVec, h2, h1]
  exact congrFun (hmat.trans hmul) i

private lemma clmToMatrix_id {m : ℕ} :
    clmToMatrix (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))) = 1 := by
  rw [← clmToMatrix_matrixToEuclideanCLMRect 1]
  congr 1
  ext x i
  have hmat := ProbabilityTheory.ofLp_matrixToEuclideanCLMRect (1 : Matrix (Fin m) (Fin m) ℝ) x
  exact (congrFun (hmat.trans (Matrix.one_mulVec x.ofLp)) i).symm

private lemma clmToMatrix_mul_symm {m : ℕ}
    (G : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)) :
    clmToMatrix (G : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) *
        clmToMatrix (G.symm : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) = 1 ∧
      clmToMatrix (G.symm : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) *
        clmToMatrix (G : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) = 1 := by
  have hc1 : (G : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)).comp
      (G.symm : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)) := by ext x; simp
  have hc2 : (G.symm : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)).comp
      (G : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)) := by ext x; simp
  refine ⟨?_, ?_⟩
  · rw [clmToMatrix_comp, hc1, clmToMatrix_id]
  · rw [clmToMatrix_comp, hc2, clmToMatrix_id]

/-- PSE Result (11.7 parametric moment estimator limit).
Matrix representation of the inverse of a continuous linear equivalence `G` on `ℝ^m`
equals the matrix inverse `(clmToMatrix G)⁻¹`. -/
lemma clmToMatrix_symm_eq_inv {m : ℕ}
    (G : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)) :
    clmToMatrix (G.symm : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) =
      (clmToMatrix (G : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)))⁻¹ :=
  (Matrix.inv_eq_right_inv (clmToMatrix_mul_symm G).1).symm

/-- PSE Result (11.7 parametric moment estimator limit).
Asymptotic normality of the parametric method-of-moments estimator:
if `X` is i.i.d. under `P` (`P = P_{β₀}`), `g` is measurable with `MemLp (g ∘ X_0) 2 P`,
`μ(β₀) = E[g(X_0)]` with `β₀ ∈ interior B` and `HasStrictFDerivAt μ G β₀` for an invertible
continuous linear equivalence `G`, `β̂_n →_p β₀`, and `P{μ(β̂_n) = μ̂_n} → 1`, then
`√n • (β̂_n - β₀) ⇝ N(0, G⁻¹ V_μ G⁻ᵀ)`. -/
theorem result_11_7_parametric_moment_estimator_limit
    {Ω Ω' α : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {m : ℕ} {X : ℕ → Ω → α}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {g : α → EuclideanSpace ℝ (Fin m)} (hg_meas : Measurable g)
    (hL2 : MemLp (fun ω => g (X 0 ω)) 2 P)
    {B : Set (EuclideanSpace ℝ (Fin m))} {β₀ : EuclideanSpace ℝ (Fin m)}
    (_hβ₀_int : β₀ ∈ interior B)
    {μ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} (hμ_meas : Measurable μ)
    (hμ₀ : μ β₀ = P[fun ω => g (X 0 ω)])
    {G : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hμ_deriv : HasStrictFDerivAt μ
      (G : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) β₀)
    {β_hat : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hβ_aem : ∀ n, AEMeasurable (β_hat n) P)
    (hβ_consist : TendstoInMeasure P β_hat atTop (fun _ => β₀))
    (h_solve : Tendsto
      (fun n => P {ω | μ (β_hat n ω) = (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, g (X i ω)})
      atTop (𝓝 1))
    {Y : Ω' → EuclideanSpace ℝ (Fin m)}
    (hY : HasLaw Y (multivariateGaussian 0
      ((clmToMatrix (G : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)))⁻¹ *
        covMatrix (fun ω => g (X 0 ω)) P *
        ((clmToMatrix (G : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)))⁻¹)ᵀ)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (β_hat n ω - β₀))
      atTop Y (fun _ => P) P' := by
  let Zg : ℕ → Ω → EuclideanSpace ℝ (Fin m) := fun i ω => g (X i ω)
  have hZg_indep : iIndepFun Zg P := hindep.comp (fun _ => g) (fun _ => hg_meas)
  have hZg_ident : ∀ i, IdentDistrib (Zg i) (Zg 0) P P := fun i => (hident i).comp hg_meas
  let μ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin m) :=
    fun n ω => (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Zg i ω
  have hμ_hat_consist : TendstoInMeasure P μ_hat atTop (fun _ => μ β₀) := by
    rw [hμ₀]
    exact Hansen_PSE.Ch07.theorem_7_6 hZg_indep hZg_ident (hL2.integrable one_le_two)
  set e := hμ_deriv.toOpenPartialHomeomorph μ
  set W : Set (EuclideanSpace ℝ (Fin m)) := e.target
  have hW_open : IsOpen W := e.open_target
  have hμ₀_W : μ β₀ ∈ W := hμ_deriv.image_mem_toOpenPartialHomeomorph_target
  let h_loc : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
    hμ_deriv.localInverse μ G β₀
  have hh_loc_cont : ContinuousOn h_loc W := e.continuousOn_symm
  let h_tilde : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) := W.indicator h_loc
  have hh_tilde_meas : Measurable h_tilde :=
    measurable_indicator_open_continuousOn hW_open hh_loc_cont
  have hh_tilde_eq : h_tilde =ᶠ[𝓝 (μ β₀)] h_loc :=
    eventuallyEq_of_mem (hW_open.mem_nhds hμ₀_W) fun y hy => Set.indicator_of_mem hy h_loc
  have hh_tilde_deriv : HasFDerivAt h_tilde
      (G.symm : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) (μ β₀) :=
    hμ_deriv.to_localInverse.hasFDerivAt.congr_of_eventuallyEq hh_tilde_eq
  have hh_tilde_μ₀ : h_tilde (μ β₀) = β₀ := by
    dsimp [h_tilde, h_loc]
    rw [Set.indicator_of_mem hμ₀_W, hμ_deriv.localInverse_apply_image]
  have hY_asymp : HasLaw Y (multivariateGaussian 0
      (Hansen_PSE.Ch08.asympCov id
        (G.symm : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) Zg P)) P' := by
    dsimp [Hansen_PSE.Ch08.asympCov, Zg]
    rwa [clmToMatrix_symm_eq_inv G]
  have hh_deriv' : HasFDerivAt h_tilde
      (G.symm : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) (P[Zg 0]) := by
    rwa [← hμ₀]
  have hclt_tilde := Hansen_PSE.Ch08.theorem_8_9 hZg_indep hZg_ident measurable_id hL2
    hh_tilde_meas hh_deriv' hY_asymp
  have hclt_tilde' : TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (h_tilde (μ_hat n ω) - β₀))
      atTop Y (fun _ => P) P' := by
    refine hclt_tilde.congr (fun n => ae_of_all P fun ω => ?_) (EventuallyEq.refl _ _)
    simp [Hansen_PSE.Ch08.pluginSampleMean, μ_hat, Zg, ← hμ₀, hh_tilde_μ₀]
  obtain ⟨rU, hrU_pos, hU_left⟩ := Metric.eventually_nhds_iff_ball.mp hμ_deriv.eventually_left_inverse
  obtain ⟨rW, hrW_pos, hW_ball⟩ := Metric.isOpen_iff.mp hW_open (μ β₀) hμ₀_W
  have hsub_zero : TendstoInMeasure P
      ((fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (β_hat n ω - β₀)) -
        (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (h_tilde (μ_hat n ω) - β₀)))
      atTop 0 := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hB1 : Tendsto (fun n => P {ω | rU ≤ dist (β_hat n ω) β₀}) atTop (𝓝 0) :=
      (tendstoInMeasure_iff_dist.mp hβ_consist) rU hrU_pos
    have hB2 : Tendsto (fun n => P {ω | rW ≤ dist (μ_hat n ω) (μ β₀)}) atTop (𝓝 0) :=
      (tendstoInMeasure_iff_dist.mp hμ_hat_consist) rW hrW_pos
    have hB3 : Tendsto (fun n => P {ω | μ (β_hat n ω) ≠ μ_hat n ω}) atTop (𝓝 0) := by
      let S : ℕ → Set Ω := fun n => {ω | μ (β_hat n ω) = μ_hat n ω}
      have hS_nm : ∀ n, NullMeasurableSet (S n) P := by
        intro n
        have hμhat_aem : AEMeasurable (μ_hat n) P :=
          (continuous_const_smul (n : ℝ)⁻¹).measurable.comp_aemeasurable
            (Finset.aemeasurable_fun_sum _ fun i _ => (hZg_ident i).aemeasurable_fst)
        have hdiff_aem : AEMeasurable (fun ω => μ (β_hat n ω) - μ_hat n ω) P :=
          (hμ_meas.comp_aemeasurable (hβ_aem n)).sub hμhat_aem
        have hset : S n =
            (fun ω => μ (β_hat n ω) - μ_hat n ω) ⁻¹' {(0 : EuclideanSpace ℝ (Fin m))} := by
          ext ω; simp [S, sub_eq_zero]
        rw [hset]
        exact hdiff_aem.nullMeasurable (measurableSet_singleton 0)
      have hcompl_eq : ∀ n, {ω | μ (β_hat n ω) ≠ μ_hat n ω} = (S n)ᶜ := fun n => by
        ext ω; simp [S]
      simp_rw [hcompl_eq]
      rw [← ENNReal.tendsto_toReal_iff (fun n => measure_ne_top P (S n)ᶜ) ENNReal.zero_ne_top]
      have hreal_S : Tendsto (fun n => (P (S n)).toReal) atTop (𝓝 1) :=
        (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h_solve
      have hadd : ∀ n, (P (S n)ᶜ).toReal = 1 - (P (S n)).toReal := by
        intro n
        have hsum : P (S n) + P (S n)ᶜ = 1 := by
          rw [measure_add_measure_compl₀ (hS_nm n), measure_univ]
        have htr := congrArg ENNReal.toReal hsum
        rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at htr
        linarith
      simp_rw [hadd, ENNReal.toReal_zero]
      simpa using hreal_S.const_sub (1 : ℝ)
    have hsum3 : Tendsto
        (fun n => (P {ω | rU ≤ dist (β_hat n ω) β₀} + P {ω | rW ≤ dist (μ_hat n ω) (μ β₀)}) +
          P {ω | μ (β_hat n ω) ≠ μ_hat n ω})
        atTop (𝓝 0) := by
      simpa using (hB1.add hB2).add hB3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum3
      (fun _ => zero_le) fun n => ?_
    refine (measure_mono fun ω hω => ?_).trans
      ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
    simp only [Set.mem_union, Set.mem_ofPred_eq, Pi.sub_apply, Pi.zero_apply, sub_zero] at hω ⊢
    by_contra hnot
    rcases not_or.mp hnot with ⟨hnot12, hnot3⟩
    rcases not_or.mp hnot12 with ⟨hnot1, hnot2⟩
    have hdU : dist (β_hat n ω) β₀ < rU := not_le.mp hnot1
    have hdW : dist (μ_hat n ω) (μ β₀) < rW := not_le.mp hnot2
    have heq_μ : μ (β_hat n ω) = μ_hat n ω := not_ne_iff.mp hnot3
    have hmem_W : μ_hat n ω ∈ W := hW_ball (Metric.mem_ball.mpr hdW)
    have hht : h_tilde (μ_hat n ω) = β_hat n ω := by
      dsimp [h_tilde]
      rw [Set.indicator_of_mem hmem_W, ← heq_μ]
      exact hU_left (β_hat n ω) (Metric.mem_ball.mpr hdU)
    rw [hht, sub_self, norm_zero] at hω
    linarith
  have htarget_aem : ∀ n : ℕ, AEMeasurable
      (fun ω => Real.sqrt (n : ℝ) • (β_hat n ω - β₀)) P :=
    fun n => ((hβ_aem n).sub_const β₀).const_smul (Real.sqrt (n : ℝ))
  exact MeasureTheory.tendstoInDistribution_of_tendstoInMeasure_sub _ Y
    hclt_tilde' hsub_zero htarget_aem

/-- PSE Result (11.7 parametric moment estimator limit).
Consistency under global identification: if `X` is i.i.d. under `P`,
`g` is measurable with `Integrable (g ∘ X_0) P`, `μ(β₀) = E[g(X_0)]`, the moment map is
well separated on `B` (`∀ ε > 0, ∃ δ > 0, ∀ β ∈ B, ε ≤ ‖β - β₀‖ → δ ≤ ‖μ β - μ β₀‖`, which is
continuity of `μ⁻¹ : μ(B) → B` at `μ(β₀)`), `β̂_n ∈ B`, and `P{μ(β̂_n) = μ̂_n} → 1`, then
`β̂_n →_p β₀`. -/
theorem result_11_7_parametric_moment_estimator_limit_consistency
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ} {X : ℕ → Ω → α}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {g : α → EuclideanSpace ℝ (Fin m)} (hg_meas : Measurable g)
    (hL1 : Integrable (fun ω => g (X 0 ω)) P)
    {B : Set (EuclideanSpace ℝ (Fin m))} {β₀ : EuclideanSpace ℝ (Fin m)}
    {μ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} (hμ_meas : Measurable μ)
    (hμ₀ : μ β₀ = P[fun ω => g (X 0 ω)])
    (hsep : ∀ ε > 0, ∃ δ > 0, ∀ β ∈ B, ε ≤ dist β β₀ → δ ≤ dist (μ β) (μ β₀))
    {β_hat : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hβ_aem : ∀ n, AEMeasurable (β_hat n) P)
    (hβ_mem : ∀ n ω, β_hat n ω ∈ B)
    (h_solve : Tendsto
      (fun n => P {ω | μ (β_hat n ω) = (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, g (X i ω)})
      atTop (𝓝 1)) :
    TendstoInMeasure P β_hat atTop (fun _ => β₀) := by
  let Zg : ℕ → Ω → EuclideanSpace ℝ (Fin m) := fun i ω => g (X i ω)
  have hZg_indep : iIndepFun Zg P := hindep.comp (fun _ => g) (fun _ => hg_meas)
  have hZg_ident : ∀ i, IdentDistrib (Zg i) (Zg 0) P P := fun i => (hident i).comp hg_meas
  let μ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin m) :=
    fun n ω => (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Zg i ω
  have hμ_hat : TendstoInMeasure P μ_hat atTop (fun _ => μ β₀) := by
    rw [hμ₀]
    exact Hansen_PSE.Ch07.theorem_7_6 hZg_indep hZg_ident hL1
  have hB3 : Tendsto (fun n => P {ω | μ (β_hat n ω) ≠ μ_hat n ω}) atTop (𝓝 0) := by
    let S : ℕ → Set Ω := fun n => {ω | μ (β_hat n ω) = μ_hat n ω}
    have hS_nm : ∀ n, NullMeasurableSet (S n) P := by
      intro n
      have hμhat_aem : AEMeasurable (μ_hat n) P :=
        (continuous_const_smul (n : ℝ)⁻¹).measurable.comp_aemeasurable
          (Finset.aemeasurable_fun_sum _ fun i _ => (hZg_ident i).aemeasurable_fst)
      have hdiff_aem : AEMeasurable (fun ω => μ (β_hat n ω) - μ_hat n ω) P :=
        (hμ_meas.comp_aemeasurable (hβ_aem n)).sub hμhat_aem
      have hset : S n =
          (fun ω => μ (β_hat n ω) - μ_hat n ω) ⁻¹' {(0 : EuclideanSpace ℝ (Fin m))} := by
        ext ω; simp [S, sub_eq_zero]
      rw [hset]
      exact hdiff_aem.nullMeasurable (measurableSet_singleton 0)
    have hcompl_eq : ∀ n, {ω | μ (β_hat n ω) ≠ μ_hat n ω} = (S n)ᶜ := fun n => by
      ext ω; simp [S]
    simp_rw [hcompl_eq]
    rw [← ENNReal.tendsto_toReal_iff (fun n => measure_ne_top P (S n)ᶜ) ENNReal.zero_ne_top]
    have hreal_S : Tendsto (fun n => (P (S n)).toReal) atTop (𝓝 1) :=
      (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h_solve
    have hadd : ∀ n, (P (S n)ᶜ).toReal = 1 - (P (S n)).toReal := by
      intro n
      have hsum : P (S n) + P (S n)ᶜ = 1 := by
        rw [measure_add_measure_compl₀ (hS_nm n), measure_univ]
      have htr := congrArg ENNReal.toReal hsum
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at htr
      linarith
    simp_rw [hadd, ENNReal.toReal_zero]
    simpa using hreal_S.const_sub (1 : ℝ)
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  obtain ⟨δ, hδ, hsepδ⟩ := hsep ε hε
  have hB2 : Tendsto (fun n => P {ω | δ ≤ dist (μ_hat n ω) (μ β₀)}) atTop (𝓝 0) :=
    (tendstoInMeasure_iff_dist.mp hμ_hat) δ hδ
  have hsum : Tendsto (fun n => P {ω | δ ≤ dist (μ_hat n ω) (μ β₀)} +
      P {ω | μ (β_hat n ω) ≠ μ_hat n ω}) atTop (𝓝 0) := by
    simpa using hB2.add hB3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) fun n => ?_
  refine (measure_mono fun ω (hω : ε ≤ dist (β_hat n ω) β₀) => ?_).trans (measure_union_le _ _)
  by_cases heq : μ (β_hat n ω) = μ_hat n ω
  · have h := hsepδ (β_hat n ω) (hβ_mem n ω) hω
    rw [heq] at h
    exact Or.inl h
  · exact Or.inr heq

/-- PSE Result (11.7 parametric moment estimator limit).
Compact case of the consistency result: on a compact `B`, a moment map `μ` that is
continuous and injective on `B` is automatically well separated at `β₀ ∈ B`, so `β̂_n →_p β₀`. -/
theorem result_11_7_parametric_moment_estimator_limit_consistency_compact
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ} {X : ℕ → Ω → α}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {g : α → EuclideanSpace ℝ (Fin m)} (hg_meas : Measurable g)
    (hL1 : Integrable (fun ω => g (X 0 ω)) P)
    {B : Set (EuclideanSpace ℝ (Fin m))} (hB : IsCompact B)
    {β₀ : EuclideanSpace ℝ (Fin m)} (hβ₀ : β₀ ∈ B)
    {μ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} (hμ_meas : Measurable μ)
    (hμ_cont : ContinuousOn μ B) (hμ_inj : Set.InjOn μ B)
    (hμ₀ : μ β₀ = P[fun ω => g (X 0 ω)])
    {β_hat : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hβ_aem : ∀ n, AEMeasurable (β_hat n) P)
    (hβ_mem : ∀ n ω, β_hat n ω ∈ B)
    (h_solve : Tendsto
      (fun n => P {ω | μ (β_hat n ω) = (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, g (X i ω)})
      atTop (𝓝 1)) :
    TendstoInMeasure P β_hat atTop (fun _ => β₀) := by
  refine result_11_7_parametric_moment_estimator_limit_consistency hindep hident hg_meas hL1
    hμ_meas hμ₀ ?_ hβ_aem hβ_mem h_solve
  intro ε hε
  obtain ⟨η, hη, h⟩ := well_separated_of_unique_zero_compact (m₀ := fun β => μ β - μ β₀) hB
    (hμ_cont.sub continuousOn_const) hβ₀ (sub_self (μ β₀))
    (fun β hβ hz => hμ_inj hβ hβ₀ (sub_eq_zero.mp hz)) ε hε
  exact ⟨η, hη, fun β hβ hd => by simpa [dist_eq_norm] using h β hβ hd⟩

/-- PSE Result (11.7 parametric moment estimator limit).
Asymptotic normality without a separate consistency hypothesis: under the hypotheses of
`result_11_7_parametric_moment_estimator_limit` with `β̂_n →_p β₀` replaced by `β̂_n ∈ B` and
well separation of `μ` on `B`, `√n • (β̂_n - β₀) ⇝ N(0, G⁻¹ V_μ G⁻ᵀ)`. -/
theorem result_11_7_parametric_moment_estimator_limit_of_identified
    {Ω Ω' α : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {m : ℕ} {X : ℕ → Ω → α}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {g : α → EuclideanSpace ℝ (Fin m)} (hg_meas : Measurable g)
    (hL2 : MemLp (fun ω => g (X 0 ω)) 2 P)
    {B : Set (EuclideanSpace ℝ (Fin m))} {β₀ : EuclideanSpace ℝ (Fin m)}
    (hβ₀_int : β₀ ∈ interior B)
    {μ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} (hμ_meas : Measurable μ)
    (hμ₀ : μ β₀ = P[fun ω => g (X 0 ω)])
    (hsep : ∀ ε > 0, ∃ δ > 0, ∀ β ∈ B, ε ≤ dist β β₀ → δ ≤ dist (μ β) (μ β₀))
    {G : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hμ_deriv : HasStrictFDerivAt μ
      (G : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) β₀)
    {β_hat : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hβ_aem : ∀ n, AEMeasurable (β_hat n) P)
    (hβ_mem : ∀ n ω, β_hat n ω ∈ B)
    (h_solve : Tendsto
      (fun n => P {ω | μ (β_hat n ω) = (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, g (X i ω)})
      atTop (𝓝 1))
    {Y : Ω' → EuclideanSpace ℝ (Fin m)}
    (hY : HasLaw Y (multivariateGaussian 0
      ((clmToMatrix (G : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)))⁻¹ *
        covMatrix (fun ω => g (X 0 ω)) P *
        ((clmToMatrix (G : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)))⁻¹)ᵀ)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (β_hat n ω - β₀))
      atTop Y (fun _ => P) P' :=
  result_11_7_parametric_moment_estimator_limit hindep hident hg_meas hL2 hβ₀_int hμ_meas hμ₀
    hμ_deriv hβ_aem
    (result_11_7_parametric_moment_estimator_limit_consistency hindep hident hg_meas
      (hL2.integrable one_le_two) hμ_meas hμ₀ hsep hβ_aem hβ_mem h_solve)
    h_solve hY

/-! ### Section 11.10: Nonlinear Moment Equations, Consistency (`Theorem 11.3`) and Asymptotic Normality (`Theorem 11.4`) -/

/-- PSE Theorem 11.3.
Consistency of nonlinear moment-equation estimators under `P.map (X 0)`-a.e. envelope and
continuity conditions: if `B ⊆ ℝ^k` is compact and nonempty, `x ↦ m x β` is measurable,
dominated `P_X`-a.e. by an integrable envelope `M`, `β ↦ m x β` is continuous on `B` `P_X`-a.e.,
`β₀ ∈ B` is the unique zero in `B` of `m₀(β) = ∫ m(X_0, β) dP`, and `β̂_n ∈ B` satisfies
`‖m̄_n(β̂_n)‖ →_p 0`, then `β̂_n →_p β₀`. -/
theorem theorem_11_3_ae
    {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace α] {k : ℕ}
    {X : ℕ → Ω → α} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {B : Set (EuclideanSpace ℝ (Fin k))} (hB : IsCompact B) (hB_ne : B.Nonempty)
    {m : α → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (hm_meas : ∀ β ∈ B, Measurable (fun x => m x β))
    {M : α → ℝ} (hM_int : Integrable (fun ω => M (X 0 ω)) P)
    (hm_bound : ∀ᵐ x ∂(P.map (X 0)), ∀ β ∈ B, ‖m x β‖ ≤ M x)
    (hm_cont : ∀ᵐ x ∂(P.map (X 0)), ContinuousOn (m x) B)
    {β₀ : EuclideanSpace ℝ (Fin k)} (hβ₀ : β₀ ∈ B)
    (hzero : (∫ ω, m (X 0 ω) β₀ ∂P) = 0)
    (huniq : ∀ β ∈ B, (∫ ω, m (X 0 ω) β ∂P) = 0 → β = β₀)
    {β_hat : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (hβ_mem : ∀ n ω, β_hat n ω ∈ B)
    (hnear : TendstoInMeasure P
      (fun (n : ℕ) ω => ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, m (X i ω) (β_hat n ω)‖)
      atTop (fun _ => (0 : ℝ))) :
    TendstoInMeasure P β_hat atTop (fun _ => β₀) := by
  have : Nonempty B := hB_ne.to_subtype
  have hX0_aem : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
  set m₀ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) :=
    fun β => ∫ ω, m (X 0 ω) β ∂P
  have hbd_all := ae_forall_iid_of_ae_map hident hm_bound
  have hct_all := ae_forall_iid_of_ae_map hident hm_cont
  have hm₀_cont : ContinuousOn m₀ B :=
    continuousOn_expected_moment hX0_aem hm_meas hM_int
      (ae_all_iff.mp hbd_all 0) (ae_all_iff.mp hct_all 0)
  have hm_int : ∀ β ∈ B, Integrable (fun ω => m (X 0 ω) β) P := by
    intro β hβ
    refine hM_int.mono' (((hm_meas β hβ).comp_aemeasurable hX0_aem).aestronglyMeasurable) ?_
    exact (ae_all_iff.mp hbd_all 0).mono fun ω hω => hω β hβ
  have hm₀_bdd : ∀ β ∈ B, ‖m₀ β‖ ≤ ∫ ω, M (X 0 ω) ∂P := fun β hβ => by
    calc ‖∫ ω, m (X 0 ω) β ∂P‖
        ≤ ∫ ω, ‖m (X 0 ω) β‖ ∂P := norm_integral_le_integral_norm _
      _ ≤ ∫ ω, M (X 0 ω) ∂P :=
        integral_mono_ae (hm_int β hβ).norm hM_int ((ae_all_iff.mp hbd_all 0).mono fun ω hω => hω β hβ)
  have hsep := well_separated_of_unique_zero_compact hB hm₀_cont hβ₀ hzero huniq
  obtain ⟨_, _, hU_inm⟩ := uniform_lln_compact hindep hident hB hm_meas hM_int hm_bound hm_cont
  set U : ℕ → Ω → ℝ := fun n ω =>
    ⨆ β : B, ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, m (X i ω) β.1 - m₀ β.1‖
  let G_good : Set Ω :=
    {ω | (∀ i : ℕ, ContinuousOn (fun β => m (X i ω) β) B) ∧
         (∀ i : ℕ, ∀ β ∈ B, ‖m (X i ω) β‖ ≤ M (X i ω))}
  have hG_null : P G_goodᶜ = 0 := mem_ae_iff.mp (hct_all.and hbd_all)
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  obtain ⟨η, hη, hsep_η⟩ := hsep ε hε
  have hU_tail : Tendsto (fun n => P {ω | η / 2 ≤ ‖U n ω - 0‖}) atTop (𝓝 0) :=
    (tendstoInMeasure_iff_norm.mp hU_inm) (η / 2) (half_pos hη)
  have hnear_tail : Tendsto
      (fun (n : ℕ) => P {ω | η / 2 ≤ ‖‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, m (X i ω) (β_hat n ω)‖ - 0‖})
      atTop (𝓝 0) :=
    (tendstoInMeasure_iff_norm.mp hnear) (η / 2) (half_pos hη)
  have hsum : Tendsto
      (fun (n : ℕ) => (P G_goodᶜ + P {ω | η / 2 ≤ ‖U n ω - 0‖}) +
        P {ω | η / 2 ≤ ‖‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, m (X i ω) (β_hat n ω)‖ - 0‖})
      atTop (𝓝 0) := by
    simp_rw [hG_null, zero_add]
    simpa using hU_tail.add hnear_tail
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) fun n => ?_
  refine (measure_mono fun ω hω => ?_).trans
    ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
  simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
  by_cases hgood : ω ∈ G_good
  · obtain ⟨_, hbd_ω⟩ := hgood
    have hβ_in_B : β_hat n ω ∈ B := hβ_mem n ω
    have hη_le : η ≤ ‖m₀ (β_hat n ω)‖ := hsep_η (β_hat n ω) hβ_in_B hω
    -- On `G_good`, the supremum `U n ω` is bounded above, so `‖m̄_n(β̂_n) - m₀(β̂_n)‖ ≤ U n ω`:
    have hf_bdd : BddAbove (Set.range fun β : B =>
        ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, m (X i ω) β.1 - m₀ β.1‖) := by
      refine ⟨|(n : ℝ)⁻¹| * (∑ i ∈ Finset.range n, max (M (X i ω)) 0) +
          |∫ ω', M (X 0 ω') ∂P|, ?_⟩
      rintro _ ⟨β, rfl⟩
      calc ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, m (X i ω) β.1 - m₀ β.1‖
          ≤ |(n : ℝ)⁻¹| * (∑ i ∈ Finset.range n, ‖m (X i ω) β.1‖) + ‖m₀ β.1‖ := by
            refine (norm_sub_le _ _).trans ?_
            rw [norm_smul, Real.norm_eq_abs]
            gcongr; exact norm_sum_le _ _
        _ ≤ |(n : ℝ)⁻¹| * (∑ i ∈ Finset.range n, max (M (X i ω)) 0) +
              |∫ ω', M (X 0 ω') ∂P| := by
            gcongr with i
            · exact (hbd_ω i β.1 β.2).trans (le_max_left _ _)
            · exact (hm₀_bdd β.1 β.2).trans (le_abs_self _)
    have hle_U : ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, m (X i ω) (β_hat n ω) - m₀ (β_hat n ω)‖ ≤
        U n ω :=
      le_ciSup hf_bdd ⟨β_hat n ω, hβ_in_B⟩
    have htri : ‖m₀ (β_hat n ω)‖ ≤
        ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, m (X i ω) (β_hat n ω) - m₀ (β_hat n ω)‖ +
        ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, m (X i ω) (β_hat n ω)‖ := by
      set s_n := (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, m (X i ω) (β_hat n ω)
      calc ‖m₀ (β_hat n ω)‖
          = ‖s_n - (s_n - m₀ (β_hat n ω))‖ := by congr 1; abel
        _ ≤ ‖s_n‖ + ‖s_n - m₀ (β_hat n ω)‖ := norm_sub_le _ _
        _ = ‖s_n - m₀ (β_hat n ω)‖ + ‖s_n‖ := add_comm _ _
    by_contra hnot
    rcases not_or.mp hnot with ⟨hnot12, hnot3⟩
    rcases not_or.mp hnot12 with ⟨_, hnot2⟩
    have hU_lt : U n ω < η / 2 := by
      have h1 := not_le.mp hnot2
      rw [sub_zero, Real.norm_eq_abs] at h1
      exact (le_abs_self _).trans_lt h1
    have hn_lt : ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, m (X i ω) (β_hat n ω)‖ < η / 2 := by
      have h1 := not_le.mp hnot3
      rw [sub_zero, Real.norm_eq_abs] at h1
      exact (le_abs_self _).trans_lt h1
    linarith [hη_le, htri, hle_U, hU_lt, hn_lt]
  · exact Or.inl (Or.inl hgood)

/-- PSE Theorem 11.3.
Consistency of the method-of-moments / Z-estimator under compact `B ⊆ ℝ^k`, pointwise envelope
`‖m x β‖ ≤ M x` with `Integrable (M ∘ X_0) P`, almost-sure continuity of `β ↦ m x β` on `B`,
unique population root `β₀ ∈ B` of `m₀(β) = ∫ m(X_0, β) dP`, and approximate sample root
`‖m̄_n(β̂_n)‖ →_p 0`. -/
theorem theorem_11_3
    {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace α] {k : ℕ}
    {X : ℕ → Ω → α} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {B : Set (EuclideanSpace ℝ (Fin k))} (hB : IsCompact B) (hB_ne : B.Nonempty)
    {m : α → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (hm_meas : ∀ β ∈ B, Measurable (fun x => m x β))
    {M : α → ℝ} (hM_int : Integrable (fun ω => M (X 0 ω)) P)
    (hm_bound : ∀ x, ∀ β ∈ B, ‖m x β‖ ≤ M x)
    (hm_cont : ∀ᵐ x ∂(P.map (X 0)), ContinuousOn (m x) B)
    {β₀ : EuclideanSpace ℝ (Fin k)} (hβ₀ : β₀ ∈ B)
    (hzero : (∫ ω, m (X 0 ω) β₀ ∂P) = 0)
    (huniq : ∀ β ∈ B, (∫ ω, m (X 0 ω) β ∂P) = 0 → β = β₀)
    {β_hat : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (_hβ_meas : ∀ n, Measurable (β_hat n))
    (hβ_mem : ∀ n ω, β_hat n ω ∈ B)
    (hnear : TendstoInMeasure P
      (fun (n : ℕ) ω => ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, m (X i ω) (β_hat n ω)‖)
      atTop (fun _ => (0 : ℝ))) :
    TendstoInMeasure P β_hat atTop (fun _ => β₀) :=
  theorem_11_3_ae hindep hident hB hB_ne hm_meas hM_int
    (ae_of_all _ hm_bound) hm_cont hβ₀ hzero huniq hβ_mem hnear

/-- PSE Theorem 11.3.
Consistency of a minimum-norm estimator: if `β̂_n ∈ B` does at least as well as `β₀`,
`‖m̄_n(β̂_n)‖ ≤ ‖m̄_n(β₀)‖` (for instance `β̂_n ∈ argmin_{β ∈ B} ‖m̄_n(β)‖`), then
`‖m̄_n(β̂_n)‖ →_p 0` by the WLLN and hence `β̂_n →_p β₀` under the hypotheses of
`theorem_11_3_ae`. -/
theorem theorem_11_3_ae_of_le_at_root
    {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace α] {k : ℕ}
    {X : ℕ → Ω → α} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {B : Set (EuclideanSpace ℝ (Fin k))} (hB : IsCompact B) (hB_ne : B.Nonempty)
    {m : α → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (hm_meas : ∀ β ∈ B, Measurable (fun x => m x β))
    {M : α → ℝ} (hM_int : Integrable (fun ω => M (X 0 ω)) P)
    (hm_bound : ∀ᵐ x ∂(P.map (X 0)), ∀ β ∈ B, ‖m x β‖ ≤ M x)
    (hm_cont : ∀ᵐ x ∂(P.map (X 0)), ContinuousOn (m x) B)
    {β₀ : EuclideanSpace ℝ (Fin k)} (hβ₀ : β₀ ∈ B)
    (hzero : (∫ ω, m (X 0 ω) β₀ ∂P) = 0)
    (huniq : ∀ β ∈ B, (∫ ω, m (X 0 ω) β ∂P) = 0 → β = β₀)
    {β_hat : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (hβ_mem : ∀ n ω, β_hat n ω ∈ B)
    (hmin : ∀ (n : ℕ) ω, ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, m (X i ω) (β_hat n ω)‖ ≤
      ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, m (X i ω) β₀‖) :
    TendstoInMeasure P β_hat atTop (fun _ => β₀) := by
  have hX0_aem : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
  have hbd_all := ae_forall_iid_of_ae_map hident hm_bound
  have hint : Integrable (fun ω => m (X 0 ω) β₀) P :=
    hM_int.mono' (((hm_meas β₀ hβ₀).comp_aemeasurable hX0_aem).aestronglyMeasurable)
      ((ae_all_iff.mp hbd_all 0).mono fun ω hω => hω β₀ hβ₀)
  let Z : ℕ → Ω → EuclideanSpace ℝ (Fin k) := fun i ω => m (X i ω) β₀
  have hZ_indep : iIndepFun Z P :=
    hindep.comp (fun _ x => m x β₀) (fun _ => hm_meas β₀ hβ₀)
  have hZ_ident : ∀ i, IdentDistrib (Z i) (Z 0) P P := fun i => (hident i).comp (hm_meas β₀ hβ₀)
  have hwlln := Hansen_PSE.Ch07.theorem_7_6 hZ_indep hZ_ident hint
  have hmean : P[Z 0] = 0 := hzero
  rw [hmean] at hwlln
  refine theorem_11_3_ae hindep hident hB hB_ne hm_meas hM_int hm_bound hm_cont hβ₀ hzero huniq
    hβ_mem ?_
  rw [tendstoInMeasure_iff_norm] at hwlln ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hwlln ε hε)
    (fun _ => zero_le) fun n => ?_
  refine measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq, sub_zero, norm_norm] at hω ⊢
  exact hω.trans (hmin n ω)

/-- PSE Theorem 11.4.
Expected-Jacobian bridge (`Q = E[(Dm(X_0, β₀))ᵀ] = (Dm₀(β₀))ᵀ = Jᵀ`): when `β ↦ m x β` is
Lipschitz on an open ball `Metric.ball β₀ r` with integrable modulus `L` and almost surely
Fréchet-differentiable at `β₀` with derivative `m' x`, `m₀(β) = ∫ m(X_0, β) dP` has Fréchet
derivative `J = ∫ m'(X_0) dP` at `β₀`, so Hansen's `Q := ∫ (clmToMatrix (m' (X_0 ω)))ᵀ dP`
equals `(clmToMatrix J)ᵀ`. -/
theorem theorem_11_4_expected_jacobian
    {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace α] {k : ℕ}
    {X₀ : Ω → α} (hX₀ : AEMeasurable X₀ P)
    {m : α → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    {β₀ : EuclideanSpace ℝ (Fin k)} {r : ℝ} (hr : 0 < r)
    (hm_meas : ∀ β ∈ Metric.ball β₀ r, Measurable (fun x => m x β))
    (hm₀_int : Integrable (fun ω => m (X₀ ω) β₀) P)
    {L : α → ℝ} (hL_int : Integrable (fun ω => L (X₀ ω)) P)
    (hLip : ∀ x, ∀ β₁ ∈ Metric.ball β₀ r, ∀ β₂ ∈ Metric.ball β₀ r,
      ‖m x β₁ - m x β₂‖ ≤ L x * ‖β₁ - β₂‖)
    {m' : α → EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)}
    (hm'_aem : AEStronglyMeasurable (fun ω => m' (X₀ ω)) P)
    (hm_diff : ∀ᵐ ω ∂P, HasFDerivAt (fun β => m (X₀ ω) β) (m' (X₀ ω)) β₀) :
    Integrable (fun ω => m' (X₀ ω)) P ∧
      HasFDerivAt (fun β => ∫ ω, m (X₀ ω) β ∂P) (∫ ω, m' (X₀ ω) ∂P) β₀ ∧
      ∀ a b : Fin k,
        (∫ ω, (clmToMatrix (m' (X₀ ω)))ᵀ a b ∂P) = (clmToMatrix (∫ ω, m' (X₀ ω) ∂P))ᵀ a b := by
  have hs_nhds : Metric.ball β₀ r ∈ 𝓝 β₀ := Metric.ball_mem_nhds β₀ hr
  have hF_meas : ∀ᶠ β in 𝓝 β₀, AEStronglyMeasurable (fun ω => m (X₀ ω) β) P := by
    filter_upwards [hs_nhds] with β hβ
    exact ((hm_meas β hβ).comp_aemeasurable hX₀).aestronglyMeasurable
  have h_lip_ae : ∀ᵐ ω ∂P,
      LipschitzOnWith (Real.nnabs (L (X₀ ω))) (fun β => m (X₀ ω) β) (Metric.ball β₀ r) := by
    refine ae_of_all P fun ω => LipschitzOnWith.of_dist_le_mul fun β₁ h₁ β₂ h₂ => ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_nnabs]
    calc ‖m (X₀ ω) β₁ - m (X₀ ω) β₂‖
        ≤ L (X₀ ω) * ‖β₁ - β₂‖ := hLip (X₀ ω) β₁ h₁ β₂ h₂
      _ ≤ |L (X₀ ω)| * ‖β₁ - β₂‖ :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
  obtain ⟨hint_m', hderiv⟩ := hasFDerivAt_integral_of_dominated_loc_of_lip hs_nhds hF_meas
    hm₀_int hm'_aem h_lip_ae hL_int hm_diff
  refine ⟨hint_m', hderiv, fun a b => ?_⟩
  simp only [Matrix.transpose_apply]
  -- `L ↦ clmToMatrix L b a` is a continuous linear map on `(ℝ^k →L[ℝ] ℝ^k)`:
  let eval_ba : (EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj b : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin k)) (EuclideanSpace.single a 1))
  have heval_eq : ∀ T : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k),
      clmToMatrix T b a = eval_ba T := by
    intro T
    rw [clmToMatrix_apply]
    rfl
  simp_rw [heval_eq]
  exact eval_ba.integral_comp_comm hint_m'

/-- PSE Theorem 11.4.
Asymptotic normality of nonlinear moment-equation estimators (Z-estimators, vdV Theorem 5.21):
under the hypotheses of Theorem 11.3, `MemLp (m(·, β₀) ∘ X_0) 2 P`, stochastic Lipschitz
continuity `‖m x β₁ - m x β₂‖ ≤ L x * ‖β₁ - β₂‖` on `Metric.ball β₀ r ⊆ B` with `MemLp (L ∘ X_0) 2 P`,
Fréchet differentiability of `m₀(β) = ∫ m(X_0, β) dP` at `β₀` with invertible Jacobian `J`
(`Q = (clmToMatrix J)ᵀ`), and `√n • m̄_n(β̂_n) →_p 0`, we have
`√n • (β̂_n - β₀) ⇝ N(0, J⁻¹ Ω J⁻ᵀ) = N(0, (Q⁻¹)ᵀ Ω Q⁻¹)`. -/
theorem theorem_11_4
    {Ω Ω' : Type*} {α : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {k : ℕ} {X : ℕ → Ω → α}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {B : Set (EuclideanSpace ℝ (Fin k))} (hB : IsCompact B)
    {m : α → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (hm_joint : Measurable (fun p : α × B => m p.1 p.2.1))
    {M : α → ℝ} (hM_int : Integrable (fun ω => M (X 0 ω)) P)
    (hm_bound : ∀ x, ∀ β ∈ B, ‖m x β‖ ≤ M x)
    (hm_cont : ∀ᵐ x ∂(P.map (X 0)), ContinuousOn (m x) B)
    {β₀ : EuclideanSpace ℝ (Fin k)}
    (hzero : (∫ ω, m (X 0 ω) β₀ ∂P) = 0)
    (huniq : ∀ β ∈ B, (∫ ω, m (X 0 ω) β ∂P) = 0 → β = β₀)
    (hm_L2 : MemLp (fun ω => m (X 0 ω) β₀) 2 P)
    {r : ℝ} (hr : 0 < r) (hball_sub : Metric.ball β₀ r ⊆ B)
    {L : α → ℝ} (hL_meas : Measurable L) (hL_L2 : MemLp (fun ω => L (X 0 ω)) 2 P)
    (hLip : ∀ x, ∀ β₁ ∈ Metric.ball β₀ r, ∀ β₂ ∈ Metric.ball β₀ r,
      ‖m x β₁ - m x β₂‖ ≤ L x * ‖β₁ - β₂‖)
    {J : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)}
    (hm₀_deriv : HasFDerivAt (fun β => ∫ ω, m (X 0 ω) β ∂P)
      (J : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) β₀)
    {β_hat : ∀ n, (Fin n → α) → EuclideanSpace ℝ (Fin k)}
    (hβ_meas : ∀ n, Measurable (β_hat n))
    (hβ_mem : ∀ n (xs : Fin n → α), β_hat n xs ∈ B)
    (h_root : TendstoInMeasure P
      (fun (n : ℕ) ω =>
        Real.sqrt (n : ℝ) •
          ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
            m (X i ω) (β_hat n (fun j : Fin n => X j.val ω))))
      atTop (fun _ => (0 : EuclideanSpace ℝ (Fin k))))
    {Y : Ω' → EuclideanSpace ℝ (Fin k)}
    (hY : HasLaw Y (multivariateGaussian 0
      ((clmToMatrix (J : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)))⁻¹ *
        covMatrix (fun ω => m (X 0 ω) β₀) P *
        ((clmToMatrix (J : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)))⁻¹)ᵀ)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω =>
        Real.sqrt (n : ℝ) • (β_hat n (fun j : Fin n => X j.val ω) - β₀))
      atTop Y (fun _ => P) P' := by
  classical
  have hβ₀_B : β₀ ∈ B := hball_sub (Metric.mem_ball_self hr)
  have hB_ne : B.Nonempty := ⟨β₀, hβ₀_B⟩
  have hm_meas : ∀ β ∈ B, Measurable (fun x => m x β) := fun β hβ =>
    hm_joint.comp (measurable_id.prodMk (measurable_const : Measurable fun _ : α => (⟨β, hβ⟩ : B)))
  -- Canonical measurable modifications `X'` and canonical sequence space `Ξ₀ := ℕ → α : Type`:
  let X' : ℕ → Ω → α := fun i => (hident i).aemeasurable_fst.mk (X i)
  have hX'_meas : ∀ i, Measurable (X' i) := fun i => (hident i).aemeasurable_fst.measurable_mk
  have hX'_ae : ∀ i, X i =ᵐ[P] X' i := fun i => (hident i).aemeasurable_fst.ae_eq_mk
  have hX'_all_ae : ∀ᵐ ω ∂P, ∀ i : ℕ, X i ω = X' i ω := ae_all_iff.mpr hX'_ae
  let Φ : Ω → (ℕ → α) := fun ω i => X' i ω
  have hΦ_meas : Measurable Φ := measurable_pi_iff.mpr hX'_meas
  let μ₀ : Measure (ℕ → α) := P.map Φ
  have : IsProbabilityMeasure μ₀ := isProbabilityMeasure_map_of_aemeasurable hΦ_meas.aemeasurable
  let X₀ : ℕ → (ℕ → α) → α := fun i y => y i
  have hX₀_meas : ∀ i, Measurable (X₀ i) := measurable_pi_apply
  let P_X : Measure α := P.map (X 0)
  have : IsProbabilityMeasure P_X :=
    isProbabilityMeasure_map_of_aemeasurable (hident 0).aemeasurable_fst
  have hX₀_map : ∀ i, μ₀.map (X₀ i) = P_X := by
    intro i
    change (P.map Φ).map (X₀ i) = P.map (X 0)
    rw [Measure.map_map (hX₀_meas i) hΦ_meas]
    have hcomp : X₀ i ∘ Φ = X' i := rfl
    rw [hcomp, ← Measure.map_congr (hX'_ae i), (hident i).map_eq]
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
      congr 1
      ext ω
      simp [X₀, Φ]
    have h2 : ∀ i ∈ s, μ₀ (X₀ i ⁻¹' sets i) = P (X' i ⁻¹' sets i) := by
      intro i hi
      dsimp only [μ₀]
      rw [Measure.map_apply hΦ_meas ((hsets i hi).preimage (hX₀_meas i))]
      rfl
    rw [h1, Finset.prod_congr rfl h2]
    exact (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hX'_indep) s hsets
  -- Derive `‖m̄_n(β̂_n)‖ →_p 0` from `h_root`, then apply `theorem_11_3_ae` for consistency:
  have hnear_P : TendstoInMeasure P
      (fun (n : ℕ) ω =>
        ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
          m (X i ω) (β_hat n (fun j : Fin n => X j.val ω))‖)
      atTop (fun _ => (0 : ℝ)) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hroot_tail := (tendstoInMeasure_iff_norm.mp h_root) ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hroot_tail
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine measure_mono fun ω hω => ?_
    simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at hω ⊢
    let v := (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, m (X i ω) (β_hat n (fun j : Fin n => X j.val ω))
    have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
    have hns : ‖Real.sqrt (n : ℝ) • v‖ = Real.sqrt (n : ℝ) * ‖v‖ := by
      rw [norm_smul (Real.sqrt (n : ℝ)) v, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc ε ≤ |‖v‖| := hω
      _ = 1 * ‖v‖ := by rw [abs_of_nonneg (norm_nonneg v), one_mul]
      _ ≤ Real.sqrt (n : ℝ) * ‖v‖ := mul_le_mul_of_nonneg_right h1_le_sqrt (norm_nonneg v)
      _ = ‖Real.sqrt (n : ℝ) • v‖ := hns.symm
  have hβ_consist_P : TendstoInMeasure P
      (fun (n : ℕ) ω => β_hat n (fun j : Fin n => X j.val ω)) atTop (fun _ => β₀) :=
    theorem_11_3_ae hindep hident hB hB_ne hm_meas hM_int (ae_of_all _ hm_bound) hm_cont
      hβ₀_B hzero huniq (fun n ω => hβ_mem n _) hnear_P
  -- Transfer consistency and `h_root` from `P` to `μ₀`:
  have htup_meas : ∀ n : ℕ, Measurable (fun y : ℕ → α => fun j : Fin n => X₀ j.val y) :=
    fun n => measurable_pi_iff.mpr fun j : Fin n => hX₀_meas j.val
  have hθhat_μ₀_meas : ∀ n : ℕ, Measurable
      (fun y : ℕ → α => β_hat n (fun j : Fin n => X₀ j.val y)) :=
    fun n => (hβ_meas n).comp (htup_meas n)
  have h_consist_μ₀ : ∀ ε : ℝ, 0 < ε → Tendsto
      (fun n => μ₀ {y | ε < ‖β_hat n (fun j : Fin n => X₀ j.val y) - β₀‖}) atTop (𝓝 0) := by
    intro ε hε
    have htail_P := (tendstoInMeasure_iff_norm.mp hβ_consist_P) ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htail_P
      (fun _ => zero_le) fun n => ?_
    have hmeas_set : MeasurableSet {y : ℕ → α | ε < ‖β_hat n (fun j : Fin n => X₀ j.val y) - β₀‖} :=
      measurableSet_lt measurable_const ((hθhat_μ₀_meas n).sub_const β₀).norm
    rw [Measure.map_apply hΦ_meas hmeas_set]
    refine measure_mono_ae ?_
    filter_upwards [hX'_all_ae] with ω hω hmem
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Φ, X₀] at hmem ⊢
    have hfun : (fun j : Fin n => X' j.val ω) = fun j : Fin n => X j.val ω :=
      funext fun j => (hω j.val).symm
    rw [hfun] at hmem
    exact hmem.le
  -- Define `ψ_B` for `zEstimator_asymptotic_normality`:
  let ψ_B : EuclideanSpace ℝ (Fin k) → Fin k → (α → ℝ) :=
    fun θ j x => if θ ∈ B then m x θ j else 0
  have hψ_meas : ∀ (θ : EuclideanSpace ℝ (Fin k)) (j : Fin k), Measurable (ψ_B θ j) := by
    intro θ j
    by_cases hθ : θ ∈ B
    · have hfn : ψ_B θ j = fun x => m x θ j := by ext x; simp [ψ_B, hθ]
      rw [hfn]
      exact (PiLp.continuous_apply 2 (fun _ : Fin k => ℝ) j).measurable.comp (hm_meas θ hθ)
    · have hfn : ψ_B θ j = fun _ => 0 := by ext x; simp [ψ_B, hθ]
      rw [hfn]
      exact measurable_const
  have hψ_joint : ∀ (n : ℕ) (h : Fin k), Measurable
      (fun p : (ℕ → α) × α => ψ_B (β_hat n (fun i : Fin n => X₀ i.val p.1)) h p.2) := by
    intro n h
    have hsub_meas : Measurable (fun y : ℕ → α =>
        (⟨β_hat n (fun i : Fin n => X₀ i.val y), hβ_mem n _⟩ : B)) :=
      (hθhat_μ₀_meas n).subtype_mk
    have hfn : (fun p : (ℕ → α) × α => ψ_B (β_hat n (fun i : Fin n => X₀ i.val p.1)) h p.2) =
        ((fun v : EuclideanSpace ℝ (Fin k) => v h) ∘ fun q : α × B => m q.1 q.2.1) ∘
          fun p : (ℕ → α) × α => (p.2, ⟨β_hat n (fun i : Fin n => X₀ i.val p.1), hβ_mem n _⟩) := by
      ext p
      simp [ψ_B, hβ_mem n _]
    rw [hfn]
    exact ((PiLp.continuous_apply 2 (fun _ : Fin k => ℝ) h).measurable.comp hm_joint).comp
      (measurable_snd.prodMk (hsub_meas.comp measurable_fst))
  -- Nonnegative `L²(P_X)` Lipschitz modulus `L_pos x := max (L x) 0`:
  let L_pos : α → ℝ := fun x => max (L x) 0
  have hLpos_meas : Measurable L_pos := hL_meas.max measurable_const
  have hLpos_L2 : MemLp L_pos 2 P_X := by
    have hL_PX : MemLp L 2 P_X := by
      rwa [memLp_map_measure_iff hL_meas.aestronglyMeasurable (hident 0).aemeasurable_fst]
    exact hL_PX.sup (memLp_const 0)
  have hLip_ψ : ∀ θ₁ : EuclideanSpace ℝ (Fin k), ‖θ₁ - β₀‖ < r →
      ∀ θ₂ : EuclideanSpace ℝ (Fin k), ‖θ₂ - β₀‖ < r →
      ∀ (j : Fin k) (x : α), |ψ_B θ₁ j x - ψ_B θ₂ j x| ≤ L_pos x * ‖θ₁ - θ₂‖ := by
    intro θ₁ h₁ θ₂ h₂ j x
    have hb₁ : θ₁ ∈ Metric.ball β₀ r := by rwa [Metric.mem_ball, dist_eq_norm]
    have hb₂ : θ₂ ∈ Metric.ball β₀ r := by rwa [Metric.mem_ball, dist_eq_norm]
    have hB₁ : θ₁ ∈ B := hball_sub hb₁
    have hB₂ : θ₂ ∈ B := hball_sub hb₂
    simp only [ψ_B, L_pos, hB₁, hB₂, ↓reduceIte]
    calc |m x θ₁ j - m x θ₂ j|
        = ‖(m x θ₁ - m x θ₂) j‖ := by simp [Real.norm_eq_abs]
      _ ≤ ‖m x θ₁ - m x θ₂‖ := PiLp.norm_apply_le (m x θ₁ - m x θ₂) j
      _ ≤ L x * ‖θ₁ - θ₂‖ := hLip x θ₁ hb₁ θ₂ hb₂
      _ ≤ max (L x) 0 * ‖θ₁ - θ₂‖ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  -- Population moment identity `∫ x, m x θ ∂P_X = ∫ ω, m (X 0 ω) θ ∂P` for `θ ∈ B`:
  have hint_PX_eq : ∀ θ ∈ B, ∀ h : Fin k,
      (∫ x, ψ_B θ h x ∂P_X) = (∫ ω, m (X 0 ω) θ ∂P) h := by
    intro θ hθ h
    have hfn : ψ_B θ h = fun x => m x θ h := by ext x; simp [ψ_B, hθ]
    rw [hfn]
    have hm_int_θ : Integrable (fun ω => m (X 0 ω) θ) P := by
      refine hM_int.mono' (((hm_meas θ hθ).comp_aemeasurable
        (hident 0).aemeasurable_fst).aestronglyMeasurable) (ae_of_all P fun ω => hm_bound _ θ hθ)
    let proj_h : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ := EuclideanSpace.proj h
    have hproj : (∫ ω, m (X 0 ω) θ h ∂P) = (∫ ω, m (X 0 ω) θ ∂P) h :=
      proj_h.integral_comp_comm hm_int_θ
    have hmap : (∫ x, m x θ h ∂P_X) = ∫ ω, m (X 0 ω) θ h ∂P :=
      integral_map (hident 0).aemeasurable_fst
        ((PiLp.continuous_apply 2 (fun _ : Fin k => ℝ) h).measurable.comp (hm_meas θ hθ)).aestronglyMeasurable
    exact hmap.trans hproj
  have hPθ₀_zero : ∀ h : Fin k, ∫ x, ψ_B β₀ h x ∂P_X = 0 := by
    intro h
    rw [hint_PX_eq β₀ hβ₀_B h, hzero]
    simp
  -- Matrix `V := clmToMatrix J` is nonsingular:
  set V : Matrix (Fin k) (Fin k) ℝ :=
    clmToMatrix (J : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k))
  have hV_unit : IsUnit V.det := Matrix.isUnit_det_of_left_inverse (clmToMatrix_mul_symm J).2
  -- Fréchet differentiability in `AsymptoticStatistics.EmpiricalProcess` form:
  have hfrechet : ∀ ε > 0, ∃ δ > 0, ∀ θ : EuclideanSpace ℝ (Fin k),
      0 < ‖θ - β₀‖ → ‖θ - β₀‖ < δ →
      (⨆ h : Fin k, ENNReal.ofReal
          |∫ x, ψ_B θ h x ∂P_X - ∫ x, ψ_B β₀ h x ∂P_X -
            AsymptoticStatistics.EmpiricalProcess.Vlin V (θ - β₀) h|)
        ≤ ENNReal.ofReal (ε * ‖θ - β₀‖) := by
    intro ε hε
    have ho := hm₀_deriv.isLittleO.bound hε
    obtain ⟨δ₁, hδ₁_pos, hδ₁_bd⟩ := Metric.eventually_nhds_iff_ball.mp ho
    refine ⟨min δ₁ r, lt_min hδ₁_pos hr, fun θ _hpos hlt => ?_⟩
    have hlt_δ₁ : dist θ β₀ < δ₁ := by
      rw [dist_eq_norm]; exact hlt.trans_le (min_le_left _ _)
    have hlt_r : dist θ β₀ < r := by
      rw [dist_eq_norm]; exact hlt.trans_le (min_le_right _ _)
    have hθ_B : θ ∈ B := hball_sub (Metric.mem_ball.mpr hlt_r)
    have hnorm_bd := hδ₁_bd θ (Metric.mem_ball.mpr hlt_δ₁)
    refine iSup_le fun h => ENNReal.ofReal_le_ofReal ?_
    rw [hint_PX_eq θ hθ_B h, hint_PX_eq β₀ hβ₀_B h]
    have hVlin_eq : AsymptoticStatistics.EmpiricalProcess.Vlin V (θ - β₀) h = (J (θ - β₀)) h := by
      dsimp [AsymptoticStatistics.EmpiricalProcess.Vlin, V]
      have hmat : clmToMatrix (J : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) *ᵥ
          (θ - β₀).ofLp = (J (θ - β₀)).ofLp := by
        rw [← ProbabilityTheory.ofLp_matrixToEuclideanCLMRect, matrixToEuclideanCLMRect_clmToMatrix]
        rfl
      exact congrFun hmat h
    rw [hVlin_eq]
    set diff_vec := (∫ ω, m (X 0 ω) θ ∂P) - (∫ ω, m (X 0 ω) β₀ ∂P) - J (θ - β₀)
    calc |diff_vec h|
        = ‖diff_vec h‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖diff_vec‖ := PiLp.norm_apply_le diff_vec h
      _ ≤ ε * ‖θ - β₀‖ := hnorm_bd
  -- `MemLp (psiVec ψ_B β₀) 2 P_X`:
  have hψ_L2 : MemLp (AsymptoticStatistics.EmpiricalProcess.psiVec ψ_B β₀) 2 P_X := by
    have hfn : AsymptoticStatistics.EmpiricalProcess.psiVec ψ_B β₀ = fun x => m x β₀ := by
      ext x j
      simp [AsymptoticStatistics.EmpiricalProcess.psiVec, ψ_B, hβ₀_B]
    rw [hfn]
    rwa [memLp_map_measure_iff (hm_meas β₀ hβ₀_B).aestronglyMeasurable (hident 0).aemeasurable_fst]
  -- `h_est_eq`: `TendstoZeroInOuterProbSup μ₀` from `h_root`:
  have h_est_eq : AsymptoticStatistics.EmpiricalProcess.TendstoZeroInOuterProbSup μ₀
      (fun n y h =>
        Real.sqrt n * AsymptoticStatistics.EmpiricalProcess.empiricalAvg
          (ψ_B (β_hat n (fun i : Fin n => X₀ i.val y)) h) n (fun i : Fin n => X₀ i.val y)) := by
    intro ε hε
    have hroot_tail := (tendstoInMeasure_iff_norm.mp h_root) ε hε
    let r_vec : ℕ → (ℕ → α) → EuclideanSpace ℝ (Fin k) := fun n y =>
      Real.sqrt (n : ℝ) •
        ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
          m (X₀ i y) (β_hat n (fun j : Fin n => X₀ j.val y)))
    let E_meas : ℕ → Set (ℕ → α) := fun n => {y | ε ≤ ‖r_vec n y‖}
    have hE_meas : ∀ n, MeasurableSet (E_meas n) := by
      intro n
      have hsub : Measurable (fun y : ℕ → α =>
          (⟨β_hat n (fun j : Fin n => X₀ j.val y), hβ_mem n _⟩ : B)) :=
        (hθhat_μ₀_meas n).subtype_mk
      have hsum_m : Measurable (fun y : ℕ → α =>
          ∑ i ∈ Finset.range n, m (X₀ i y) (β_hat n (fun j : Fin n => X₀ j.val y))) :=
        Finset.measurable_sum _ fun i _ => hm_joint.comp ((hX₀_meas i).prodMk hsub)
      have hr_m : Measurable (r_vec n) :=
        (continuous_const_smul (Real.sqrt (n : ℝ))).measurable.comp
          ((continuous_const_smul (n : ℝ)⁻¹).measurable.comp hsum_m)
      exact measurableSet_le measurable_const hr_m.norm
    have hE_tendsto : Tendsto (fun n => μ₀ (E_meas n)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hroot_tail
        (fun _ => zero_le) fun n => ?_
      dsimp only [μ₀]
      rw [Measure.map_apply hΦ_meas (hE_meas n)]
      refine measure_mono_ae ?_
      filter_upwards [hX'_all_ae] with ω hω hmem
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, E_meas, r_vec, Φ, X₀, sub_zero] at hmem ⊢
      have hfun_tup : (fun j : Fin n => X' j.val ω) = fun j : Fin n => X j.val ω :=
        funext fun j => (hω j.val).symm
      have hsum_eq : (∑ i ∈ Finset.range n, m (X' i ω) (β_hat n (fun j : Fin n => X' j.val ω))) =
          ∑ i ∈ Finset.range n, m (X i ω) (β_hat n (fun j : Fin n => X j.val ω)) := by
        rw [hfun_tup]
        exact Finset.sum_congr rfl fun i _ => by rw [hω i]
      rwa [hsum_eq] at hmem
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hE_tendsto
      (fun _ => zero_le) fun n => ?_
    refine (AsymptoticStatistics.EmpiricalProcess.outerMeasureStar_mono μ₀ ?_).trans
      (le_of_eq (MeasureTheory.outerMeasureStar_eq_measure (hE_meas n)))
    intro y hy
    obtain ⟨h, hh⟩ := hy
    simp only [Set.mem_ofPred_eq, E_meas, r_vec]
    have hcoord_eq :
        Real.sqrt (n : ℝ) * AsymptoticStatistics.EmpiricalProcess.empiricalAvg
          (ψ_B (β_hat n (fun i : Fin n => X₀ i.val y)) h) n (fun i : Fin n => X₀ i.val y) =
        (r_vec n y) h := by
      simp only [AsymptoticStatistics.EmpiricalProcess.empiricalAvg, ψ_B,
        hβ_mem n _, ↓reduceIte, r_vec, PiLp.smul_apply, smul_eq_mul]
      rw [Fin.sum_univ_eq_sum_range
        (fun i => m (X₀ i y) (β_hat n (fun j : Fin n => X₀ j.val y)) h) n]
      simp [Finset.sum_apply]
    dsimp only at hh
    rw [hcoord_eq] at hh
    calc ε ≤ |(r_vec n y) h| := hh.le
      _ ≤ ‖r_vec n y‖ := (Real.norm_eq_abs _).symm ▸ PiLp.norm_apply_le _ h
  -- Invoke `StatLean`'s `zEstimator_asymptotic_normality`:
  have hwc := AsymptoticStatistics.EmpiricalProcess.zEstimator_asymptotic_normality
    P_X ψ_B β₀ V hV_unit r hr L_pos hLpos_L2 hLpos_meas hLip_ψ hψ_meas hPθ₀_zero
    hfrechet hψ_L2 β_hat μ₀ X₀ hX₀_meas hX₀_indep hX₀_id (hX₀_map 0) hθhat_μ₀_meas
    hψ_joint h_consist_μ₀ h_est_eq
  -- Identify `psiCov P_X ψ_B β₀` with `covMatrix (fun ω => m (X 0 ω) β₀) P`:
  have hcov_eq : AsymptoticStatistics.EmpiricalProcess.psiCov P_X ψ_B β₀ =
      covMatrix (fun ω => m (X 0 ω) β₀) P := by
    ext a b
    dsimp [AsymptoticStatistics.EmpiricalProcess.psiCov, covMatrix]
    have hfn_a : ψ_B β₀ a = fun x => m x β₀ a := by ext x; simp [ψ_B, hβ₀_B]
    have hfn_b : ψ_B β₀ b = fun x => m x β₀ b := by ext x; simp [ψ_B, hβ₀_B]
    rw [hfn_a, hfn_b]
    have hma_L2 : MemLp (fun ω => m (X 0 ω) β₀ a) 2 P := hm_L2.eval_piLp a
    have hmb_L2 : MemLp (fun ω => m (X 0 ω) β₀ b) 2 P := hm_L2.eval_piLp b
    have hma_zero : P[fun ω => m (X 0 ω) β₀ a] = 0 := by
      let proj_a : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ := EuclideanSpace.proj a
      have hcomm : (∫ ω, m (X 0 ω) β₀ a ∂P) = (∫ ω, m (X 0 ω) β₀ ∂P) a :=
        proj_a.integral_comp_comm (hm_L2.integrable one_le_two)
      rw [hcomm, hzero]
      simp
    have hcov_ab := covariance_eq_sub hma_L2 hmb_L2
    rw [hma_zero, zero_mul, sub_zero] at hcov_ab
    have hmap_ab := integral_map (hident 0).aemeasurable_fst
      (((PiLp.continuous_apply 2 _ a).measurable.comp (hm_meas β₀ hβ₀_B)).mul
        ((PiLp.continuous_apply 2 _ b).measurable.comp (hm_meas β₀ hβ₀_B))).aestronglyMeasurable
    exact hmap_ab.trans hcov_ab.symm
  -- Identify the pushforward measures of `μ₀` and `P`:
  have hmap_seq : ∀ n : ℕ,
      μ₀.map (fun y => Real.sqrt (n : ℝ) • (β_hat n (fun i : Fin n => X₀ i.val y) - β₀)) =
      P.map (fun ω => Real.sqrt (n : ℝ) • (β_hat n (fun i : Fin n => X i.val ω) - β₀)) := by
    intro n
    change (P.map Φ).map _ = _
    have hfn_m : Measurable
        (fun y : ℕ → α => Real.sqrt (n : ℝ) • (β_hat n (fun i : Fin n => X₀ i.val y) - β₀)) :=
      (continuous_const_smul (Real.sqrt (n : ℝ))).measurable.comp
        ((hθhat_μ₀_meas n).sub_const β₀)
    rw [Measure.map_map hfn_m hΦ_meas]
    refine Measure.map_congr ?_
    filter_upwards [hX'_all_ae] with ω hω
    dsimp [Φ, X₀]
    have htup : (fun i : Fin n => X' i.val ω) = fun i : Fin n => X i.val ω :=
      funext fun i => (hω i.val).symm
    rw [htup]
  have hsrc_aem : ∀ n : ℕ, AEMeasurable
      (fun ω => Real.sqrt (n : ℝ) • (β_hat n (fun i : Fin n => X i.val ω) - β₀)) P := by
    intro n
    have htup_aem : AEMeasurable (fun ω => fun i : Fin n => X i.val ω) P := by
      refine ⟨fun ω i => X' i.val ω,
        measurable_pi_iff.mpr fun i : Fin n => hX'_meas i.val, ?_⟩
      filter_upwards [hX'_all_ae] with ω hω
      exact funext fun i => hω i.val
    exact (continuous_const_smul (Real.sqrt (n : ℝ))).measurable.comp_aemeasurable
      (((hβ_meas n).comp_aemeasurable htup_aem).sub_const β₀)
  rw [hcov_eq, ← hY.map_eq] at hwc
  have hwc_P : AsymptoticStatistics.WeakConverges
      (fun n => P.map (fun ω => Real.sqrt (n : ℝ) • (β_hat n (fun i : Fin n => X i.val ω) - β₀)))
      (P'.map Y) := by
    intro f
    simpa only [hmap_seq] using hwc f
  exact (tendstoInDistribution_iff_weakConverges hsrc_aem hY.aemeasurable).mpr hwc_P

end Hansen_PSE.Ch11
