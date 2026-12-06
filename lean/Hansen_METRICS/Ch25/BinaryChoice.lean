import Hansen_METRICS.Ch22.MEstimators
import Hansen_PSE.Ch05.UnivariateNormalAndMills
import Hansen_PSE.Common.UniformLLN
import StatLean.AsymptoticStatistics.ForMathlib.MeanVarConvergence
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Probability.CondVar
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.MeasureTheory.Integral.Prod

/-! # ECON Chapter 25: Binary Choice -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped ProbabilityTheory ENNReal NNReal InnerProductSpace Topology BigOperators Matrix

noncomputable section

namespace Hansen_METRICS.Ch25

open Hansen_PSE.Ch05

/-- ECON Result (25.5 global concavity of probit and logit log-likelihoods).
The two links share the binary-response likelihood notation. -/
inductive Link
  | logit
  | probit

/-- ECON Result (25.5 global concavity of probit and logit log-likelihoods).
The logistic or standard-normal distribution function. -/
def Link.value : Link → ℝ → ℝ
  | .logit => Real.sigmoid
  | .probit => stdNormalCDF

/-- ECON Result (25.5 global concavity of probit and logit log-likelihoods).
The derivative of the log link. -/
def Link.score : Link → ℝ → ℝ
  | .logit => fun t => 1 - Real.sigmoid t
  | .probit => invMills

/-- ECON Result (25.5 global concavity of probit and logit log-likelihoods).
The negative second derivative of the log link. -/
def Link.curvature : Link → ℝ → ℝ
  | .logit => fun t => Real.sigmoid t * (1 - Real.sigmoid t)
  | .probit => fun t => invMills t * (t + invMills t)

private lemma Link.value_pos (L : Link) (t : ℝ) : 0 < L.value t :=
  match L with
  | .logit => Real.sigmoid_pos t
  | .probit => stdNormalCDF_pos t

private lemma Link.value_lt_one (L : Link) (t : ℝ) : L.value t < 1 :=
  match L with
  | .logit => Real.sigmoid_lt_one t
  | .probit => stdNormalCDF_lt_one t

private lemma Link.hasDerivAt_log (L : Link) (t : ℝ) :
    HasDerivAt (fun a => Real.log (L.value a)) (L.score t) t := by
  cases L with
  | logit =>
    have h := (Real.hasDerivAt_sigmoid t).log (Real.sigmoid_pos t).ne'
    refine h.congr_deriv ?_
    change Real.sigmoid t * (1 - Real.sigmoid t) / Real.sigmoid t = 1 - Real.sigmoid t
    field_simp [(Real.sigmoid_pos t).ne']
  | probit => exact (hasDerivAt_stdNormalCDF t).log (stdNormalCDF_pos t).ne'

private lemma Link.hasDerivAt_score (L : Link) (t : ℝ) :
    HasDerivAt L.score (-L.curvature t) t := by
  cases L with
  | logit => exact (Real.hasDerivAt_sigmoid t).const_sub _
  | probit =>
    change HasDerivAt invMills (-(invMills t * (t + invMills t))) t
    simpa only [neg_mul] using hasDerivAt_invMills t

private lemma Link.curvature_pos (L : Link) (t : ℝ) : 0 < L.curvature t := by
  cases L with
  | logit => exact mul_pos (Real.sigmoid_pos t) (sub_pos.mpr (Real.sigmoid_lt_one t))
  | probit =>
    have h := (theorem_5_7.2.2.2.2.2.2.1 t).2.2
    change 0 < invMills t * (t + invMills t)
    linarith only [show -(invMills t * (t + invMills t)) < 0 by simpa only [neg_mul] using h]

private lemma Link.log_continuous (L : Link) : Continuous (fun t => Real.log (L.value t)) :=
  continuous_iff_continuousAt.mpr fun t => (L.hasDerivAt_log t).continuousAt

private lemma Link.log_strictConcave (L : Link) :
    StrictConcaveOn ℝ univ (fun t => Real.log (L.value t)) := by
  apply strictConcaveOn_univ_of_deriv2_neg L.log_continuous
  have hDeriv : deriv (fun t => Real.log (L.value t)) = L.score :=
    funext fun t => (L.hasDerivAt_log t).deriv
  intro t
  change deriv (deriv (fun t => Real.log (L.value t))) t < 0
  rw [hDeriv, (L.hasDerivAt_score t).deriv]
  exact neg_lt_zero.mpr (L.curvature_pos t)

private lemma Link.log_strictMono (L : Link) :
    StrictMono (fun t => Real.log (L.value t)) := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(L.hasDerivAt_log t).deriv]
  cases L with
  | logit => exact sub_pos.mpr (Real.sigmoid_lt_one t)
  | probit => exact theorem_5_7.2.1 t

private lemma Link.log_nonpos (L : Link) (t : ℝ) : Real.log (L.value t) ≤ 0 :=
  Real.log_nonpos (L.value_pos t).le (L.value_lt_one t).le

private lemma Link.log_tendsto_atBot (L : Link) :
    Tendsto (fun t => Real.log (L.value t)) atBot atBot := by
  have h : Tendsto L.value atBot (𝓝 0) := by
    cases L with
    | logit => exact Real.tendsto_sigmoid_atBot
    | probit => exact tendsto_cdf_atBot _
  have hWithin : Tendsto L.value atBot (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨h, Eventually.of_forall L.value_pos⟩
  exact Real.tendsto_log_nhdsGT_zero.comp hWithin

section Likelihood

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- ECON Result (25.5 global concavity of probit and logit log-likelihoods).
Multiplying a regressor by the sign of its binary response gives the likelihood index. -/
def signedRegressor (obs : Bool × E) : E :=
  if obs.1 then obs.2 else -obs.2

/-- ECON Result (25.5 global concavity of probit and logit log-likelihoods).
The log likelihood of an observed binary response. -/
def contribution (L : Link) (obs : Bool × E) (β : E) : ℝ :=
  Real.log (L.value ⟪signedRegressor obs, β⟫_ℝ)

/-- ECON Result (25.5 global concavity of probit and logit log-likelihoods).
The fixed-sample log likelihood. -/
def sampleLogLikelihood (L : Link) {ι : Type*} [Fintype ι]
    (sample : ι → Bool × E) (β : E) : ℝ :=
  ∑ i, contribution L (sample i) β

private lemma contribution_continuous (L : Link) (obs : Bool × E) :
    Continuous (contribution L obs) :=
  L.log_continuous.comp (innerSL ℝ (signedRegressor obs)).continuous

private lemma contribution_nonpos (L : Link) (obs : Bool × E) (β : E) :
    contribution L obs β ≤ 0 :=
  L.log_nonpos _

private lemma contribution_mix (L : Link) (obs : Bool × E) (β β' : E) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * contribution L obs β + b * contribution L obs β' ≤
      contribution L obs (a • β + b • β') := by
  have h := L.log_strictConcave.concaveOn.2
    (mem_univ ⟪signedRegressor obs, β⟫_ℝ) (mem_univ ⟪signedRegressor obs, β'⟫_ℝ)
    ha hb hab
  simpa only [contribution, inner_add_right, inner_smul_right, RCLike.conj_to_real,
    smul_eq_mul] using h

private lemma contribution_strict_mix (L : Link) (obs : Bool × E) (β β' : E) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hd : ⟪signedRegressor obs, β - β'⟫_ℝ ≠ 0) :
    a * contribution L obs β + b * contribution L obs β' <
      contribution L obs (a • β + b • β') := by
  have hne : ⟪signedRegressor obs, β⟫_ℝ ≠ ⟪signedRegressor obs, β'⟫_ℝ := by
    rwa [inner_sub_right, sub_ne_zero] at hd
  have h := L.log_strictConcave.2 (mem_univ ⟪signedRegressor obs, β⟫_ℝ)
    (mem_univ ⟪signedRegressor obs, β'⟫_ℝ) hne ha hb hab
  simpa only [contribution, inner_add_right, inner_smul_right, RCLike.conj_to_real,
    smul_eq_mul] using h

private lemma signedRegressor_inner_ne_zero (obs : Bool × E) (d : E) :
    ⟪signedRegressor obs, d⟫_ℝ ≠ 0 ↔ ⟪obs.2, d⟫_ℝ ≠ 0 := by
  rcases obs with ⟨b, x⟩
  cases b <;> simp [signedRegressor, inner_neg_left]

private lemma sample_exists_max {ι : Type*} [Fintype ι] [Nonempty ι]
    [FiniteDimensional ℝ E] (L : Link) (sample : ι → Bool × E)
    (hsep : ¬ ∃ d : E, d ≠ 0 ∧ ∀ i, 0 ≤ ⟪signedRegressor (sample i), d⟫_ℝ) :
    ∃ β : E, IsMaxOn (sampleLogLikelihood L sample) univ β := by
  classical
  let f := sampleLogLikelihood L sample
  by_cases hE : ∃ d : E, d ≠ 0
  swap
  · refine ⟨0, isMaxOn_iff.mpr fun β _ => ?_⟩
    have hβ : β = 0 := by
      by_contra h
      exact hE ⟨β, h⟩
    rw [hβ]
  obtain ⟨d, hd⟩ := hE
  have normalize (β : E) (hβ : β ≠ 0) : ‖β‖⁻¹ • β ∈ Metric.sphere (0 : E) 1 := by
    have hn := norm_pos_iff.mpr hβ
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
  let univNonempty : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
  let low (β : E) : ℝ :=
    Finset.univ.inf' univNonempty (fun i => ⟪signedRegressor (sample i), β⟫_ℝ)
  have hLow : Continuous low := Continuous.finset_inf'_apply _ fun i _ =>
    (innerSL ℝ (signedRegressor (sample i))).continuous
  obtain ⟨u, hu, huMax⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn
    ⟨_, normalize d hd⟩ hLow.continuousOn
  have huNe : u ≠ 0 := by
    intro h
    subst u
    simp at hu
  have hNeg (v : E) (hv : v ≠ 0) : ∃ i, ⟪signedRegressor (sample i), v⟫_ℝ < 0 := by
    by_contra h
    exact hsep ⟨v, hv, fun i => le_of_not_gt (fun hi => h ⟨i, hi⟩)⟩
  obtain ⟨j, hj⟩ := hNeg u huNe
  have hLowNeg : low u < 0 :=
    (Finset.inf'_le _ (Finset.mem_univ j)).trans_lt hj
  have hε : 0 < -low u := neg_pos.mpr hLowNeg
  obtain ⟨t, ht⟩ := eventually_atBot.mp
    (tendsto_atBot.mp L.log_tendsto_atBot (f 0 - 1))
  let t₀ := min t (-1)
  have ht₀ : t₀ < 0 := (min_le_right _ _).trans_lt (by norm_num)
  have htF : Real.log (L.value t₀) < f 0 :=
    (ht t₀ (min_le_left _ _)).trans_lt (by linarith)
  let rad := -t₀ / (-low u)
  have hrad : 0 < rad := div_pos (neg_pos.mpr ht₀) hε
  have hz : (0 : E) ∈ Metric.closedBall (0 : E) rad := Metric.mem_closedBall_self hrad.le
  have hF : Continuous f := continuous_finsetSum _ fun i _ => contribution_continuous L (sample i)
  obtain ⟨β, hβ, hβMax⟩ := (isCompact_closedBall (0 : E) rad).exists_isMaxOn
    ⟨0, hz⟩ hF.continuousOn
  refine ⟨β, isMaxOn_iff.mpr fun α _ => ?_⟩
  by_cases hα : α ∈ Metric.closedBall (0 : E) rad
  · exact isMaxOn_iff.mp hβMax α hα
  have hαnorm : rad < ‖α‖ := by
    by_contra h
    exact hα (by simpa [Metric.mem_closedBall] using le_of_not_gt h)
  have hαPos : 0 < ‖α‖ := hrad.trans hαnorm
  have hαNe : α ≠ 0 := norm_pos_iff.mp hαPos
  have hLowα : low (‖α‖⁻¹ • α) ≤ low u :=
    isMaxOn_iff.mp huMax _ (normalize α hαNe)
  have hLowαt : low (‖α‖⁻¹ • α) < t₀ / ‖α‖ := by
    apply hLowα.trans_lt
    rw [lt_div_iff₀ hαPos]
    have h := (div_lt_iff₀ hε).mp hαnorm
    linarith
  obtain ⟨i, _, hi⟩ := (Finset.inf'_lt_iff _).mp hLowαt
  have hIndex : ⟪signedRegressor (sample i), α⟫_ℝ < t₀ := by
    rw [inner_smul_right] at hi
    exact (div_lt_div_iff_of_pos_right hαPos).mp (by simpa only [div_eq_inv_mul] using hi)
  have hOne : f α ≤ contribution L (sample i) α := by
    unfold f sampleLogLikelihood
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    have hRest : ∑ j ∈ Finset.univ.erase i, contribution L (sample j) α ≤ 0 :=
      Finset.sum_nonpos fun j _ => contribution_nonpos L (sample j) α
    linarith
  exact (hOne.trans (L.log_strictMono.monotone hIndex.le)).trans
    (htF.le.trans (isMaxOn_iff.mp hβMax 0 hz))

/-- ECON Result (25.5 global concavity of probit and logit log-likelihoods).
The fixed-sample likelihood is strictly concave exactly when the design has full
rank. With full rank it has a unique finite maximizer exactly when there is no
nonzero direction with every signed index nonnegative. -/
theorem result_25_5_global_concavity_probit_logit
    {ι : Type*} [Fintype ι] [Nonempty ι] [FiniteDimensional ℝ E]
    (L : Link) (sample : ι → Bool × E) :
    let f := sampleLogLikelihood L sample
    let rank := ∀ d : E, d ≠ 0 → ∃ i, ⟪(sample i).2, d⟫_ℝ ≠ 0
    (∀ t, 0 < L.curvature t) ∧ ConcaveOn ℝ univ f ∧
    (StrictConcaveOn ℝ univ f ↔ rank) ∧
    (rank → (∀ β β', IsMaxOn f univ β → IsMaxOn f univ β' → β = β') ∧
      ((∃ β, IsMaxOn f univ β) ↔
        ¬ ∃ d : E, d ≠ 0 ∧ ∀ i, 0 ≤ ⟪signedRegressor (sample i), d⟫_ℝ)) := by
  classical
  dsimp only
  have hStrict (hRank : ∀ d : E, d ≠ 0 → ∃ i, ⟪(sample i).2, d⟫_ℝ ≠ 0) :
      StrictConcaveOn ℝ univ (sampleLogLikelihood L sample) := by
    refine ⟨convex_univ, fun β _ β' _ hne a b ha hb hab => ?_⟩
    obtain ⟨i, hi⟩ := hRank (β - β') (sub_ne_zero.mpr hne)
    simp only [sampleLogLikelihood, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_lt_sum
      (fun j _ => contribution_mix L (sample j) β β' ha.le hb.le hab)
      ⟨i, Finset.mem_univ i, contribution_strict_mix L (sample i) β β' ha hb hab
        ((signedRegressor_inner_ne_zero _ _).2 hi)⟩
  refine ⟨L.curvature_pos, ⟨convex_univ, fun β _ β' _ a b ha hb hab => ?_⟩,
    ⟨?_, hStrict⟩, ?_⟩
  · simp only [sampleLogLikelihood, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => contribution_mix L (sample i) β β' ha hb hab
  · intro hConc d hd
    by_contra hNone
    have hNull (i : ι) : ⟪signedRegressor (sample i), d⟫_ℝ = 0 := by
      by_contra hi
      exact hNone ⟨i, (signedRegressor_inner_ne_zero _ _).1 hi⟩
    have hLine (c : ℝ) : sampleLogLikelihood L sample (c • d) =
        sampleLogLikelihood L sample 0 := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [contribution, inner_smul_right, hNull, mul_zero, inner_zero_right]
    have h := hConc.2 (mem_univ (0 : E)) (mem_univ d) (Ne.symm hd)
      (show 0 < (1 / 2 : ℝ) by norm_num) (show 0 < (1 / 2 : ℝ) by norm_num)
      (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
    rw [smul_zero, zero_add, hLine (1 / 2), ← one_smul ℝ d, hLine 1] at h
    simp only [smul_eq_mul] at h
    linarith
  · intro hRank
    refine ⟨fun β β' hβ hβ' =>
      (hStrict hRank).eq_of_isMaxOn hβ hβ' (mem_univ β) (mem_univ β'), ⟨?_, ?_⟩⟩
    · rintro ⟨β, hβ⟩ ⟨d, hd, hSep⟩
      obtain ⟨i, hi⟩ := hRank d hd
      have hPos : 0 < ⟪signedRegressor (sample i), d⟫_ℝ :=
        lt_of_le_of_ne (hSep i) ((signedRegressor_inner_ne_zero _ _).2 hi).symm
      have hIncr : sampleLogLikelihood L sample β < sampleLogLikelihood L sample (β + d) := by
        apply Finset.sum_lt_sum
        · intro j _
          apply L.log_strictMono.monotone
          rw [inner_add_right]
          linarith [hSep j]
        · refine ⟨i, Finset.mem_univ i, L.log_strictMono ?_⟩
          rw [inner_add_right]
          linarith
      exact (not_lt_of_ge (isMaxOn_iff.mp hβ _ (mem_univ (β + d)))) hIncr
    · exact sample_exists_max L sample

end Likelihood

/-- ECON Result (25.5 global concavity of probit and logit log-likelihoods).
The public `Link.score` and `Link.curvature` are the book's `h = (log G)'` and
`H = -(log G)''`: the derivative of the log link is the score, the derivative of
the score is minus the curvature, and the second derivative of the log link is `-H`. -/
theorem result_25_5_global_concavity_probit_logit_derivatives (L : Link) (t : ℝ) :
    HasDerivAt (fun a => Real.log (L.value a)) (L.score t) t ∧
    HasDerivAt L.score (-L.curvature t) t ∧
    deriv (deriv fun a => Real.log (L.value a)) t = -L.curvature t := by
  have hD : deriv (fun a => Real.log (L.value a)) = L.score :=
    funext fun s => (L.hasDerivAt_log s).deriv
  exact ⟨L.hasDerivAt_log t, L.hasDerivAt_score t, by rw [hD, (L.hasDerivAt_score t).deriv]⟩

section Population

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- ECON Result (25.6 concavity of expected log-likelihood and uniqueness of pseudo-true value).
The population criterion integrates the binary-response log likelihood. -/
def expectedLogLikelihood (L : Link) (μ : Measure Ω) (W : Ω → Bool × E) (β : E) : ℝ :=
  ∫ ω, contribution L (W ω) β ∂μ

/-- ECON Theorem 25.1.
The empirical link criterion is the mean log likelihood of the first observations. -/
def averageLogLikelihood (L : Link) (W : ℕ → Ω → Bool × E) (n : ℕ) (ω : Ω) (β : E) : ℝ :=
  (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, contribution L (W i ω) β

omit [InnerProductSpace ℝ E] in
private lemma measurable_signedRegressor : Measurable (signedRegressor (E := E)) :=
  Measurable.ite (measurable_fst (measurableSet_singleton true)) measurable_snd measurable_snd.neg

private lemma contribution_measurable (L : Link) (β : E) :
    Measurable (fun obs : Bool × E => contribution L obs β) := by
  have h : (fun obs : Bool × E => contribution L obs β) =
      (fun z : E => Real.log (L.value ((innerSL ℝ β) z))) ∘ signedRegressor := by
    funext z
    simp only [contribution, Function.comp_apply, innerSL_apply_apply, real_inner_comm]
  rw [h]
  exact (L.log_continuous.comp (innerSL ℝ β).continuous).measurable.comp
    measurable_signedRegressor

private def slopeBound (L : Link) (r : ℝ) : ℝ :=
  match L with
  | .logit => 1
  | .probit => 1 + r

private lemma slopeBound_nonneg (L : Link) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ slopeBound L r := by
  cases L with
  | logit => exact zero_le_one
  | probit => exact add_nonneg zero_le_one hr

private lemma score_bound (L : Link) {t r : ℝ} (h : |t| ≤ r) :
    ‖L.score t‖ ≤ slopeBound L r := by
  cases L with
  | logit =>
    change |1 - Real.sigmoid t| ≤ 1
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.sigmoid_le_one t))]
    linarith only [Real.sigmoid_pos t]
  | probit =>
    change |invMills t| ≤ 1 + r
    rw [abs_of_pos (theorem_5_7.2.1 t)]
    exact (theorem_5_7.2.2.2.2.2.1 t).le.trans (by linarith)

private lemma log_bound (L : Link) {r t : ℝ} (hr : 0 ≤ r) (ht : |t| ≤ r) :
    ‖Real.log (L.value t)‖ ≤ ‖Real.log (L.value 0)‖ + slopeBound L r * r := by
  let g : ℝ → ℝ := fun a => Real.log (L.value a)
  have hZero : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr⟩
  have hT : t ∈ Icc (-r) r := abs_le.mp ht
  have hLip := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun a _ => (L.hasDerivAt_log a).differentiableAt)
    (fun a ha => by
      change ‖deriv g a‖ ≤ slopeBound L r
      rw [(L.hasDerivAt_log a).deriv]
      exact score_bound L (abs_le.mpr ha))
    (convex_Icc (-r) r) hZero hT
  change ‖g t‖ ≤ ‖g 0‖ + slopeBound L r * r
  calc
    ‖g t‖ = ‖g t - g 0 + g 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖g t - g 0‖ + ‖g 0‖ := norm_add_le _ _
    _ ≤ _ := by
      change ‖g t - g 0‖ ≤ slopeBound L r * ‖t - 0‖ at hLip
      rw [sub_zero, Real.norm_eq_abs t] at hLip
      have h := hLip.trans (mul_le_mul_of_nonneg_left ht (slopeBound_nonneg L hr))
      linarith only [h]

private def likelihoodEnvelope (L : Link) (R : ℝ) (obs : Bool × E) : ℝ :=
  ‖Real.log (L.value 0)‖ + slopeBound L (R * ‖obs.2‖) * (R * ‖obs.2‖)

omit [MeasurableSpace E] [BorelSpace E] in
private lemma contribution_bound (L : Link) {R : ℝ} (hR : 0 ≤ R)
    (obs : Bool × E) {β : E} (hβ : ‖β‖ ≤ R) :
    ‖contribution L obs β‖ ≤ likelihoodEnvelope L R obs := by
  have hNorm : ‖signedRegressor obs‖ = ‖obs.2‖ := by
    rcases obs with ⟨b, x⟩
    cases b <;> simp [signedRegressor]
  have hInner := abs_real_inner_le_norm (signedRegressor obs) β
  rw [hNorm] at hInner
  apply log_bound L (mul_nonneg hR (norm_nonneg _))
  exact hInner.trans (by
    rw [mul_comm R]
    exact mul_le_mul_of_nonneg_left hβ (norm_nonneg _))

/-- ECON Theorem 25.2.
Logit needs a first moment of the regressors and probit needs a second moment. -/
def Link.moment (L : Link) (μ : Measure Ω) (W : Ω → Bool × E) : Prop :=
  match L with
  | .logit => Integrable (fun ω => ‖(W ω).2‖) μ
  | .probit => MemLp (fun ω => (W ω).2) 2 μ

omit [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma likelihoodEnvelope_integrable {L : Link} {W : Ω → Bool × E}
    (hM : L.moment μ W) (R : ℝ) :
    Integrable (fun ω => likelihoodEnvelope L R (W ω)) μ := by
  cases L with
  | logit =>
    change Integrable (fun ω => ‖(W ω).2‖) μ at hM
    convert (integrable_const ‖Real.log (Link.logit.value 0)‖).add (hM.const_mul R) using 1
    funext ω
    simp only [likelihoodEnvelope, slopeBound, one_mul, Pi.add_apply]
  | probit =>
    change MemLp (fun ω => (W ω).2) 2 μ at hM
    have hLin := ((hM.integrable (by norm_num)).norm).const_mul R
    have hQuad : Integrable (fun ω => (R * ‖(W ω).2‖) ^ 2) μ := by
      simpa only [mul_pow] using
        ((hM.integrable_norm_pow' (p := 2)).const_mul (R ^ 2))
    convert (integrable_const ‖Real.log (Link.probit.value 0)‖).add (hLin.add hQuad) using 1
    funext ω
    simp only [likelihoodEnvelope, slopeBound, Pi.add_apply]
    ring

private lemma contribution_integrable {L : Link} {W : Ω → Bool × E}
    (hW : AEMeasurable W μ) (hM : L.moment μ W) (β : E) :
    Integrable (fun ω => contribution L (W ω) β) μ :=
  (likelihoodEnvelope_integrable hM ‖β‖).mono'
    ((contribution_measurable L β).comp_aemeasurable hW).aestronglyMeasurable
    (Eventually.of_forall fun ω => contribution_bound L (norm_nonneg _) (W ω) le_rfl)

private lemma expected_concaveon {L : Link} {W : Ω → Bool × E}
    (hW : AEMeasurable W μ) (hM : L.moment μ W) :
    ConcaveOn ℝ univ (expectedLogLikelihood L μ W) := by
  refine ⟨convex_univ, fun β _ β' _ a b ha hb hab => ?_⟩
  have hβ := (contribution_integrable hW hM β).const_mul a
  have hβ' := (contribution_integrable hW hM β').const_mul b
  have h := integral_mono (hβ.add hβ') (contribution_integrable hW hM (a • β + b • β'))
    (fun ω => contribution_mix L (W ω) β β' ha hb hab)
  simpa only [expectedLogLikelihood, smul_eq_mul, Pi.add_apply, integral_add hβ hβ',
    integral_const_mul] using h

private lemma expected_strictConcaveOn {L : Link} {W : Ω → Bool × E}
    (hW : AEMeasurable W μ) (hM : L.moment μ W)
    (hRank : ∀ d : E, d ≠ 0 → ¬ (∀ᵐ ω ∂μ, ⟪(W ω).2, d⟫_ℝ = 0)) :
    StrictConcaveOn ℝ univ (expectedLogLikelihood L μ W) := by
  refine ⟨convex_univ, fun β _ β' _ hne a b ha hb hab => ?_⟩
  let f := fun ω => contribution L (W ω) (a • β + b • β')
  let g := fun ω => a * contribution L (W ω) β + b * contribution L (W ω) β'
  have hf : Integrable f μ := contribution_integrable hW hM _
  have hβ := (contribution_integrable hW hM β).const_mul a
  have hβ' := (contribution_integrable hW hM β').const_mul b
  have hg : Integrable g μ := hβ.add hβ'
  have hm : 0 ≤ f - g := fun ω =>
    sub_nonneg.mpr (contribution_mix L (W ω) β β' ha.le hb.le hab)
  have hNontrivial : μ (Function.support (f - g)) ≠ 0 := by
    intro hzero
    apply hRank (β - β') (sub_ne_zero.mpr hne)
    rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) hzero
    have h := contribution_strict_mix L (W ω) β β' ha hb hab
      ((signedRegressor_inner_ne_zero _ _).2 hω)
    exact (sub_pos.mpr h).ne'
  have hStrict := (integral_pos_iff_support_of_nonneg hm (hf.sub hg)).2
    (pos_iff_ne_zero.mpr hNontrivial)
  change 0 < ∫ ω, f ω - g ω ∂μ at hStrict
  rw [integral_sub hf hg] at hStrict
  change a * (∫ ω, contribution L (W ω) β ∂μ) +
    b * (∫ ω, contribution L (W ω) β' ∂μ) < ∫ ω, f ω ∂μ
  have hgInt : (∫ ω, g ω ∂μ) = a * (∫ ω, contribution L (W ω) β ∂μ) +
      b * (∫ ω, contribution L (W ω) β' ∂μ) := by
    unfold g
    rw [integral_add hβ hβ', integral_const_mul, integral_const_mul]
  linarith

/-- ECON Result (25.6 concavity of expected log-likelihood and uniqueness of pseudo-true value).
Population concavity requires the moment of the link. A positive-definite
population curvature form implies that any maximizer is unique. -/
theorem result_25_6_concavity_expected_log_likelihood
    {L : Link} {W : Ω → Bool × E} (hW : AEMeasurable W μ) (hM : L.moment μ W) :
    ConcaveOn ℝ univ (expectedLogLikelihood L μ W) ∧
    ∀ β₀, IsMaxOn (expectedLogLikelihood L μ W) univ β₀ →
      (∀ d : E, d ≠ 0 → 0 < ∫ ω, ⟪(W ω).2, d⟫_ℝ ^ 2 *
        L.curvature ⟪signedRegressor (W ω), β₀⟫_ℝ ∂μ) →
      ∀ β, IsMaxOn (expectedLogLikelihood L μ W) univ β → β = β₀ := by
  refine ⟨expected_concaveon hW hM, fun β₀ hβ₀ hQ β hβ => ?_⟩
  have hRank (d : E) (hd : d ≠ 0) : ¬ (∀ᵐ ω ∂μ, ⟪(W ω).2, d⟫_ℝ = 0) := by
    intro heq
    have hZ := integral_congr_ae (heq.mono fun ω hω =>
      show ⟪(W ω).2, d⟫_ℝ ^ 2 * L.curvature ⟪signedRegressor (W ω), β₀⟫_ℝ = 0 by
        simp [hω])
    have hPos := hQ d hd
    rw [hZ, integral_zero] at hPos
    exact lt_irrefl _ hPos
  exact (expected_strictConcaveOn hW hM hRank).eq_of_isMaxOn hβ hβ₀ (mem_univ β) (mem_univ β₀)

/-- ECON Result (25.6 concavity of expected log-likelihood and uniqueness of pseudo-true value).
Strict form of the uniqueness claim: a global maximizer with positive curvature form
strictly dominates every other parameter value. -/
theorem result_25_6_concavity_expected_log_likelihood_strict
    {L : Link} {W : Ω → Bool × E} (hW : AEMeasurable W μ) (hM : L.moment μ W) {β₀ : E}
    (hMax : IsMaxOn (expectedLogLikelihood L μ W) univ β₀)
    (hQ : ∀ d : E, d ≠ 0 → 0 < ∫ ω, ⟪(W ω).2, d⟫_ℝ ^ 2 *
        L.curvature ⟪signedRegressor (W ω), β₀⟫_ℝ ∂μ) :
    ∀ β, β ≠ β₀ → expectedLogLikelihood L μ W β < expectedLogLikelihood L μ W β₀ := by
  intro β hβ
  refine lt_of_le_of_ne (isMaxOn_iff.mp hMax β (mem_univ β)) fun heq => hβ ?_
  have hβmax : IsMaxOn (expectedLogLikelihood L μ W) univ β := isMaxOn_iff.mpr fun b _ => by
    rw [heq]
    exact isMaxOn_iff.mp hMax b (mem_univ b)
  exact (result_25_6_concavity_expected_log_likelihood hW hM).2 β₀ hMax hQ β hβmax

private theorem compact_choice_consistency
    (L : Link) (W : ℕ → Ω → Bool × E) {B : Set E} (hB : IsCompact B)
    {β₀ : E} (hβ₀ : β₀ ∈ B) (hInd : iIndepFun W μ)
    (hId : ∀ i, IdentDistrib (W i) (W 0) μ μ) (hM : L.moment μ (W 0))
    (hUnique : ∀ β ∈ B, β ≠ β₀ →
      expectedLogLikelihood L μ (W 0) β < expectedLogLikelihood L μ (W 0) β₀)
    (βhat : ℕ → Ω → E) (R : ℕ → Ω → ℝ)
    (hNear : ∀ n, ∀ᵐ ω ∂μ, βhat n ω ∈ B ∧ ∀ β ∈ B,
      averageLogLikelihood L W n ω β - R n ω ≤ averageLogLikelihood L W n ω (βhat n ω))
    (hR : TendstoInMeasure μ R atTop (fun _ => 0)) :
    TendstoInMeasure μ βhat atTop (fun _ => β₀) := by
  classical
  let M := expectedLogLikelihood L μ (W 0)
  let Mn := averageLogLikelihood L W
  let U : ℕ → Ω → ℝ := fun n ω => ⨆ β : B, ‖Mn n ω β - M β‖
  obtain ⟨C, hC, hCB⟩ := hB.isBounded.exists_pos_norm_le
  have hMCont : ContinuousOn M B :=
    Hansen_PSE.Common.continuousOn_expected_moment (hId 0).aemeasurable_fst
      (fun β _ => contribution_measurable L β) (likelihoodEnvelope_integrable hM C)
      (Eventually.of_forall fun ω β hβ => contribution_bound L hC.le (W 0 ω) (hCB β hβ))
      (Eventually.of_forall fun ω => (contribution_continuous L (W 0 ω)).continuousOn)
  have hU : TendstoInMeasure μ U atTop (fun _ => 0) :=
    (Hansen_PSE.Common.uniform_lln_compact hInd hId hB (fun β _ => contribution_measurable L β)
      (likelihoodEnvelope_integrable hM C)
      (Eventually.of_forall fun obs β hβ => contribution_bound L hC.le obs (hCB β hβ))
      (Eventually.of_forall fun obs => (contribution_continuous L obs).continuousOn)).2.2
  have hDom (n : ℕ) (ω : Ω) (β : E) (hβ : β ∈ B) : ‖Mn n ω β - M β‖ ≤ U n ω := by
    have hCont : Continuous (Mn n ω) :=
      (continuous_finsetSum (Finset.range n) fun i _ =>
        contribution_continuous L (W i ω)).const_smul (n : ℝ)⁻¹
    have hDev := (hCont.continuousOn.sub hMCont).norm
    have hBdd : BddAbove (range fun z : B => ‖Mn n ω z - M z‖) := by
      have hImage := (hB.image_of_continuousOn hDev).bddAbove
      refine hImage.mono ?_
      rintro _ ⟨z, rfl⟩
      exact ⟨z, z.property, rfl⟩
    exact le_ciSup hBdd ⟨β, hβ⟩
  have hGapCont : ContinuousOn (fun β => M β₀ - M β) B :=
    continuousOn_const.sub hMCont
  have hGapEq (β : E) (hβ : β ∈ B) (hzero : M β₀ - M β = 0) : β = β₀ := by
    by_contra hne
    linarith only [hUnique β hβ hne, hzero]
  have hGap := Hansen_PSE.Common.well_separated_of_unique_zero_compact hB hGapCont hβ₀
    (sub_self _) hGapEq
  have hNearConv : TendstoInMeasure μ (fun n ω => 2 * U n ω + R n ω) atTop (fun _ => 0) := by
    simpa only [mul_zero, add_zero] using AsymptoticStatistics.tendstoInMeasure_add
      (AsymptoticStatistics.tendstoInMeasure_const_mul 2 hU) hR
  apply tendstoInMeasure_iff_dist.mpr
  intro ε hε
  obtain ⟨η, hη, hSep⟩ := hGap ε hε
  have hSub (n : ℕ) : {ω | ε ≤ dist (βhat n ω) β₀} ≤ᵐ[μ]
      {ω | η ≤ ‖(2 * U n ω + R n ω) - 0‖} := by
    filter_upwards [hNear n] with ω hω
    intro hFar
    change ε ≤ dist (βhat n ω) β₀ at hFar
    have hBound := hSep (βhat n ω) hω.1 hFar
    have hWeak : M (βhat n ω) ≤ M β₀ := by
      by_cases hEq : βhat n ω = β₀
      · rw [hEq]
      · exact (hUnique _ hω.1 hEq).le
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hWeak)] at hBound
    have hDom₀ := abs_le.mp (hDom n ω β₀ hβ₀)
    have hDomHat := abs_le.mp (hDom n ω (βhat n ω) hω.1)
    have hCompare := hω.2 β₀ hβ₀
    change Mn n ω β₀ - R n ω ≤ Mn n ω (βhat n ω) at hCompare
    rw [sub_zero, Real.norm_eq_abs]
    refine le_trans ?_ (le_abs_self _)
    linarith only [hBound, hDom₀.1, hDomHat.2, hCompare]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendstoInMeasure_iff_norm.mp hNearConv η hη)
    (Eventually.of_forall fun _ => zero_le)
    (Eventually.of_forall fun n => measure_mono_ae (hSub n))

/-- ECON Theorem 25.1.
An approximate logit maximum on a compact identified parameter set converges
in probability under the first-moment condition. -/
theorem theorem_25_1
    (W : ℕ → Ω → Bool × E) {B : Set E} (hB : IsCompact B) {β₀ : E} (hβ₀ : β₀ ∈ B)
    (hInd : iIndepFun W μ) (hId : ∀ i, IdentDistrib (W i) (W 0) μ μ)
    (hM : Integrable (fun ω => ‖(W 0 ω).2‖) μ)
    (hUnique : ∀ β ∈ B, β ≠ β₀ →
      expectedLogLikelihood Link.logit μ (W 0) β < expectedLogLikelihood Link.logit μ (W 0) β₀)
    (βhat : ℕ → Ω → E) (R : ℕ → Ω → ℝ)
    (hNear : ∀ n, ∀ᵐ ω ∂μ, βhat n ω ∈ B ∧ ∀ β ∈ B,
      averageLogLikelihood Link.logit W n ω β - R n ω ≤
        averageLogLikelihood Link.logit W n ω (βhat n ω))
    (hR : TendstoInMeasure μ R atTop (fun _ => 0)) :
    TendstoInMeasure μ βhat atTop (fun _ => β₀) :=
  compact_choice_consistency .logit W hB hβ₀ hInd hId hM hUnique βhat R hNear hR

/-- ECON Theorem 25.2.
An approximate probit maximum on a compact identified parameter set converges
in probability under the second-moment condition. -/
theorem theorem_25_2
    (W : ℕ → Ω → Bool × E) {B : Set E} (hB : IsCompact B) {β₀ : E} (hβ₀ : β₀ ∈ B)
    (hInd : iIndepFun W μ) (hId : ∀ i, IdentDistrib (W i) (W 0) μ μ)
    (hM : MemLp (fun ω => (W 0 ω).2) 2 μ)
    (hUnique : ∀ β ∈ B, β ≠ β₀ →
      expectedLogLikelihood Link.probit μ (W 0) β < expectedLogLikelihood Link.probit μ (W 0) β₀)
    (βhat : ℕ → Ω → E) (R : ℕ → Ω → ℝ)
    (hNear : ∀ n, ∀ᵐ ω ∂μ, βhat n ω ∈ B ∧ ∀ β ∈ B,
      averageLogLikelihood Link.probit W n ω β - R n ω ≤
        averageLogLikelihood Link.probit W n ω (βhat n ω))
    (hR : TendstoInMeasure μ R atTop (fun _ => 0)) :
    TendstoInMeasure μ βhat atTop (fun _ => β₀) :=
  compact_choice_consistency .probit W hB hβ₀ hInd hId hM hUnique βhat R hNear hR

/-- ECON Theorem 25.1.
Book form of the identification condition: `β₀` is the global maximizer of the
expected logit log likelihood and the population curvature form `Q_logit` is positive. -/
theorem theorem_25_1_of_curvature
    (W : ℕ → Ω → Bool × E) {B : Set E} (hB : IsCompact B) {β₀ : E} (hβ₀ : β₀ ∈ B)
    (hInd : iIndepFun W μ) (hId : ∀ i, IdentDistrib (W i) (W 0) μ μ)
    (hM : Integrable (fun ω => ‖(W 0 ω).2‖) μ)
    (hMax : IsMaxOn (expectedLogLikelihood Link.logit μ (W 0)) univ β₀)
    (hQ : ∀ d : E, d ≠ 0 → 0 < ∫ ω, ⟪(W 0 ω).2, d⟫_ℝ ^ 2 *
        Link.logit.curvature ⟪signedRegressor (W 0 ω), β₀⟫_ℝ ∂μ)
    (βhat : ℕ → Ω → E) (R : ℕ → Ω → ℝ)
    (hNear : ∀ n, ∀ᵐ ω ∂μ, βhat n ω ∈ B ∧ ∀ β ∈ B,
      averageLogLikelihood Link.logit W n ω β - R n ω ≤
        averageLogLikelihood Link.logit W n ω (βhat n ω))
    (hR : TendstoInMeasure μ R atTop (fun _ => 0)) :
    TendstoInMeasure μ βhat atTop (fun _ => β₀) :=
  theorem_25_1 W hB hβ₀ hInd hId hM
    (fun β _ hβ => result_25_6_concavity_expected_log_likelihood_strict (L := Link.logit)
      (hId 0).aemeasurable_fst hM hMax hQ β hβ) βhat R hNear hR

/-- ECON Theorem 25.2.
Book form of the identification condition: `β₀` is the global maximizer of the
expected probit log likelihood and the population curvature form `Q_probit` is positive. -/
theorem theorem_25_2_of_curvature
    (W : ℕ → Ω → Bool × E) {B : Set E} (hB : IsCompact B) {β₀ : E} (hβ₀ : β₀ ∈ B)
    (hInd : iIndepFun W μ) (hId : ∀ i, IdentDistrib (W i) (W 0) μ μ)
    (hM : MemLp (fun ω => (W 0 ω).2) 2 μ)
    (hMax : IsMaxOn (expectedLogLikelihood Link.probit μ (W 0)) univ β₀)
    (hQ : ∀ d : E, d ≠ 0 → 0 < ∫ ω, ⟪(W 0 ω).2, d⟫_ℝ ^ 2 *
        Link.probit.curvature ⟪signedRegressor (W 0 ω), β₀⟫_ℝ ∂μ)
    (βhat : ℕ → Ω → E) (R : ℕ → Ω → ℝ)
    (hNear : ∀ n, ∀ᵐ ω ∂μ, βhat n ω ∈ B ∧ ∀ β ∈ B,
      averageLogLikelihood Link.probit W n ω β - R n ω ≤
        averageLogLikelihood Link.probit W n ω (βhat n ω))
    (hR : TendstoInMeasure μ R atTop (fun _ => 0)) :
    TendstoInMeasure μ βhat atTop (fun _ => β₀) :=
  theorem_25_2 W hB hβ₀ hInd hId hM
    (fun β _ hβ => result_25_6_concavity_expected_log_likelihood_strict (L := Link.probit)
      (hId 0).aemeasurable_fst hM hMax hQ β hβ) βhat R hNear hR

end Population

/-- ECON Result (25.2 regression representation of binary choice).
Subtracting the conditional response probability gives a conditionally centered
residual, and the conditional variance is the Bernoulli variance. -/
theorem result_25_2_regression_representation_binary_choice
    {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {Y : Ω → ℝ} (hY : AEMeasurable Y μ) (hBinary : ∀ᵐ ω ∂μ, Y ω = 0 ∨ Y ω = 1) :
    let P := μ[Y | m]
    let e := Y - P
    μ[e | m] =ᵐ[μ] 0 ∧
    condVar m Y μ =ᵐ[μ] (fun ω => P ω * (1 - P ω)) ∧
    (∀ ω, Y ω = 1 → e ω = 1 - P ω) ∧
    (∀ ω, Y ω = 0 → e ω = -P ω) := by
  dsimp only
  have hLp : MemLp Y 2 μ := by
    refine (memLp_top_of_bound hY.aestronglyMeasurable 1 ?_).mono_exponent (by simp)
    filter_upwards [hBinary] with ω hω
    rcases hω with h | h <;> simp [h]
  have hSquare : Y ^ 2 =ᵐ[μ] Y := by
    filter_upwards [hBinary] with ω hω
    rcases hω with h | h <;> simp [Pi.pow_apply, h]
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [condExp_sub (hLp.integrable (by norm_num))
      (integrable_condExp (m := m) (f := Y)) m,
      condExp_condExp_of_le (μ := μ) (f := Y) le_rfl hm] with ω hSub hTower
    change _ = 0
    rw [hSub]
    exact sub_eq_zero.mpr hTower.symm
  · filter_upwards [condVar_ae_eq_condExp_sq_sub_sq_condExp hm hLp,
      condExp_congr_ae (m := m) hSquare] with ω hVar hExp
    rw [hVar]
    change μ[Y ^ 2 | m] ω - (μ[Y | m] ω) ^ 2 = _
    rw [hExp]
    ring
  · intro ω hω
    simp [hω]
  · intro ω hω
    simp [hω]

private theorem condExp_threshold
    {Ω S : Type*} [m₀ : MeasurableSpace Ω] [mS : MeasurableSpace S]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → S} {e : Ω → ℝ} {t : S → ℝ}
    (hX : Measurable X) (he : Measurable e) (ht : Measurable t)
    (hInd : X ⟂ᵢ[μ] e) :
    μ[{ω | t (X ω) < e ω}.indicator (fun _ => (1 : ℝ)) | mS.comap X] =ᵐ[μ]
      fun ω => 1 - cdf (μ.map e) (t (X ω)) := by
  let ν := μ.map e
  let η := μ.map X
  let Y : Ω → ℝ := {ω | t (X ω) < e ω}.indicator (fun _ => 1)
  let p : S → ℝ := fun x => 1 - cdf ν (t x)
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map_iff he.aemeasurable |>.2
    inferInstance
  have : IsProbabilityMeasure η := Measure.isProbabilityMeasure_map_iff hX.aemeasurable |>.2
    inferInstance
  have hm : mS.comap X ≤ m₀ := hX.comap_le
  have hP : Measurable p := measurable_const.sub ((monotone_cdf ν).measurable.comp ht)
  have hpBound (x : S) : ‖p x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (cdf_le_one ν _))]
    linarith [cdf_nonneg ν (t x)]
  have hYMeas : MeasurableSet {ω | t (X ω) < e ω} := measurableSet_lt (ht.comp hX) he
  have hY : Integrable Y μ := (integrable_const (1 : ℝ)).indicator hYMeas
  have hPInt : Integrable (p ∘ X) μ :=
    (integrable_const (1 : ℝ)).mono' (hP.comp hX).aestronglyMeasurable
      (Eventually.of_forall fun ω => hpBound (X ω))
  change (μ[Y | mS.comap X]) =ᵐ[μ] p ∘ X
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hY (fun _ _ _ => hPInt.integrableOn)
    (fun s hs _ => ?_) ((hP.comp (comap_measurable X)).stronglyMeasurable.aestronglyMeasurable)
  obtain ⟨A, hA, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
  let B : Set (S × ℝ) := {z | z.1 ∈ A ∧ t z.1 < z.2}
  let F : S × ℝ → ℝ := B.indicator (fun _ => 1)
  have hB : MeasurableSet B :=
    (measurable_fst hA).inter (measurableSet_lt (ht.comp measurable_fst) measurable_snd)
  have hJoint : μ.map (fun ω => (X ω, e ω)) = η.prod ν :=
    hInd.map_prod_eq_prod_map_map hX.aemeasurable he.aemeasurable
  have hF : Integrable F (η.prod ν) := (integrable_const (1 : ℝ)).indicator hB
  have hCDF (a : ℝ) : ν.real (Ioi a) = 1 - cdf ν a := by
    rw [cdf_eq_real, ← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ]
  have hInner (x : S) : ∫ a, F (x, a) ∂ν = A.indicator p x := by
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
      have hSlice : (fun a => F (x, a)) = (Ioi (t x)).indicator (fun _ => 1) := by
        funext a
        apply congrFun (congrArg (fun s : Set ℝ => s.indicator (fun _ => (1 : ℝ)))
          (show {a | (x, a) ∈ B} = Ioi (t x) by ext v; simp [B, hx])) a
      rw [hSlice, integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one]
      exact hCDF (t x)
    · rw [indicator_of_notMem hx]
      have hSlice : (fun a => F (x, a)) = 0 := by
        funext a
        exact indicator_of_notMem (show (x, a) ∉ B by simp [B, hx]) _
      rw [hSlice]
      change (∫ _ : ℝ, (0 : ℝ) ∂ν) = 0
      exact integral_zero _ _
  calc
    (∫ ω in X ⁻¹' A, (p ∘ X) ω ∂μ) =
        ∫ x, A.indicator p x ∂η := by
      rw [integral_map hX.aemeasurable (hP.indicator hA).aestronglyMeasurable,
        ← integral_indicator (hX hA)]
      rfl
    _ = ∫ z, F z ∂(η.prod ν) := by
      rw [integral_prod F hF]
      exact integral_congr_ae (Eventually.of_forall fun x => (hInner x).symm)
    _ = ∫ ω in X ⁻¹' A, Y ω ∂μ := by
      rw [← hJoint, integral_map (hX.prodMk he).aemeasurable
        ((measurable_const.indicator hB).aestronglyMeasurable), ← integral_indicator (hX hA)]
      apply integral_congr_ae
      refine Eventually.of_forall fun ω => ?_
      by_cases hx : X ω ∈ A <;> by_cases heω : t (X ω) < e ω <;>
        simp [B, Y, Set.indicator, hx, heω]

section Index

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- ECON Result (25.4 equivalence of latent variable and index models).
Conditioning on the regressors substitutes their observed index into the
survival probability of the independent latent disturbance. -/
theorem result_25_4_equivalence_latent_variable_index
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → E} {e : Ω → ℝ}
    (β : E) (hX : Measurable X) (he : Measurable e) (hInd : e ⟂ᵢ[μ] X)
    (hSym : ∀ t, cdf (μ.map e) (-t) = 1 - cdf (μ.map e) t) :
    μ[{ω | 0 < ⟪β, X ω⟫_ℝ + e ω}.indicator (fun _ => (1 : ℝ)) |
      (‹MeasurableSpace E›).comap X] =ᵐ[μ] fun ω => cdf (μ.map e) ⟪β, X ω⟫_ℝ := by
  have hSet : {ω | 0 < ⟪β, X ω⟫_ℝ + e ω} = {ω | -⟪β, X ω⟫_ℝ < e ω} := by
    ext ω
    change (0 < ⟪β, X ω⟫_ℝ + e ω) ↔ -⟪β, X ω⟫_ℝ < e ω
    constructor <;> intro h <;> linarith
  rw [hSet]
  exact (condExp_threshold hX he ((innerSL ℝ β).continuous.measurable.neg) hInd.symm).trans
    (Eventually.of_forall fun ω => by
      change 1 - cdf (μ.map e) (-⟪β, X ω⟫_ℝ) = cdf (μ.map e) ⟪β, X ω⟫_ℝ
      rw [hSym, sub_sub_cancel])

/-- ECON Result (25.4 scale non-identification and identified parameters).
Common scaling preserves response probabilities. The scaled coefficient is identified
by a strictly increasing link and a non-collinear regressor distribution. -/
theorem result_25_4_scale_non_identification_identified
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → E}
    {G g : ℝ → ℝ} (hG : StrictMono G) (hg : ∀ t, HasDerivAt G (g t) t)
    (hRank : ∀ d : E, d ≠ 0 → ¬ (∀ᵐ ω ∂μ, ⟪d, X ω⟫_ℝ = 0)) :
    (∀ (β x : E) (σ c : ℝ), 0 < σ → 0 < c →
      G (⟪c • β, x⟫_ℝ / (c * σ)) = G (⟪β, x⟫_ℝ / σ)) ∧
    (∀ b₁ b₂ : E, (fun ω => G ⟪b₁, X ω⟫_ℝ) =ᵐ[μ] (fun ω => G ⟪b₂, X ω⟫_ℝ) →
      b₁ = b₂) ∧
    (∀ (β₁ β₂ σ : ℝ), β₂ ≠ 0 → 0 < σ → (β₁ / σ) / (β₂ / σ) = β₁ / β₂) ∧
    (∀ (β x : E) (σ : ℝ), HasFDerivAt (fun z => G ⟪σ⁻¹ • β, z⟫_ℝ)
      (g ⟪σ⁻¹ • β, x⟫_ℝ • innerSL ℝ (σ⁻¹ • β)) x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro β x σ c hσ hc
    congr 1
    rw [real_inner_smul_left]
    field_simp
  · intro b₁ b₂ h
    by_contra hne
    apply hRank (b₁ - b₂) (sub_ne_zero.mpr hne)
    filter_upwards [h] with ω hω
    rw [inner_sub_left]
    exact sub_eq_zero.mpr (hG.injective hω)
  · intro β₁ β₂ σ hβ₂ hσ
    field_simp
  · intro β x σ
    exact (hg _).comp_hasFDerivAt x (innerSL ℝ (σ⁻¹ • β)).hasFDerivAt

end Index

/-- ECON Result (25.4 nonparametric non-identification of link and index).
An increasing reparameterization of the latent disturbance and the corresponding
change in the threshold leave the response probability unchanged. -/
theorem result_25_4_nonparametric_non_identification_link
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → S} {e : Ω → ℝ} {m : S → ℝ}
    (hX : Measurable X) (he : Measurable e) (hm : Measurable m) (hInd : e ⟂ᵢ[μ] X) :
    (μ[{ω | -m (X ω) < e ω}.indicator (fun _ => (1 : ℝ)) |
      (‹MeasurableSpace S›).comap X] =ᵐ[μ] fun ω => 1 - cdf (μ.map e) (-m (X ω))) ∧
    ∀ (T : ℝ ≃o ℝ),
      (∀ v, cdf (μ.map fun ω => T (e ω)) v = cdf (μ.map e) (T.symm v)) ∧
      ∀ x, 1 - cdf (μ.map fun ω => T (e ω)) (T (-m x)) = 1 - cdf (μ.map e) (-m x) := by
  refine ⟨condExp_threshold hX he hm.neg hInd.symm, ?_⟩
  intro T
  have hT : Measurable T := T.monotone.measurable
  have : IsProbabilityMeasure (μ.map e) :=
    (Measure.isProbabilityMeasure_map_iff he.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (μ.map fun ω => T (e ω)) :=
    (Measure.isProbabilityMeasure_map_iff (hT.comp he).aemeasurable).2 inferInstance
  have hCDF (v : ℝ) : cdf (μ.map fun ω => T (e ω)) v = cdf (μ.map e) (T.symm v) := by
    rw [cdf_eq_real, cdf_eq_real]
    change (μ.map (T ∘ e)).real (Iic v) = (μ.map e).real (Iic (T.symm v))
    rw [← Measure.map_map hT he, map_measureReal_apply hT measurableSet_Iic]
    congr 1
    ext a
    change (T a ≤ v) ↔ a ≤ T.symm v
    constructor
    · intro h
      exact T.le_iff_le.mp (by simpa only [T.apply_symm_apply] using h)
    · intro h
      simpa only [T.apply_symm_apply] using T.monotone h
  exact ⟨hCDF, fun x => by rw [hCDF, T.symm_apply_apply]⟩

private lemma score_square {G g : ℝ → ℝ}
    (hG₀ : ∀ t, 0 < G t) (hG₁ : ∀ t, G t < 1) (hs : ∀ t, G (-t) = 1 - G t)
    (hg : ∀ t, HasDerivAt G (g t) t) (u y : ℝ) (hy : y = 0 ∨ y = 1) :
    (g ((2 * y - 1) * u) / G ((2 * y - 1) * u)) ^ 2 =
      g u ^ 2 / G u ^ 2 * y + g u ^ 2 / (1 - G u) ^ 2 * (1 - y) ∧
    (g ((2 * y - 1) * u) / G ((2 * y - 1) * u)) ^ 2 =
      g u ^ 2 * (y - G u) ^ 2 / (G u ^ 2 * (1 - G u) ^ 2) := by
  have hgEven : g (-u) = g u := by
    have hleft : HasDerivAt (fun t : ℝ => G (-t)) (-g (-u)) u := by
      have hNeg : HasDerivAt (fun t : ℝ => -t) (-1) u := (hasDerivAt_id u).neg
      simpa only [Function.comp_def, smul_eq_mul, neg_mul, one_mul] using (hg (-u)).scomp u hNeg
    have hright := (hg u).const_sub (1 : ℝ)
    have hEq : (fun t : ℝ => G (-t)) = (fun t => 1 - G t) := funext hs
    rw [hEq] at hleft
    exact neg_inj.mp (hleft.unique hright)
  have hp := (hG₀ u).ne'
  have hq : 1 - G u ≠ 0 := by linarith [hG₁ u]
  rcases hy with rfl | rfl
  · norm_num [hs, hgEven, div_pow]
    field_simp
  · norm_num [div_pow]
    field_simp

/-- ECON Result (25.7 score square identity and logit variance formula).
The response-indicator expansion gives the generic score identity. For the logistic
link the square of the score multiplier is the squared response residual. -/
theorem result_25_7_score_square_identity_logit
    {G g : ℝ → ℝ} (hG₀ : ∀ t, 0 < G t) (hG₁ : ∀ t, G t < 1)
    (hs : ∀ t, G (-t) = 1 - G t) (hg : ∀ t, HasDerivAt G (g t) t)
    {u y : ℝ} (hy : y = 0 ∨ y = 1) :
    ((g ((2 * y - 1) * u) / G ((2 * y - 1) * u)) ^ 2 =
      g u ^ 2 / G u ^ 2 * y + g u ^ 2 / (1 - G u) ^ 2 * (1 - y)) ∧
    ((g ((2 * y - 1) * u) / G ((2 * y - 1) * u)) ^ 2 =
      g u ^ 2 * (y - G u) ^ 2 / (G u ^ 2 * (1 - G u) ^ 2)) ∧
    (deriv Real.sigmoid ((2 * y - 1) * u) / Real.sigmoid ((2 * y - 1) * u)) ^ 2 =
      (y - Real.sigmoid u) ^ 2 := by
  obtain ⟨h1, h2⟩ := score_square hG₀ hG₁ hs hg u y hy
  refine ⟨h1, h2, ?_⟩
  have h := (score_square Real.sigmoid_pos Real.sigmoid_lt_one Real.sigmoid_neg
      Real.hasDerivAt_sigmoid u y hy).2
  rw [Real.deriv_sigmoid]
  change _ = (y - Real.sigmoid u) ^ 2
  rw [h]
  have hp := (Real.sigmoid_pos u).ne'
  have hq : 1 - Real.sigmoid u ≠ 0 := by linarith [Real.sigmoid_lt_one u]
  field_simp

section Information

/-- ECON Result (25.7 asymptotic covariance simplification under correct specification).
The conditional information for a correctly specified binary link. -/
def Link.information : Link → ℝ → ℝ
  | .logit => fun t => Real.sigmoid t * (1 - Real.sigmoid t)
  | .probit => fun t => invMills t * invMills (-t)

private lemma Link.score_continuous (L : Link) : Continuous L.score :=
  continuous_iff_continuousAt.mpr fun t => (L.hasDerivAt_score t).continuousAt

private lemma Link.curvature_continuous (L : Link) : Continuous L.curvature := by
  cases L with
  | logit =>
    have h : Continuous Real.sigmoid :=
      continuous_iff_continuousAt.mpr fun t => (Real.hasDerivAt_sigmoid t).continuousAt
    exact h.mul (continuous_const.sub h)
  | probit =>
    have h := Link.probit.score_continuous
    change Continuous invMills at h
    exact h.mul (continuous_id.add h)

private lemma logit_curvature_le_quarter (t : ℝ) : Link.logit.curvature t ≤ 1 / 4 := by
  change Real.sigmoid t * (1 - Real.sigmoid t) ≤ 1 / 4
  nlinarith only [sq_nonneg (Real.sigmoid t - 1 / 2)]

private lemma Link.curvature_le_one (L : Link) (t : ℝ) : L.curvature t ≤ 1 := by
  cases L with
  | logit => exact (logit_curvature_le_quarter t).trans (by norm_num)
  | probit =>
    have h := (theorem_5_7.2.2.2.2.2.2.1 t).2.1
    change invMills t * (t + invMills t) ≤ 1
    linarith only [show -1 < -(invMills t * (t + invMills t)) by simpa only [neg_mul] using h]

private lemma Link.information_eq (L : Link) (t : ℝ) :
    L.value t * L.score t ^ 2 + (1 - L.value t) * L.score (-t) ^ 2 = L.information t ∧
    L.value t * L.curvature t + (1 - L.value t) * L.curvature (-t) = L.information t := by
  cases L with
  | logit =>
    simp only [Link.value, Link.score, Link.curvature, Link.information, Real.sigmoid_neg]
    constructor <;> ring
  | probit =>
    have hp := (stdNormalCDF_pos t).ne'
    have hq := (sub_pos.mpr (stdNormalCDF_lt_one t)).ne'
    have hPSE := theorem_5_7.1 t
    simp only [Link.value, Link.score, Link.curvature, Link.information, hPSE]
    unfold invMills
    constructor <;> field_simp <;> ring

private lemma Link.information_bounds (L : Link) (t : ℝ) :
    0 ≤ L.information t ∧ L.information t ≤ 1 := by
  rw [← (L.information_eq t).2]
  have hp := (L.value_pos t).le
  have hq := sub_nonneg.mpr (L.value_lt_one t).le
  refine ⟨add_nonneg (mul_nonneg hp (L.curvature_pos t).le)
    (mul_nonneg hq (L.curvature_pos (-t)).le), ?_⟩
  calc
    _ ≤ L.value t * 1 + (1 - L.value t) * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left (L.curvature_le_one t) hp)
        (mul_le_mul_of_nonneg_left (L.curvature_le_one (-t)) hq)
    _ = _ := by ring

private lemma condExp_binary_mix {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {Y A B p : Ω → ℝ} (hY : AEMeasurable Y μ)
    (hBinary : ∀ᵐ ω ∂μ, Y ω = 0 ∨ Y ω = 1)
    (hA : StronglyMeasurable[m] A) (hB : StronglyMeasurable[m] B)
    (hAInt : Integrable A μ) (hBInt : Integrable B μ)
    (hp : μ[Y | m] =ᵐ[μ] p) :
    μ[A * Y + B * (1 - Y) | m] =ᵐ[μ] fun ω => A ω * p ω + B ω * (1 - p ω) := by
  have hYInt : Integrable Y μ := (integrable_const (1 : ℝ)).mono'
    hY.aestronglyMeasurable (hBinary.mono fun ω hω => by rcases hω with h | h <;> simp [h])
  have hY' : Integrable (1 - Y) μ := (integrable_const (1 : ℝ)).sub hYInt
  have hAY : Integrable (A * Y) μ := hAInt.norm.mono'
    (hAInt.aestronglyMeasurable.mul hYInt.aestronglyMeasurable) (by
      filter_upwards [hBinary] with ω hω
      rcases hω with h | h <;> simp [h])
  have hBY : Integrable (B * (1 - Y)) μ := hBInt.norm.mono'
    (hBInt.aestronglyMeasurable.mul hY'.aestronglyMeasurable) (by
      filter_upwards [hBinary] with ω hω
      rcases hω with h | h <;> simp [h])
  filter_upwards [condExp_add hAY hBY m,
    condExp_mul_of_stronglyMeasurable_left hA hAY hYInt,
    condExp_mul_of_stronglyMeasurable_left hB hBY hY',
    condExp_sub (integrable_const (1 : ℝ)) hYInt m, hp] with ω hSum hPullA hPullB hComp hP
  simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply] at hSum hPullA hPullB hComp
  change μ[1 - Y | m] ω = μ[(1 : Ω → ℝ) | m] ω - μ[Y | m] ω at hComp
  have hOne : μ[(1 : Ω → ℝ) | m] = 1 := condExp_const hm (μ := μ) (1 : ℝ)
  rw [hSum, hPullA, hPullB, hComp, hP, hOne, Pi.one_apply]

set_option maxHeartbeats 1000000 in
private lemma binary_information_conditional {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    (L : Link) {Y x : Ω → ℝ} (hY : AEMeasurable Y μ)
    (hBinary : ∀ᵐ ω ∂μ, Y ω = 0 ∨ Y ω = 1)
    (hx : Measurable[m] x) (hxLp : MemLp x 2 μ)
    (hp : μ[Y | m] =ᵐ[μ] fun ω => L.value (x ω)) :
    let z := fun ω => (2 * Y ω - 1) * x ω
    Integrable (fun ω => L.score (z ω) ^ 2) μ ∧
    Integrable (fun ω => L.curvature (z ω)) μ ∧
    (μ[(fun ω => L.score (z ω) ^ 2) | m] =ᵐ[μ] fun ω => L.information (x ω)) ∧
    (μ[(fun ω => L.curvature (z ω)) | m] =ᵐ[μ] fun ω => L.information (x ω)) := by
  let p := fun ω => L.value (x ω)
  let scoreA := fun ω => L.score (x ω) ^ 2
  let scoreB := fun ω => L.score (-x ω) ^ 2
  let curvA := fun ω => L.curvature (x ω)
  let curvB := fun ω => L.curvature (-x ω)
  have hSA : StronglyMeasurable[m] scoreA :=
    ((L.score_continuous.measurable.comp hx).pow_const 2).stronglyMeasurable
  have hSB : StronglyMeasurable[m] scoreB :=
    ((L.score_continuous.measurable.comp hx.neg).pow_const 2).stronglyMeasurable
  have hCA : StronglyMeasurable[m] curvA :=
    (L.curvature_continuous.measurable.comp hx).stronglyMeasurable
  have hCB : StronglyMeasurable[m] curvB :=
    (L.curvature_continuous.measurable.comp hx.neg).stronglyMeasurable
  have hScoreBound (t : ℝ) : |L.score t| ≤ 1 + |t| := by
    have h := score_bound L (le_rfl : |t| ≤ |t|)
    rw [Real.norm_eq_abs] at h
    cases L with
    | logit => exact h.trans (by dsimp [slopeBound]; linarith only [abs_nonneg t])
    | probit => exact h
  have hInt : Integrable (fun ω => (1 + |x ω|) ^ 2) μ := by
    have hAbs : Integrable (fun ω => |x ω|) μ := (hxLp.integrable (by norm_num)).abs
    have hSq : Integrable (fun ω => x ω ^ 2) μ := hxLp.integrable_sq
    convert (integrable_const (1 : ℝ)).add ((hAbs.const_mul 2).add hSq) using 1
    funext ω
    change (1 + |x ω|) ^ 2 = 1 + (2 * |x ω| + x ω ^ 2)
    nlinarith [sq_abs (x ω)]
  have hSAInt : Integrable scoreA μ := hInt.mono'
    (hSA.mono hm).aestronglyMeasurable (Eventually.of_forall fun ω => by
      change ‖L.score (x ω) ^ 2‖ ≤ (1 + |x ω|) ^ 2
      rw [norm_pow, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hScoreBound _) 2)
  have hSBInt : Integrable scoreB μ := hInt.mono'
    (hSB.mono hm).aestronglyMeasurable (Eventually.of_forall fun ω => by
      change ‖L.score (-x ω) ^ 2‖ ≤ (1 + |x ω|) ^ 2
      rw [norm_pow, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (by simpa only [abs_neg] using hScoreBound (-x ω)) 2)
  have hCAInt : Integrable curvA μ := (integrable_const 1).mono'
    (hCA.mono hm).aestronglyMeasurable (Eventually.of_forall fun ω => by
      change ‖L.curvature (x ω)‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_pos (L.curvature_pos _)]
      exact L.curvature_le_one _)
  have hCBInt : Integrable curvB μ := (integrable_const 1).mono'
    (hCB.mono hm).aestronglyMeasurable (Eventually.of_forall fun ω => by
      change ‖L.curvature (-x ω)‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_pos (L.curvature_pos _)]
      exact L.curvature_le_one _)
  have hMix (f : ℝ → ℝ) : (fun ω => f ((2 * Y ω - 1) * x ω)) =ᵐ[μ]
      (fun ω => f (x ω)) * Y + (fun ω => f (-x ω)) * (1 - Y) := by
    filter_upwards [hBinary] with ω hω
    rcases hω with h | h <;> norm_num [h]
  have hWeighted {A B : Ω → ℝ} (hA : Integrable A μ) (hB : Integrable B μ) :
      Integrable (A * Y + B * (1 - Y)) μ := by
    have hAE := hY.aestronglyMeasurable
    apply Integrable.add
    · exact hA.norm.mono' (hA.aestronglyMeasurable.mul hAE) (by
        filter_upwards [hBinary] with ω hω
        rcases hω with h | h <;> simp [h])
    · exact hB.norm.mono' (hB.aestronglyMeasurable.mul (aestronglyMeasurable_const.sub hAE)) (by
        filter_upwards [hBinary] with ω hω
        rcases hω with h | h <;> simp [h])
  dsimp only
  refine ⟨(hWeighted hSAInt hSBInt).congr (hMix fun t => L.score t ^ 2).symm,
    (hWeighted hCAInt hCBInt).congr (hMix L.curvature).symm, ?_, ?_⟩
  · refine (condExp_congr_ae (m := m) (hMix fun t => L.score t ^ 2)).trans ?_
    exact (condExp_binary_mix (m₀ := m₀) (m := m) (μ := μ)
      hm hY hBinary hSA hSB hSAInt hSBInt hp).trans
      (Eventually.of_forall fun ω => by
        change L.score (x ω) ^ 2 * L.value (x ω) +
          L.score (-x ω) ^ 2 * (1 - L.value (x ω)) = _
        rw [mul_comm (L.score (x ω) ^ 2), mul_comm (L.score (-x ω) ^ 2)]
        exact (L.information_eq (x ω)).1)
  · refine (condExp_congr_ae (m := m) (hMix L.curvature)).trans ?_
    exact (condExp_binary_mix (m₀ := m₀) (m := m) (μ := μ)
      hm hY hBinary hCA hCB hCAInt hCBInt hp).trans
      (Eventually.of_forall fun ω => by
        change L.curvature (x ω) * L.value (x ω) +
          L.curvature (-x ω) * (1 - L.value (x ω)) = _
        rw [mul_comm (L.curvature (x ω)), mul_comm (L.curvature (-x ω))]
        exact (L.information_eq (x ω)).2)

private lemma integrate_nonneg_conditional_weight {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {f k w : Ω → ℝ} (hf : Integrable f μ) (hfn : ∀ ω, 0 ≤ f ω)
    (hk : Measurable[m] k) (hkn : ∀ ω, 0 ≤ k ω)
    (hw : Measurable[m] w) (hwn : ∀ ω, 0 ≤ w ω)
    (hCond : μ[f | m] =ᵐ[μ] k) (hWK : Integrable (w * k) μ) :
    Integrable (w * f) μ ∧ (∫ ω, w ω * f ω ∂μ) = ∫ ω, w ω * k ω ∂μ := by
  let cut (n : ℕ) (ω : Ω) := min (n : ℝ) (w ω)
  have hCut (n : ℕ) : Measurable[m] (cut n) := measurable_const.min hw
  have hCutPos (n : ℕ) (ω : Ω) : 0 ≤ cut n ω := le_min (Nat.cast_nonneg n) (hwn ω)
  have hCutF (n : ℕ) : Integrable (cut n * f) μ := (hf.norm.const_mul (n : ℝ)).mono'
    ((hCut n).stronglyMeasurable.mono hm |>.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Eventually.of_forall fun ω => by
      rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs (cut n ω), abs_of_nonneg (hCutPos n ω)]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))
  have hCutK (n : ℕ) : Integrable (cut n * k) μ := hWK.norm.mono'
    ((hCut n).stronglyMeasurable.mono hm |>.aestronglyMeasurable.mul
      (hk.stronglyMeasurable.mono hm).aestronglyMeasurable)
    (Eventually.of_forall fun ω => by
      simp only [Pi.mul_apply, norm_mul, Real.norm_eq_abs]
      rw [abs_of_nonneg (hCutPos n ω), abs_of_nonneg (hwn ω)]
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _))
  have hEq (n : ℕ) : (∫ ω, cut n ω * f ω ∂μ) = ∫ ω, cut n ω * k ω ∂μ := by
    rw [show (fun ω => cut n ω * f ω) = cut n * f from rfl, ← integral_condExp hm]
    exact integral_congr_ae
      ((condExp_mul_of_stronglyMeasurable_left (hCut n).stronglyMeasurable (hCutF n) hf).trans
        (hCond.mono fun ω hω => by simp only [Pi.mul_apply, hω]))
  have hEqL (n : ℕ) : (∫⁻ ω, ENNReal.ofReal (cut n ω * f ω) ∂μ) =
      ∫⁻ ω, ENNReal.ofReal (cut n ω * k ω) ∂μ := by
    change (∫⁻ ω, ENNReal.ofReal ((cut n * f) ω) ∂μ) =
      ∫⁻ ω, ENNReal.ofReal ((cut n * k) ω) ∂μ
    rw [← ofReal_integral_eq_lintegral_ofReal (hCutF n)
        (Eventually.of_forall fun ω => mul_nonneg (hCutPos n ω) (hfn ω)),
      ← ofReal_integral_eq_lintegral_ofReal (hCutK n)
        (Eventually.of_forall fun ω => mul_nonneg (hCutPos n ω) (hkn ω))]
    exact congrArg ENNReal.ofReal (hEq n)
  have hConv (Z : Ω → ℝ) (hZ : AEMeasurable Z μ) (hZ0 : ∀ ω, 0 ≤ Z ω) :
      Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (cut n ω * Z ω) ∂μ) atTop
        (𝓝 (∫⁻ ω, ENNReal.ofReal (w ω * Z ω) ∂μ)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone (fun n => ?_) ?_ ?_
    · exact (((hCut n).mono hm le_rfl).aemeasurable.mul hZ).ennreal_ofReal
    · exact Eventually.of_forall fun ω _ _ hij => ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (min_le_min_right _ (Nat.cast_le.mpr hij)) (hZ0 ω))
    · refine Eventually.of_forall fun ω => ?_
      obtain ⟨N, hN⟩ := exists_nat_ge (w ω)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
      rw [show cut n ω = w ω from min_eq_right (hN.trans (Nat.cast_le.mpr hn))]
  have hLF := hConv f hf.aemeasurable hfn
  have hLK := hConv k (hk.mono hm le_rfl).aemeasurable hkn
  simp_rw [hEqL] at hLF
  have hE := tendsto_nhds_unique hLF hLK
  have hWX : Integrable (w * f) μ := by
    refine ⟨(hw.stronglyMeasurable.mono hm).aestronglyMeasurable.mul hf.aestronglyMeasurable, ?_⟩
    apply (hasFiniteIntegral_iff_ofReal (f := w * f)
      (Eventually.of_forall fun ω => mul_nonneg (hwn ω) (hfn ω))).2
    change (∫⁻ ω, ENNReal.ofReal (w ω * f ω) ∂μ) < ∞
    rw [hE]
    exact (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun ω => mul_nonneg (hwn ω) (hkn ω))).mp hWK.2
  refine ⟨hWX, ?_⟩
  change (∫ ω, (w * f) ω ∂μ) = ∫ ω, (w * k) ω ∂μ
  rw [integral_eq_lintegral_of_nonneg_ae (f := w * f)
      (Eventually.of_forall fun ω => mul_nonneg (hwn ω) (hfn ω)) hWX.1,
    integral_eq_lintegral_of_nonneg_ae (f := w * k)
      (Eventually.of_forall fun ω => mul_nonneg (hwn ω) (hkn ω)) hWK.1]
  exact congrArg ENNReal.toReal hE

private lemma integrate_conditional_weight {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {f k w : Ω → ℝ} (hf : Integrable f μ) (hfn : ∀ ω, 0 ≤ f ω)
    (hk : Measurable[m] k) (hkn : ∀ ω, 0 ≤ k ω) (hk₁ : ∀ ω, k ω ≤ 1)
    (hw : Measurable[m] w) (hWInt : Integrable w μ)
    (hCond : μ[f | m] =ᵐ[μ] k) :
    Integrable (w * f) μ ∧ (∫ ω, w ω * f ω ∂μ) = ∫ ω, w ω * k ω ∂μ := by
  let p := fun ω => max (w ω) 0
  let n := fun ω => max (-w ω) 0
  have hp : Measurable[m] p := hw.max measurable_const
  have hn : Measurable[m] n := hw.neg.max measurable_const
  have hPos (u : Ω → ℝ) (hu : Measurable[m] u) (hun : ∀ ω, 0 ≤ u ω)
      (hub : ∀ ω, u ω ≤ ‖w ω‖) :
      Integrable (u * k) μ := hWInt.norm.mono'
    (((hu.mul hk).mono hm le_rfl).aestronglyMeasurable) (Eventually.of_forall fun ω => by
      rw [Pi.mul_apply, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hun ω) (hkn ω))]
      exact (mul_le_of_le_one_right (hun ω) (hk₁ ω)).trans (hub ω))
  have hP := integrate_nonneg_conditional_weight (m₀ := m₀) (m := m) (μ := μ)
    (f := f) (k := k) (w := p) hm hf hfn hk hkn hp
    (fun ω => le_max_right _ _) hCond
    (hPos p hp (fun ω => le_max_right _ _) fun ω => by
      rw [Real.norm_eq_abs]
      exact max_le (le_abs_self _) (abs_nonneg _))
  have hN := integrate_nonneg_conditional_weight (m₀ := m₀) (m := m) (μ := μ)
    (f := f) (k := k) (w := n) hm hf hfn hk hkn hn
    (fun ω => le_max_right _ _) hCond
    (hPos n hn (fun ω => le_max_right _ _) fun ω => by
      rw [Real.norm_eq_abs]
      exact max_le (neg_le_abs _) (abs_nonneg _))
  have hSplit : p - n = w := by
    funext ω
    by_cases h : 0 ≤ w ω
    · simp only [p, n, Pi.sub_apply, max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · have hn' := le_of_not_ge h
      simp only [p, n, Pi.sub_apply, max_eq_right hn', max_eq_left (neg_nonneg.mpr hn'),
        zero_sub, neg_neg]
  have hPF : p * f - n * f = w * f := by rw [← sub_mul, hSplit]
  have hPK : p * k - n * k = w * k := by rw [← sub_mul, hSplit]
  refine ⟨hPF ▸ hP.1.sub hN.1, ?_⟩
  have hPKi := hPos p hp (fun ω => le_max_right _ _) fun ω => by
    rw [Real.norm_eq_abs]; exact max_le (le_abs_self _) (abs_nonneg _)
  have hNKi := hPos n hn (fun ω => le_max_right _ _) fun ω => by
    rw [Real.norm_eq_abs]; exact max_le (neg_le_abs _) (abs_nonneg _)
  calc
    (∫ ω, w ω * f ω ∂μ) = ∫ ω, (p * f - n * f) ω ∂μ := by rw [hPF]; rfl
    _ = (∫ ω, p ω * f ω ∂μ) - ∫ ω, n ω * f ω ∂μ := integral_sub' hP.1 hN.1
    _ = (∫ ω, p ω * k ω ∂μ) - ∫ ω, n ω * k ω ∂μ := by rw [hP.2, hN.2]
    _ = ∫ ω, (p * k - n * k) ω ∂μ := (integral_sub' hPKi hNKi).symm
    _ = ∫ ω, w ω * k ω ∂μ := by rw [hPK]; rfl

/-- ECON Result (25.7 score square identity and logit variance formula).
Embed a binary response into the real-valued outcome used for moments. -/
def responseNumber (b : Bool) : ℝ := if b then 1 else 0

/-- ECON Result (25.7 asymptotic covariance simplification under correct specification).
The negative population Hessian in finite-dimensional regression coordinates. -/
def curvatureMatrix {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (L : Link) (μ : Measure Ω) (W : Ω → Bool × EuclideanSpace ℝ (Fin d))
    (β : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => ∫ ω, (W ω).2 i * (W ω).2 j *
    L.curvature ⟪signedRegressor (W ω), β⟫_ℝ ∂μ

/-- ECON Result (25.7 score square identity and logit variance formula).
The second-moment matrix of the individual likelihood score. -/
def scoreVarianceMatrix {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (L : Link) (μ : Measure Ω) (W : Ω → Bool × EuclideanSpace ℝ (Fin d))
    (β : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => ∫ ω, (W ω).2 i * (W ω).2 j * L.score ⟪signedRegressor (W ω), β⟫_ℝ ^ 2 ∂μ

/-- ECON Result (25.7 score square identity and logit variance formula).
The logit score variance takes the weighted squared-residual form. -/
theorem logit_score_variance_eq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (W : Ω → Bool × EuclideanSpace ℝ (Fin d))
    (β : EuclideanSpace ℝ (Fin d)) :
    scoreVarianceMatrix .logit μ W β = fun i j =>
      ∫ ω, (W ω).2 i * (W ω).2 j * (responseNumber (W ω).1 -
        Real.sigmoid ⟪(W ω).2, β⟫_ℝ) ^ 2 ∂μ := by
  ext i j
  apply integral_congr_ae
  refine Eventually.of_forall fun ω => ?_
  dsimp only
  rcases W ω with ⟨b, x⟩
  cases b <;> simp [signedRegressor, Link.score, inner_neg_left, responseNumber, Real.sigmoid_neg]

private lemma information_continuous (L : Link) : Continuous L.information := by
  cases L with
  | logit => exact Link.logit.curvature_continuous
  | probit =>
    have h := Link.probit.score_continuous
    change Continuous invMills at h
    exact h.mul (h.comp continuous_neg)

/-- ECON Result (25.7 asymptotic covariance simplification under correct specification).
Correct specification gives equality of the conditional score and curvature
moments, equality of the population matrices, and the inverse curvature
matrix for the sandwich covariance. -/
theorem result_25_7_asymptotic_covariance_simplification_correct
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    (L : Link) (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → Bool)
    (β : EuclideanSpace ℝ (Fin d))
    (hX : Measurable X) (hY : Measurable Y) (hM : MemLp X 2 μ)
    (hCorrect : μ[responseNumber ∘ Y | (inferInstance : MeasurableSpace
        (EuclideanSpace ℝ (Fin d))).comap X] =ᵐ[μ] fun ω => L.value ⟪X ω, β⟫_ℝ) :
    let W := fun ω => (Y ω, X ω)
    let z := fun ω => ⟪signedRegressor (W ω), β⟫_ℝ
    let Q := curvatureMatrix L μ W β
    let V := scoreVarianceMatrix L μ W β
    (μ[(fun ω => L.score (z ω) ^ 2) | (inferInstance : MeasurableSpace
        (EuclideanSpace ℝ (Fin d))).comap X] =ᵐ[μ]
          fun ω => L.information ⟪X ω, β⟫_ℝ) ∧
    (μ[(fun ω => L.curvature (z ω)) | (inferInstance : MeasurableSpace
        (EuclideanSpace ℝ (Fin d))).comap X] =ᵐ[μ]
          fun ω => L.information ⟪X ω, β⟫_ℝ) ∧
    V = Q ∧
    Q = (fun i j => ∫ ω, X ω i * X ω j * L.information ⟪X ω, β⟫_ℝ ∂μ) ∧
    (Q.PosDef → Q⁻¹ * V * Q⁻¹ = Q⁻¹) := by
  let W := fun ω => (Y ω, X ω)
  let x := fun ω => ⟪X ω, β⟫_ℝ
  let z := fun ω => ⟪signedRegressor (W ω), β⟫_ℝ
  let XSpace : MeasurableSpace (EuclideanSpace ℝ (Fin d)) := inferInstance
  have hm : XSpace.comap X ≤ ‹MeasurableSpace Ω› := hX.comap_le
  have hβFun : (fun a : EuclideanSpace ℝ (Fin d) => ⟪a, β⟫_ℝ) = innerSL ℝ β := by
    funext a
    exact real_inner_comm _ _
  have hx : Measurable[XSpace.comap X] x := by
    change Measurable[XSpace.comap X] ((fun a : EuclideanSpace ℝ (Fin d) => ⟪a, β⟫_ℝ) ∘ X)
    rw [hβFun]
    exact (innerSL ℝ β).continuous.measurable.comp (comap_measurable X)
  have hxLp : MemLp x 2 μ := by
    change MemLp ((fun a : EuclideanSpace ℝ (Fin d) => ⟪a, β⟫_ℝ) ∘ X) 2 μ
    rw [hβFun]
    exact (innerSL ℝ β).comp_memLp' hM
  have hy : Measurable (responseNumber ∘ Y) := Measurable.of_discrete.comp hY
  have hyBin : ∀ᵐ ω ∂μ, (responseNumber ∘ Y) ω = 0 ∨ (responseNumber ∘ Y) ω = 1 := by
    refine Eventually.of_forall fun ω => ?_
    cases Y ω <;> simp [responseNumber]
  have hzEq (ω : Ω) : (2 * (responseNumber ∘ Y) ω - 1) * x ω = z ω := by
    by_cases h : Y ω = true <;>
      norm_num [x, z, W, responseNumber, signedRegressor, inner_neg_left, h]
  obtain ⟨hScoreInt, hCurvInt, hScore, hCurv⟩ :=
    binary_information_conditional hm L hy.aemeasurable hyBin hx hxLp hCorrect
  simp_rw [hzEq] at hScoreInt hCurvInt hScore hCurv
  let Q := curvatureMatrix L μ W β
  let V := scoreVarianceMatrix L μ W β
  let I : Matrix (Fin d) (Fin d) ℝ := fun i j => ∫ ω, X ω i * X ω j * L.information (x ω) ∂μ
  have hK : Measurable[XSpace.comap X] (L.information ∘ x) :=
    (information_continuous L).measurable.comp hx
  have hBounds (ω : Ω) := L.information_bounds (x ω)
  have hXY (i j : Fin d) : Measurable[XSpace.comap X] (fun ω => X ω i * X ω j) :=
    ((PiLp.continuous_apply 2 _ i).measurable.comp (comap_measurable X)).mul
      ((PiLp.continuous_apply 2 _ j).measurable.comp (comap_measurable X))
  have hInt (i j : Fin d) : Integrable (fun ω => X ω i * X ω j) μ :=
    (hM.eval_piLp i).integrable_mul (hM.eval_piLp j)
  have hVI : V = I := by
    ext i j
    exact (integrate_conditional_weight hm hScoreInt (fun ω => sq_nonneg _) hK
      (fun ω => (hBounds ω).1) (fun ω => (hBounds ω).2) (hXY i j) (hInt i j) hScore).2
  have hQI : Q = I := by
    ext i j
    exact (integrate_conditional_weight hm hCurvInt (fun ω => (L.curvature_pos _).le) hK
      (fun ω => (hBounds ω).1) (fun ω => (hBounds ω).2) (hXY i j) (hInt i j) hCurv).2
  refine ⟨hScore, hCurv, hVI.trans hQI.symm, hQI, fun hQ => ?_⟩
  change Q⁻¹ * V * Q⁻¹ = Q⁻¹
  have hQdet := (Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit
  rw [hVI.trans hQI.symm, Matrix.nonsing_inv_mul _ hQdet, one_mul]

end Information

section SmoothLikelihood

open InnerProductSpace
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 200000

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

private def negativeScore (L : Link) (β : E) (obs : Bool × E) : E :=
  -L.score ⟪signedRegressor obs, β⟫_ℝ • signedRegressor obs

private def scoreDerivative (L : Link) (β : E) (obs : Bool × E) : E →L[ℝ] E :=
  L.curvature ⟪signedRegressor obs, β⟫_ℝ •
    (innerSL ℝ (signedRegressor obs)).smulRight (signedRegressor obs)

private lemma signedRegressor_norm (obs : Bool × E) : ‖signedRegressor obs‖ = ‖obs.2‖ := by
  rcases obs with ⟨b, x⟩
  cases b <;> simp [signedRegressor]

private lemma negativeScore_measurable (L : Link) :
    Measurable (fun p : E × (Bool × E) => negativeScore L p.1 p.2) := by
  have hZ : Measurable (fun p : E × (Bool × E) => signedRegressor p.2) :=
    measurable_signedRegressor.comp measurable_snd
  have hInner : Continuous (fun p : E × E => ⟪p.1, p.2⟫_ℝ) :=
    continuous_fst.inner continuous_snd
  exact ((L.score_continuous.measurable.comp
    (hInner.measurable.comp (hZ.prodMk measurable_fst))).neg).smul hZ

private lemma signedIndex_measurable (β : E) :
    Measurable (fun obs : Bool × E => ⟪signedRegressor obs, β⟫_ℝ) := by
  have hEq : (fun obs : Bool × E => ⟪signedRegressor obs, β⟫_ℝ) =
      (innerSL ℝ β) ∘ signedRegressor := by
    funext obs
    exact real_inner_comm _ _
  rw [hEq]
  exact (innerSL ℝ β).continuous.measurable.comp measurable_signedRegressor

private lemma contribution_hasFDerivAt (L : Link) (β : E) (obs : Bool × E) :
    HasFDerivAt (fun b => -contribution L obs b) (innerSL ℝ (negativeScore L β obs)) β := by
  let z := signedRegressor obs
  let l := innerSL ℝ z
  have h := ((L.hasDerivAt_log ⟪z, β⟫_ℝ).neg).comp_hasFDerivAt β l.hasFDerivAt
  have hD : innerSL ℝ (negativeScore L β obs) = -L.score ⟪z, β⟫_ℝ • l := by
    ext1 b
    change ⟪(-L.score ⟪z, β⟫_ℝ) • z, b⟫_ℝ =
      (-L.score ⟪z, β⟫_ℝ) * ⟪z, b⟫_ℝ
    rw [real_inner_smul_left]
  rw [hD]
  exact h

private lemma negativeScore_hasFDerivAt (L : Link) (β : E) (obs : Bool × E) :
    HasFDerivAt (fun b => negativeScore L b obs) (scoreDerivative L β obs) β := by
  let z := signedRegressor obs
  let l := innerSL ℝ z
  have h := (((L.hasDerivAt_score ⟪z, β⟫_ℝ).neg).congr_deriv (neg_neg _)).comp_hasFDerivAt
    β l.hasFDerivAt
  have hD : scoreDerivative L β obs = (L.curvature ⟪z, β⟫_ℝ • l).smulRight z := by
    ext1 b
    change L.curvature ⟪z, β⟫_ℝ • (l b • z) = (L.curvature ⟪z, β⟫_ℝ * l b) • z
    exact (mul_smul _ _ _).symm
  rw [hD]
  exact h.smul_const z

private lemma scoreDerivative_measurable (L : Link) (β : E) :
    Measurable (scoreDerivative L β) := by
  have hRank : Continuous (fun z : E => (innerSL ℝ z).smulRight z) :=
    ((ContinuousLinearMap.smulRightL ℝ E E).continuous.comp
      (innerSL ℝ).continuous).clm_apply continuous_id
  have hC : Measurable (fun obs : Bool × E => L.curvature ⟪signedRegressor obs, β⟫_ℝ) :=
    L.curvature_continuous.measurable.comp (signedIndex_measurable β)
  exact hC.smul (hRank.measurable.comp measurable_signedRegressor)

private lemma scoreDerivative_bound (L : Link) (β : E) (obs : Bool × E) :
    ‖scoreDerivative L β obs‖ ≤ ‖obs.2‖ ^ 2 := by
  unfold scoreDerivative
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (L.curvature_pos _),
    ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, signedRegressor_norm]
  rw [← sq]
  exact mul_le_of_le_one_left (sq_nonneg _) (L.curvature_le_one _)

private lemma negativeScore_lip (L : Link) (β t : E) (obs : Bool × E) :
    ‖negativeScore L β obs - negativeScore L t obs‖ ≤ ‖obs.2‖ ^ 2 * ‖β - t‖ := by
  let g := fun b => negativeScore L b obs
  exact Convex.norm_image_sub_le_of_norm_fderiv_le
    (f := g) (fun b _ => (negativeScore_hasFDerivAt L b obs).differentiableAt)
    (fun b _ => by
      rw [(negativeScore_hasFDerivAt L b obs).fderiv]
      exact scoreDerivative_bound L b obs)
    (convex_univ : Convex ℝ (univ : Set E)) (mem_univ t) (mem_univ β)

private lemma negativeScore_bound (L : Link) (β : E) (obs : Bool × E) :
    ‖negativeScore L β obs‖ ≤ ‖obs.2‖ + ‖β‖ * ‖obs.2‖ ^ 2 := by
  let t := ⟪signedRegressor obs, β⟫_ℝ
  have ht : |t| ≤ ‖obs.2‖ * ‖β‖ := by
    simpa only [signedRegressor_norm] using
      abs_real_inner_le_norm (signedRegressor obs) β
  have hs := score_bound L ht
  have hs' : ‖L.score t‖ ≤ 1 + ‖obs.2‖ * ‖β‖ := by
    cases L with
    | logit =>
      exact hs.trans (by dsimp [slopeBound]; linarith only [mul_nonneg (norm_nonneg obs.2) (norm_nonneg β)])
    | probit => exact hs
  unfold negativeScore
  rw [norm_smul, norm_neg, signedRegressor_norm]
  calc
    _ ≤ (1 + ‖obs.2‖ * ‖β‖) * ‖obs.2‖ := mul_le_mul_of_nonneg_right hs' (norm_nonneg _)
    _ = _ := by ring

private lemma negativeScore_measurable_fixed (L : Link) (β : E) :
    Measurable (negativeScore L β) := by
  change Measurable (fun obs : Bool × E =>
    (-L.score ⟪signedRegressor obs, β⟫_ℝ) • signedRegressor obs)
  exact (L.score_continuous.measurable.comp (signedIndex_measurable β)).neg.smul
    measurable_signedRegressor

private lemma signedRegressor_coordinate_product (obs : Bool × E) (i j : Fin d) :
    signedRegressor obs i * signedRegressor obs j = obs.2 i * obs.2 j := by
  rcases obs with ⟨b, x⟩
  cases b <;> simp [signedRegressor]

private lemma euclid_coordinate_measurable (i : Fin d) : Measurable (fun x : E => x i) :=
  (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).measurable

private lemma negativeScore_integrable (L : Link) (β : E)
    {ν : Measure (Bool × E)} [IsProbabilityMeasure ν]
    (hX : MemLp (Prod.snd : Bool × E → E) 2 ν) :
    Integrable (negativeScore L β) ν := by
  have h1 := (hX.integrable (by norm_num)).norm
  have h2 := (hX.integrable_norm_pow' (p := 2)).const_mul ‖β‖
  exact (h1.add h2).mono' (negativeScore_measurable_fixed L β).aestronglyMeasurable
    (Eventually.of_forall (negativeScore_bound L β))

private lemma population_negative_gradient (L : Link) (β : E)
    {ν : Measure (Bool × E)} [IsProbabilityMeasure ν]
    (hX : MemLp (Prod.snd : Bool × E → E) 2 ν) :
    gradient (Hansen_METRICS.Ch22.populationCriterion ν fun obs b => -contribution L obs b) β =
      ∫ obs, negativeScore L β obs ∂ν := by
  let F := fun (b : E) (obs : Bool × E) => -contribution L obs b
  let J := (toDual ℝ E).toLinearIsometry
  let D := fun (b : E) (obs : Bool × E) => J (negativeScore L b obs)
  have hJ (v : E) : J v = innerSL ℝ v := by
    ext1 w
    rfl
  let R := ‖β‖ + 1
  have hb : β ∈ Metric.ball (0 : E) R := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [R]
    linarith
  have hFmeas (b : E) : AEStronglyMeasurable (F b) ν :=
    (contribution_measurable L b).neg.aestronglyMeasurable
  have hFI : Integrable (F β) ν := by
    have hL : L.moment ν (id : (Bool × E) → Bool × E) := by
      cases L with
      | logit => exact (hX.integrable (by norm_num)).norm
      | probit => exact hX
    exact (contribution_integrable measurable_id.aemeasurable hL β).neg
  have hDmeas : AEStronglyMeasurable (D β) ν :=
    (J.continuous.measurable.comp (negativeScore_measurable_fixed L β)).aestronglyMeasurable
  let bound : Bool × E → ℝ := fun obs => ‖obs.2‖ + R * ‖obs.2‖ ^ 2
  have hBoundInt : Integrable bound ν :=
    ((hX.integrable (by norm_num)).norm).add ((hX.integrable_norm_pow' (p := 2)).const_mul R)
  have hBound (obs : Bool × E) (b : E) (hb' : b ∈ Metric.ball (0 : E) R) :
      ‖D b obs‖ ≤ bound obs := by
    have hbNorm : ‖b‖ ≤ R := le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hb')
    change ‖J (negativeScore L b obs)‖ ≤ _
    rw [J.norm_map]
    exact (negativeScore_bound L b obs).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hbNorm (sq_nonneg _)))
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := F) (F' := D) (x₀ := β) (Metric.isOpen_ball.mem_nhds hb)
    (Eventually.of_forall hFmeas) hFI hDmeas (Eventually.of_forall hBound) hBoundInt
    (Eventually.of_forall fun obs b _ => by
      change HasFDerivAt (fun t => -contribution L obs t) (J (negativeScore L b obs)) b
      rw [hJ]
      exact contribution_hasFDerivAt L b obs)
  have hD : (∫ obs, D β obs ∂ν) = J (∫ obs, negativeScore L β obs ∂ν) := by
    let Jc := J.toContinuousLinearMap
    change (∫ obs, Jc (negativeScore L β obs) ∂ν) =
      Jc (∫ obs, negativeScore L β obs ∂ν)
    exact Jc.integral_comp_comm (μ := ν) (φ := negativeScore L β)
      (negativeScore_integrable L β hX)
  rw [hD] at h
  exact (hasGradientAt_iff_hasFDerivAt.mpr h).gradient

private lemma expected_score_hasFDerivAt (L : Link) (β : E)
    {ν : Measure (Bool × E)} [IsProbabilityMeasure ν]
    (hX : MemLp (Prod.snd : Bool × E → E) 2 ν) :
    HasFDerivAt (fun b => ∫ obs, negativeScore L b obs ∂ν)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (curvatureMatrix L ν id β)) β := by
  let D := scoreDerivative L β
  have hBoundInt : Integrable (fun obs : Bool × E => ‖obs.2‖ ^ 2) ν :=
    hX.integrable_norm_pow' (p := 2)
  have hDI : Integrable D ν := hBoundInt.mono' (scoreDerivative_measurable L β).aestronglyMeasurable
    (Eventually.of_forall (scoreDerivative_bound L β))
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := negativeScore L) (F' := scoreDerivative L) (x₀ := β) (s := univ) univ_mem
    (Eventually.of_forall fun b => (negativeScore_measurable_fixed L b).aestronglyMeasurable)
    (negativeScore_integrable L β hX) (scoreDerivative_measurable L β).aestronglyMeasurable
    (Eventually.of_forall fun obs b _ => scoreDerivative_bound L b obs) hBoundInt
    (Eventually.of_forall fun obs b _ => negativeScore_hasFDerivAt L b obs)
  have hD : (∫ obs, D obs ∂ν) = Matrix.toEuclideanCLM (𝕜 := ℝ) (curvatureMatrix L ν id β) := by
    let A := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)
    have hRank (v : E) :
        A.symm (rankOne ℝ v v) = Matrix.vecMulVec v.ofLp v.ofLp := by
      have h := InnerProductSpace.symm_toEuclideanLin_rankOne v v
      simp only [star_trivial] at h
      apply Matrix.toEuclideanLin.injective
      have hA : Matrix.toEuclideanLin (A.symm (rankOne ℝ v v)) = (rankOne ℝ v v).toLinearMap := by
        rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
        exact congrArg ContinuousLinearMap.toLinearMap (A.apply_symm_apply _)
      rw [hA, ← h, LinearEquiv.apply_symm_apply]
    apply A.symm.injective
    change A.symm (∫ obs, D obs ∂ν) = A.symm (A (curvatureMatrix L ν id β))
    rw [A.symm_apply_apply]
    ext i j
    let coord : (E →L[ℝ] E) →ₗ[ℝ] ℝ :=
      { toFun := fun T => A.symm T i j
        map_add' := fun s t => by rw [map_add]; rfl
        map_smul' := fun a T => by rw [map_smul]; rfl }
    let eval := coord.toContinuousLinearMap
    change eval (∫ obs, D obs ∂ν) = _
    rw [← eval.integral_comp_comm hDI]
    apply integral_congr_ae
    refine Eventually.of_forall fun obs => ?_
    let z := signedRegressor obs
    let c := L.curvature ⟪z, β⟫_ℝ
    change A.symm (c • rankOne ℝ z z) i j = obs.2 i * obs.2 j * c
    rw [map_smul, hRank]
    change c * (signedRegressor obs i * signedRegressor obs j) = _
    rw [signedRegressor_coordinate_product obs i j]
    ring
  change HasFDerivAt _ (∫ obs, D obs ∂ν) β at h
  rwa [hD] at h

private theorem choice_asymptotic_normality
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (L : Link) (W : ℕ → Ω → Bool × E) {B : Set E} (hB : IsCompact B)
    {β₀ : E} (hβ₀ : β₀ ∈ interior B)
    (hW : ∀ i, Measurable (W i)) (hInd : iIndepFun W μ)
    (hId : ∀ i, IdentDistrib (W i) (W 0) μ μ) (hMoment : MemLp (fun ω => (W 0 ω).2) 4 μ)
    (hUnique : ∀ β ∈ B, β ≠ β₀ →
      expectedLogLikelihood L μ (W 0) β < expectedLogLikelihood L μ (W 0) β₀)
    (hQ : (curvatureMatrix L μ (W 0) β₀).PosDef)
    (est : ∀ n, (Fin n → Bool × E) → E)
    (hEst : ∀ n, Measurable (fun ω => est n (fun i : Fin n => W i ω)))
    (hExact : ∀ n, ∀ᵐ ω ∂μ, let b := est n (fun i : Fin n => W i ω)
      b ∈ B ∧ IsMaxOn (averageLogLikelihood L W n ω) B b) :
    TendstoInDistribution (fun (n : ℕ) ω =>
      Real.sqrt n • (est n (fun i : Fin n => W i ω) - β₀))
      atTop id (fun _ => μ)
      (multivariateGaussian 0 ((curvatureMatrix L μ (W 0) β₀)⁻¹ *
        scoreVarianceMatrix L μ (W 0) β₀ * (curvatureMatrix L μ (W 0) β₀)⁻¹)) := by
  let ν := μ.map (W 0)
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff (hW 0).aemeasurable).2
    inferInstance
  let loss : (Bool × E) → E → ℝ := fun obs b => -contribution L obs b
  let ψ : E → Bool × E → E := negativeScore L
  let env : Bool × E → ℝ := fun obs => ‖obs.2‖ ^ 2
  let Q := curvatureMatrix L μ (W 0) β₀
  let V := scoreVarianceMatrix L μ (W 0) β₀
  let βhat : ℕ → Ω → E := fun n ω => est n (fun i : Fin n => W i ω)
  have hβ₀mem : β₀ ∈ B := interior_subset hβ₀
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hβ₀)
  have hX4 : MemLp (Prod.snd : Bool × E → E) 4 ν :=
    (memLp_map_measure_iff measurable_snd.aestronglyMeasurable (hW 0).aemeasurable).2 hMoment
  have hX2 : MemLp (Prod.snd : Bool × E → E) 2 ν :=
    hX4.mono_exponent (by norm_num)
  have hEnv : MemLp env 2 ν := by
    have h := hX4.norm_rpow_div (2 : ℝ≥0∞)
    have hExp : (4 : ℝ≥0∞) / 2 = 2 := by
      symm
      apply (ENNReal.eq_div_iff (by norm_num) (by simp)).2
      norm_num
    rw [hExp] at h
    simpa only [env, ENNReal.toReal_ofNat, Real.rpow_two] using h
  have hScore : MemLp (ψ β₀) 2 ν := by
    have hDom : MemLp (fun obs : Bool × E => ‖obs.2‖ + ‖β₀‖ * env obs) 2 ν :=
      hX2.norm.add (hEnv.const_mul ‖β₀‖)
    exact hDom.mono' (negativeScore_measurable_fixed L β₀).aestronglyMeasurable
      (Eventually.of_forall (negativeScore_bound L β₀))
  have hMom : L.moment ν (id : (Bool × E) → Bool × E) := by
    cases L with
    | logit => exact (hX2.integrable (by norm_num)).norm
    | probit => exact hX2
  have hPop (b : E) : Hansen_METRICS.Ch22.populationCriterion ν loss b =
      -expectedLogLikelihood L μ (W 0) b := by
    calc
      _ = ∫ ω, -contribution L (W 0 ω) b ∂μ :=
        integral_map (hW 0).aemeasurable
          ((contribution_measurable L b).neg.aestronglyMeasurable)
      _ = _ := integral_neg (fun ω => contribution L (W 0 ω) b)
  have hPopMin : IsMinOn (Hansen_METRICS.Ch22.populationCriterion ν loss) B β₀ := by
    apply isMinOn_iff.mpr
    intro b hb
    rw [hPop, hPop]
    by_cases h : b = β₀
    · rw [h]
    · exact neg_le_neg (hUnique b hb h).le
  have hQlaw : curvatureMatrix L ν id β₀ = Q := by
    ext i j
    change (∫ obs : Bool × E, obs.2 i * obs.2 j *
      L.curvature ⟪signedRegressor obs, β₀⟫_ℝ ∂ν) = _
    have hCoord (i : Fin d) : Measurable (fun obs : Bool × E => obs.2 i) :=
      (euclid_coordinate_measurable i).comp measurable_snd
    have hC : Measurable (fun obs : Bool × E => L.curvature ⟪signedRegressor obs, β₀⟫_ℝ) :=
      L.curvature_continuous.measurable.comp (signedIndex_measurable β₀)
    exact integral_map (hW 0).aemeasurable
      (((hCoord i).mul (hCoord j)).mul hC).aestronglyMeasurable
  have hH := expected_score_hasFDerivAt L β₀ hX2
  rw [hQlaw] at hH
  have hHess : HasFDerivAt (gradient (Hansen_METRICS.Ch22.populationCriterion ν loss))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) Q) β₀ :=
    hH.congr_of_eventuallyEq (Eventually.of_forall fun b => population_negative_gradient L b hX2)
  have hVarLaw : AsymptoticStatistics.EmpiricalProcess.psiCov ν
      (Hansen_METRICS.Ch22.coordinateScore ψ) β₀ = V := by
    ext i j
    have hCoord (i : Fin d) : Measurable (fun obs : Bool × E => ψ β₀ obs i) :=
      (euclid_coordinate_measurable i).comp (negativeScore_measurable_fixed L β₀)
    calc
      _ = ∫ ω, ψ β₀ (W 0 ω) i * ψ β₀ (W 0 ω) j ∂μ :=
        integral_map (hW 0).aemeasurable ((hCoord i).mul (hCoord j)).aestronglyMeasurable
      _ = _ := by
        apply integral_congr_ae
        refine Eventually.of_forall fun ω => ?_
        let s := L.score ⟪signedRegressor (W 0 ω), β₀⟫_ℝ
        change (-s * signedRegressor (W 0 ω) i) * (-s * signedRegressor (W 0 ω) j) =
          (W 0 ω).2 i * (W 0 ω).2 j * s ^ 2
        rw [← signedRegressor_coordinate_product (W 0 ω) i j]
        ring
  have hMomμ : L.moment μ (W 0) := by
    have hX := hMoment.mono_exponent (q := 4) (p := 2) (by norm_num)
    cases L with
    | logit => exact (hX.integrable (by norm_num)).norm
    | probit => exact hX
  have hCons : TendstoInMeasure μ βhat atTop (fun _ => β₀) := by
    refine compact_choice_consistency L W hB hβ₀mem hInd hId hMomμ hUnique βhat
      (fun _ _ => 0) (fun n => ?_) ?_
    · filter_upwards [hExact n] with ω hw
      exact ⟨hw.1, fun b hb => by
        rw [sub_zero]
        exact isMaxOn_iff.mp hw.2 b hb⟩
    · rw [tendstoInMeasure_iff_dist]
      intro ε hε
      simp [hε.not_ge]
  have hEmp (n : ℕ) (ω : Ω) (b : E) :
      (n : ℝ)⁻¹ * ∑ i : Fin n, loss (W i ω) b = -averageLogLikelihood L W n ω b := by
    unfold averageLogLikelihood loss
    rw [Finset.sum_neg_distrib, mul_neg, smul_eq_mul]
    exact congrArg (fun t : ℝ => -((n : ℝ)⁻¹ * t))
      (Fin.sum_univ_eq_sum_range (fun i => contribution L (W i ω) b) n)
  have hMin : ∀ n : ℕ, ∀ᵐ ω ∂μ, IsMinOn (fun b => (n : ℝ)⁻¹ * ∑ i : Fin n, loss (W i ω) b)
      B (βhat n ω) := by
    intro n
    filter_upwards [hExact n] with ω hw
    apply isMinOn_iff.mpr
    intro b hb
    rw [hEmp, hEmp]
    exact neg_le_neg (isMaxOn_iff.mp hw.2 b hb)
  have hw := Hansen_METRICS.Ch22.theorem_22_4 ν μ W hW hInd hId rfl B β₀ r hr hBall
    loss ψ (fun b _ => (contribution_measurable L b).neg.aestronglyMeasurable)
    (fun b _ => (contribution_integrable measurable_id.aemeasurable hMom b).neg)
    (negativeScore_measurable L)
    (fun b _ obs => hasGradientAt_iff_hasFDerivAt.mpr (contribution_hasFDerivAt L b obs))
    env (measurable_snd.norm.pow_const 2) hEnv
    (fun b _ t _ obs => negativeScore_lip L b t obs) hScore hPopMin Q hQ hHess
    est hEst hCons hMin
  rw [hVarLaw] at hw
  refine ⟨fun n => ((hEst n).sub_const β₀ |>.const_smul (Real.sqrt n)).aemeasurable,
    measurable_id.aemeasurable, ?_⟩
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  simpa only [ProbabilityMeasure.coe_mk, Measure.map_id, Q, V] using hw f

/-- ECON Theorem 25.3.
The exact compact logit maximum is asymptotically Gaussian with its sandwich
covariance under the fourth moment and positive-curvature hypotheses. -/
theorem theorem_25_3 {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (W : ℕ → Ω → Bool × E) {B : Set E} (hB : IsCompact B) {β₀ : E} (hβ₀ : β₀ ∈ interior B)
    (hW : ∀ i, Measurable (W i)) (hInd : iIndepFun W μ)
    (hId : ∀ i, IdentDistrib (W i) (W 0) μ μ) (hM : MemLp (fun ω => (W 0 ω).2) 4 μ)
    (hUnique : ∀ β ∈ B, β ≠ β₀ →
      expectedLogLikelihood Link.logit μ (W 0) β < expectedLogLikelihood Link.logit μ (W 0) β₀)
    (hQ : (curvatureMatrix Link.logit μ (W 0) β₀).PosDef)
    (est : ∀ n, (Fin n → Bool × E) → E)
    (hEst : ∀ n, Measurable (fun ω => est n (fun i : Fin n => W i ω)))
    (hExact : ∀ n, ∀ᵐ ω ∂μ, let b := est n (fun i : Fin n => W i ω)
      b ∈ B ∧ IsMaxOn (averageLogLikelihood Link.logit W n ω) B b) :
    let Q := curvatureMatrix Link.logit μ (W 0) β₀
    TendstoInDistribution (fun (n : ℕ) ω =>
      Real.sqrt n • (est n (fun i : Fin n => W i ω) - β₀))
      atTop id (fun _ => μ)
      (multivariateGaussian 0 (Q⁻¹ * scoreVarianceMatrix Link.logit μ (W 0) β₀ * Q⁻¹)) :=
  choice_asymptotic_normality .logit W hB hβ₀ hW hInd hId hM hUnique hQ est hEst hExact

/-- ECON Theorem 25.4.
The exact compact probit maximum is asymptotically Gaussian with the
inverse-Mills score covariance in the sandwich formula. -/
theorem theorem_25_4 {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (W : ℕ → Ω → Bool × E) {B : Set E} (hB : IsCompact B) {β₀ : E} (hβ₀ : β₀ ∈ interior B)
    (hW : ∀ i, Measurable (W i)) (hInd : iIndepFun W μ)
    (hId : ∀ i, IdentDistrib (W i) (W 0) μ μ) (hM : MemLp (fun ω => (W 0 ω).2) 4 μ)
    (hUnique : ∀ β ∈ B, β ≠ β₀ →
      expectedLogLikelihood Link.probit μ (W 0) β < expectedLogLikelihood Link.probit μ (W 0) β₀)
    (hQ : (curvatureMatrix Link.probit μ (W 0) β₀).PosDef)
    (est : ∀ n, (Fin n → Bool × E) → E)
    (hEst : ∀ n, Measurable (fun ω => est n (fun i : Fin n => W i ω)))
    (hExact : ∀ n, ∀ᵐ ω ∂μ, let b := est n (fun i : Fin n => W i ω)
      b ∈ B ∧ IsMaxOn (averageLogLikelihood Link.probit W n ω) B b) :
    let Q := curvatureMatrix Link.probit μ (W 0) β₀
    TendstoInDistribution (fun (n : ℕ) ω =>
      Real.sqrt n • (est n (fun i : Fin n => W i ω) - β₀))
      atTop id (fun _ => μ)
      (multivariateGaussian 0 (Q⁻¹ * scoreVarianceMatrix Link.probit μ (W 0) β₀ * Q⁻¹)) :=
  choice_asymptotic_normality .probit W hB hβ₀ hW hInd hId hM hUnique hQ est hEst hExact

end SmoothLikelihood

/-- ECON Result (25.6 concavity of expected log-likelihood and uniqueness of pseudo-true value).
A positive-definite population Hessian matrix `Q(β)` (finite under a second moment)
gives the positive curvature form used in the uniqueness claim. -/
theorem result_25_6_concavity_expected_log_likelihood_of_posDef
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    (L : Link) {W : Ω → Bool × EuclideanSpace ℝ (Fin d)} (hW : AEMeasurable W μ)
    (hM : MemLp (fun ω => (W ω).2) 2 μ) (β : EuclideanSpace ℝ (Fin d))
    (hQ : (curvatureMatrix L μ W β).PosDef) :
    ∀ v : EuclideanSpace ℝ (Fin d), v ≠ 0 → 0 < ∫ ω, ⟪(W ω).2, v⟫_ℝ ^ 2 *
        L.curvature ⟪signedRegressor (W ω), β⟫_ℝ ∂μ := by
  intro v hv
  let c : Ω → ℝ := fun ω => L.curvature ⟪signedRegressor (W ω), β⟫_ℝ
  have hCont : Continuous L.curvature := L.curvature_continuous
  have hBound (t : ℝ) : |L.curvature t| ≤ 1 :=
    abs_le.mpr ⟨by linarith [L.curvature_pos t], L.curvature_le_one t⟩
  have hSigned : Measurable (signedRegressor (E := EuclideanSpace ℝ (Fin d))) :=
    Measurable.ite (measurable_fst (measurableSet_singleton true)) measurable_snd
      measurable_snd.neg
  have hc : AEStronglyMeasurable c μ :=
    ((hCont.measurable.comp ((continuous_id.inner continuous_const).measurable.comp
      hSigned)).comp_aemeasurable hW).aestronglyMeasurable
  let x : Fin d → ℝ := v.ofLp
  have hx : x ≠ 0 := fun h => hv (by simpa [x] using h)
  have hInt (i j : Fin d) : Integrable (fun ω => (W ω).2 i * (W ω).2 j * c ω) μ := by
    have hXX := (hM.eval_piLp i).integrable_mul (hM.eval_piLp j)
    refine hXX.norm.mono' (hXX.aestronglyMeasurable.mul hc) (Eventually.of_forall fun ω => ?_)
    rw [norm_mul, Real.norm_eq_abs (c ω)]
    exact mul_le_of_le_one_right (norm_nonneg _) (hBound _)
  have hpt (ω : Ω) : ⟪(W ω).2, v⟫_ℝ ^ 2 * c ω =
      ∑ i, ∑ j, x i * ((W ω).2 i * (W ω).2 j * c ω) * x j := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [x]
    ring
  have hEq : star x ⬝ᵥ (curvatureMatrix L μ W β *ᵥ x) =
      ∫ ω, ⟪(W ω).2, v⟫_ℝ ^ 2 * c ω ∂μ := by
    rw [integral_congr_ae (Eventually.of_forall hpt),
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        ((hInt i j).const_mul (x i)).mul_const (x j)]
    simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => ((hInt i j).const_mul (x i)).mul_const (x j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_mul_const, integral_const_mul, mul_assoc]
    rfl
  exact hEq ▸ hQ.dotProduct_mulVec_pos hx

/-- ECON Theorem 25.3.
Book form of the hypotheses: `β₀` is the global maximizer of the expected logit
log likelihood and `Q_logit` is positive definite. Identification on `B` is derived. -/
theorem theorem_25_3_of_global_max {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (W : ℕ → Ω → Bool × EuclideanSpace ℝ (Fin d)) {B : Set (EuclideanSpace ℝ (Fin d))}
    (hB : IsCompact B) {β₀ : EuclideanSpace ℝ (Fin d)} (hβ₀ : β₀ ∈ interior B)
    (hW : ∀ i, Measurable (W i)) (hInd : iIndepFun W μ)
    (hId : ∀ i, IdentDistrib (W i) (W 0) μ μ) (hM : MemLp (fun ω => (W 0 ω).2) 4 μ)
    (hMax : IsMaxOn (expectedLogLikelihood Link.logit μ (W 0)) univ β₀)
    (hQ : (curvatureMatrix Link.logit μ (W 0) β₀).PosDef)
    (est : ∀ n, (Fin n → Bool × EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (hEst : ∀ n, Measurable (fun ω => est n (fun i : Fin n => W i ω)))
    (hExact : ∀ n, ∀ᵐ ω ∂μ, let b := est n (fun i : Fin n => W i ω)
      b ∈ B ∧ IsMaxOn (averageLogLikelihood Link.logit W n ω) B b) :
    let Q := curvatureMatrix Link.logit μ (W 0) β₀
    TendstoInDistribution (fun (n : ℕ) ω =>
      Real.sqrt n • (est n (fun i : Fin n => W i ω) - β₀))
      atTop id (fun _ => μ)
      (multivariateGaussian 0 (Q⁻¹ * scoreVarianceMatrix Link.logit μ (W 0) β₀ * Q⁻¹)) := by
  have h2 : MemLp (fun ω => (W 0 ω).2) 2 μ := hM.mono_exponent (by norm_num)
  have hMom : Link.logit.moment μ (W 0) := (h2.integrable (by norm_num)).norm
  exact theorem_25_3 W hB hβ₀ hW hInd hId hM
    (fun β _ hβ => result_25_6_concavity_expected_log_likelihood_strict
      (hW 0).aemeasurable hMom hMax
      (result_25_6_concavity_expected_log_likelihood_of_posDef Link.logit
        (hW 0).aemeasurable h2 β₀ hQ) β hβ) hQ est hEst hExact

/-- ECON Theorem 25.4.
Book form of the hypotheses: `β₀` is the global maximizer of the expected probit
log likelihood and `Q_probit` is positive definite. Identification on `B` is derived. -/
theorem theorem_25_4_of_global_max {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (W : ℕ → Ω → Bool × EuclideanSpace ℝ (Fin d)) {B : Set (EuclideanSpace ℝ (Fin d))}
    (hB : IsCompact B) {β₀ : EuclideanSpace ℝ (Fin d)} (hβ₀ : β₀ ∈ interior B)
    (hW : ∀ i, Measurable (W i)) (hInd : iIndepFun W μ)
    (hId : ∀ i, IdentDistrib (W i) (W 0) μ μ) (hM : MemLp (fun ω => (W 0 ω).2) 4 μ)
    (hMax : IsMaxOn (expectedLogLikelihood Link.probit μ (W 0)) univ β₀)
    (hQ : (curvatureMatrix Link.probit μ (W 0) β₀).PosDef)
    (est : ∀ n, (Fin n → Bool × EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (hEst : ∀ n, Measurable (fun ω => est n (fun i : Fin n => W i ω)))
    (hExact : ∀ n, ∀ᵐ ω ∂μ, let b := est n (fun i : Fin n => W i ω)
      b ∈ B ∧ IsMaxOn (averageLogLikelihood Link.probit W n ω) B b) :
    let Q := curvatureMatrix Link.probit μ (W 0) β₀
    TendstoInDistribution (fun (n : ℕ) ω =>
      Real.sqrt n • (est n (fun i : Fin n => W i ω) - β₀))
      atTop id (fun _ => μ)
      (multivariateGaussian 0 (Q⁻¹ * scoreVarianceMatrix Link.probit μ (W 0) β₀ * Q⁻¹)) := by
  have h2 : MemLp (fun ω => (W 0 ω).2) 2 μ := hM.mono_exponent (by norm_num)
  have hMom : Link.probit.moment μ (W 0) := h2
  exact theorem_25_4 W hB hβ₀ hW hInd hId hM
    (fun β _ hβ => result_25_6_concavity_expected_log_likelihood_strict
      (hW 0).aemeasurable hMom hMax
      (result_25_6_concavity_expected_log_likelihood_of_posDef Link.probit
        (hW 0).aemeasurable h2 β₀ hQ) β hβ) hQ est hEst hExact

private lemma indep_first_of_pair
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {a b : Ω → ℝ} {W : Ω → S}
    (ha : Measurable a) (hb : Measurable b) (hW : Measurable W)
    (hab : a ⟂ᵢ[μ] b) (hWab : (fun ω => (a ω, b ω)) ⟂ᵢ[μ] W) :
    a ⟂ᵢ[μ] (fun ω => (b ω, W ω)) := by
  have habLaw := hab.map_prod_eq_prod_map_map ha.aemeasurable hb.aemeasurable
  have habW := hWab.map_prod_eq_prod_map_map (ha.prodMk hb).aemeasurable hW.aemeasurable
  have hbW : b ⟂ᵢ[μ] W := hWab.comp measurable_snd measurable_id
  have hbWLaw := hbW.map_prod_eq_prod_map_map hb.aemeasurable hW.aemeasurable
  have : IsProbabilityMeasure (μ.map W) :=
    (Measure.isProbabilityMeasure_map_iff hW.aemeasurable).2 inferInstance
  apply (indepFun_iff_map_prod_eq_prod_map_map ha.aemeasurable (hb.prodMk hW).aemeasurable).2
  change μ.map (MeasurableEquiv.prodAssoc ∘ fun ω => ((a ω, b ω), W ω)) = _
  rw [← Measure.map_map MeasurableEquiv.prodAssoc.measurable ((ha.prodMk hb).prodMk hW),
    habW, habLaw, hbWLaw, Measure.prodAssoc_prod]

/-- ECON Result (25.12 IV probit joint density factorization).
Orthogonalizing the Gaussian structural disturbance yields a normal residual
independent of the first-stage outcome and the regressors. This gives the
conditional Bernoulli factor of the joint likelihood. -/
theorem result_25_12_iv_probit_joint_density
    {Ω S : Type*} [MeasurableSpace Ω] [mS : MeasurableSpace S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {e₁ e₂ : Ω → ℝ} {W : Ω → S}
    (h₁ : Measurable e₁) (h₂ : Measurable e₂) (hW : Measurable W)
    (hGaussian : HasGaussianLaw (fun ω => (e₁ ω, e₂ ω)) μ)
    (hInd : (fun ω => (e₁ ω, e₂ ω)) ⟂ᵢ[μ] W)
    {s₁₂ v₂ : ℝ} (hv₂ : 0 < v₂) (hDet : s₁₂ ^ 2 < v₂)
    (hMean₁ : (∫ ω, e₁ ω ∂μ) = 0) (hMean₂ : (∫ ω, e₂ ω ∂μ) = 0)
    (hVar₁ : Var[e₁; μ] = 1) (hVar₂ : Var[e₂; μ] = v₂)
    (hCov : cov[e₁, e₂; μ] = s₁₂)
    (r₂ : S → ℝ) (r₁ : ℝ × S → ℝ) (hr₂ : Measurable r₂) (hr₁ : Measurable r₁) :
    let ρ := s₁₂ / v₂
    let v := 1 - s₁₂ ^ 2 / v₂
    let ε := fun ω => e₁ ω - ρ * e₂ ω
    let V := fun ω => (r₂ (W ω) + e₂ ω, W ω)
    let m := fun x : ℝ × S => r₁ x + ρ * (x.1 - r₂ x.2)
    μ.map e₂ = gaussianReal 0 v₂.toNNReal ∧
    μ.map ε = gaussianReal 0 v.toNNReal ∧ ε ⟂ᵢ[μ] V ∧
    (∀ ω, r₁ (V ω) + e₁ ω = m (V ω) + ε ω) ∧
    (μ[{ω | 0 < r₁ (V ω) + e₁ ω}.indicator (fun _ => (1 : ℝ)) |
      (inferInstance : MeasurableSpace (ℝ × S)).comap V] =ᵐ[μ]
       fun ω => stdNormalCDF (m (V ω) / Real.sqrt v)) := by
  let ρ := s₁₂ / v₂
  let v := 1 - s₁₂ ^ 2 / v₂
  let ε := fun ω => e₁ ω - ρ * e₂ ω
  let V := fun ω => (r₂ (W ω) + e₂ ω, W ω)
  let m := fun x : ℝ × S => r₁ x + ρ * (x.1 - r₂ x.2)
  change μ.map e₂ = gaussianReal 0 v₂.toNNReal ∧
    μ.map ε = gaussianReal 0 v.toNNReal ∧ ε ⟂ᵢ[μ] V ∧
    (∀ ω, r₁ (V ω) + e₁ ω = m (V ω) + ε ω) ∧ _
  have hv : 0 < v := sub_pos.mpr ((div_lt_one hv₂).mpr hDet)
  have hε : Measurable ε := h₁.sub (h₂.const_mul ρ)
  have hV : Measurable V := ((hr₂.comp hW).add h₂).prodMk hW
  have hm : Measurable m := hr₁.add ((measurable_fst.sub (hr₂.comp measurable_snd)).const_mul ρ)
  let A : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ) - ρ • (ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hProj : HasGaussianLaw (fun ω => (ε ω, e₂ ω)) μ := hGaussian.map A
  have hL₁ := hGaussian.fst.memLp_two
  have hL₂ := hGaussian.snd.memLp_two
  have hL₂ρ := hL₂.const_mul ρ
  have hρ : ρ * v₂ = s₁₂ := by dsimp [ρ]; field_simp
  have hεCov : cov[ε, e₂; μ] = 0 := by
    unfold ε
    rw [covariance_fun_sub_left hL₁ hL₂ρ hL₂, covariance_const_mul_left,
      covariance_self, hVar₂, hCov, hρ, sub_self]
    exact h₂.aemeasurable
  have hεVar : Var[ε; μ] = v := by
    rw [← covariance_self]
    · unfold ε
      rw [covariance_fun_sub_fun_sub hL₁ hL₂ρ hL₁ hL₂ρ, covariance_const_mul_right,
        covariance_const_mul_left, covariance_const_mul_right, covariance_const_mul_left,
        covariance_comm e₂ e₁, covariance_self, covariance_self, hVar₁, hVar₂, hCov, hρ]
      · dsimp [v, ρ]
        field_simp
        ring
      · exact h₂.aemeasurable
      · exact h₁.aemeasurable
    · exact hε.aemeasurable
  have hεMean : (∫ ω, ε ω ∂μ) = 0 := by
    unfold ε
    rw [integral_sub (hL₁.integrable (by norm_num)) (hL₂ρ.integrable (by norm_num)),
      integral_const_mul, hMean₁, hMean₂, mul_zero, sub_self]
  have hLaw : μ.map ε = gaussianReal 0 v.toNNReal := by
    rw [hProj.fst.map_eq_gaussianReal, hεMean, hεVar]
  have hE₂Law : μ.map e₂ = gaussianReal 0 v₂.toNNReal := by
    rw [hGaussian.snd.map_eq_gaussianReal, hMean₂, hVar₂]
  have hProjInd : (fun ω => (ε ω, e₂ ω)) ⟂ᵢ[μ] W :=
    hInd.comp A.continuous.measurable measurable_id
  have hεInd : ε ⟂ᵢ[μ] V :=
    (indep_first_of_pair hε h₂ hW (hProj.indepFun_of_covariance_eq_zero hεCov) hProjInd).comp
      measurable_id ((hr₂.comp measurable_snd).add measurable_fst |>.prodMk measurable_snd)
  have hDecomp (ω : Ω) : r₁ (V ω) + e₁ ω = m (V ω) + ε ω := by
    dsimp [m, V, ε]
    ring
  refine ⟨hE₂Law, hLaw, hεInd, hDecomp, ?_⟩
  let σ := Real.sqrt v
  have hσ : 0 < σ := Real.sqrt_pos.mpr hv
  let z := fun ω => ε ω / σ
  have hz : Measurable z := hε.div_const σ
  have hzInd : z ⟂ᵢ[μ] V := hεInd.comp (measurable_id.div_const σ) measurable_id
  have hzLaw : μ.map z = gaussianReal 0 1 := by
    change μ.map ((fun x : ℝ => x / σ) ∘ ε) = _
    have hScale : Measurable (fun x : ℝ => x / σ) := measurable_id.div_const σ
    rw [← Measure.map_map hScale hε, hLaw, gaussianReal_map_div_const,
      zero_div]
    congr 1
    have hSq : NNReal.mk (σ ^ 2) (sq_nonneg _) = v.toNNReal := by
      apply Subtype.ext
      change σ ^ 2 = (v.toNNReal : ℝ)
      rw [Real.coe_toNNReal v hv.le]
      exact Real.sq_sqrt hv.le
    have hVne : v.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv).ne'
    rw [hSq, div_self hVne]
  have hSet : {ω | 0 < r₁ (V ω) + e₁ ω} = {ω | -m (V ω) / σ < z ω} := by
    ext ω
    change (0 < r₁ (V ω) + e₁ ω) ↔ -m (V ω) / σ < ε ω / σ
    rw [hDecomp, div_lt_div_iff_of_pos_right hσ]
    constructor <;> intro h <;> linarith
  change (μ[{ω | 0 < r₁ (V ω) + e₁ ω}.indicator (fun _ => (1 : ℝ)) |
    (inferInstance : MeasurableSpace (ℝ × S)).comap V]) =ᵐ[μ] _
  rw [hSet]
  exact (condExp_threshold hV hz (hm.neg.div_const σ) hzInd.symm).trans
    (Eventually.of_forall fun ω => by
      change 1 - cdf (μ.map z) (-m (V ω) / σ) = stdNormalCDF (m (V ω) / σ)
      rw [hzLaw, neg_div, stdNormalCDF, (result_5_2_standard_normal_symmetry _).2,
        neg_neg, sub_sub_cancel])

private lemma sigmoid_switcher (a b : ℝ) :
    (Real.sigmoid a * (1 - Real.sigmoid b)) /
        (Real.sigmoid a * (1 - Real.sigmoid b) +
          (1 - Real.sigmoid a) * Real.sigmoid b) = 1 - Real.sigmoid (b - a) := by
  have ha : 1 + Real.exp (-a) ≠ 0 := by positivity
  have hb : 1 + Real.exp (-b) ≠ 0 := by positivity
  have hab : Real.exp (-a) + Real.exp (-b) ≠ 0 := by positivity
  have he : Real.exp (-b) ≠ 0 := Real.exp_ne_zero _
  have h₁ (t : ℝ) : Real.sigmoid t * Real.exp (-t) = 1 - Real.sigmoid t := by
    rw [Real.sigmoid_mul_rexp_neg, Real.sigmoid_neg]
  rw [← h₁ b, ← h₁ a, ← Real.sigmoid_neg, neg_sub]
  simp only [Real.sigmoid_def]
  rw [show -(a - b) = -a - -b by ring, Real.exp_sub]
  field_simp [ha, hb, hab, he]

/-- ECON Result (25.13 conditional logit likelihood for T=2).
For each fixed pair of regressors and individual effect, the two independent
Bernoulli responses have the displayed switcher probabilities. The common
individual effect cancels from both probabilities. -/
theorem result_25_13_conditional_logit_likelihood_t (x₁ x₂ u : ℝ) :
    let p₁ := Real.sigmoid (x₁ + u)
    let p₂ := Real.sigmoid (x₂ + u)
    let m₁₀ := p₁ * (1 - p₂)
    let m₀₁ := (1 - p₁) * p₂
    0 < m₁₀ + m₀₁ ∧
    m₁₀ / (m₁₀ + m₀₁) = 1 - Real.sigmoid (x₂ - x₁) ∧
    m₀₁ / (m₁₀ + m₀₁) = Real.sigmoid (x₂ - x₁) := by
  dsimp only
  have hPos : 0 < Real.sigmoid (x₁ + u) * (1 - Real.sigmoid (x₂ + u)) +
      (1 - Real.sigmoid (x₁ + u)) * Real.sigmoid (x₂ + u) :=
    add_pos (mul_pos (Real.sigmoid_pos _) (sub_pos.mpr (Real.sigmoid_lt_one _)))
      (mul_pos (sub_pos.mpr (Real.sigmoid_lt_one _)) (Real.sigmoid_pos _))
  refine ⟨hPos, ?_, ?_⟩
  · convert sigmoid_switcher (x₁ + u) (x₂ + u) using 3
    ring
  · have h := sigmoid_switcher (x₁ + u) (x₂ + u)
    rw [show x₂ + u - (x₁ + u) = x₂ - x₁ by ring] at h
    calc
      _ = 1 - (Real.sigmoid (x₁ + u) * (1 - Real.sigmoid (x₂ + u))) /
        (Real.sigmoid (x₁ + u) * (1 - Real.sigmoid (x₂ + u)) +
          (1 - Real.sigmoid (x₁ + u)) * Real.sigmoid (x₂ + u)) := by
        field_simp [hPos.ne']
        ring
      _ = _ := by rw [h]; ring

/-- ECON Result (25.13 conditional logit likelihood for T=2).
Conditional on each fixed regressor pair and individual effect, the conditional
measure of first-period success among switchers depends only on the index change. -/
theorem conditional_logit_switcher_measure (ν : Measure (Bool × Bool))
    [IsProbabilityMeasure ν] (x₁ x₂ u : ℝ)
    (hInd : (Prod.fst : Bool × Bool → Bool) ⟂ᵢ[ν] (Prod.snd : Bool × Bool → Bool))
    (h₁ : ν.real (Prod.fst ⁻¹' {true}) = Real.sigmoid (x₁ + u))
    (h₂ : ν.real (Prod.snd ⁻¹' {true}) = Real.sigmoid (x₂ + u)) :
    ν[{p : Bool × Bool | p.1 = true} | {p : Bool × Bool | p.1 ≠ p.2}].toReal =
      1 - Real.sigmoid (x₂ - x₁) := by
  let A : Set (Bool × Bool) := Prod.fst ⁻¹' {true}
  let B : Set (Bool × Bool) := Prod.snd ⁻¹' {true}
  let T : Set (Bool × Bool) := {p | p.1 ≠ p.2}
  have hA : MeasurableSet A := measurable_fst (measurableSet_singleton true)
  have hB : MeasurableSet B := measurable_snd (measurableSet_singleton true)
  have h10 : ν.real (A ∩ Bᶜ) = ν.real A * (1 - ν.real B) := by
    have h := hInd.measure_inter_preimage_eq_mul {true} ({true} : Set Bool)ᶜ
      (measurableSet_singleton true) (measurableSet_singleton true).compl
    change ν (A ∩ Bᶜ) = ν A * ν Bᶜ at h
    simp only [measureReal_def, h, ENNReal.toReal_mul]
    change ν.real A * ν.real Bᶜ = ν.real A * (1 - ν.real B)
    rw [measureReal_compl hB, probReal_univ]
  have h01 : ν.real (Aᶜ ∩ B) = (1 - ν.real A) * ν.real B := by
    have h := hInd.measure_inter_preimage_eq_mul ({true} : Set Bool)ᶜ {true}
      (measurableSet_singleton true).compl (measurableSet_singleton true)
    change ν (Aᶜ ∩ B) = ν Aᶜ * ν B at h
    simp only [measureReal_def, h, ENNReal.toReal_mul]
    change ν.real Aᶜ * ν.real B = (1 - ν.real A) * ν.real B
    rw [measureReal_compl hA, probReal_univ]
  have hSplit : T = (A ∩ Bᶜ) ∪ (Aᶜ ∩ B) := by
    ext p
    rcases p with ⟨a, b⟩
    cases a <;> cases b <;> simp [A, B, T]
  have hDisj : Disjoint (A ∩ Bᶜ) (Aᶜ ∩ B) :=
    disjoint_left.mpr fun _ ha hb => hb.1 ha.1
  have hBoth : T ∩ A = A ∩ Bᶜ := by
    ext p
    rcases p with ⟨a, b⟩
    cases a <;> cases b <;> simp [A, B, T]
  have hT : ν.real T = ν.real A * (1 - ν.real B) + (1 - ν.real A) * ν.real B := by
    rw [hSplit, measureReal_union hDisj (hA.compl.inter hB), h10, h01]
  change ν[A | T].toReal = _
  rw [cond_apply' hA ν, ENNReal.toReal_mul, ENNReal.toReal_inv, hBoth]
  change (ν.real T)⁻¹ * ν.real (A ∩ Bᶜ) = _
  rw [h10, hT]
  change ν.real A = _ at h₁
  change ν.real B = _ at h₂
  rw [h₁, h₂, ← div_eq_inv_mul]
  exact (result_25_13_conditional_logit_likelihood_t x₁ x₂ u).2.1

end Hansen_METRICS.Ch25
