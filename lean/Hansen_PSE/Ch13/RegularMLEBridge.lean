import Hansen_PSE.Ch10.AsymptoticNormalityAndVariance
import Hansen_PSE.Ch13.LikelihoodRatioTests
import StatLean.AsymptoticStatistics.MaximumLikelihood.AsymptoticNormality
import Mathlib.Probability.HasLawExists

/-!
Regular-MLE bridge for Theorems 13.6 and 13.7.

`theorem_13_6` and `theorem_13_7` assume DQM, the two-point log-likelihood envelope `henv`,
asymptotic linearity of the estimator and (for 13.6) a consistent Hessian estimate. These hold
for the MLE under the regularity conditions of Theorem 10.9 plus
`C²` smoothness of the log density. This file derives each of them for the exact MLE over a compact
`Θ ∋ θ₀` (interior) and composes the results:

(1) `theorem_13_6_bridge_dqm`: DQM from a locally dominated Fisher integrand.
(2) `theorem_13_6_bridge_envelope`: `henv` from the Lipschitz score, `Menv = max B 0`.
(3) `theorem_13_6_bridge_asymptoticallyLinear`: van der Vaart (1998, Theorem 5.39) from StatLean,
  with consistency from `Result 10.18`.
(4) `theorem_13_6_bridge_hessian`: `Ĥ_n →p H(θ₀)` from Chapter 10.
(5) `theorem_13_6_of_regular_mle`, `theorem_13_7_of_regular_mle`: the composed statements.

The Chapter 10 results live on an i.i.d. sequence. They are moved to `productMeasure` through an
i.i.d. sequence built by `ProbabilityTheory.exists_iid`.
-/
set_option autoImplicit false

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Real
open AsymptoticStatistics AsymptoticStatistics.AsymptoticRepresentation
open StatLean.HypothesisTesting
open scoped ENNReal NNReal Topology RealInnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Hansen_PSE.Ch13

open Hansen_PSE.Common

/-- PSE Theorem 13.6.
Pointwise identity `‖fderiv (log p(·, x)) u‖ = ‖obsScore p u x‖` (the gradient is the Riesz
representative of the derivative). Helper for the regular-MLE bridge. -/
theorem ch13_norm_fderiv_eq {𝓧 : Type*} {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → 𝓧 → ℝ) (u : EuclideanSpace ℝ (Fin m)) (x : 𝓧) :
    ‖fderiv ℝ (fun v => Real.log (f v x)) u‖ = ‖obsScore f u x‖ := by
  dsimp [obsScore, gradient]
  exact (LinearIsometryEquiv.norm_map _ _).symm

/-- PSE Theorem 13.6.
`‖fderiv (log p(·, x)) u - fderiv (log p(·, x)) w‖ = ‖obsScore p u x - obsScore p w x‖`.
Helper for the regular-MLE bridge. -/
theorem ch13_norm_fderiv_sub_eq {𝓧 : Type*} {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → 𝓧 → ℝ) (u w : EuclideanSpace ℝ (Fin m)) (x : 𝓧) :
    ‖fderiv ℝ (fun v => Real.log (f v x)) u - fderiv ℝ (fun v => Real.log (f v x)) w‖ =
      ‖obsScore f u x - obsScore f w x‖ := by
  dsimp [obsScore, gradient]
  rw [← map_sub]
  exact (LinearIsometryEquiv.norm_map _ _).symm

/-- PSE Theorem 13.6.
`fderiv (log p(·, x)) θ₀ v = ⟪v, obsScore p θ₀ x⟫`. Helper for the regular-MLE bridge. -/
theorem ch13_fderiv_apply_eq_inner {𝓧 : Type*} {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → 𝓧 → ℝ) (u v : EuclideanSpace ℝ (Fin m)) (x : 𝓧) :
    fderiv ℝ (fun w => Real.log (f w x)) u v = ⟪v, obsScore f u x⟫ := by
  rw [real_inner_comm]
  dsimp [obsScore, gradient]
  rw [InnerProductSpace.toDual_symm_apply]

/-- PSE Theorem 13.6.
Two-point log-likelihood envelope from a locally Lipschitz score (the `henv` hypothesis of
`theorem_13_6`). If `log p(·, x)` is differentiable on `ball θ₀ r` for every `x`, the score
`ℓ = ∇ log p(θ₀, ·)`, and `‖s(θ₁, x) - s(θ₂, x)‖ ≤ B(x) ‖θ₁ - θ₂‖` on that ball (the Lipschitz
condition of `Theorem 10.9`, here for every `x`), then for `δ < r` the envelope holds with
`Menv = max B 0`. Proof: the mean value inequality on the segment `[θ', θ]`. -/
theorem theorem_13_6_bridge_envelope {𝓧 : Type*} [MeasurableSpace 𝓧] {m : ℕ}
    (M : ParametricFamily 𝓧 (EuclideanSpace ℝ (Fin m)))
    (θ₀ : EuclideanSpace ℝ (Fin m)) (ℓ : 𝓧 → EuclideanSpace ℝ (Fin m))
    (hf_pos : ∀ θ x, 0 < M.density θ x)
    {r : ℝ}
    (hdiff : ∀ x, DifferentiableOn ℝ (fun θ => Real.log (M.density θ x)) (Metric.ball θ₀ r))
    (hℓ : ∀ x, ℓ x = obsScore M.density θ₀ x)
    {B : 𝓧 → ℝ}
    (hLip : ∀ x, ∀ θ₁ ∈ Metric.ball θ₀ r, ∀ θ₂ ∈ Metric.ball θ₀ r,
      ‖obsScore M.density θ₁ x - obsScore M.density θ₂ x‖ ≤ B x * ‖θ₁ - θ₂‖)
    {δ : ℝ} (hδr : δ < r) :
    ∀ θ θ' : EuclideanSpace ℝ (Fin m), ‖θ - θ₀‖ ≤ δ → ‖θ' - θ₀‖ ≤ δ → ∀ x : 𝓧,
      |Real.log (M.density θ x / M.density θ₀ x)
          - Real.log (M.density θ' x / M.density θ₀ x) - ⟪θ - θ', ℓ x⟫|
        ≤ max (B x) 0 * (‖θ - θ₀‖ + ‖θ' - θ₀‖) * ‖θ - θ'‖ := by
  intro θ θ' hθ hθ' x
  set g : EuclideanSpace ℝ (Fin m) → ℝ := fun u => Real.log (M.density u x) with hg
  set R : ℝ := ‖θ - θ₀‖ + ‖θ' - θ₀‖ with hR
  have hseg_ball : segment ℝ θ' θ ⊆ Metric.ball θ₀ r := by
    refine (convex_closedBall θ₀ δ).segment_subset ?_ ?_ |>.trans ?_
    · rw [Metric.mem_closedBall, dist_eq_norm]; exact hθ'
    · rw [Metric.mem_closedBall, dist_eq_norm]; exact hθ
    · exact Metric.closedBall_subset_ball hδr
  have hseg_R : segment ℝ θ' θ ⊆ Metric.closedBall θ₀ R := by
    refine (convex_closedBall θ₀ R).segment_subset ?_ ?_
    · rw [Metric.mem_closedBall, dist_eq_norm, hR]; linarith [norm_nonneg (θ - θ₀)]
    · rw [Metric.mem_closedBall, dist_eq_norm, hR]; linarith [norm_nonneg (θ' - θ₀)]
  have hθ₀_ball : θ₀ ∈ Metric.ball θ₀ r := by
    refine Metric.mem_ball_self ?_
    exact lt_of_le_of_lt ((norm_nonneg _).trans hθ) hδr
  have hdiffAt : ∀ u ∈ segment ℝ θ' θ, DifferentiableAt ℝ g u := fun u hu =>
    (hdiff x u (hseg_ball hu)).differentiableAt (Metric.isOpen_ball.mem_nhds (hseg_ball hu))
  have hbound : ∀ u ∈ segment ℝ θ' θ,
      ‖fderiv ℝ g u - fderiv ℝ g θ₀‖ ≤ max (B x) 0 * R := by
    intro u hu
    rw [hg, ch13_norm_fderiv_sub_eq]
    have h1 := hLip x u (hseg_ball hu) θ₀ hθ₀_ball
    have h2 : ‖u - θ₀‖ ≤ R := by
      have := hseg_R hu
      rwa [Metric.mem_closedBall, dist_eq_norm] at this
    calc ‖obsScore M.density u x - obsScore M.density θ₀ x‖ ≤ B x * ‖u - θ₀‖ := h1
      _ ≤ max (B x) 0 * ‖u - θ₀‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ ≤ max (B x) 0 * R := mul_le_mul_of_nonneg_left h2 (le_max_right _ _)
  have hmvt := (convex_segment θ' θ).norm_image_sub_le_of_norm_fderiv_le' hdiffAt hbound
    (left_mem_segment ℝ θ' θ) (right_mem_segment ℝ θ' θ)
  have hlog : Real.log (M.density θ x / M.density θ₀ x)
      - Real.log (M.density θ' x / M.density θ₀ x) = g θ - g θ' := by
    rw [hg, Real.log_div (hf_pos θ x).ne' (hf_pos θ₀ x).ne',
      Real.log_div (hf_pos θ' x).ne' (hf_pos θ₀ x).ne']
    ring
  have hlin : fderiv ℝ g θ₀ (θ - θ') = ⟪θ - θ', ℓ x⟫ := by
    rw [hg, ch13_fderiv_apply_eq_inner, hℓ x]
  rw [hlog, ← hlin, ← Real.norm_eq_abs]
  exact hmvt

/-- PSE Theorem 13.6.
Derivative of the root density: if `p(·, x) > 0` and `log p(·, x)` is differentiable at `u`, then
`√p(·, x)` has derivative `√p(u, x) • (½ • D log p(u, x))` at `u`. Helper for the DQM bridge. -/
theorem ch13_hasFDerivAt_sqrtDensity {𝓧 : Type*} [MeasurableSpace 𝓧] {m : ℕ}
    (M : ParametricFamily 𝓧 (EuclideanSpace ℝ (Fin m))) (x : 𝓧)
    (hpos : ∀ θ, 0 < M.density θ x) (u : EuclideanSpace ℝ (Fin m))
    (hd : DifferentiableAt ℝ (fun v => Real.log (M.density v x)) u) :
    HasFDerivAt (fun v => M.sqrtDensity v x)
      (Real.sqrt (M.density u x) •
        ((1 / 2 : ℝ) • fderiv ℝ (fun v => Real.log (M.density v x)) u)) u := by
  have hfun : (fun v => M.sqrtDensity v x) =
      fun v => Real.exp ((1 / 2 : ℝ) * Real.log (M.density v x)) := by
    funext v
    rw [ParametricFamily.sqrtDensity, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (hpos v), mul_comm]
  rw [hfun]
  have h := (hd.hasFDerivAt.const_mul (1 / 2 : ℝ)).exp
  convert h using 2
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (hpos u), mul_comm]


/-- PSE Theorem 13.6.
Differentiability in quadratic mean from a differentiable log density with a locally dominated
Fisher-information integrand (step (i) of the regular-MLE bridge, a dominated-convergence form of
van der Vaart (1998, Lemma 7.6)). Assume `p(θ, x) > 0`, `log p(·, x)` differentiable on
`ball θ₀ r` for `μ`-a.e. `x`, the score `ℓ = ∇ log p(θ₀, ·)` a.e., and the local envelope
`‖∇ log p(θ, x)‖² p(θ, x) ≤ G(x)` on `ball θ₀ r` with `G ∈ L¹(μ)`. Then the model is DQM at `θ₀`
with score `ℓ`. -/
theorem theorem_13_6_bridge_dqm {𝓧 : Type*} [MeasurableSpace 𝓧] {m : ℕ}
    (M : ParametricFamily 𝓧 (EuclideanSpace ℝ (Fin m))) (μ : Measure 𝓧)
    (θ₀ : EuclideanSpace ℝ (Fin m)) (ℓ : 𝓧 → EuclideanSpace ℝ (Fin m)) (hℓ_meas : Measurable ℓ)
    (hf_pos : ∀ θ x, 0 < M.density θ x)
    {r : ℝ} (hr : 0 < r)
    (hdiff : ∀ᵐ x ∂μ, DifferentiableOn ℝ (fun θ => Real.log (M.density θ x)) (Metric.ball θ₀ r))
    (hℓ : ∀ᵐ x ∂μ, ℓ x = obsScore M.density θ₀ x)
    {G : 𝓧 → ℝ} (hG_int : Integrable G μ)
    (hG_bd : ∀ᵐ x ∂μ, ∀ θ ∈ Metric.ball θ₀ r,
      ‖obsScore M.density θ x‖ ^ 2 * M.density θ x ≤ G x) :
    DifferentiableQuadraticMean M μ θ₀ ℓ := by
  set R : EuclideanSpace ℝ (Fin m) → 𝓧 → ℝ := fun h x =>
    M.sqrtDensity (θ₀ + h) x - M.sqrtDensity θ₀ x - (1 / 2 : ℝ) * ⟪h, ℓ x⟫ * M.sqrtDensity θ₀ x
    with hR_def
  have hR_meas : ∀ h, Measurable (R h) := by
    intro h
    show Measurable (fun x => M.sqrtDensity (θ₀ + h) x - M.sqrtDensity θ₀ x
      - (1 / 2 : ℝ) * ⟪h, ℓ x⟫ * M.sqrtDensity θ₀ x)
    exact ((M.sqrtDensity_meas _).sub (M.sqrtDensity_meas _)).sub
      ((measurable_const.mul (measurable_const.inner hℓ_meas)).mul (M.sqrtDensity_meas _))
  have hR_zero : ∀ x, R 0 x = 0 := by
    intro x
    show M.sqrtDensity (θ₀ + 0) x - M.sqrtDensity θ₀ x
      - (1 / 2 : ℝ) * ⟪(0 : EuclideanSpace ℝ (Fin m)), ℓ x⟫ * M.sqrtDensity θ₀ x = 0
    simp
  have hgood : ∀ᵐ x ∂μ, (∀ h : EuclideanSpace ℝ (Fin m), ‖h‖ < r → R h x ^ 2 ≤ G x * ‖h‖ ^ 2) ∧
      Tendsto (fun h => R h x / ‖h‖) (𝓝 (0 : EuclideanSpace ℝ (Fin m))) (𝓝 0) := by
    filter_upwards [hdiff, hℓ, hG_bd] with x hdx hℓx hGx
    have hpos : ∀ θ, 0 < M.density θ x := fun θ => hf_pos θ x
    have hθ₀b : θ₀ ∈ Metric.ball θ₀ r := Metric.mem_ball_self hr
    have hdAt : ∀ u ∈ Metric.ball θ₀ r,
        DifferentiableAt ℝ (fun v => Real.log (M.density v x)) u :=
      fun u hu => (hdx u hu).differentiableAt (Metric.isOpen_ball.mem_nhds hu)
    set D : EuclideanSpace ℝ (Fin m) → (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := fun u =>
      Real.sqrt (M.density u x) • ((1 / 2 : ℝ) • fderiv ℝ (fun v => Real.log (M.density v x)) u)
      with hD
    have hfd : ∀ u ∈ Metric.ball θ₀ r, HasFDerivAt (fun v => M.sqrtDensity v x) (D u) u :=
      fun u hu => ch13_hasFDerivAt_sqrtDensity M x hpos u (hdAt u hu)
    have hR_eq : ∀ h, R h x = M.sqrtDensity (θ₀ + h) x - M.sqrtDensity θ₀ x - D θ₀ h := by
      intro h
      show M.sqrtDensity (θ₀ + h) x - M.sqrtDensity θ₀ x
          - (1 / 2 : ℝ) * ⟪h, ℓ x⟫ * M.sqrtDensity θ₀ x =
        M.sqrtDensity (θ₀ + h) x - M.sqrtDensity θ₀ x -
          (Real.sqrt (M.density θ₀ x) •
            ((1 / 2 : ℝ) • fderiv ℝ (fun v => Real.log (M.density v x)) θ₀)) h
      rw [_root_.smul_apply, _root_.smul_apply, smul_eq_mul,
        smul_eq_mul, ch13_fderiv_apply_eq_inner, ← hℓx]
      simp only [ParametricFamily.sqrtDensity]
      ring
    have hG_nonneg : 0 ≤ G x :=
      (mul_nonneg (sq_nonneg _) (hpos θ₀).le :
        (0 : ℝ) ≤ ‖obsScore M.density θ₀ x‖ ^ 2 * M.density θ₀ x).trans
        (hGx θ₀ hθ₀b)
    have hD_le : ∀ u ∈ Metric.ball θ₀ r, ‖D u‖ ≤ Real.sqrt (G x) / 2 := by
      intro u hu
      show ‖Real.sqrt (M.density u x) •
        ((1 / 2 : ℝ) • fderiv ℝ (fun v => Real.log (M.density v x)) u)‖ ≤ Real.sqrt (G x) / 2
      rw [norm_smul, norm_smul, ch13_norm_fderiv_eq, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hsq : Real.sqrt (M.density u x) * ‖obsScore M.density u x‖ ≤ Real.sqrt (G x) := by
        have : Real.sqrt (M.density u x) * ‖obsScore M.density u x‖ =
            Real.sqrt (‖obsScore M.density u x‖ ^ 2 * M.density u x) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), mul_comm]
        rw [this]
        exact Real.sqrt_le_sqrt (hGx u hu)
      linarith [hsq]
    refine ⟨fun h hh => ?_, ?_⟩
    · have hbound : ∀ u ∈ Metric.ball θ₀ r,
          ‖fderiv ℝ (fun v => M.sqrtDensity v x) u - D θ₀‖ ≤ Real.sqrt (G x) := by
        intro u hu
        rw [(hfd u hu).fderiv]
        calc ‖D u - D θ₀‖ ≤ ‖D u‖ + ‖D θ₀‖ := norm_sub_le _ _
          _ ≤ Real.sqrt (G x) / 2 + Real.sqrt (G x) / 2 :=
              add_le_add (hD_le u hu) (hD_le θ₀ hθ₀b)
          _ = Real.sqrt (G x) := by ring
      have hmem : θ₀ + h ∈ Metric.ball θ₀ r := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hh
      have hmvt := (convex_ball θ₀ r).norm_image_sub_le_of_norm_fderiv_le'
        (fun u hu => (hfd u hu).differentiableAt) hbound hθ₀b hmem
      rw [add_sub_cancel_left] at hmvt
      rw [hR_eq h]
      have habs : |M.sqrtDensity (θ₀ + h) x - M.sqrtDensity θ₀ x - D θ₀ h| ≤
          Real.sqrt (G x) * ‖h‖ := by
        rw [← Real.norm_eq_abs]; exact hmvt
      calc (M.sqrtDensity (θ₀ + h) x - M.sqrtDensity θ₀ x - D θ₀ h) ^ 2
          = |M.sqrtDensity (θ₀ + h) x - M.sqrtDensity θ₀ x - D θ₀ h| ^ 2 := (sq_abs _).symm
        _ ≤ (Real.sqrt (G x) * ‖h‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = G x * ‖h‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hG_nonneg]
    · have hlo := hasFDerivAt_iff_isLittleO_nhds_zero.mp (hfd θ₀ hθ₀b)
      have hlo' : (fun h => R h x) =o[𝓝 (0 : EuclideanSpace ℝ (Fin m))] (fun h => ‖h‖) :=
        (hlo.congr_left fun h => (hR_eq h).symm).norm_right
      exact hlo'.tendsto_div_nhds_zero
  have hev_ball : ∀ᶠ h in 𝓝 (0 : EuclideanSpace ℝ (Fin m)), ‖h‖ < r := by
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin m)) hr] with h hh
    simpa [Metric.mem_ball, dist_zero_right] using hh
  refine ⟨?_, ?_⟩
  · show ∀ᶠ h in 𝓝 (0 : EuclideanSpace ℝ (Fin m)), MemLp (R h) 2 μ
    filter_upwards [hev_ball] with h hh
    refine (memLp_two_iff_integrable_sq (hR_meas h).aestronglyMeasurable).2 ?_
    refine (hG_int.mul_const (‖h‖ ^ 2)).mono' ((hR_meas h).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hgood] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hx.1 h hh
  · show (fun h => ∫ x, R h x ^ 2 ∂μ) =o[𝓝 (0 : EuclideanSpace ℝ (Fin m))] (fun h => ‖h‖ ^ 2)
    have hF_meas : ∀ᶠ h in 𝓝[≠] (0 : EuclideanSpace ℝ (Fin m)),
        AEStronglyMeasurable (fun x => R h x ^ 2 / ‖h‖ ^ 2) μ :=
      Eventually.of_forall fun h => (((hR_meas h).pow_const 2).div_const _).aestronglyMeasurable
    have hF_bound : ∀ᶠ h in 𝓝[≠] (0 : EuclideanSpace ℝ (Fin m)),
        ∀ᵐ x ∂μ, ‖R h x ^ 2 / ‖h‖ ^ 2‖ ≤ G x := by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds hev_ball, self_mem_nhdsWithin]
        with h hh hne
      have hne' : h ≠ 0 := hne
      have hpos : 0 < ‖h‖ ^ 2 := pow_pos (norm_pos_iff.mpr hne') 2
      filter_upwards [hgood] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) hpos.le), div_le_iff₀ hpos]
      exact hx.1 h hh
    have hF_lim : ∀ᵐ x ∂μ, Tendsto (fun h => R h x ^ 2 / ‖h‖ ^ 2)
        (𝓝[≠] (0 : EuclideanSpace ℝ (Fin m))) (𝓝 0) := by
      filter_upwards [hgood] with x hx
      have h2 := hx.2.pow 2
      rw [zero_pow two_ne_zero] at h2
      exact (tendsto_nhdsWithin_of_tendsto_nhds h2).congr fun h => by rw [div_pow]
    have hDCT := tendsto_integral_filter_of_dominated_convergence (μ := μ)
      (l := 𝓝[≠] (0 : EuclideanSpace ℝ (Fin m)))
      (F := fun h x => R h x ^ 2 / ‖h‖ ^ 2) (f := fun _ => (0 : ℝ)) G hF_meas hF_bound hG_int hF_lim
    simp only [integral_zero] at hDCT
    refine (Asymptotics.isLittleO_iff_tendsto' ?_).2 ?_
    · filter_upwards with h hh
      have h0 : h = 0 := by simpa using hh
      subst h0
      simp [hR_zero]
    · rw [← nhdsNE_sup_pure (0 : EuclideanSpace ℝ (Fin m))]
      refine Tendsto.sup ?_ ?_
      · refine hDCT.congr fun h => ?_
        rw [integral_div]
      · refine tendsto_pure_left.2 fun s hs => ?_
        show (∫ x, R 0 x ^ 2 ∂μ) / ‖(0 : EuclideanSpace ℝ (Fin m))‖ ^ 2 ∈ s
        simp only [hR_zero, norm_zero]
        simpa using mem_of_mem_nhds hs

/-- PSE Theorem 13.6.
Joint law of the first `n` draws of an i.i.d. sequence with law `P_{θ₀}`: it is the product measure
`productMeasure M μ θ₀ n` used by `theorem_13_6`. Helper for the regular-MLE bridge. -/
theorem ch13_map_eq_productMeasure {𝓧 Ω : Type*} [MeasurableSpace 𝓧] [MeasurableSpace Ω]
    {m : ℕ} (M : ParametricFamily 𝓧 (EuclideanSpace ℝ (Fin m))) (μ : Measure 𝓧)
    (θ₀ : EuclideanSpace ℝ (Fin m))
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → 𝓧} (hXm : ∀ i, Measurable (X i))
    (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = μ.withDensity fun x => ENNReal.ofReal (M.density θ₀ x))
    (n : ℕ) :
    P.map (fun ω (i : Fin n) => X i.val ω) = productMeasure M μ θ₀ n := by
  have hind' : iIndepFun (fun (i : Fin n) => X i.val) P := hind.precomp Fin.val_injective
  have h := (iIndepFun_iff_map_fun_eq_pi_map (fun i : Fin n => (hXm i.val).aemeasurable)).mp hind'
  refine h.trans ?_
  unfold productMeasure
  congr 1
  funext i
  exact hlaw i.val

/-- PSE Theorem 13.6.
Probabilities of measurable events under `productMeasure M μ θ₀ n` are probabilities of the
corresponding events for the first `n` draws of an i.i.d. `P_{θ₀}` sequence. Helper for the bridge. -/
theorem ch13_probReal_eq {𝓧 Ω : Type*} [MeasurableSpace 𝓧] [MeasurableSpace Ω]
    {m : ℕ} (M : ParametricFamily 𝓧 (EuclideanSpace ℝ (Fin m))) (μ : Measure 𝓧)
    (θ₀ : EuclideanSpace ℝ (Fin m))
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → 𝓧} (hXm : ∀ i, Measurable (X i))
    (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = μ.withDensity fun x => ENNReal.ofReal (M.density θ₀ x))
    (n : ℕ) {S : Set (Fin n → 𝓧)} (hS : MeasurableSet S) :
    (productMeasure M μ θ₀ n).real S = P.real ((fun ω (i : Fin n) => X i.val ω) ⁻¹' S) := by
  rw [← ch13_map_eq_productMeasure M μ θ₀ hXm hind hlaw n, measureReal_def, measureReal_def,
    Measure.map_apply (measurable_pi_iff.mpr fun i => hXm i.val) hS]

/-- PSE Theorem 13.6.
Consistency `θ̂_n →p θ₀` of a sample-tuple MLE over a compact `Θ`, read on an i.i.d. sequence
(`Result 10.18` under the conditions of `Theorem 10.9`). Helper for the bridge. -/
theorem ch13_consistency {𝓧 Ω : Type*} [MeasurableSpace 𝓧] [MeasurableSpace Ω] {m : ℕ}
    (M : ParametricFamily 𝓧 (EuclideanSpace ℝ (Fin m)))
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure 𝓧} {X : ℕ → Ω → 𝓧}
    (hind : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hQ : P.map (X 0) = Q)
    {Θ : Set (EuclideanSpace ℝ (Fin m))} (hΘ_comp : IsCompact Θ)
    {θ₀ : EuclideanSpace ℝ (Fin m)} (hθ₀ : θ₀ ∈ Θ)
    (hf_pos : ∀ θ x, 0 < M.density θ x)
    (hcont : ∀ᵐ x ∂Q, ContinuousOn (fun θ => Real.log (M.density θ x)) Θ)
    {G_log : 𝓧 → ℝ} (hG_log_int : Integrable G_log Q)
    (hG_log_bd : ∀ᵐ x ∂Q, ∀ θ ∈ Θ, |Real.log (M.density θ x)| ≤ G_log x)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ₀ →
      Ch10.expectedLogLik M.density Q θ < Ch10.expectedLogLik M.density Q θ₀)
    (est : ∀ n, (Fin n → 𝓧) → EuclideanSpace ℝ (Fin m)) (hθ_mem : ∀ n x, est n x ∈ Θ)
    (hmax : ∀ (n : ℕ) (x : Fin n → 𝓧),
      IsMaxOn (fun θ => (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (M.density θ (x i))) Θ (est n x)) :
    TendstoInMeasure P (fun n ω => est n (fun i : Fin n => X i.val ω)) atTop (fun _ => θ₀) := by
  have hmax_P : ∀ n ω, IsMaxOn (Ch10.sampleAvgLogLik M.density X n ω) Θ
      (est n (fun i : Fin n => X i.val ω)) := by
    intro n ω θ hθ
    change Ch10.sampleAvgLogLik M.density X n ω θ ≤
      Ch10.sampleAvgLogLik M.density X n ω (est n (fun i : Fin n => X i.val ω))
    have hm : (n : ℝ)⁻¹ * (∑ i : Fin n, Real.log (M.density θ (X i.val ω))) ≤
        (n : ℝ)⁻¹ * (∑ i : Fin n,
          Real.log (M.density (est n (fun j : Fin n => X j.val ω)) (X i.val ω))) :=
      hmax n (fun i : Fin n => X i.val ω) hθ
    have havg : ∀ u : EuclideanSpace ℝ (Fin m),
        (n : ℝ)⁻¹ * (∑ i : Fin n, Real.log (M.density u (X i.val ω))) =
          Ch10.sampleAvgLogLik M.density X n ω u := by
      intro u
      unfold Ch10.sampleAvgLogLik Ch10.sampleLogLik
      rw [Fin.sum_univ_eq_sum_range (fun j => Real.log (M.density u (X j ω))) n]
    rwa [havg θ, havg (est n (fun i : Fin n => X i.val ω))] at hm
  exact Ch10.result_10_18_consistency_pseudo_true_parameter hind hident hQ M hΘ_comp hθ₀ hf_pos
    hcont hG_log_int hG_log_bd huniq (fun n ω => hθ_mem n _) (fun n => Eventually.of_forall (hmax_P n))

/-- PSE Theorem 13.6.
Joint measurability in `(θ, x)` of an entry of the measurable sample-Hessian modification
`Ch10.logHessianMod`. Helper for the bridge. -/
theorem ch13_measurable_logHessianMod_entry {𝓧 : Type*} [MeasurableSpace 𝓧] {m : ℕ}
    {f : EuclideanSpace ℝ (Fin m) → 𝓧 → ℝ} (hf : Measurable (Function.uncurry f)) (i j : Fin m) :
    Measurable (fun p : EuclideanSpace ℝ (Fin m) × 𝓧 => Ch10.logHessianMod f p.1 p.2 i j) := by
  dsimp [Ch10.logHessianMod]
  refine Measurable.limsup fun k => measurable_const.mul ?_
  have hs := Ch10.measurable_uncurry_scoreMod hf
  have hm1 := (PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) j).measurable.comp
    (hs.comp ((measurable_fst.add_const (((k : ℝ) + 1)⁻¹ • EuclideanSpace.single i 1)).prodMk
      measurable_snd))
  have hm0 := (PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) j).measurable.comp hs
  exact hm1.sub hm0

/-- PSE Theorem 13.6.
Consistency of the sample Hessian at the MLE (step (iv) of the regular-MLE bridge: the hypothesis
`hH` of `theorem_13_6`, with `J` the expected Hessian). Under the consistency conditions of
`Theorem 10.9` (compact `Θ`, `θ₀ ∈ Θ`, dominated continuous log density, unique maximizer),
`log p(·, x) ∈ C²(ball θ₀ r)` for every `x` and an integrable Hessian envelope (the conditions of
`Theorem 10.11(c)`), every entry of `Ĥ_n = -n⁻¹ ∑ᵢ ∇² log p(θ̂_n, Xᵢ)` converges in
`P_{θ₀}^n`-probability to the expected Hessian `H(θ₀)`. -/
theorem theorem_13_6_bridge_hessian {𝓧 : Type*} [MeasurableSpace 𝓧] {m : ℕ}
    (M : ParametricFamily 𝓧 (EuclideanSpace ℝ (Fin m))) (μ : Measure 𝓧) (hPDF : IsPDFOf M μ)
    (hjoint : Measurable (Function.uncurry M.density))
    {Θ : Set (EuclideanSpace ℝ (Fin m))} (hΘ_comp : IsCompact Θ)
    {θ₀ : EuclideanSpace ℝ (Fin m)} (hθ₀ : θ₀ ∈ Θ)
    (Q : Measure 𝓧) (hQdef : Q = μ.withDensity fun x => ENNReal.ofReal (M.density θ₀ x))
    (hf_pos : ∀ θ x, 0 < M.density θ x)
    (hcont : ∀ᵐ x ∂Q, ContinuousOn (fun θ => Real.log (M.density θ x)) Θ)
    {G_log : 𝓧 → ℝ} (hG_log_int : Integrable G_log Q)
    (hG_log_bd : ∀ᵐ x ∂Q, ∀ θ ∈ Θ, |Real.log (M.density θ x)| ≤ G_log x)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ₀ →
      Ch10.expectedLogLik M.density Q θ < Ch10.expectedLogLik M.density Q θ₀)
    (hs_L2 : MemLp (obsScore M.density θ₀) 2 Q)
    {r : ℝ} (hr : 0 < r)
    (hC2 : ∀ x, ContDiffOn ℝ 2 (fun u => Real.log (M.density u x)) (Metric.ball θ₀ r))
    {G_H : 𝓧 → ℝ} (hGH_int : Integrable G_H Q)
    (hGH_bd : ∀ᵐ x ∂Q, ∀ θ ∈ Metric.ball θ₀ r,
      ‖Ch10.hessianMatrix (fun u => Real.log (M.density u x)) θ‖ ≤ G_H x)
    (est : ∀ n, (Fin n → 𝓧) → EuclideanSpace ℝ (Fin m)) (hest : ∀ n, Measurable (est n))
    (hθ_mem : ∀ n x, est n x ∈ Θ)
    (hmax : ∀ (n : ℕ) (x : Fin n → 𝓧),
      IsMaxOn (fun θ => (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (M.density θ (x i))) Θ (est n x)) :
    ∀ (a b : Fin m) (ε : ℝ), 0 < ε →
      Tendsto (fun n : ℕ => (productMeasure M μ θ₀ n).real
        {ω : Fin n → 𝓧 | ε ≤ |(Matrix.of fun a b => -(n : ℝ)⁻¹ * ∑ i : Fin n,
            Ch10.hessianMatrix (fun u => Real.log (M.density u (ω i))) (est n ω) a b) a b
          - Ch10.expectedHessian M.density Q θ₀ a b|}) atTop (𝓝 0) := by
  intro a b ε hε
  have : IsProbabilityMeasure Q := by
    rw [hQdef]; exact isProbabilityMeasure_withDensity_parametric M μ hPDF θ₀
  obtain ⟨Ω, mΩ, P, X, hXm, hlaw, hind, hP⟩ := ProbabilityTheory.exists_iid ℕ Q
  have hlaw' : ∀ i, P.map (X i) = Q := fun i => (hlaw i).map_eq
  have hlawQ : ∀ i, P.map (X i) = μ.withDensity fun x => ENNReal.ofReal (M.density θ₀ x) :=
    fun i => (hlaw' i).trans hQdef
  have hident : ∀ i, IdentDistrib (X i) (X 0) P P := fun i =>
    ⟨(hXm i).aemeasurable, (hXm 0).aemeasurable, by rw [hlaw' i, hlaw' 0]⟩
  have hcons := ch13_consistency M hind hident (hlaw' 0) hΘ_comp hθ₀ hf_pos hcont hG_log_int
    hG_log_bd huniq est hθ_mem hmax
  have hlog_int : Integrable (fun x => Real.log (M.density θ₀ x)) Q :=
    hG_log_int.mono' (Real.measurable_log.comp (M.density_meas θ₀)).aestronglyMeasurable
      (hG_log_bd.mono fun x hx => by simpa [Real.norm_eq_abs] using hx θ₀ hθ₀)
  have hs_int : Integrable (fun x => ‖obsScore M.density θ₀ x‖) Q :=
    (hs_L2.integrable one_le_two).norm
  have hH := Ch10.sampleHessianEst_tendstoInMeasure hind hident (hlaw' 0) M hr hlog_int hs_int
    (ae_of_all _ hC2) hGH_int hGH_bd hcons
  have hab := (Ch10.tendstoInMeasure_matrix_iff_entry.mp hH) a b
  have hA := (tendstoInMeasure_iff_norm.mp hab) ε hε
  have hB := (tendstoInMeasure_iff_dist.mp hcons) r hr
  set H₀ : ℝ := Ch10.expectedHessian M.density Q θ₀ a b with hH₀
  -- measurable modification of the sample Hessian entry
  let Hm : ∀ n, (Fin n → 𝓧) → ℝ := fun n ω =>
    -(n : ℝ)⁻¹ * ∑ i : Fin n, Ch10.logHessianMod M.density (est n ω) (ω i) a b
  have hHm_meas : ∀ n, Measurable (Hm n) := by
    intro n
    refine measurable_const.mul (Finset.measurable_sum _ fun i _ => ?_)
    have h1 := (ch13_measurable_logHessianMod_entry hjoint a b).comp
      ((hest n).prodMk (measurable_pi_apply i))
    exact h1
  have hEq : ∀ n (ω : Fin n → 𝓧), dist (est n ω) θ₀ < r →
      Hm n ω = -(n : ℝ)⁻¹ * ∑ i : Fin n,
        Ch10.hessianMatrix (fun u => Real.log (M.density u (ω i))) (est n ω) a b := by
    intro n ω hd
    have hmem : est n ω ∈ Metric.ball θ₀ r := hd
    show -(n : ℝ)⁻¹ * ∑ i : Fin n, Ch10.logHessianMod M.density (est n ω) (ω i) a b = _
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Ch10.logHessianMod_eq_hessianMatrix Metric.isOpen_ball hmem (hC2 (ω i))]
  have hsum : Tendsto (fun n : ℕ =>
      P.real {ω | ε ≤ ‖Ch10.sampleHessianEst M.density X
          (fun n ω => est n (fun i : Fin n => X i.val ω)) n ω a b - H₀‖} +
        P.real {ω | r ≤ dist (est n (fun i : Fin n => X i.val ω)) θ₀}) atTop (𝓝 0) := by
    have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hA
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hB
    rw [ENNReal.toReal_zero] at h1 h2
    have := h1.add h2
    rw [add_zero] at this
    exact this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => measureReal_nonneg) fun n => ?_
  have hS'meas : MeasurableSet ({ω : Fin n → 𝓧 | ε ≤ ‖Hm n ω - H₀‖} ∪
      {ω | r ≤ dist (est n ω) θ₀}) :=
    (measurableSet_le measurable_const ((hHm_meas n).sub_const _).norm).union
      (measurableSet_le measurable_const ((hest n).dist measurable_const))
  have hsub1 : {ω : Fin n → 𝓧 | ε ≤ |(Matrix.of fun a b => -(n : ℝ)⁻¹ * ∑ i : Fin n,
      Ch10.hessianMatrix (fun u => Real.log (M.density u (ω i))) (est n ω) a b) a b - H₀|} ⊆
      {ω : Fin n → 𝓧 | ε ≤ ‖Hm n ω - H₀‖} ∪ {ω | r ≤ dist (est n ω) θ₀} := by
    intro ω hω
    by_cases hd : dist (est n ω) θ₀ < r
    · left
      simp only [Set.mem_ofPred_eq, Matrix.of_apply] at hω ⊢
      rw [hEq n ω hd, Real.norm_eq_abs]
      exact hω
    · right
      exact not_lt.mp hd
  have hsub2 : (fun ω (i : Fin n) => X i.val ω) ⁻¹'
      ({ω : Fin n → 𝓧 | ε ≤ ‖Hm n ω - H₀‖} ∪ {ω | r ≤ dist (est n ω) θ₀}) ⊆
      {ω | ε ≤ ‖Ch10.sampleHessianEst M.density X
          (fun n ω => est n (fun i : Fin n => X i.val ω)) n ω a b - H₀‖} ∪
        {ω | r ≤ dist (est n (fun i : Fin n => X i.val ω)) θ₀} := by
    intro ω hω
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
    by_cases hd : dist (est n (fun i : Fin n => X i.val ω)) θ₀ < r
    · left
      rcases hω with hω | hω
      · rw [hEq n _ hd] at hω
        have hrange : Ch10.sampleHessianEst M.density X
            (fun n ω => est n (fun i : Fin n => X i.val ω)) n ω a b =
            -(n : ℝ)⁻¹ * ∑ i : Fin n, Ch10.hessianMatrix
              (fun u => Real.log (M.density u (X i.val ω))) (est n (fun i : Fin n => X i.val ω))
                a b := by
          simp only [Ch10.sampleHessianEst, Matrix.of_apply]
          rw [Fin.sum_univ_eq_sum_range (fun j => Ch10.hessianMatrix
            (fun u => Real.log (M.density u (X j ω))) (est n (fun i : Fin n => X i.val ω)) a b) n]
        rw [hrange]
        exact hω
      · exact absurd hω (not_le.mpr hd)
    · right
      exact not_lt.mp hd
  calc (productMeasure M μ θ₀ n).real {ω : Fin n → 𝓧 | ε ≤ |(Matrix.of fun a b =>
        -(n : ℝ)⁻¹ * ∑ i : Fin n,
          Ch10.hessianMatrix (fun u => Real.log (M.density u (ω i))) (est n ω) a b) a b - H₀|}
      ≤ (productMeasure M μ θ₀ n).real ({ω : Fin n → 𝓧 | ε ≤ ‖Hm n ω - H₀‖} ∪
          {ω | r ≤ dist (est n ω) θ₀}) := by
        have := productMeasure_isProbabilityMeasure M μ hPDF θ₀ n
        exact measureReal_mono hsub1
    _ = P.real ((fun ω (i : Fin n) => X i.val ω) ⁻¹'
          ({ω : Fin n → 𝓧 | ε ≤ ‖Hm n ω - H₀‖} ∪ {ω | r ≤ dist (est n ω) θ₀})) :=
        ch13_probReal_eq M μ θ₀ hXm hind hlawQ n hS'meas
    _ ≤ P.real ({ω | ε ≤ ‖Ch10.sampleHessianEst M.density X
          (fun n ω => est n (fun i : Fin n => X i.val ω)) n ω a b - H₀‖} ∪
        {ω | r ≤ dist (est n (fun i : Fin n => X i.val ω)) θ₀}) := measureReal_mono hsub2
    _ ≤ _ := measureReal_union_le _ _

/-- PSE Theorem 13.6.
The model `M` with every parameter outside `Θ` sent to the density at `θ₀`. An exact maximizer of the
likelihood over `Θ ∋ θ₀` is a global maximizer for this family, which agrees with `M` on `Θ`.
Helper for the bridge. -/
def ch13_extend {𝓧 : Type*} [MeasurableSpace 𝓧] {m : ℕ}
    (M : ParametricFamily 𝓧 (EuclideanSpace ℝ (Fin m))) (Θ : Set (EuclideanSpace ℝ (Fin m)))
    (θ₀ : EuclideanSpace ℝ (Fin m)) : ParametricFamily 𝓧 (EuclideanSpace ℝ (Fin m)) := by
  classical
  exact
    { density := fun θ => if θ ∈ Θ then M.density θ else M.density θ₀
      density_meas := fun θ => by
        by_cases h : θ ∈ Θ
        · simpa [h] using M.density_meas θ
        · simpa [h] using M.density_meas θ₀
      density_nonneg := fun θ x => by
        by_cases h : θ ∈ Θ
        · simpa [h] using M.density_nonneg θ x
        · simpa [h] using M.density_nonneg θ₀ x }

/-- PSE Theorem 13.6. `ch13_extend M Θ θ₀` agrees with `M` on `Θ`. -/
theorem ch13_extend_density_of_mem {𝓧 : Type*} [MeasurableSpace 𝓧] {m : ℕ}
    (M : ParametricFamily 𝓧 (EuclideanSpace ℝ (Fin m))) (Θ : Set (EuclideanSpace ℝ (Fin m)))
    (θ₀ : EuclideanSpace ℝ (Fin m)) {θ : EuclideanSpace ℝ (Fin m)} (h : θ ∈ Θ) :
    (ch13_extend M Θ θ₀).density θ = M.density θ := by
  simp [ch13_extend, h]

/-- PSE Theorem 13.6. Off `Θ`, `ch13_extend M Θ θ₀` has the density at `θ₀`. -/
theorem ch13_extend_density_of_notMem {𝓧 : Type*} [MeasurableSpace 𝓧] {m : ℕ}
    (M : ParametricFamily 𝓧 (EuclideanSpace ℝ (Fin m))) (Θ : Set (EuclideanSpace ℝ (Fin m)))
    (θ₀ : EuclideanSpace ℝ (Fin m)) {θ : EuclideanSpace ℝ (Fin m)} (h : θ ∉ Θ) :
    (ch13_extend M Θ θ₀).density θ = M.density θ₀ := by
  simp [ch13_extend, h]

/-- PSE Theorem 13.6. `ch13_extend M Θ θ₀` is again a family of probability densities. -/
theorem ch13_extend_isPDF {𝓧 : Type*} [MeasurableSpace 𝓧] {m : ℕ}
    (M : ParametricFamily 𝓧 (EuclideanSpace ℝ (Fin m))) (μ : Measure 𝓧)
    (Θ : Set (EuclideanSpace ℝ (Fin m))) (θ₀ : EuclideanSpace ℝ (Fin m)) (hPDF : IsPDFOf M μ) :
    IsPDFOf (ch13_extend M Θ θ₀) μ := by
  refine ⟨fun θ => ?_, fun θ => ?_⟩
  · by_cases h : θ ∈ Θ
    · rw [ch13_extend_density_of_mem M Θ θ₀ h]; exact hPDF.density_integral_eq_one θ
    · rw [ch13_extend_density_of_notMem M Θ θ₀ h]; exact hPDF.density_integral_eq_one θ₀
  · by_cases h : θ ∈ Θ
    · rw [ch13_extend_density_of_mem M Θ θ₀ h]; exact hPDF.density_integrable θ
    · rw [ch13_extend_density_of_notMem M Θ θ₀ h]; exact hPDF.density_integrable θ₀

/-- PSE Theorem 13.6. DQM at an interior `θ₀` only sees `M` near `θ₀`, so it passes to
`ch13_extend M Θ θ₀`. -/
theorem ch13_extend_dqm {𝓧 : Type*} [MeasurableSpace 𝓧] {m : ℕ}
    (M : ParametricFamily 𝓧 (EuclideanSpace ℝ (Fin m))) (μ : Measure 𝓧)
    (Θ : Set (EuclideanSpace ℝ (Fin m))) {θ₀ : EuclideanSpace ℝ (Fin m)}
    (hθ₀int : θ₀ ∈ interior Θ) (ℓ : 𝓧 → EuclideanSpace ℝ (Fin m))
    (hDQM : DifferentiableQuadraticMean M μ θ₀ ℓ) :
    DifferentiableQuadraticMean (ch13_extend M Θ θ₀) μ θ₀ ℓ := by
  have hθ₀Θ : θ₀ ∈ Θ := interior_subset hθ₀int
  have hsq : ∀ θ ∈ Θ, ∀ x, (ch13_extend M Θ θ₀).sqrtDensity θ x = M.sqrtDensity θ x := by
    intro θ hθ x
    simp only [ParametricFamily.sqrtDensity, ch13_extend_density_of_mem M Θ θ₀ hθ]
  have hev : ∀ᶠ h in 𝓝 (0 : EuclideanSpace ℝ (Fin m)), θ₀ + h ∈ Θ := by
    have ht : Tendsto (fun h : EuclideanSpace ℝ (Fin m) => θ₀ + h) (𝓝 0) (𝓝 (θ₀ + 0)) :=
      tendsto_const_nhds.add tendsto_id
    rw [add_zero] at ht
    exact ht.eventually (mem_interior_iff_mem_nhds.mp hθ₀int)
  refine ⟨?_, ?_⟩
  · filter_upwards [hDQM.mem, hev] with h hmem hh
    simp only [hsq _ hh, hsq _ hθ₀Θ]
    exact hmem
  · refine hDQM.isLittleO.congr' ?_ EventuallyEq.rfl
    filter_upwards [hev] with h hh
    simp only [hsq _ hh, hsq _ hθ₀Θ]

/-- PSE Theorem 13.6.
The StatLean Fisher-information matrix of the score `ℓ = ∇ log p(θ₀, ·)` is the PSE Fisher
information `fisherInfo` under `P_{θ₀} = μ.withDensity p(θ₀, ·)`. -/
theorem ch13_fisherInformationMatrix_eq {𝓧 : Type*} [MeasurableSpace 𝓧] {m : ℕ}
    (M : ParametricFamily 𝓧 (EuclideanSpace ℝ (Fin m))) (μ : Measure 𝓧)
    (θ₀ : EuclideanSpace ℝ (Fin m)) (ℓ : 𝓧 → EuclideanSpace ℝ (Fin m))
    (hℓ : ∀ x, ℓ x = obsScore M.density θ₀ x) :
    fisherInformationMatrix M μ θ₀ ℓ =
      fisherInfo M.density θ₀ (μ.withDensity fun x => ENNReal.ofReal (M.density θ₀ x)) := by
  ext i j
  simp only [fisherInformationMatrix, fisherInfo, Matrix.of_apply, fisherInformation]
  rw [integral_withDensity_eq_integral_toReal_smul (M.density_meas θ₀).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (M.density_nonneg θ₀ x), ← hℓ x]
  rw [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
  simp only [map_one, one_mul]
  ring

/-- PSE Theorem 13.6.
The event `{ε ≤ ‖√n (θ̂_n - θ₀) - J⁻¹ n^{-1/2} ∑ ℓ(xᵢ)‖}` is measurable for a measurable estimator
and a measurable score. Helper for the bridge. -/
theorem ch13_measurableSet_linErr {𝓧 : Type*} [MeasurableSpace 𝓧] {m : ℕ}
    (θ₀ : EuclideanSpace ℝ (Fin m)) {ℓ : 𝓧 → EuclideanSpace ℝ (Fin m)} (hℓ : Measurable ℓ)
    (J : Matrix (Fin m) (Fin m) ℝ) (est : ∀ n, (Fin n → 𝓧) → EuclideanSpace ℝ (Fin m))
    (hest : ∀ n, Measurable (est n)) (ε : ℝ) (n : ℕ) :
    MeasurableSet {ω : Fin n → 𝓧 |
      ε ≤ ‖Real.sqrt n • (est n ω - θ₀) - mulVecE J⁻¹ (scoreSum ℓ n ω)‖} := by
  have hs : Measurable (fun ω : Fin n → 𝓧 => ∑ i : Fin n, ℓ (ω i)) :=
    Finset.measurable_sum (f := fun i (ω : Fin n → 𝓧) => ℓ (ω i)) Finset.univ
      (fun i _ => hℓ.comp (measurable_pi_apply i))
  have h1 : Measurable (fun ω : Fin n → 𝓧 => scoreSum ℓ n ω) := by
    unfold scoreSum
    exact hs.const_smul ((Real.sqrt n)⁻¹)
  have h2 : Measurable (fun ω : Fin n → 𝓧 => mulVecE J⁻¹ (scoreSum ℓ n ω)) := by
    simp only [mulVecE_apply_clm]
    exact (Matrix.toEuclideanCLM (𝕜 := ℝ) J⁻¹).continuous.measurable.comp h1
  have h3 : Measurable (fun ω : Fin n → 𝓧 => Real.sqrt n • (est n ω - θ₀)) :=
    ((hest n).sub_const θ₀).const_smul (Real.sqrt n)
  exact measurableSet_le measurable_const (h3.sub h2).norm

/-- PSE Theorem 13.6.
Asymptotic linearity of the MLE (step (iii) of the regular-MLE bridge, giving the hypothesis `hlin` of
`theorem_13_6`, with `J` the expected Hessian). Under the conditions of `Theorem 10.9` (compact
`Θ`, `θ₀ ∈ interior Θ`, dominated continuous log density, unique maximizer, Lipschitz score with an
`L²` constant `B`, `H(θ₀)` positive definite, `I(θ₀) = H(θ₀)`), with the differentiability and
Lipschitz conditions for every `x`, the score `ℓ = ∇ log p(θ₀, ·)` measurable, and DQM at `θ₀`
(step (i)), the MLE over `Θ` satisfies `√n (θ̂_n - θ₀) = H(θ₀)⁻¹ n^{-1/2} ∑ ℓ(Xᵢ) + o_p(1)`.
Proof: van der Vaart (1998, Theorem 5.39) in StatLean, applied to the family extended by `θ₀` off
`Θ`, with consistency from `Result 10.18`. -/
theorem theorem_13_6_bridge_asymptoticallyLinear {𝓧 : Type} [MeasurableSpace 𝓧] {m : ℕ}
    (M : ParametricFamily 𝓧 (EuclideanSpace ℝ (Fin m))) (μ : Measure 𝓧) (hPDF : IsPDFOf M μ)
    {Θ : Set (EuclideanSpace ℝ (Fin m))} (hΘ_comp : IsCompact Θ)
    {θ₀ : EuclideanSpace ℝ (Fin m)} (hθ₀_int : θ₀ ∈ interior Θ)
    (Q : Measure 𝓧) (hQdef : Q = μ.withDensity fun x => ENNReal.ofReal (M.density θ₀ x))
    (hf_pos : ∀ θ x, 0 < M.density θ x)
    (hcont : ∀ᵐ x ∂Q, ContinuousOn (fun θ => Real.log (M.density θ x)) Θ)
    {G_log : 𝓧 → ℝ} (hG_log_int : Integrable G_log Q)
    (hG_log_bd : ∀ᵐ x ∂Q, ∀ θ ∈ Θ, |Real.log (M.density θ x)| ≤ G_log x)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ₀ →
      Ch10.expectedLogLik M.density Q θ < Ch10.expectedLogLik M.density Q θ₀)
    {r : ℝ} (hr : 0 < r)
    (hdiff : ∀ x, DifferentiableOn ℝ (fun θ => Real.log (M.density θ x)) (Metric.ball θ₀ r))
    {B : 𝓧 → ℝ} (hB_meas : Measurable B) (hB_L2 : MemLp B 2 Q)
    (hLip : ∀ x, ∀ θ₁ ∈ Metric.ball θ₀ r, ∀ θ₂ ∈ Metric.ball θ₀ r,
      ‖obsScore M.density θ₁ x - obsScore M.density θ₂ x‖ ≤ B x * ‖θ₁ - θ₂‖)
    (hH_pos : (Ch10.expectedHessian M.density Q θ₀).PosDef)
    (hIH : fisherInfo M.density θ₀ Q = Ch10.expectedHessian M.density Q θ₀)
    (ℓ : 𝓧 → EuclideanSpace ℝ (Fin m)) (hℓ_meas : Measurable ℓ)
    (hℓ : ∀ x, ℓ x = obsScore M.density θ₀ x)
    (hDQM : DifferentiableQuadraticMean M μ θ₀ ℓ)
    (est : ∀ n, (Fin n → 𝓧) → EuclideanSpace ℝ (Fin m)) (hest : ∀ n, Measurable (est n))
    (hθ_mem : ∀ n x, est n x ∈ Θ)
    (hmax : ∀ (n : ℕ) (x : Fin n → 𝓧),
      IsMaxOn (fun θ => (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (M.density θ (x i))) Θ (est n x)) :
    IsAsymptoticallyLinear M μ θ₀ ℓ (Ch10.expectedHessian M.density Q θ₀) est := by
  have hθ₀Θ : θ₀ ∈ Θ := interior_subset hθ₀_int
  have : IsProbabilityMeasure Q := by
    rw [hQdef]; exact isProbabilityMeasure_withDensity_parametric M μ hPDF θ₀
  obtain ⟨Ω, mΩ, P, X, hXm, hlaw, hind, hP⟩ := ProbabilityTheory.exists_iid ℕ Q
  have hlaw' : ∀ i, P.map (X i) = Q := fun i => (hlaw i).map_eq
  have hlawQ : ∀ i, P.map (X i) = μ.withDensity fun x => ENNReal.ofReal (M.density θ₀ x) :=
    fun i => (hlaw' i).trans hQdef
  have hident : ∀ i, IdentDistrib (X i) (X 0) P P := fun i =>
    ⟨(hXm i).aemeasurable, (hXm 0).aemeasurable, by rw [hlaw' i, hlaw' 0]⟩
  have hcons := ch13_consistency M hind hident (hlaw' 0) hΘ_comp hθ₀Θ hf_pos hcont hG_log_int
    hG_log_bd huniq est hθ_mem hmax
  -- a closed ball around `θ₀` inside `Θ ∩ ball θ₀ r`
  obtain ⟨ε₁, hε₁, hball_int⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hθ₀_int)
  set ρ : ℝ := min (r / 2) (ε₁ / 2) with hρ
  have hρpos : 0 < ρ := lt_min (half_pos hr) (half_pos hε₁)
  have hcb : Metric.closedBall θ₀ ρ ⊆ Θ ∩ Metric.ball θ₀ r := by
    intro u hu
    have hu' : dist u θ₀ ≤ ρ := hu
    refine ⟨hball_int ?_, ?_⟩
    · show dist u θ₀ < ε₁
      linarith [min_le_right (r / 2) (ε₁ / 2)]
    · show dist u θ₀ < r
      linarith [min_le_left (r / 2) (ε₁ / 2)]
  have hd' : (ch13_extend M Θ θ₀).density θ₀ = M.density θ₀ :=
    ch13_extend_density_of_mem M Θ θ₀ hθ₀Θ
  have hPDF' := ch13_extend_isPDF M μ Θ θ₀ hPDF
  have hDQM' := ch13_extend_dqm M μ Θ hθ₀_int ℓ hDQM
  -- the log-likelihood Lipschitz envelope of vdV Theorem 5.39
  have hℓL2 : MemLp ℓ 2 Q := by
    have h : MemLp ℓ 2 (μ.withDensity fun x => ENNReal.ofReal (M.density θ₀ x)) :=
      dqm_scoreVector_memLp_two M μ θ₀ ℓ hℓ_meas hPDF hDQM
    rw [hQdef]; exact h
  have hmenv : MemLp (fun x => ‖ℓ x‖ + ρ * max (B x) 0) 2
      (μ.withDensity fun x => ENNReal.ofReal ((ch13_extend M Θ θ₀).density θ₀ x)) := by
    have hBmax : MemLp (fun x => max (B x) 0) 2 Q :=
      hB_L2.mono (hB_meas.max measurable_const).aestronglyMeasurable (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (le_abs_self _) (abs_nonneg _))
    rw [hd', ← hQdef]
    exact hℓL2.norm.add (hBmax.const_mul ρ)
  have hmenv_meas : Measurable (fun x => ‖ℓ x‖ + ρ * max (B x) 0) :=
    hℓ_meas.norm.add (measurable_const.mul (hB_meas.max measurable_const))
  have hLip' : ∀ θ₁ ∈ Metric.closedBall θ₀ ρ, ∀ θ₂ ∈ Metric.closedBall θ₀ ρ, ∀ x,
      |(ch13_extend M Θ θ₀).logDensity θ₁ x - (ch13_extend M Θ θ₀).logDensity θ₂ x| ≤
        (fun x => ‖ℓ x‖ + ρ * max (B x) 0) x * ‖θ₁ - θ₂‖ := by
    intro θ₁ h₁ θ₂ h₂ x
    simp only [ParametricFamily.logDensity]
    rw [ch13_extend_density_of_mem M Θ θ₀ (hcb h₁).1,
      ch13_extend_density_of_mem M Θ θ₀ (hcb h₂).1, ← Real.norm_eq_abs]
    refine (convex_closedBall θ₀ ρ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := fun u => Real.log (M.density u x)) (fun u hu => ?_) (fun u hu => ?_) h₂ h₁
    · exact (hdiff x u (hcb hu).2).differentiableAt (Metric.isOpen_ball.mem_nhds (hcb hu).2)
    · rw [ch13_norm_fderiv_eq]
      have h1 := hLip x u (hcb hu).2 θ₀ (Metric.mem_ball_self hr)
      have h2 : ‖u - θ₀‖ ≤ ρ := by rw [← dist_eq_norm]; exact hu
      have h3 : ‖obsScore M.density u x - obsScore M.density θ₀ x‖ ≤ max (B x) 0 * ρ :=
        h1.trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left h2 (le_max_right _ _)))
      have h4 := norm_sub_norm_le (obsScore M.density u x) (obsScore M.density θ₀ x)
      show ‖obsScore M.density u x‖ ≤ ‖ℓ x‖ + ρ * max (B x) 0
      rw [hℓ x]
      linarith [h3, h4, mul_comm ρ (max (B x) 0)]
  -- Fisher information of the extended family
  have hFIM : fisherInformationMatrix (ch13_extend M Θ θ₀) μ θ₀ ℓ =
      Ch10.expectedHessian M.density Q θ₀ := by
    have h1 : fisherInformationMatrix (ch13_extend M Θ θ₀) μ θ₀ ℓ =
        fisherInformationMatrix M μ θ₀ ℓ := by
      unfold fisherInformationMatrix fisherInformation
      rw [hd']
    rw [h1, ch13_fisherInformationMatrix_eq M μ θ₀ ℓ hℓ, ← hQdef, hIH]
  have hI' : (fisherInformationMatrix (ch13_extend M Θ θ₀) μ θ₀ ℓ).PosDef := by
    rw [hFIM]; exact hH_pos
  -- the exact MLE over `Θ` is a global MLE of the extended family
  have hprod_le : ∀ n (x : Fin n → 𝓧), ∀ θ ∈ Θ,
      ∏ i, M.density θ (x i) ≤ ∏ i, M.density (est n x) (x i) := by
    intro n x θ hθ
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have h : (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (M.density θ (x i)) ≤
          (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (M.density (est n x) (x i)) := hmax n x hθ
      have hn' : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hn)
      have hsum := le_of_mul_le_mul_left h hn'
      rw [← Real.exp_log (Finset.prod_pos fun i _ => hf_pos θ (x i)),
        ← Real.exp_log (Finset.prod_pos fun i _ => hf_pos (est n x) (x i)),
        Real.log_prod (fun i _ => (hf_pos θ (x i)).ne'),
        Real.log_prod (fun i _ => (hf_pos (est n x) (x i)).ne')]
      exact Real.exp_le_exp.mpr hsum
  have hMLE' : MaximumLikelihood.IsMaximumLikelihoodEstimator (ch13_extend M Θ θ₀) est := by
    intro n x θ
    simp only [MaximumLikelihood.sampleLikelihood]
    rw [ch13_extend_density_of_mem M Θ θ₀ (hθ_mem n x)]
    by_cases hθ : θ ∈ Θ
    · rw [ch13_extend_density_of_mem M Θ θ₀ hθ]; exact hprod_le n x θ hθ
    · rw [ch13_extend_density_of_notMem M Θ θ₀ hθ]; exact hprod_le n x θ₀ hθ₀Θ
  have hConsistent : TendstoInProbZero (fun _ : ℕ => P)
      (fun n ξ => est n (fun i : Fin n => X i.val ξ) - θ₀) := by
    intro ε hε
    have h := (tendstoInMeasure_iff_norm.mp hcons) ε hε
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    rw [ENNReal.toReal_zero] at h2
    exact h2
  have hθhat_meas : ∀ n, Measurable (fun ξ : Ω => est n (fun i : Fin n => X i.val ξ)) :=
    fun n => (hest n).comp (measurable_pi_iff.mpr fun i => hXm i.val)
  have hlawM' : P.map (X 0) =
      μ.withDensity fun x => ENNReal.ofReal ((ch13_extend M Θ θ₀).density θ₀ x) := by
    rw [hd']; exact hlawQ 0
  have hres := (MaximumLikelihood.mle_asymptotic_normality_of_consistent (ch13_extend M Θ θ₀)
    μ θ₀ hPDF' est P X ℓ hℓ_meas hDQM' (fun x => ‖ℓ x‖ + ρ * max (B x) 0) hmenv hmenv_meas ρ
    hρpos hLip' hI' hXm hind hident hlawM' hθhat_meas hConsistent hMLE').1
  -- identify the empirical score process with `scoreSum`
  have hmean : ∀ j : Fin m, ∫ x, ℓ x j ∂(μ.withDensity fun x =>
      ENNReal.ofReal ((ch13_extend M Θ θ₀).density θ₀ x)) = 0 := by
    intro j; rw [hd']; exact dqm_scoreCoordinate_mean_zero M μ θ₀ ℓ hℓ_meas hPDF hDQM j
  have hEP : ∀ n (xs : Fin n → 𝓧), EmpiricalProcess.empiricalProcessVec (μ.withDensity fun x =>
      ENNReal.ofReal ((ch13_extend M Θ θ₀).density θ₀ x)) (fun _ i x => ℓ x i) θ₀ n xs =
        scoreSum ℓ n xs := by
    intro n xs
    ext j
    have h1 : (scoreSum ℓ n xs) j = (Real.sqrt n)⁻¹ * ∑ i, ℓ (xs i) j := by
      simp [scoreSum, WithLp.ofLp_sum, Finset.sum_apply]
    rw [h1]
    show Real.sqrt n * ((n : ℝ)⁻¹ * ∑ i, ℓ (xs i) j - ∫ x, ℓ x j ∂(μ.withDensity fun x =>
      ENNReal.ofReal ((ch13_extend M Θ θ₀).density θ₀ x))) = _
    rw [hmean j, sub_zero, ← mul_assoc, ← div_eq_mul_inv, Real.sqrt_div_self]
  unfold IsAsymptoticallyLinear
  intro ε hε
  have hS_meas : ∀ n, MeasurableSet {ω : Fin n → 𝓧 | ε ≤ ‖Real.sqrt n • (est n ω - θ₀) -
      mulVecE (Ch10.expectedHessian M.density Q θ₀)⁻¹ (scoreSum ℓ n ω)‖} :=
    fun n => ch13_measurableSet_linErr θ₀ hℓ_meas _ est hest ε n
  have hfun : (fun n : ℕ => (productMeasure M μ θ₀ n).real {ω : Fin n → 𝓧 |
      ε ≤ ‖Real.sqrt n • (est n ω - θ₀) -
        mulVecE (Ch10.expectedHessian M.density Q θ₀)⁻¹ (scoreSum ℓ n ω)‖}) =
      fun n : ℕ => P.real {ξ | ε ≤ ‖Real.sqrt n • (est n (fun i : Fin n => X i.val ξ) - θ₀) -
        mulVecE (Ch10.expectedHessian M.density Q θ₀)⁻¹
          (scoreSum ℓ n (fun i : Fin n => X i.val ξ))‖} := by
    funext n
    rw [ch13_probReal_eq M μ θ₀ hXm hind hlawQ n (hS_meas n), Set.preimage_ofPred_eq]
  have hres' := hres ε hε
  simp only [hFIM, hEP, ← mulVecE_apply_clm] at hres'
  rw [hfun]
  exact hres'

/-- PSE Theorem 13.6.
Under DQM the Fisher bilinear form is represented by the Fisher information matrix:
`fisherInformation M μ θ₀ ℓ u v = ⟪u, I v⟫` for all `u, v`. Bilinear version of StatLean's
diagonal identity, used as a helper for the bridge. -/
theorem ch13_fisherInformation_eq_inner {𝓧 : Type*} [MeasurableSpace 𝓧] {m : ℕ}
    (M : ParametricFamily 𝓧 (EuclideanSpace ℝ (Fin m))) (μ : Measure 𝓧) (hPDF : IsPDFOf M μ)
    (θ₀ : EuclideanSpace ℝ (Fin m)) (ℓ : 𝓧 → EuclideanSpace ℝ (Fin m))
    (hDQM : DifferentiableQuadraticMean M μ θ₀ ℓ) (u v : EuclideanSpace ℝ (Fin m)) :
    fisherInformation M μ θ₀ ℓ u v = ⟪u, mulVecE (fisherInformationMatrix M μ θ₀ ℓ) v⟫ := by
  have hFisher : ∀ w : EuclideanSpace ℝ (Fin m),
      Integrable (fun x => ⟪w, ℓ x⟫ ^ 2 * M.density θ₀ x) μ := fun w =>
    dqm_fisher_integrable M μ θ₀ ℓ (hPDF.density_integrable θ₀) hDQM w
      (fun t => hPDF.density_integrable (θ₀ + t • w))
  let e : Fin m → EuclideanSpace ℝ (Fin m) := fun i => EuclideanSpace.single i (1 : ℝ)
  have hcross (a b : EuclideanSpace ℝ (Fin m)) :
      Integrable (fun x => (⟪a, ℓ x⟫ * ⟪b, ℓ x⟫) * M.density θ₀ x) μ := by
    have hpol := (hFisher (a + b)).sub ((hFisher a).add (hFisher b))
    have hhalf := hpol.const_mul ((2 : ℝ)⁻¹)
    apply hhalf.congr
    filter_upwards with x
    simp only [Pi.sub_apply, Pi.add_apply, inner_add_left]
    ring
  have heval (i : Fin m) (x : 𝓧) : ⟪e i, ℓ x⟫ = (ℓ x).ofLp i := by
    simpa [e] using EuclideanSpace.inner_single_left (𝕜 := ℝ) i (1 : ℝ) (ℓ x)
  have hinner (h : EuclideanSpace ℝ (Fin m)) (x : 𝓧) :
      ⟪h, ℓ x⟫ = ∑ i, h.ofLp i * ⟪e i, ℓ x⟫ := by
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [heval]
    change (ℓ x).ofLp i * h.ofLp i = h.ofLp i * (ℓ x).ofLp i
    ring
  have hterm (i j : Fin m) :
      Integrable (fun x => (u.ofLp i * v.ofLp j) *
        ((⟪e i, ℓ x⟫ * ⟪e j, ℓ x⟫) * M.density θ₀ x)) μ :=
    (hcross (e i) (e j)).const_mul (u.ofLp i * v.ofLp j)
  rw [fisherInformation, mulVecE_apply_clm, Matrix.inner_toEuclideanCLM]
  simp only [fisherInformationMatrix, dotProduct, Matrix.mulVec]
  calc
    ∫ x, ⟪u, ℓ x⟫ * ⟪v, ℓ x⟫ * M.density θ₀ x ∂μ =
        ∫ x, ∑ i, ∑ j, (u.ofLp i * v.ofLp j) *
          ((⟪e i, ℓ x⟫ * ⟪e j, ℓ x⟫) * M.density θ₀ x) ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      rw [hinner u, hinner v, Fintype.sum_mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ i, ∫ x, ∑ j, (u.ofLp i * v.ofLp j) *
          ((⟪e i, ℓ x⟫ * ⟪e j, ℓ x⟫) * M.density θ₀ x) ∂μ := by
      apply integral_finsetSum
      intro i _
      apply integrable_finsetSum
      intro j _
      exact hterm i j
    _ = ∑ i, ∑ j, ∫ x, (u.ofLp i * v.ofLp j) *
          ((⟪e i, ℓ x⟫ * ⟪e j, ℓ x⟫) * M.density θ₀ x) ∂μ := by
      apply Finset.sum_congr rfl
      intro i _
      apply integral_finsetSum
      intro j _
      exact hterm i j
    _ = ∑ i, u.ofLp i * ∑ j,
          (∫ x, (⟪e i, ℓ x⟫ * ⟪e j, ℓ x⟫) * M.density θ₀ x ∂μ) * v.ofLp j := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [integral_const_mul]
      ring
    _ = ∑ i, u.ofLp i * ∑ j,
          fisherInformation M μ θ₀ ℓ (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) * v.ofLp j := by
      rfl

/-- PSE Theorem 13.6.
The assumed inputs of `theorem_13_6` other than `hH` (DQM, `hJ` with `J = H(θ₀)`, asymptotic
linearity, the envelope with `Menv = max B 0` and `δ = r / 2`, and `Menv ∈ L¹(P_{θ₀})`), derived from
the conditions of `Theorem 10.9` with differentiability and the Lipschitz score for every `x`, the
DQM envelope `‖∇ log p(θ, ·)‖² p(θ, ·) ≤ G ∈ L¹(μ)` near `θ₀`, and a measurable score. -/
theorem theorem_13_6_bridge_regular_inputs {𝓧 : Type} [MeasurableSpace 𝓧] {m : ℕ}
    (M : ParametricFamily 𝓧 (EuclideanSpace ℝ (Fin m))) (μ : Measure 𝓧) (hPDF : IsPDFOf M μ)
    {Θ : Set (EuclideanSpace ℝ (Fin m))} (hΘ_comp : IsCompact Θ)
    {θ₀ : EuclideanSpace ℝ (Fin m)} (hθ₀_int : θ₀ ∈ interior Θ)
    (Q : Measure 𝓧) (hQdef : Q = μ.withDensity fun x => ENNReal.ofReal (M.density θ₀ x))
    (hf_pos : ∀ θ x, 0 < M.density θ x)
    (hcont : ∀ᵐ x ∂Q, ContinuousOn (fun θ => Real.log (M.density θ x)) Θ)
    {G_log : 𝓧 → ℝ} (hG_log_int : Integrable G_log Q)
    (hG_log_bd : ∀ᵐ x ∂Q, ∀ θ ∈ Θ, |Real.log (M.density θ x)| ≤ G_log x)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ₀ →
      Ch10.expectedLogLik M.density Q θ < Ch10.expectedLogLik M.density Q θ₀)
    {r : ℝ} (hr : 0 < r)
    (hdiff : ∀ x, DifferentiableOn ℝ (fun θ => Real.log (M.density θ x)) (Metric.ball θ₀ r))
    {B : 𝓧 → ℝ} (hB_meas : Measurable B) (hB_L2 : MemLp B 2 Q)
    (hLip : ∀ x, ∀ θ₁ ∈ Metric.ball θ₀ r, ∀ θ₂ ∈ Metric.ball θ₀ r,
      ‖obsScore M.density θ₁ x - obsScore M.density θ₂ x‖ ≤ B x * ‖θ₁ - θ₂‖)
    {G : 𝓧 → ℝ} (hG_int : Integrable G μ)
    (hG_bd : ∀ᵐ x ∂μ, ∀ θ ∈ Metric.ball θ₀ r,
      ‖obsScore M.density θ x‖ ^ 2 * M.density θ x ≤ G x)
    (hH_pos : (Ch10.expectedHessian M.density Q θ₀).PosDef)
    (hIH : fisherInfo M.density θ₀ Q = Ch10.expectedHessian M.density Q θ₀)
    (ℓ : 𝓧 → EuclideanSpace ℝ (Fin m)) (hℓ_meas : Measurable ℓ)
    (hℓ : ∀ x, ℓ x = obsScore M.density θ₀ x)
    (est : ∀ n, (Fin n → 𝓧) → EuclideanSpace ℝ (Fin m)) (hest : ∀ n, Measurable (est n))
    (hθ_mem : ∀ n x, est n x ∈ Θ)
    (hmax : ∀ (n : ℕ) (x : Fin n → 𝓧),
      IsMaxOn (fun θ => (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (M.density θ (x i))) Θ (est n x)) :
    DifferentiableQuadraticMean M μ θ₀ ℓ ∧
      (∀ u v : EuclideanSpace ℝ (Fin m), fisherInformation M μ θ₀ ℓ u v =
        ⟪u, mulVecE (Ch10.expectedHessian M.density Q θ₀) v⟫) ∧
      IsAsymptoticallyLinear M μ θ₀ ℓ (Ch10.expectedHessian M.density Q θ₀) est ∧
      Integrable (fun x => max (B x) 0)
        (μ.withDensity fun x => ENNReal.ofReal (M.density θ₀ x)) ∧
      (∀ θ θ' : EuclideanSpace ℝ (Fin m), ‖θ - θ₀‖ ≤ r / 2 → ‖θ' - θ₀‖ ≤ r / 2 → ∀ x : 𝓧,
        |Real.log (M.density θ x / M.density θ₀ x)
            - Real.log (M.density θ' x / M.density θ₀ x) - ⟪θ - θ', ℓ x⟫|
          ≤ max (B x) 0 * (‖θ - θ₀‖ + ‖θ' - θ₀‖) * ‖θ - θ'‖) := by
  have hDQM : DifferentiableQuadraticMean M μ θ₀ ℓ :=
    theorem_13_6_bridge_dqm M μ θ₀ ℓ hℓ_meas hf_pos hr (ae_of_all _ hdiff) (ae_of_all _ hℓ)
      hG_int hG_bd
  have hJeq : fisherInformationMatrix M μ θ₀ ℓ = Ch10.expectedHessian M.density Q θ₀ := by
    rw [ch13_fisherInformationMatrix_eq M μ θ₀ ℓ hℓ, ← hQdef, hIH]
  have hBmax : MemLp (fun x => max (B x) 0) 2 Q :=
    hB_L2.mono (hB_meas.max measurable_const).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _))
  have : IsProbabilityMeasure Q := by
    rw [hQdef]; exact isProbabilityMeasure_withDensity_parametric M μ hPDF θ₀
  refine ⟨hDQM, fun u v => ?_, ?_, ?_, ?_⟩
  · rw [← hJeq]; exact ch13_fisherInformation_eq_inner M μ hPDF θ₀ ℓ hDQM u v
  · exact theorem_13_6_bridge_asymptoticallyLinear M μ hPDF hΘ_comp hθ₀_int Q hQdef hf_pos hcont
      hG_log_int hG_log_bd huniq hr hdiff hB_meas hB_L2 hLip hH_pos hIH ℓ hℓ_meas hℓ hDQM est
      hest hθ_mem hmax
  · rw [← hQdef]; exact hBmax.integrable one_le_two
  · exact theorem_13_6_bridge_envelope M θ₀ ℓ hf_pos hdiff hℓ hLip (half_lt_self hr)

/-- PSE Theorem 13.6.
Wilks' theorem for the regular MLE. Let `θ̂_n` maximize the
log-likelihood over a compact `Θ` with `θ₀ ∈ interior Θ`, under the conditions of `Theorem 10.9`
(dominated continuous log density, unique maximizer, Lipschitz score with an `L²` constant,
`H(θ₀)` positive definite, `I(θ₀) = H(θ₀)`), with `log p(·, x) ∈ C²` near `θ₀` and the Lipschitz
score for every `x`, an integrable Hessian envelope, a locally dominated Fisher integrand
`‖∇ log p(θ, ·)‖² p(θ, ·) ≤ G ∈ L¹(μ)`, and the score `ℓ = ∇ log p(θ₀, ·)` measurable. Then the
conclusions of `theorem_13_6` hold with `J = H(θ₀)` and `Ĥ_n = -n⁻¹ ∑ᵢ ∇² log p(θ̂_n, Xᵢ)`. -/
theorem theorem_13_6_of_regular_mle {𝓧 : Type} [MeasurableSpace 𝓧] {m : ℕ}
    (M : ParametricFamily 𝓧 (EuclideanSpace ℝ (Fin m))) (μ : Measure 𝓧) [SigmaFinite μ]
    (hPDF : IsPDFOf M μ) (hjoint : Measurable (Function.uncurry M.density)) (hm : 0 < m)
    {Θ : Set (EuclideanSpace ℝ (Fin m))} (hΘ_comp : IsCompact Θ)
    {θ₀ : EuclideanSpace ℝ (Fin m)} (hθ₀_int : θ₀ ∈ interior Θ)
    (Q : Measure 𝓧) (hQdef : Q = μ.withDensity fun x => ENNReal.ofReal (M.density θ₀ x))
    (hf_pos : ∀ θ x, 0 < M.density θ x)
    (hcont : ∀ᵐ x ∂Q, ContinuousOn (fun θ => Real.log (M.density θ x)) Θ)
    {G_log : 𝓧 → ℝ} (hG_log_int : Integrable G_log Q)
    (hG_log_bd : ∀ᵐ x ∂Q, ∀ θ ∈ Θ, |Real.log (M.density θ x)| ≤ G_log x)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ₀ →
      Ch10.expectedLogLik M.density Q θ < Ch10.expectedLogLik M.density Q θ₀)
    {r : ℝ} (hr : 0 < r)
    (hC2 : ∀ x, ContDiffOn ℝ 2 (fun u => Real.log (M.density u x)) (Metric.ball θ₀ r))
    {B : 𝓧 → ℝ} (hB_meas : Measurable B) (hB_L2 : MemLp B 2 Q)
    (hLip : ∀ x, ∀ θ₁ ∈ Metric.ball θ₀ r, ∀ θ₂ ∈ Metric.ball θ₀ r,
      ‖obsScore M.density θ₁ x - obsScore M.density θ₂ x‖ ≤ B x * ‖θ₁ - θ₂‖)
    {G_H : 𝓧 → ℝ} (hGH_int : Integrable G_H Q)
    (hGH_bd : ∀ᵐ x ∂Q, ∀ θ ∈ Metric.ball θ₀ r,
      ‖Ch10.hessianMatrix (fun u => Real.log (M.density u x)) θ‖ ≤ G_H x)
    {G : 𝓧 → ℝ} (hG_int : Integrable G μ)
    (hG_bd : ∀ᵐ x ∂μ, ∀ θ ∈ Metric.ball θ₀ r,
      ‖obsScore M.density θ x‖ ^ 2 * M.density θ x ≤ G x)
    (hH_pos : (Ch10.expectedHessian M.density Q θ₀).PosDef)
    (hIH : fisherInfo M.density θ₀ Q = Ch10.expectedHessian M.density Q θ₀)
    (ℓ : 𝓧 → EuclideanSpace ℝ (Fin m)) (hℓ_meas : Measurable ℓ)
    (hℓ : ∀ x, ℓ x = obsScore M.density θ₀ x)
    (est : ∀ n, (Fin n → 𝓧) → EuclideanSpace ℝ (Fin m)) (hest : ∀ n, Measurable (est n))
    (hθ_mem : ∀ n x, est n x ∈ Θ)
    (hmax : ∀ (n : ℕ) (x : Fin n → 𝓧),
      IsMaxOn (fun θ => (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (M.density θ (x i))) Θ (est n x))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let LR := fun n => logLRStatistic M est (fun _ _ => θ₀) n
    let W_hat := fun n => hessianWaldStatistic (fun n (ω : Fin n → 𝓧) => Matrix.of fun a b =>
      -(n : ℝ)⁻¹ * ∑ i : Fin n,
        Ch10.hessianMatrix (fun u => Real.log (M.density u (ω i))) (est n ω) a b) θ₀ est n
    let q := StatLean.HypothesisTesting.quantile
      (⇑(ProbabilityTheory.cdf (Hansen_PSE.Common.chiSquared m))) (1 - α)
    (∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => (productMeasure M μ θ₀ n).real
        {ω : Fin n → 𝓧 | ε ≤ |LR n ω - W_hat n ω|}) atTop (𝓝 0)) ∧
      WeakConverges (fun n => (productMeasure M μ θ₀ n).map (LR n))
        (Hansen_PSE.Common.chiSquared m) ∧
      Tendsto (fun n : ℕ => (productMeasure M μ θ₀ n).real
        {ω : Fin n → 𝓧 | q < LR n ω}) atTop (𝓝 α) := by
  have hdiff : ∀ x, DifferentiableOn ℝ (fun θ => Real.log (M.density θ x)) (Metric.ball θ₀ r) :=
    fun x => (hC2 x).differentiableOn (by norm_num)
  obtain ⟨hDQM, hJ, hlin, hMenv_int, henv⟩ := theorem_13_6_bridge_regular_inputs M μ hPDF hΘ_comp
    hθ₀_int Q hQdef hf_pos hcont hG_log_int hG_log_bd huniq hr hdiff hB_meas hB_L2 hLip hG_int
    hG_bd hH_pos hIH ℓ hℓ_meas hℓ est hest hθ_mem hmax
  have : IsProbabilityMeasure Q := by
    rw [hQdef]; exact isProbabilityMeasure_withDensity_parametric M μ hPDF θ₀
  have hs_L2 : MemLp (obsScore M.density θ₀) 2 Q := by
    have h : MemLp ℓ 2 (μ.withDensity fun x => ENNReal.ofReal (M.density θ₀ x)) :=
      dqm_scoreVector_memLp_two M μ θ₀ ℓ hℓ_meas hPDF hDQM
    have hfun : obsScore M.density θ₀ = ℓ := funext fun x => (hℓ x).symm
    rw [hfun, hQdef]; exact h
  have hH := theorem_13_6_bridge_hessian M μ hPDF hjoint hΘ_comp (interior_subset hθ₀_int) Q hQdef
    hf_pos hcont hG_log_int hG_log_bd huniq hs_L2 hr hC2 hGH_int hGH_bd est hest hθ_mem hmax
  exact theorem_13_6 M μ hPDF hjoint hm θ₀ ℓ hℓ_meas hDQM _ hH_pos hJ est hest hlin
    (fun x => max (B x) 0) (hB_meas.max measurable_const) hMenv_int (r / 2) (half_pos hr) henv
    _ hH hα0 hα1

/-- PSE Theorem 13.7.
The likelihood ratio test and the t-test are asymptotically equivalent for the regular scalar MLE:
under the conditions of `theorem_13_6_of_regular_mle` with `m = 1` (no Hessian envelope needed) and
a measurable `V̂_n` with `n V̂_n →p H(θ₀)⁻¹`, the conclusion of `theorem_13_7` holds with
`J = H(θ₀)`. -/
theorem theorem_13_7_of_regular_mle {𝓧 : Type} [MeasurableSpace 𝓧]
    (M : ParametricFamily 𝓧 (EuclideanSpace ℝ (Fin 1))) (μ : Measure 𝓧) [SigmaFinite μ]
    (hPDF : IsPDFOf M μ) (hjoint : Measurable (Function.uncurry M.density))
    {Θ : Set (EuclideanSpace ℝ (Fin 1))} (hΘ_comp : IsCompact Θ)
    {θ₀ : EuclideanSpace ℝ (Fin 1)} (hθ₀_int : θ₀ ∈ interior Θ)
    (Q : Measure 𝓧) (hQdef : Q = μ.withDensity fun x => ENNReal.ofReal (M.density θ₀ x))
    (hf_pos : ∀ θ x, 0 < M.density θ x)
    (hcont : ∀ᵐ x ∂Q, ContinuousOn (fun θ => Real.log (M.density θ x)) Θ)
    {G_log : 𝓧 → ℝ} (hG_log_int : Integrable G_log Q)
    (hG_log_bd : ∀ᵐ x ∂Q, ∀ θ ∈ Θ, |Real.log (M.density θ x)| ≤ G_log x)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ₀ →
      Ch10.expectedLogLik M.density Q θ < Ch10.expectedLogLik M.density Q θ₀)
    {r : ℝ} (hr : 0 < r)
    (hC2 : ∀ x, ContDiffOn ℝ 2 (fun u => Real.log (M.density u x)) (Metric.ball θ₀ r))
    {B : 𝓧 → ℝ} (hB_meas : Measurable B) (hB_L2 : MemLp B 2 Q)
    (hLip : ∀ x, ∀ θ₁ ∈ Metric.ball θ₀ r, ∀ θ₂ ∈ Metric.ball θ₀ r,
      ‖obsScore M.density θ₁ x - obsScore M.density θ₂ x‖ ≤ B x * ‖θ₁ - θ₂‖)
    {G : 𝓧 → ℝ} (hG_int : Integrable G μ)
    (hG_bd : ∀ᵐ x ∂μ, ∀ θ ∈ Metric.ball θ₀ r,
      ‖obsScore M.density θ x‖ ^ 2 * M.density θ x ≤ G x)
    (hH_pos : (Ch10.expectedHessian M.density Q θ₀).PosDef)
    (hIH : fisherInfo M.density θ₀ Q = Ch10.expectedHessian M.density Q θ₀)
    (ℓ : 𝓧 → EuclideanSpace ℝ (Fin 1)) (hℓ_meas : Measurable ℓ)
    (hℓ : ∀ x, ℓ x = obsScore M.density θ₀ x)
    (est : ∀ n, (Fin n → 𝓧) → EuclideanSpace ℝ (Fin 1)) (hest : ∀ n, Measurable (est n))
    (hθ_mem : ∀ n x, est n x ∈ Θ)
    (hmax : ∀ (n : ℕ) (x : Fin n → 𝓧),
      IsMaxOn (fun θ => (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (M.density θ (x i))) Θ (est n x))
    (V_hat : ∀ n, (Fin n → 𝓧) → ℝ) (hV_meas : ∀ n, Measurable (V_hat n))
    (hV : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => (productMeasure M μ θ₀ n).real
        {ω : Fin n → 𝓧 |
          ε ≤ |(n : ℝ) * V_hat n ω - (Ch10.expectedHessian M.density Q θ₀ 0 0)⁻¹|})
        atTop (𝓝 0))
    {c : ℝ} (hc : 0 < c) :
    let LR := fun n => logLRStatistic M est (fun _ _ => θ₀) n
    let T_n := fun n (ω : Fin n → 𝓧) => (est n ω 0 - θ₀ 0) / Real.sqrt (V_hat n ω)
    AsymptoticallyEquivalentTests
      (fun n => productMeasure M μ θ₀ n)
      (fun n => Set.indicator {ω | c ^ 2 < LR n ω} (1 : (Fin n → 𝓧) → ℝ))
      (fun n => Set.indicator {ω | c < |T_n n ω|} (1 : (Fin n → 𝓧) → ℝ)) := by
  have hdiff : ∀ x, DifferentiableOn ℝ (fun θ => Real.log (M.density θ x)) (Metric.ball θ₀ r) :=
    fun x => (hC2 x).differentiableOn (by norm_num)
  obtain ⟨hDQM, hJ, hlin, hMenv_int, henv⟩ := theorem_13_6_bridge_regular_inputs M μ hPDF hΘ_comp
    hθ₀_int Q hQdef hf_pos hcont hG_log_int hG_log_bd huniq hr hdiff hB_meas hB_L2 hLip hG_int
    hG_bd hH_pos hIH ℓ hℓ_meas hℓ est hest hθ_mem hmax
  exact theorem_13_7 M μ hPDF hjoint θ₀ ℓ hℓ_meas hDQM _ hH_pos hJ est hest hlin
    (fun x => max (B x) 0) (hB_meas.max measurable_const) hMenv_int (r / 2) (half_pos hr) henv
    V_hat hV_meas hV hc

/-- PSE Theorem 13.7.
Scalar (`m = 1`) Hessian variance estimate `V̂_n = (n M_n)⁻¹`, where
`M_n = -n⁻¹ ∑ᵢ ∂² log p(θ̂_n, Xᵢ)` is the sample Hessian at the estimator, taken in the jointly
measurable `logHessianMod` version. It equals the Hessian whenever `θ̂_n` lies where
`log p(·, x)` is `C²` (`ch13_varHat_eq_of_mem`). The inverse uses Lean's `0⁻¹ = 0`. -/
def ch13_varHat {𝓧 : Type*} [MeasurableSpace 𝓧]
    (M : ParametricFamily 𝓧 (EuclideanSpace ℝ (Fin 1)))
    (est : ∀ n, (Fin n → 𝓧) → EuclideanSpace ℝ (Fin 1)) (n : ℕ) (ω : Fin n → 𝓧) : ℝ :=
  ((n : ℝ) * (-(n : ℝ)⁻¹ * ∑ i : Fin n, Ch10.logHessianMod M.density (est n ω) (ω i) 0 0))⁻¹

/-- PSE Theorem 13.7.
On the event `θ̂_n ∈ ball θ₀ r`, where `log p(·, x)` is `C²` for every `x`, the estimate
`ch13_varHat` is `(n Ĥ_n)⁻¹` with `Ĥ_n = -n⁻¹ ∑ᵢ ∂² log p(θ̂_n, Xᵢ)` the sample Hessian. -/
theorem ch13_varHat_eq_of_mem {𝓧 : Type*} [MeasurableSpace 𝓧]
    (M : ParametricFamily 𝓧 (EuclideanSpace ℝ (Fin 1)))
    (est : ∀ n, (Fin n → 𝓧) → EuclideanSpace ℝ (Fin 1)) {θ₀ : EuclideanSpace ℝ (Fin 1)} {r : ℝ}
    (hC2 : ∀ x, ContDiffOn ℝ 2 (fun u => Real.log (M.density u x)) (Metric.ball θ₀ r))
    (n : ℕ) (ω : Fin n → 𝓧) (hmem : est n ω ∈ Metric.ball θ₀ r) :
    ch13_varHat M est n ω = ((n : ℝ) * (-(n : ℝ)⁻¹ * ∑ i : Fin n,
      Ch10.hessianMatrix (fun u => Real.log (M.density u (ω i))) (est n ω) 0 0))⁻¹ := by
  have hsum : ∑ i : Fin n, Ch10.logHessianMod M.density (est n ω) (ω i) 0 0 =
      ∑ i : Fin n, Ch10.hessianMatrix (fun u => Real.log (M.density u (ω i))) (est n ω) 0 0 :=
    Finset.sum_congr rfl fun i _ => by
      rw [Ch10.logHessianMod_eq_hessianMatrix Metric.isOpen_ball hmem (hC2 (ω i))]
  unfold ch13_varHat
  rw [hsum]

/-- PSE Theorem 13.7. The Hessian variance estimate `ch13_varHat` is measurable. -/
theorem ch13_measurable_varHat {𝓧 : Type*} [MeasurableSpace 𝓧]
    (M : ParametricFamily 𝓧 (EuclideanSpace ℝ (Fin 1)))
    (hjoint : Measurable (Function.uncurry M.density))
    (est : ∀ n, (Fin n → 𝓧) → EuclideanSpace ℝ (Fin 1)) (hest : ∀ n, Measurable (est n))
    (n : ℕ) : Measurable (ch13_varHat M est n) := by
  have hs : Measurable (fun ω : Fin n → 𝓧 =>
      ∑ i : Fin n, Ch10.logHessianMod M.density (est n ω) (ω i) 0 0) := by
    refine Finset.measurable_sum _ fun i _ => ?_
    have h1 := (ch13_measurable_logHessianMod_entry hjoint 0 0).comp
      ((hest n).prodMk (measurable_pi_apply i))
    exact h1
  unfold ch13_varHat
  exact (measurable_const.mul (measurable_const.mul hs)).inv

/-- PSE Theorem 13.7.
Consistency of a sample-tuple MLE over a compact `Θ`, stated directly under the product law:
`P_{θ₀}^n(dist(θ̂_n, θ₀) ≥ r) → 0` for every `r > 0` (`Result 10.18`, moved from an i.i.d.
sequence to `productMeasure`). -/
theorem ch13_consistency_product {𝓧 : Type*} [MeasurableSpace 𝓧] {m : ℕ}
    (M : ParametricFamily 𝓧 (EuclideanSpace ℝ (Fin m))) (μ : Measure 𝓧) (hPDF : IsPDFOf M μ)
    {Θ : Set (EuclideanSpace ℝ (Fin m))} (hΘ_comp : IsCompact Θ)
    {θ₀ : EuclideanSpace ℝ (Fin m)} (hθ₀ : θ₀ ∈ Θ)
    (Q : Measure 𝓧) (hQdef : Q = μ.withDensity fun x => ENNReal.ofReal (M.density θ₀ x))
    (hf_pos : ∀ θ x, 0 < M.density θ x)
    (hcont : ∀ᵐ x ∂Q, ContinuousOn (fun θ => Real.log (M.density θ x)) Θ)
    {G_log : 𝓧 → ℝ} (hG_log_int : Integrable G_log Q)
    (hG_log_bd : ∀ᵐ x ∂Q, ∀ θ ∈ Θ, |Real.log (M.density θ x)| ≤ G_log x)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ₀ →
      Ch10.expectedLogLik M.density Q θ < Ch10.expectedLogLik M.density Q θ₀)
    (est : ∀ n, (Fin n → 𝓧) → EuclideanSpace ℝ (Fin m)) (hest : ∀ n, Measurable (est n))
    (hθ_mem : ∀ n x, est n x ∈ Θ)
    (hmax : ∀ (n : ℕ) (x : Fin n → 𝓧),
      IsMaxOn (fun θ => (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (M.density θ (x i))) Θ (est n x))
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => (productMeasure M μ θ₀ n).real
      {ω : Fin n → 𝓧 | r ≤ dist (est n ω) θ₀}) atTop (𝓝 0) := by
  have : IsProbabilityMeasure Q := by
    rw [hQdef]; exact isProbabilityMeasure_withDensity_parametric M μ hPDF θ₀
  obtain ⟨Ω, mΩ, P, X, hXm, hlaw, hind, hP⟩ := ProbabilityTheory.exists_iid ℕ Q
  have hlaw' : ∀ i, P.map (X i) = Q := fun i => (hlaw i).map_eq
  have hlawQ : ∀ i, P.map (X i) = μ.withDensity fun x => ENNReal.ofReal (M.density θ₀ x) :=
    fun i => (hlaw' i).trans hQdef
  have hident : ∀ i, IdentDistrib (X i) (X 0) P P := fun i =>
    ⟨(hXm i).aemeasurable, (hXm 0).aemeasurable, by rw [hlaw' i, hlaw' 0]⟩
  have hcons := ch13_consistency M hind hident (hlaw' 0) hΘ_comp hθ₀ hf_pos hcont hG_log_int
    hG_log_bd huniq est hθ_mem hmax
  have hB := (tendstoInMeasure_iff_dist.mp hcons) r hr
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hB
  rw [ENNReal.toReal_zero] at h2
  have hfun : (fun n : ℕ => (productMeasure M μ θ₀ n).real
      {ω : Fin n → 𝓧 | r ≤ dist (est n ω) θ₀}) =
      fun n : ℕ => P.real {ξ | r ≤ dist (est n (fun i : Fin n => X i.val ξ)) θ₀} := by
    funext n
    rw [ch13_probReal_eq M μ θ₀ hXm hind hlawQ n
      (measurableSet_le measurable_const ((hest n).dist measurable_const)),
      Set.preimage_ofPred_eq]
  rw [hfun]
  exact h2

/-- PSE Theorem 13.7.
The measurable sample-Hessian entry `M_n = -n⁻¹ ∑ᵢ logHessianMod p (θ̂_n) (Xᵢ) 0 0` converges in
`P_{θ₀}^n`-probability to `h` when the Hessian entry `Ĥ_n 0 0` does and `θ̂_n →p θ₀`, because the
two agree on `{θ̂_n ∈ ball θ₀ r}` where `log p(·, x)` is `C²`. -/
theorem ch13_hessianMod_tendsto {𝓧 : Type*} [MeasurableSpace 𝓧]
    (M : ParametricFamily 𝓧 (EuclideanSpace ℝ (Fin 1))) (μ : Measure 𝓧) (hPDF : IsPDFOf M μ)
    (θ₀ : EuclideanSpace ℝ (Fin 1)) (est : ∀ n, (Fin n → 𝓧) → EuclideanSpace ℝ (Fin 1))
    {r : ℝ} (hC2 : ∀ x, ContDiffOn ℝ 2 (fun u => Real.log (M.density u x)) (Metric.ball θ₀ r))
    (h : ℝ)
    (hHess : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => (productMeasure M μ θ₀ n).real
      {ω : Fin n → 𝓧 | ε ≤ |(Matrix.of fun a b => -(n : ℝ)⁻¹ * ∑ i : Fin n,
        Ch10.hessianMatrix (fun u => Real.log (M.density u (ω i))) (est n ω) a b) 0 0 - h|})
      atTop (𝓝 0))
    (hcons : Tendsto (fun n : ℕ => (productMeasure M μ θ₀ n).real
      {ω : Fin n → 𝓧 | r ≤ dist (est n ω) θ₀}) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (productMeasure M μ θ₀ n).real {ω : Fin n → 𝓧 |
      ε ≤ |-(n : ℝ)⁻¹ * ∑ i : Fin n, Ch10.logHessianMod M.density (est n ω) (ω i) 0 0 - h|})
      atTop (𝓝 0) := by
  have hsum := (hHess ε hε).add hcons
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => measureReal_nonneg) fun n => ?_
  have := productMeasure_isProbabilityMeasure M μ hPDF θ₀ n
  have hsub : {ω : Fin n → 𝓧 |
      ε ≤ |-(n : ℝ)⁻¹ * ∑ i : Fin n, Ch10.logHessianMod M.density (est n ω) (ω i) 0 0 - h|} ⊆
      {ω : Fin n → 𝓧 | ε ≤ |(Matrix.of fun a b => -(n : ℝ)⁻¹ * ∑ i : Fin n,
        Ch10.hessianMatrix (fun u => Real.log (M.density u (ω i))) (est n ω) a b) 0 0 - h|} ∪
      {ω : Fin n → 𝓧 | r ≤ dist (est n ω) θ₀} := by
    intro ω hω
    by_cases hd : dist (est n ω) θ₀ < r
    · left
      have hmem : est n ω ∈ Metric.ball θ₀ r := hd
      have hsumEq : ∑ i : Fin n, Ch10.logHessianMod M.density (est n ω) (ω i) 0 0 =
          ∑ i : Fin n, Ch10.hessianMatrix (fun u => Real.log (M.density u (ω i))) (est n ω) 0 0 :=
        Finset.sum_congr rfl fun i _ => by
          rw [Ch10.logHessianMod_eq_hessianMatrix Metric.isOpen_ball hmem (hC2 (ω i))]
      have hω' : ε ≤
          |-(n : ℝ)⁻¹ * ∑ i : Fin n, Ch10.logHessianMod M.density (est n ω) (ω i) 0 0 - h| := hω
      rw [hsumEq] at hω'
      rw [Set.mem_ofPred_eq, Matrix.of_apply]
      exact hω'
    · right
      exact not_lt.mp hd
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-- PSE Theorem 13.7.
If `M_n →p h > 0` in `P_{θ₀}^n`-probability, then `n V̂_n = M_n⁻¹ →p h⁻¹` for the Hessian variance
estimate `ch13_varHat`. Proof: `|a⁻¹ - h⁻¹| ≤ 2|a - h| / h²` when `|a - h| < h / 2`. -/
theorem ch13_varHat_tendsto {𝓧 : Type*} [MeasurableSpace 𝓧]
    (M : ParametricFamily 𝓧 (EuclideanSpace ℝ (Fin 1))) (μ : Measure 𝓧) (hPDF : IsPDFOf M μ)
    (θ₀ : EuclideanSpace ℝ (Fin 1)) (est : ∀ n, (Fin n → 𝓧) → EuclideanSpace ℝ (Fin 1))
    {h : ℝ} (hpos : 0 < h)
    (hMod : ∀ η : ℝ, 0 < η → Tendsto (fun n : ℕ => (productMeasure M μ θ₀ n).real
      {ω : Fin n → 𝓧 |
        η ≤ |-(n : ℝ)⁻¹ * ∑ i : Fin n, Ch10.logHessianMod M.density (est n ω) (ω i) 0 0 - h|})
      atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (productMeasure M μ θ₀ n).real {ω : Fin n → 𝓧 |
      ε ≤ |(n : ℝ) * ch13_varHat M est n ω - h⁻¹|}) atTop (𝓝 0) := by
  set c : ℝ := min (h / 2) (ε * h ^ 2 / 2) with hc
  have hcpos : 0 < c := lt_min (half_pos hpos) (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hMod c hcpos)
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have := productMeasure_isProbabilityMeasure M μ hPDF θ₀ n
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub : {ω : Fin n → 𝓧 | ε ≤ |(n : ℝ) * ch13_varHat M est n ω - h⁻¹|} ⊆
      {ω : Fin n → 𝓧 |
        c ≤ |-(n : ℝ)⁻¹ * ∑ i : Fin n, Ch10.logHessianMod M.density (est n ω) (ω i) 0 0 - h|} := by
    intro ω hω
    set a : ℝ := -(n : ℝ)⁻¹ * ∑ i : Fin n, Ch10.logHessianMod M.density (est n ω) (ω i) 0 0
      with ha
    have hV : (n : ℝ) * ch13_varHat M est n ω = a⁻¹ := by
      unfold ch13_varHat
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
    have hω' : ε ≤ |a⁻¹ - h⁻¹| := by
      rw [← hV]; exact hω
    show c ≤ |a - h|
    by_contra hnot
    have hlt : |a - h| < c := not_le.mp hnot
    have h1 : |a - h| < h / 2 := lt_of_lt_of_le hlt (min_le_left _ _)
    have h2 : |a - h| < ε * h ^ 2 / 2 := lt_of_lt_of_le hlt (min_le_right _ _)
    have hapos : h / 2 < a := by
      have := (abs_lt.mp h1).1
      linarith
    have ha0 : 0 < a := by linarith
    have key : |a⁻¹ - h⁻¹| < ε := by
      rw [inv_sub_inv ha0.ne' hpos.ne', abs_div, abs_of_pos (mul_pos ha0 hpos),
        div_lt_iff₀ (mul_pos ha0 hpos), abs_sub_comm]
      have h3 : h * h / 2 < a * h := by nlinarith [mul_pos (sub_pos.mpr hapos) hpos]
      have h4 : ε * (h * h / 2) < ε * (a * h) := mul_lt_mul_of_pos_left h3 hε
      have h5 : ε * h ^ 2 / 2 = ε * (h * h / 2) := by ring
      linarith
    linarith
  exact measureReal_mono hsub

/-- PSE Theorem 13.7.
The likelihood ratio test and the t-test built on the sample-Hessian variance estimate are
asymptotically equivalent for the regular scalar MLE. Take the conditions of
`theorem_13_7_of_regular_mle`, with the Hessian envelope of `Theorem 10.11(c)` in place of the
assumed `V̂_n`. Then the conclusion of `theorem_13_7` holds with `J = H(θ₀)` and
`T_n = (θ̂_n - θ₀) / √V̂_n`, where `V̂_n = (n Ĥ_n)⁻¹` (`ch13_varHat`) and
`Ĥ_n = -n⁻¹ ∑ᵢ ∂² log p(θ̂_n, Xᵢ)`. -/
theorem theorem_13_7_of_regular_mle_hessian {𝓧 : Type} [MeasurableSpace 𝓧]
    (M : ParametricFamily 𝓧 (EuclideanSpace ℝ (Fin 1))) (μ : Measure 𝓧) [SigmaFinite μ]
    (hPDF : IsPDFOf M μ) (hjoint : Measurable (Function.uncurry M.density))
    {Θ : Set (EuclideanSpace ℝ (Fin 1))} (hΘ_comp : IsCompact Θ)
    {θ₀ : EuclideanSpace ℝ (Fin 1)} (hθ₀_int : θ₀ ∈ interior Θ)
    (Q : Measure 𝓧) (hQdef : Q = μ.withDensity fun x => ENNReal.ofReal (M.density θ₀ x))
    (hf_pos : ∀ θ x, 0 < M.density θ x)
    (hcont : ∀ᵐ x ∂Q, ContinuousOn (fun θ => Real.log (M.density θ x)) Θ)
    {G_log : 𝓧 → ℝ} (hG_log_int : Integrable G_log Q)
    (hG_log_bd : ∀ᵐ x ∂Q, ∀ θ ∈ Θ, |Real.log (M.density θ x)| ≤ G_log x)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ₀ →
      Ch10.expectedLogLik M.density Q θ < Ch10.expectedLogLik M.density Q θ₀)
    {r : ℝ} (hr : 0 < r)
    (hC2 : ∀ x, ContDiffOn ℝ 2 (fun u => Real.log (M.density u x)) (Metric.ball θ₀ r))
    {B : 𝓧 → ℝ} (hB_meas : Measurable B) (hB_L2 : MemLp B 2 Q)
    (hLip : ∀ x, ∀ θ₁ ∈ Metric.ball θ₀ r, ∀ θ₂ ∈ Metric.ball θ₀ r,
      ‖obsScore M.density θ₁ x - obsScore M.density θ₂ x‖ ≤ B x * ‖θ₁ - θ₂‖)
    {G_H : 𝓧 → ℝ} (hGH_int : Integrable G_H Q)
    (hGH_bd : ∀ᵐ x ∂Q, ∀ θ ∈ Metric.ball θ₀ r,
      ‖Ch10.hessianMatrix (fun u => Real.log (M.density u x)) θ‖ ≤ G_H x)
    {G : 𝓧 → ℝ} (hG_int : Integrable G μ)
    (hG_bd : ∀ᵐ x ∂μ, ∀ θ ∈ Metric.ball θ₀ r,
      ‖obsScore M.density θ x‖ ^ 2 * M.density θ x ≤ G x)
    (hH_pos : (Ch10.expectedHessian M.density Q θ₀).PosDef)
    (hIH : fisherInfo M.density θ₀ Q = Ch10.expectedHessian M.density Q θ₀)
    (ℓ : 𝓧 → EuclideanSpace ℝ (Fin 1)) (hℓ_meas : Measurable ℓ)
    (hℓ : ∀ x, ℓ x = obsScore M.density θ₀ x)
    (est : ∀ n, (Fin n → 𝓧) → EuclideanSpace ℝ (Fin 1)) (hest : ∀ n, Measurable (est n))
    (hθ_mem : ∀ n x, est n x ∈ Θ)
    (hmax : ∀ (n : ℕ) (x : Fin n → 𝓧),
      IsMaxOn (fun θ => (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (M.density θ (x i))) Θ (est n x))
    {c : ℝ} (hc : 0 < c) :
    let LR := fun n => logLRStatistic M est (fun _ _ => θ₀) n
    let T_n := fun n (ω : Fin n → 𝓧) =>
      (est n ω 0 - θ₀ 0) / Real.sqrt (ch13_varHat M est n ω)
    AsymptoticallyEquivalentTests
      (fun n => productMeasure M μ θ₀ n)
      (fun n => Set.indicator {ω | c ^ 2 < LR n ω} (1 : (Fin n → 𝓧) → ℝ))
      (fun n => Set.indicator {ω | c < |T_n n ω|} (1 : (Fin n → 𝓧) → ℝ)) := by
  have hdiff : ∀ x, DifferentiableOn ℝ (fun θ => Real.log (M.density θ x)) (Metric.ball θ₀ r) :=
    fun x => (hC2 x).differentiableOn (by norm_num)
  have hDQM := (theorem_13_6_bridge_regular_inputs M μ hPDF hΘ_comp hθ₀_int Q hQdef hf_pos hcont
    hG_log_int hG_log_bd huniq hr hdiff hB_meas hB_L2 hLip hG_int hG_bd hH_pos hIH ℓ hℓ_meas hℓ
    est hest hθ_mem hmax).1
  have : IsProbabilityMeasure Q := by
    rw [hQdef]; exact isProbabilityMeasure_withDensity_parametric M μ hPDF θ₀
  have hs_L2 : MemLp (obsScore M.density θ₀) 2 Q := by
    have h : MemLp ℓ 2 (μ.withDensity fun x => ENNReal.ofReal (M.density θ₀ x)) :=
      dqm_scoreVector_memLp_two M μ θ₀ ℓ hℓ_meas hPDF hDQM
    have hfun : obsScore M.density θ₀ = ℓ := funext fun x => (hℓ x).symm
    rw [hfun, hQdef]; exact h
  have hHess := theorem_13_6_bridge_hessian M μ hPDF hjoint hΘ_comp (interior_subset hθ₀_int) Q
    hQdef hf_pos hcont hG_log_int hG_log_bd huniq hs_L2 hr hC2 hGH_int hGH_bd est hest hθ_mem hmax
  have hcons := ch13_consistency_product M μ hPDF hΘ_comp (interior_subset hθ₀_int) Q hQdef
    hf_pos hcont hG_log_int hG_log_bd huniq est hest hθ_mem hmax hr
  have hMod := ch13_hessianMod_tendsto M μ hPDF θ₀ est hC2 _ (hHess 0 0) hcons
  have hpos : 0 < Ch10.expectedHessian M.density Q θ₀ 0 0 := hH_pos.diag_pos
  have hV := ch13_varHat_tendsto M μ hPDF θ₀ est hpos hMod
  exact theorem_13_7_of_regular_mle M μ hPDF hjoint hΘ_comp hθ₀_int Q hQdef hf_pos hcont
    hG_log_int hG_log_bd huniq hr hC2 hB_meas hB_L2 hLip hG_int hG_bd hH_pos hIH ℓ hℓ_meas hℓ est
    hest hθ_mem hmax (ch13_varHat M est) (ch13_measurable_varHat M hjoint est hest) hV hc

end Hansen_PSE.Ch13
