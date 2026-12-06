import Hansen_PSE.Ch05.MultivariateNormal
import Hansen_PSE.Common.StochasticOrder
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # ECON Chapter 28: Schwarz's Marginal Likelihood Expansion -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open Hansen_PSE.Common
open scoped ENNReal Topology ProbabilityTheory

noncomputable section

namespace Hansen_METRICS.Ch28

private lemma ordered_segment {f g : ℝ → ℝ}
    (hD : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (g t) t)
    (hSign : ∀ t ∈ Icc (0 : ℝ) 1, g t ≤ 0) : f 1 ≤ f 0 := by
  have hAnti := antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) 1)
    (fun t ht => (hD t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hD t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(hD t (interior_subset ht)).deriv]; exact hSign t (interior_subset ht))
  exact hAnti (by simp) (by simp) zero_le_one

/-- A uniform bound on the second derivative along a segment bounds its
endpoint increment when its initial first derivative is zero. -/
lemma quadratic_upper_of_derivatives {f g h : ℝ → ℝ} {b : ℝ}
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (g t) t)
    (hG : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (h t) t)
    (hAtZero : g 0 = 0) (hBound : ∀ t ∈ Icc (0 : ℝ) 1, h t ≤ b) :
    f 1 - f 0 ≤ b / 2 := by
  let v := fun t : ℝ => g t - b * t
  have hV (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt v (h t - b) t := by
    change HasDerivAt (g - fun y => b * y) (h t - b) t
    simpa only [id_eq, mul_one] using (hG t ht).sub ((hasDerivAt_id t).const_mul b)
  have hAnti : AntitoneOn v (Icc (0 : ℝ) 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t ht => (hV t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hV t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hV t (interior_subset ht)).deriv]
        exact sub_nonpos.mpr (hBound t (interior_subset ht)))
  have hVle (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : v t ≤ 0 := by
    have := hAnti (show (0 : ℝ) ∈ Icc 0 1 by simp) ht ht.1
    simpa [v, hAtZero] using this
  have hEnd := ordered_segment
    (f := fun t => f t - b / 2 * t ^ 2) (g := v)
    (fun t ht => by
      have hP : HasDerivAt (fun y : ℝ => b / 2 * y ^ 2) (b * t) t := by
        convert ((hasDerivAt_id t).pow 2).const_mul (b / 2) using 1
        · funext y
          simp only [Pi.pow_apply, id_eq]
        · norm_num [id_eq]
          ring
      change HasDerivAt (f - fun y => b / 2 * y ^ 2) (g t - b * t) t
      exact (hF t ht).sub hP) hVle
  norm_num at hEnd
  linarith

/-- The corresponding lower bound on the endpoint increment. -/
lemma quadratic_lower_of_derivatives {f g h : ℝ → ℝ} {a : ℝ}
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (g t) t)
    (hG : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (h t) t)
    (hAtZero : g 0 = 0) (hBound : ∀ t ∈ Icc (0 : ℝ) 1, a ≤ h t) :
    a / 2 ≤ f 1 - f 0 := by
  have h := quadratic_upper_of_derivatives
    (f := fun t => -f t) (g := fun t => -g t) (h := fun t => -h t) (b := -a)
    (fun t ht => (hF t ht).neg) (fun t ht => (hG t ht).neg)
    (by simp [hAtZero]) (fun t ht => neg_le_neg (hBound t ht))
  linarith

private lemma integrable_gaussian_kernel (K : ℕ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : EuclideanSpace ℝ (Fin K) => Real.exp (-a * ‖x‖ ^ 2))
      volume := by
  let c : ℝ := (2 * Real.pi) ^ (-(K : ℝ) / 2)
  have hc : 0 < c := by unfold c; positivity
  let f := fun x : EuclideanSpace ℝ (Fin K) => c * Real.exp (-‖x‖ ^ 2 / 2)
  have hf : Measurable f := by unfold f; fun_prop
  have hConst : Integrable (fun _ : EuclideanSpace ℝ (Fin K) => (1 : ℝ))
      (stdGaussian (EuclideanSpace ℝ (Fin K))) := integrable_const 1
  rw [Hansen_PSE.Ch05.stdGaussian_eq_withDensity_euclidean K] at hConst
  change Integrable _ (volume.withDensity (fun x => ENNReal.ofReal (f x))) at hConst
  have hInt := (integrable_withDensity_iff_integrable_smul' hf.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).1 hConst
  have hF : Integrable f volume := by
    refine hInt.congr (ae_of_all _ fun x => ?_)
    have hx : 0 ≤ f x := by unfold f; positivity
    simp [ENNReal.toReal_ofReal hx]
  have hG : Integrable (fun x : EuclideanSpace ℝ (Fin K) => Real.exp (-‖x‖ ^ 2 / 2)) volume := by
    have h := hF.const_mul c⁻¹
    simpa [f, ← mul_assoc, inv_mul_cancel₀ hc.ne'] using h
  have hScale : 0 < Real.sqrt (2 * a) := Real.sqrt_pos.2 (by positivity)
  have h := hG.comp_smul hScale.ne'
  refine h.congr (ae_of_all _ fun x => ?_)
  change Real.exp (-‖Real.sqrt (2 * a) • x‖ ^ 2 / 2) = Real.exp (-a * ‖x‖ ^ 2)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hScale, mul_pow, Real.sq_sqrt (by positivity)]
  congr 1
  ring

section Evidence

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Data, likelihood and prior for a fixed-dimensional model comparison. -/
structure SchwarzLikelihood (Ω S : Type*) (K : ℕ) where
  observe : ℕ → Ω → S
  parameter : Set (EuclideanSpace ℝ (Fin K))
  logDensity : S → EuclideanSpace ℝ (Fin K) → ℝ
  scoreRoot : ℕ → Ω → EuclideanSpace ℝ (Fin K)
  prior : EuclideanSpace ℝ (Fin K) → ℝ

namespace SchwarzLikelihood

variable {S : Type*} {K : ℕ} (L : SchwarzLikelihood Ω S K)

def logLikelihood (n : ℕ) (ω : Ω) (θ : EuclideanSpace ℝ (Fin K)) : ℝ :=
  ∑ j ∈ Finset.range n, L.logDensity (L.observe j ω) θ

def kernel (n : ℕ) (ω : Ω) (θ : EuclideanSpace ℝ (Fin K)) : ℝ :=
  Real.exp (L.logLikelihood n ω θ) * L.prior θ

def evidence (n : ℕ) (ω : Ω) : ℝ :=
  ∫ θ in L.parameter, L.kernel n ω θ

def bic (n : ℕ) (ω : Ω) : ℝ :=
  -2 * L.logLikelihood n ω (L.scoreRoot n ω) + (K : ℝ) * Real.log n

/-- Local conditions expressed on the likelihood's line segments. The second
derivative bounds express uniform negative curvature on a neighborhood of
the score root, while the integral bound expresses localization of posterior mass. -/
structure LocalRegularity (L : SchwarzLikelihood Ω S K) (ρ a b p₀ p₁ : ℝ)
    (n : ℕ) (ω : Ω) : Prop where
  parameterBall : Metric.ball (L.scoreRoot n ω) ρ ⊆ L.parameter
  lowerPrior : ∀ θ ∈ Metric.ball (L.scoreRoot n ω) ρ, p₀ ≤ L.prior θ
  upperPrior : ∀ θ ∈ Metric.ball (L.scoreRoot n ω) ρ, L.prior θ ≤ p₁
  derivativeBounds : ∀ θ ∈ Metric.ball (L.scoreRoot n ω) ρ,
    let x := L.scoreRoot n ω
    let f := fun t : ℝ => L.logLikelihood n ω (x + t • (θ - x))
    ∃ g h : ℝ → ℝ,
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (g t) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (h t) t) ∧ g 0 = 0 ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        -2 * b * (n : ℝ) * ‖θ - x‖ ^ 2 ≤ h t ∧ h t ≤ -2 * a * (n : ℝ) * ‖θ - x‖ ^ 2
  localization : L.evidence n ω ≤
    2 * (∫ θ in Metric.ball (L.scoreRoot n ω) ρ, L.kernel n ω θ)

end SchwarzLikelihood

open SchwarzLikelihood

omit [MeasurableSpace Ω] in
private lemma schwarz_normalized_evidence_bounds {S : Type*} {K : ℕ}
    (L : SchwarzLikelihood Ω S K) {ρ a b p₀ p₁ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hPrior : ∀ x, 0 ≤ L.prior x)
    (_hMeas : MeasurableSet L.parameter)
    {n : ℕ} (hn : 0 < n) (ω : Ω) (hr : (Real.sqrt n)⁻¹ ≤ ρ)
    (hInt : IntegrableOn (L.kernel n ω) L.parameter) (hLoc : L.LocalRegularity ρ a b p₀ p₁ n ω) :
    let m := (volume : Measure (EuclideanSpace ℝ (Fin K))).real (Metric.ball 0 1)
    let lo := (p₀ * Real.exp (-b)) * m
    let hi := 2 * p₁ * (∫ x : EuclideanSpace ℝ (Fin K), Real.exp (-a * ‖x‖ ^ 2))
    let normalized := (Real.sqrt n) ^ K * Real.exp (-L.logLikelihood n ω (L.scoreRoot n ω)) *
      L.evidence n ω
    0 < lo ∧ lo ≤ normalized ∧ normalized ≤ hi := by
  intro m lo hi normalized
  let x := L.scoreRoot n ω
  let s := Real.sqrt (n : ℝ)
  let l := L.logLikelihood n ω x
  let A := Metric.ball x ρ
  let F := A.indicator (fun θ => Real.exp (L.logLikelihood n ω θ - l) * L.prior θ)
  let G := fun z : EuclideanSpace ℝ (Fin K) => F (x + s⁻¹ • z)
  let gUpper := fun z : EuclideanSpace ℝ (Fin K) => p₁ * Real.exp (-a * ‖z‖ ^ 2)
  let gLower := (Metric.ball (0 : EuclideanSpace ℝ (Fin K)) 1).indicator
    (fun _ => p₀ * Real.exp (-b))
  have hs : 0 < s := Real.sqrt_pos.2 (Nat.cast_pos.mpr hn)
  have hsSq : s ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hA : MeasurableSet A := Metric.isOpen_ball.measurableSet
  have hM : MeasurableSet (Metric.ball (0 : EuclideanSpace ℝ (Fin K)) 1) :=
    Metric.isOpen_ball.measurableSet
  have hBound (θ : EuclideanSpace ℝ (Fin K)) (hθ : θ ∈ A) :
      -b * (n : ℝ) * ‖θ - x‖ ^ 2 ≤ L.logLikelihood n ω θ - l ∧
      L.logLikelihood n ω θ - l ≤ -a * (n : ℝ) * ‖θ - x‖ ^ 2 := by
    obtain ⟨g, h, hF, hG, hZero, hRange⟩ := hLoc.derivativeBounds θ hθ
    constructor
    · have hc := quadratic_lower_of_derivatives hF hG hZero (fun t ht => (hRange t ht).1)
      simp only [one_smul, zero_smul, add_sub_cancel, add_zero] at hc
      dsimp only [l, x]
      linarith only [hc]
    · have hc := quadratic_upper_of_derivatives hF hG hZero (fun t ht => (hRange t ht).2)
      simp only [one_smul, zero_smul, add_sub_cancel, add_zero] at hc
      dsimp only [l, x]
      linarith only [hc]
  have hDistance (z : EuclideanSpace ℝ (Fin K)) :
      ‖(x + s⁻¹ • z) - x‖ = s⁻¹ * ‖z‖ := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
  have hScale (z : EuclideanSpace ℝ (Fin K)) :
      (n : ℝ) * ‖(x + s⁻¹ • z) - x‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [hDistance, ← hsSq, mul_pow, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hs.ne',
      one_pow, one_mul]
  have hFnonneg : ∀ θ, 0 ≤ F θ := fun θ => indicator_nonneg
    (fun y _ => mul_nonneg (Real.exp_pos _).le (hPrior y)) θ
  have hGupper (z : EuclideanSpace ℝ (Fin K)) : G z ≤ gUpper z := by
    let θ := x + s⁻¹ • z
    change F θ ≤ _
    by_cases hθ : θ ∈ A
    · unfold F gUpper
      rw [indicator_of_mem hθ]
      have h := (hBound θ hθ).2
      rw [mul_assoc, hScale z] at h
      rw [mul_comm p₁]
      exact mul_le_mul (Real.exp_le_exp.mpr h)
        (hLoc.upperPrior θ hθ) (hPrior θ) (Real.exp_pos _).le
    · unfold F
      rw [indicator_of_notMem hθ]
      exact mul_nonneg hp₁.le (Real.exp_pos _).le
  have hGlower (z : EuclideanSpace ℝ (Fin K)) : gLower z ≤ G z := by
    by_cases hz : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin K)) 1
    · have hNorm : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
      have hθ : x + s⁻¹ • z ∈ A := by
        change dist (x + s⁻¹ • z) x < ρ
        rw [dist_eq_norm, hDistance]
        exact (mul_lt_mul_of_pos_left hNorm (inv_pos.mpr hs)).trans_le (by simpa [s] using hr)
      have h := (hBound _ hθ).1
      rw [mul_assoc, hScale z] at h
      have hzSq : ‖z‖ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg _) hNorm.le 2
      have hExp : Real.exp (-b) ≤ Real.exp (L.logLikelihood n ω (x + s⁻¹ • z) - l) :=
        Real.exp_le_exp.mpr (by nlinarith)
      unfold gLower
      rw [indicator_of_mem hz]
      change _ ≤ F (x + s⁻¹ • z)
      unfold F
      rw [indicator_of_mem hθ]
      rw [mul_comm p₀]
      exact mul_le_mul hExp (hLoc.lowerPrior _ hθ) hp₀.le (Real.exp_pos _).le
    · unfold gLower
      rw [indicator_of_notMem hz]
      exact hFnonneg _
  have hFA : ∀ θ, F θ = Real.exp (-l) * A.indicator (L.kernel n ω) θ := by
    intro θ
    by_cases hθ : θ ∈ A
    · unfold F
      rw [indicator_of_mem hθ, indicator_of_mem hθ, SchwarzLikelihood.kernel, sub_eq_add_neg,
        Real.exp_add]
      ring
    · unfold F
      rw [indicator_of_notMem hθ, indicator_of_notMem hθ, mul_zero]
  have hFint : Integrable F volume := by
    exact (((integrable_indicator_iff hA).2 (hInt.mono_set hLoc.parameterBall)).const_mul _).congr
      (ae_of_all _ fun θ => (hFA θ).symm)
  have hshift : Integrable (fun θ => F (x + θ)) volume :=
    hFint.comp_add_left x
  have hGint : Integrable G volume := hshift.comp_smul (inv_ne_zero hs.ne')
  have hUpperInt : Integrable gUpper volume := (integrable_gaussian_kernel K ha).const_mul _
  have hLowerInt : Integrable gLower volume :=
    (integrable_indicator_iff hM).2 (integrableOn_const (C := p₀ * Real.exp (-b))
      (measure_ball_lt_top (μ := (volume : Measure (EuclideanSpace ℝ (Fin K))))
        (x := 0) (r := 1)).ne)
  have hLocalForm :
      (∫ z, G z) = s ^ K * Real.exp (-l) * (∫ θ in A, L.kernel n ω θ) := by
    change (∫ z, (fun θ => F (x + θ)) (s⁻¹ • z)) = _
    rw [Measure.integral_comp_inv_smul_of_nonneg volume (fun θ => F (x + θ)) hs.le,
      finrank_euclideanSpace_fin, integral_add_left_eq_self (μ := volume) (f := F) x, smul_eq_mul]
    simp_rw [hFA, integral_const_mul]
    rw [integral_indicator hA]
    ring
  have hLo : lo ≤ ∫ z, G z := by
    have h := integral_mono hLowerInt hGint hGlower
    rw [show (∫ z, gLower z) = lo by
      unfold gLower
      rw [integral_indicator hM, setIntegral_const, smul_eq_mul]
      exact mul_comm _ _] at h
    exact h
  have hHi : 2 * (∫ z, G z) ≤ hi := by
    have h := integral_mono hGint hUpperInt hGupper
    rw [show (∫ z, gUpper z) = p₁ * ∫ z : EuclideanSpace ℝ (Fin K), Real.exp (-a * ‖z‖ ^ 2)
      from integral_const_mul p₁ _] at h
    unfold hi
    linarith
  have hLocalLe : (∫ θ in A, L.kernel n ω θ) ≤ L.evidence n ω :=
    setIntegral_mono_set hInt (ae_of_all _ fun θ => mul_nonneg (Real.exp_pos _).le (hPrior θ))
      (Eventually.of_forall hLoc.parameterBall)
  have hPos : 0 < m := by
    have h := Metric.measure_ball_pos (volume : Measure (EuclideanSpace ℝ (Fin K)))
      (0 : EuclideanSpace ℝ (Fin K)) (by norm_num : (0 : ℝ) < 1)
    exact ENNReal.toReal_pos h.ne' measure_ball_lt_top.ne
  refine ⟨mul_pos (mul_pos hp₀ (Real.exp_pos _)) hPos, ?_, ?_⟩
  · rw [hLocalForm] at hLo
    exact hLo.trans (mul_le_mul_of_nonneg_left hLocalLe (by positivity))
  · rw [hLocalForm] at hHi
    have h := mul_le_mul_of_nonneg_left hLoc.localization
      (show 0 ≤ s ^ K * Real.exp (-l) by positivity)
    change s ^ K * Real.exp (-l) * L.evidence n ω ≤ hi
    linarith only [h, hHi]

omit [IsProbabilityMeasure μ] in
/-- ECON Theorem 28.1.
Under local uniform curvature and posterior localization, the marginal deviance
is the Schwarz criterion up to a term bounded in probability. -/
theorem theorem_28_1 {S : Type*} [MeasurableSpace S] {K : ℕ}
    (L : SchwarzLikelihood Ω S K) (_hIID : iIndepFun L.observe μ)
    (_hIdent : ∀ i, IdentDistrib (L.observe i) (L.observe 0) μ μ)
    {ρ a b p₀ p₁ : ℝ} (hρ : 0 < ρ) (ha : 0 < a) (hb : 0 < b)
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hPrior : ∀ x, 0 ≤ L.prior x)
    (hMeas : MeasurableSet L.parameter)
    (hInt : ∀ n ω, IntegrableOn (L.kernel n ω) L.parameter)
    (hRegular : Tendsto
      (fun n => μ {ω | ¬ L.LocalRegularity ρ a b p₀ p₁ n ω}) atTop (𝓝 0)) :
    BoundedInProbability (fun _ : ℕ => μ)
      (fun n ω => -2 * Real.log (L.evidence n ω) - L.bic n ω) atTop 1 := by
  let lo := (p₀ * Real.exp (-b)) *
    (volume : Measure (EuclideanSpace ℝ (Fin K))).real (Metric.ball 0 1)
  let hi := 2 * p₁ * (∫ x : EuclideanSpace ℝ (Fin K), Real.exp (-a * ‖x‖ ^ 2))
  let C := 2 * max |Real.log lo| |Real.log hi|
  have hC : 0 ≤ C := by positivity
  have hRoot := Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hInv := tendsto_inv_atTop_zero.comp hRoot
  have hRadius : ∀ᶠ n : ℕ in atTop, (Real.sqrt n)⁻¹ ≤ ρ :=
    (hInv.eventually (gt_mem_nhds hρ)).mono (fun _ hn => hn.le)
  intro ε hε
  refine ⟨C, hC, ?_⟩
  refine le_trans (b := limsup (fun n => μ {ω | ¬ L.LocalRegularity ρ a b p₀ p₁ n ω}) atTop)
    (limsup_le_limsup ?_) ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ), hRadius] with n hn hr
    apply measure_mono
    intro ω hω
    change ¬ L.LocalRegularity ρ a b p₀ p₁ n ω
    intro hLoc
    have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    let Z := (Real.sqrt n) ^ K * Real.exp (-L.logLikelihood n ω (L.scoreRoot n ω)) *
      L.evidence n ω
    obtain ⟨hPos, hLow, hHigh⟩ :=
      schwarz_normalized_evidence_bounds L ha hb hp₀ hp₁ hPrior hMeas hn ω hr (hInt n ω) hLoc
    have hZ : 0 < Z := hPos.trans_le hLow
    have hNormPos : 0 < (Real.sqrt n) ^ K * Real.exp (-L.logLikelihood n ω (L.scoreRoot n ω)) :=
      mul_pos (pow_pos hs _) (Real.exp_pos _)
    have hEvidence : 0 < L.evidence n ω := pos_of_mul_pos_right hZ hNormPos.le
    have hLog : -2 * Real.log (L.evidence n ω) - L.bic n ω = -2 * Real.log Z := by
      unfold Z SchwarzLikelihood.bic
      rw [Real.log_mul hNormPos.ne' hEvidence.ne',
        Real.log_mul (pow_pos hs _).ne' (Real.exp_pos _).ne',
        Real.log_pow, Real.log_sqrt (Nat.cast_nonneg n), Real.log_exp]
      ring
    have hLoLog := Real.log_le_log hPos hLow
    have hHiLog := Real.log_le_log hZ hHigh
    have hAbs : |Real.log Z| ≤ max |Real.log lo| |Real.log hi| :=
      abs_le.mpr ⟨by linarith [le_max_left |Real.log lo| |Real.log hi|, neg_abs_le (Real.log lo)],
        hHiLog.trans ((le_abs_self _).trans (le_max_right _ _))⟩
    change C * |(1 : ℝ)| < ‖-2 * Real.log (L.evidence n ω) - L.bic n ω‖ at hω
    simp only [abs_one, mul_one, hLog, Real.norm_eq_abs, abs_mul, abs_neg] at hω
    norm_num at hω
    unfold C at hω
    linarith only [hω, hAbs]
  · rw [hRegular.limsup_eq]
    exact bot_le

omit [IsProbabilityMeasure μ] in
/-- ECON Theorem 28.1.
Version without the i.i.d. hypotheses, which `theorem_28_1` does not use. It
covers independent, non-identically distributed data such as the book's own
fixed-design normal-regression proof. -/
theorem theorem_28_1_general {S : Type*} {K : ℕ} (L : SchwarzLikelihood Ω S K)
    {ρ a b p₀ p₁ : ℝ} (hρ : 0 < ρ) (ha : 0 < a) (hb : 0 < b)
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hPrior : ∀ x, 0 ≤ L.prior x)
    (hMeas : MeasurableSet L.parameter)
    (hInt : ∀ n ω, IntegrableOn (L.kernel n ω) L.parameter)
    (hRegular : Tendsto
      (fun n => μ {ω | ¬ L.LocalRegularity ρ a b p₀ p₁ n ω}) atTop (𝓝 0)) :
    BoundedInProbability (fun _ : ℕ => μ)
      (fun n ω => -2 * Real.log (L.evidence n ω) - L.bic n ω) atTop 1 := by
  let lo := (p₀ * Real.exp (-b)) *
    (volume : Measure (EuclideanSpace ℝ (Fin K))).real (Metric.ball 0 1)
  let hi := 2 * p₁ * (∫ x : EuclideanSpace ℝ (Fin K), Real.exp (-a * ‖x‖ ^ 2))
  let C := 2 * max |Real.log lo| |Real.log hi|
  have hC : 0 ≤ C := by positivity
  have hRoot := Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hInv := tendsto_inv_atTop_zero.comp hRoot
  have hRadius : ∀ᶠ n : ℕ in atTop, (Real.sqrt n)⁻¹ ≤ ρ :=
    (hInv.eventually (gt_mem_nhds hρ)).mono (fun _ hn => hn.le)
  intro ε hε
  refine ⟨C, hC, ?_⟩
  refine le_trans (b := limsup (fun n => μ {ω | ¬ L.LocalRegularity ρ a b p₀ p₁ n ω}) atTop)
    (limsup_le_limsup ?_) ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ), hRadius] with n hn hr
    apply measure_mono
    intro ω hω
    change ¬ L.LocalRegularity ρ a b p₀ p₁ n ω
    intro hLoc
    have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    let Z := (Real.sqrt n) ^ K * Real.exp (-L.logLikelihood n ω (L.scoreRoot n ω)) *
      L.evidence n ω
    obtain ⟨hPos, hLow, hHigh⟩ :=
      schwarz_normalized_evidence_bounds L ha hb hp₀ hp₁ hPrior hMeas hn ω hr (hInt n ω) hLoc
    have hZ : 0 < Z := hPos.trans_le hLow
    have hNormPos : 0 < (Real.sqrt n) ^ K * Real.exp (-L.logLikelihood n ω (L.scoreRoot n ω)) :=
      mul_pos (pow_pos hs _) (Real.exp_pos _)
    have hEvidence : 0 < L.evidence n ω := pos_of_mul_pos_right hZ hNormPos.le
    have hLog : -2 * Real.log (L.evidence n ω) - L.bic n ω = -2 * Real.log Z := by
      unfold Z SchwarzLikelihood.bic
      rw [Real.log_mul hNormPos.ne' hEvidence.ne',
        Real.log_mul (pow_pos hs _).ne' (Real.exp_pos _).ne',
        Real.log_pow, Real.log_sqrt (Nat.cast_nonneg n), Real.log_exp]
      ring
    have hLoLog := Real.log_le_log hPos hLow
    have hHiLog := Real.log_le_log hZ hHigh
    have hAbs : |Real.log Z| ≤ max |Real.log lo| |Real.log hi| :=
      abs_le.mpr ⟨by linarith [le_max_left |Real.log lo| |Real.log hi|, neg_abs_le (Real.log lo)],
        hHiLog.trans ((le_abs_self _).trans (le_max_right _ _))⟩
    change C * |(1 : ℝ)| < ‖-2 * Real.log (L.evidence n ω) - L.bic n ω‖ at hω
    simp only [abs_one, mul_one, hLog, Real.norm_eq_abs, abs_mul, abs_neg] at hω
    norm_num at hω
    unfold C at hω
    linarith only [hω, hAbs]
  · rw [hRegular.limsup_eq]
    exact bot_le

omit [IsProbabilityMeasure μ] in
/-- The Schwarz approximation using the maximized log-likelihood on the parameter set. -/
theorem theorem_28_1_mle {S : Type*} {K : ℕ} (L : SchwarzLikelihood Ω S K)
    {ρ a b p₀ p₁ : ℝ} (hρ : 0 < ρ) (ha : 0 < a) (hb : 0 < b)
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hPrior : ∀ x, 0 ≤ L.prior x)
    (hMeas : MeasurableSet L.parameter)
    (hInt : ∀ n ω, IntegrableOn (L.kernel n ω) L.parameter)
    (hRegular : Tendsto
      (fun n => μ {ω | ¬ L.LocalRegularity ρ a b p₀ p₁ n ω}) atTop (𝓝 0))
    (hMax : ∀ᶠ n in atTop, ∀ᵐ ω ∂μ, L.scoreRoot n ω ∈ L.parameter ∧
      IsMaxOn (L.logLikelihood n ω) L.parameter (L.scoreRoot n ω)) :
    BoundedInProbability (fun _ : ℕ => μ)
      (fun n ω => -2 * Real.log (L.evidence n ω) - (-2 * (⨆ θ : L.parameter, L.logLikelihood n ω θ) + K * Real.log n)) atTop 1 := by
  intro ε hε
  obtain ⟨C, hC, hTail⟩ := theorem_28_1_general L hρ ha hb hp₀ hp₁ hPrior hMeas hInt hRegular ε hε
  refine ⟨C, hC, (limsup_le_limsup ?_).trans hTail⟩
  filter_upwards [hMax] with n hn
  apply measure_mono_ae
  filter_upwards [hn] with ω hω
  rw [hω.2.iSup_eq hω.1]
  exact id

omit [IsProbabilityMeasure μ] in
/-- ECON Result (28.3 BIC as approximate Bayes model selection).
For equally probable models the posterior ordering is the reverse marginal
deviance ordering. Schwarz's expansion gives the modelwise BIC approximation. -/
theorem result_28_3_bic_approximate_bayes_model {S M : Type*} [Fintype M] [Nonempty M]
    (K : M → ℕ) (L : (m : M) → SchwarzLikelihood Ω S (K m))
    (hEvidence : ∀ m n ω, 0 < (L m).evidence n ω)
    (hSchwarz : ∀ m, BoundedInProbability (fun _ : ℕ => μ)
      (fun n ω => -2 * Real.log ((L m).evidence n ω) - (L m).bic n ω) atTop 1) :
    let posterior := fun n ω m => (L m).evidence n ω / ∑ j, (L j).evidence n ω
    (∀ n ω, {m : M | ∀ j, posterior n ω j ≤ posterior n ω m} =
      {m : M | ∀ j, -2 * Real.log ((L m).evidence n ω) ≤ -2 * Real.log ((L j).evidence n ω)}) ∧
    (∀ m, BoundedInProbability (fun _ : ℕ => μ)
      (fun n ω => (L m).bic n ω - (-2 * Real.log ((L m).evidence n ω))) atTop 1) := by
  intro posterior
  refine ⟨?_, ?_⟩
  · intro n ω
    ext m
    have hs : 0 < ∑ j, (L j).evidence n ω :=
      Finset.sum_pos (fun j _ => hEvidence j n ω) Finset.univ_nonempty
    change (∀ j, (L j).evidence n ω / (∑ j, (L j).evidence n ω) ≤
      (L m).evidence n ω / (∑ j, (L j).evidence n ω)) ↔ _
    refine forall_congr' fun j => ?_
    rw [div_le_div_iff_of_pos_right hs]
    constructor
    · intro hj
      linarith only [Real.log_le_log (hEvidence j n ω) hj]
    · intro hj
      change -2 * Real.log ((L m).evidence n ω) ≤ -2 * Real.log ((L j).evidence n ω) at hj
      exact (Real.strictMonoOn_log.le_iff_le (hEvidence j n ω) (hEvidence m n ω)).mp
        (by linarith)
  · intro m ε hε
    obtain ⟨C, hC, h⟩ := hSchwarz m ε hε
    refine ⟨C, hC, ?_⟩
    simpa only [norm_sub_rev] using h

omit [IsProbabilityMeasure μ] in
/-- ECON Result (28.3 BIC as approximate Bayes model selection).
Version whose approximate part is derived from the hypotheses of Theorem 28.1
(`theorem_28_1_general`) for each candidate model, instead of being assumed. -/
theorem result_28_3_bic_approximate_bayes_model_of_regularity
    {S M : Type*} [Fintype M] [Nonempty M]
    (K : M → ℕ) (L : (m : M) → SchwarzLikelihood Ω S (K m))
    (hEvidence : ∀ m n ω, 0 < (L m).evidence n ω)
    (ρ a b p₀ p₁ : M → ℝ) (hρ : ∀ m, 0 < ρ m) (ha : ∀ m, 0 < a m) (hb : ∀ m, 0 < b m)
    (hp₀ : ∀ m, 0 < p₀ m) (hp₁ : ∀ m, 0 < p₁ m) (hPrior : ∀ m x, 0 ≤ (L m).prior x)
    (hMeas : ∀ m, MeasurableSet (L m).parameter)
    (hInt : ∀ m n ω, IntegrableOn ((L m).kernel n ω) (L m).parameter)
    (hRegular : ∀ m, Tendsto
      (fun n => μ {ω | ¬ (L m).LocalRegularity (ρ m) (a m) (b m) (p₀ m) (p₁ m) n ω})
      atTop (𝓝 0)) :
    let posterior := fun n ω m => (L m).evidence n ω / ∑ j, (L j).evidence n ω
    (∀ n ω, {m : M | ∀ j, posterior n ω j ≤ posterior n ω m} =
      {m : M | ∀ j, -2 * Real.log ((L m).evidence n ω) ≤
        -2 * Real.log ((L j).evidence n ω)}) ∧
    (∀ m, BoundedInProbability (fun _ : ℕ => μ)
      (fun n ω => (L m).bic n ω - (-2 * Real.log ((L m).evidence n ω))) atTop 1) :=
  result_28_3_bic_approximate_bayes_model K L hEvidence fun m =>
    theorem_28_1_general (L m) (hρ m) (ha m) (hb m) (hp₀ m) (hp₁ m)
      (hPrior m) (hMeas m) (hInt m) (hRegular m)

end Evidence

end Hansen_METRICS.Ch28
