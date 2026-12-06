import Hansen_METRICS.Ch10.BootstrapModes
import Hansen_METRICS.Ch10.JackknifeAndBootstrapCore
import Hansen_METRICS.Ch10.BootstrapConvergence
import StatLean.HypothesisTesting.Bootstrap.Multivariate

/-!
ECON Chapter 10: bootstrap CLT, bootstrap delta method and bootstrap variance.

Theorems 10.4, 10.6-10.9 and 10.11 and Result (10.13 variance consistency for the mean), stated with
the bootstrap convergence modes of `Hansen_METRICS.Ch10.BootstrapModes`.

(1) Efron's bootstrap is the constant kernel `ch10c_efronKernel` on index draws `Fin n → Fin n`.
  A bootstrap statistic is a function of the data `ω` and the index draw `ι`, with the resample
  `fun i => Y (ι i) ω`.
(2) The general toolbox for vector `d*` convergence (bounded continuous test functions) is proved
  directly in probability, without passing to almost surely convergent subsequences: tightness
  in probability (`ch10c_tight_of_tendstoInDistStarBC`), continuous images
  (`ch10c_tendstoInDistStarBC_comp`) and a bootstrap Slutsky lemma
  (`ch10c_tendstoInDistStarBC_of_sub`).
(3) The bootstrap CLT (Theorem 10.4) is transported from StatLean's almost sure multivariate
  bootstrap consistency for smooth functions of means.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Hansen_METRICS.Ch10

/-! ### The tail cutoff and elementary integral bounds -/

section Tools

/-- ECON Theorem 10.6.
The tail cutoff `z ↦ min 1 (max 0 (‖z‖ − R + 1))`: a bounded continuous function with values in
`[0, 1]` that vanishes on the ball of radius `R − 1` and equals `1` off the open ball of
radius `R`. -/
def ch10c_tailCutoff {E : Type*} [NormedAddCommGroup E] (R : ℝ) : E →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun z => min 1 (max 0 (‖z‖ - R + 1)))
    (by fun_prop) 1 (fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (le_max_left _ _))]
      exact min_le_left _ _)

/-- ECON Theorem 10.6.
Value of the tail cutoff. -/
theorem ch10c_tailCutoff_apply {E : Type*} [NormedAddCommGroup E] (R : ℝ) (z : E) :
    ch10c_tailCutoff R z = min 1 (max 0 (‖z‖ - R + 1)) := rfl

/-- ECON Theorem 10.6.
The tail cutoff is nonnegative. -/
theorem ch10c_tailCutoff_nonneg {E : Type*} [NormedAddCommGroup E] (R : ℝ) (z : E) :
    0 ≤ ch10c_tailCutoff R z := le_min zero_le_one (le_max_left _ _)

/-- ECON Theorem 10.6.
The tail cutoff equals `1` off the open ball of radius `R`. -/
theorem ch10c_tailCutoff_eq_one {E : Type*} [NormedAddCommGroup E] {R : ℝ} {z : E}
    (hz : R ≤ ‖z‖) : ch10c_tailCutoff R z = 1 := by
  rw [ch10c_tailCutoff_apply, max_eq_right (by linarith), min_eq_left (by linarith)]

/-- ECON Theorem 10.6.
For a finite measure, the mass seen by the tail cutoff of radius `j` vanishes as `j → ∞`. -/
theorem ch10c_tendsto_integral_tailCutoff {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (ν : Measure E) [IsFiniteMeasure ν] :
    Tendsto (fun j : ℕ => ∫ z, ch10c_tailCutoff (j : ℝ) z ∂ν) atTop (𝓝 0) := by
  have hzero : (0 : ℝ) = ∫ _z : E, (0 : ℝ) ∂ν := by simp
  rw [hzero]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun j => (ch10c_tailCutoff (j : ℝ)).continuous.aestronglyMeasurable) (integrable_const _)
    (fun j => Filter.Eventually.of_forall fun z => ?_) (Filter.Eventually.of_forall fun z => ?_)
  · rw [Real.norm_eq_abs, abs_of_nonneg (ch10c_tailCutoff_nonneg _ z), ch10c_tailCutoff_apply]
    exact min_le_left _ _
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈‖z‖ + 1⌉₊] with j hj
    have hjr : ‖z‖ + 1 ≤ (j : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.2 hj)
    rw [ch10c_tailCutoff_apply, max_eq_left (by linarith), min_eq_right zero_le_one]

/-- ECON Theorem 10.6.
A bounded continuous function composed with a measurable map is integrable for a finite
measure. -/
theorem ch10c_integrable_bcf_comp {α E : Type*} [MeasurableSpace α] [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure α} [IsFiniteMeasure μ]
    (f : E →ᵇ ℝ) {Z : α → E} (hZ : Measurable Z) : Integrable (fun a => f (Z a)) μ :=
  (f.integrable (μ.map Z)).comp_measurable hZ

/-- ECON Theorem 10.6.
Markov-type bound: the measure of a measurable set is at most the integral of any nonnegative
integrable function that is at least `1` on the set. -/
theorem ch10c_real_le_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {s : Set α} (hs : MeasurableSet s) {g : α → ℝ} (hg : Integrable g μ)
    (hgs : ∀ a ∈ s, 1 ≤ g a) (hg0 : ∀ a, 0 ≤ g a) : μ.real s ≤ ∫ a, g a ∂μ := by
  rw [← integral_indicator_one hs]
  refine integral_mono ((integrable_const (1 : ℝ)).indicator hs) hg (fun a => ?_)
  by_cases ha : a ∈ s
  · simp only [indicator_of_mem ha, Pi.one_apply]
    exact hgs a ha
  · simp only [indicator_of_notMem ha]
    exact hg0 a

end Tools

/-! ### General toolbox for vector `d*` convergence -/

section General

variable {Ω : Type*} [MeasurableSpace Ω] {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)]

/-- ECON Theorem 10.6.
Tightness in probability of a sequence converging in bootstrap distribution: for every `δ > 0`
there is a radius `R` such that, for every `R' ≥ R`, the probability that the bootstrap mass
`P*(‖Zₙ*‖ ≥ R')` exceeds `δ` tends to `0`. -/
theorem ch10c_tight_of_tendstoInDistStarBC {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    {P : Measure Ω} {κ : ∀ n, Kernel Ω (Ωs n)} [∀ n, IsFiniteKernel (κ n)]
    {Z : ∀ n, Ω → Ωs n → E} (hZ : ∀ n ω, Measurable (Z n ω))
    {ν : Measure E} [IsFiniteMeasure ν] (h : TendstoInDistStarBC P κ Z ν) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℝ, ∀ R' : ℝ, R ≤ R' →
      Tendsto (fun n => P {ω | δ < (κ n ω).real {ωs | R' ≤ ‖Z n ω ωs‖}}) atTop (𝓝 0) := by
  obtain ⟨j, hj⟩ := ((ch10c_tendsto_integral_tailCutoff ν).eventually
    (gt_mem_nhds (half_pos hδ))).exists
  refine ⟨(j : ℝ), fun R' hR' => ?_⟩
  have hconv := (tendstoInMeasure_iff_norm.mp (h (ch10c_tailCutoff (j : ℝ)))) (δ / 2)
    (half_pos hδ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv
    (fun _ => zero_le) (fun n => measure_mono (fun ω hω => ?_))
  simp only [mem_ofPred_eq] at hω ⊢
  have hle : (κ n ω).real {ωs | R' ≤ ‖Z n ω ωs‖}
      ≤ ∫ ωs, ch10c_tailCutoff (j : ℝ) (Z n ω ωs) ∂(κ n ω) := by
    refine ch10c_real_le_integral (measurableSet_le measurable_const (hZ n ω).norm)
      (ch10c_integrable_bcf_comp _ (hZ n ω)) (fun a ha => ?_)
      (fun a => ch10c_tailCutoff_nonneg _ _)
    exact (ch10c_tailCutoff_eq_one (le_trans hR' ha)).ge
  rw [Real.norm_eq_abs]
  have := le_abs_self ((∫ ωs, ch10c_tailCutoff (j : ℝ) (Z n ω ωs) ∂(κ n ω)) -
    ∫ y, ch10c_tailCutoff (j : ℝ) y ∂ν)
  linarith

/-- ECON Theorem 10.6.
Continuous images preserve vector bootstrap convergence in distribution: if `Zₙ* →d* ν` and `g`
is continuous, then `g(Zₙ*) →d* ν ∘ g⁻¹`. -/
theorem ch10c_tendstoInDistStarBC_comp {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
    {P : Measure Ω} {κ : ∀ n, Kernel Ω (Ωs n)}
    {Z : ∀ n, Ω → Ωs n → E} {ν : Measure E} (h : TendstoInDistStarBC P κ Z ν)
    {g : E → F} (hg : Continuous g) :
    TendstoInDistStarBC P κ (fun n ω ωs => g (Z n ω ωs)) (ν.map g) := by
  intro f
  have hmap : ∫ y, f y ∂(ν.map g) = ∫ y, f (g y) ∂ν :=
    integral_map hg.aemeasurable f.continuous.aestronglyMeasurable
  rw [hmap]
  exact h (f.compContinuous ⟨g, hg⟩)

/-- ECON Theorem 10.6.
Bootstrap Slutsky lemma: if `Vₙ* →d* ν` and `Wₙ* − Vₙ* →p* 0`, then `Wₙ* →d* ν`. The proof
runs in probability: tightness of `Vₙ*` and uniform continuity of the test function on a
compact ball control `E*|f(Wₙ*) − f(Vₙ*)|`. -/
theorem ch10c_tendstoInDistStarBC_of_sub {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [ProperSpace E]
    {P : Measure Ω} {κ : ∀ n, Kernel Ω (Ωs n)} [∀ n, IsMarkovKernel (κ n)]
    {V W : ∀ n, Ω → Ωs n → E} (hV : ∀ n ω, Measurable (V n ω))
    (hW : ∀ n ω, Measurable (W n ω))
    {ν : Measure E} [IsProbabilityMeasure ν] (hVν : TendstoInDistStarBC P κ V ν)
    (hWV : TendstoInProbStar P κ (fun n ω ωs => W n ω ωs - V n ω ωs) (fun _ => 0)) :
    TendstoInDistStarBC P κ W ν := by
  intro f
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  set C : ℝ := ‖f‖ with hC
  have hC0 : 0 ≤ C := norm_nonneg _
  have hfC : ∀ x, |f x| ≤ C := fun x => by
    have := f.norm_coe_le_norm x
    rwa [Real.norm_eq_abs] at this
  set c : ℝ := ε / (16 * (C + 1)) with hc
  have hcpos : 0 < c := div_pos hε (by positivity)
  have h16 : c * (16 * (C + 1)) = ε := div_mul_cancel₀ ε (ne_of_gt (by positivity))
  have hkey : 2 * C * (c + c) < ε / 2 := by
    nlinarith [mul_nonneg hC0 hcpos.le]
  obtain ⟨R, hR⟩ := ch10c_tight_of_tendstoInDistStarBC hV hVν hcpos
  set R1 : ℝ := max R 0 with hR1
  have hR1R : R ≤ R1 := le_max_left _ _
  have huc : UniformContinuousOn f (Metric.closedBall (0 : E) (R1 + 1)) :=
    (isCompact_closedBall _ _).uniformContinuousOn_of_continuous f.continuous.continuousOn
  obtain ⟨η, hηpos, hη⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 4) (by positivity)
  set η' : ℝ := min η 1 / 2 with hη'
  have hη'pos : 0 < η' := by positivity
  have hη'η : η' < η := by
    have : min η 1 ≤ η := min_le_left _ _
    rw [hη']; linarith
  have hη'1 : η' ≤ 1 := by
    have : min η 1 ≤ 1 := min_le_right _ _
    rw [hη']; linarith
  set A : ∀ n, Ω → Set (Ωs n) := fun n ω =>
    {ωs | R1 ≤ ‖V n ω ωs‖} ∪ {ωs | η' < dist (W n ω ωs - V n ω ωs) 0} with hA
  have hAmeas : ∀ n ω, MeasurableSet (A n ω) := fun n ω =>
    (measurableSet_le measurable_const (hV n ω).norm).union
      (measurableSet_lt measurable_const (((hW n ω).sub (hV n ω)).dist measurable_const))
  have hpt : ∀ n ω ωs, |f (W n ω ωs) - f (V n ω ωs)|
      ≤ ε / 4 + (A n ω).indicator (fun _ => 2 * C) ωs := by
    intro n ω ωs
    by_cases hmem : ωs ∈ A n ω
    · rw [indicator_of_mem hmem]
      have h1 := hfC (W n ω ωs)
      have h2 := hfC (V n ω ωs)
      have h3 := abs_sub (f (W n ω ωs)) (f (V n ω ωs))
      linarith
    · rw [indicator_of_notMem hmem, add_zero]
      simp only [hA, mem_union, mem_ofPred_eq, not_or, not_le, not_lt] at hmem
      obtain ⟨hVlt, hWVle⟩ := hmem
      rw [dist_zero_right] at hWVle
      have hVb : V n ω ωs ∈ Metric.closedBall (0 : E) (R1 + 1) := by
        rw [mem_closedBall_zero_iff]; linarith
      have hWb : W n ω ωs ∈ Metric.closedBall (0 : E) (R1 + 1) := by
        rw [mem_closedBall_zero_iff]
        have := norm_sub_norm_le (W n ω ωs) (V n ω ωs)
        linarith
      have hd : dist (W n ω ωs) (V n ω ωs) < η := by
        rw [dist_eq_norm]; linarith
      have := hη _ hWb _ hVb hd
      rw [Real.dist_eq] at this
      linarith
  have hint : ∀ n ω, |∫ ωs, f (W n ω ωs) ∂(κ n ω) - ∫ ωs, f (V n ω ωs) ∂(κ n ω)|
      ≤ ε / 4 + 2 * C * (κ n ω).real (A n ω) := by
    intro n ω
    rw [← integral_sub (ch10c_integrable_bcf_comp f (hW n ω))
      (ch10c_integrable_bcf_comp f (hV n ω))]
    refine (abs_integral_le_integral_abs).trans ?_
    have hrhs : ∫ ωs, (ε / 4 + (A n ω).indicator (fun _ => 2 * C) ωs) ∂(κ n ω)
        = ε / 4 + 2 * C * (κ n ω).real (A n ω) := by
      rw [integral_add (integrable_const _) ((integrable_const _).indicator (hAmeas n ω)),
        integral_const, integral_indicator_const _ (hAmeas n ω)]
      simp [smul_eq_mul, mul_comm]
    rw [← hrhs]
    exact integral_mono (((ch10c_integrable_bcf_comp f (hW n ω)).sub
      (ch10c_integrable_bcf_comp f (hV n ω))).abs)
      ((integrable_const _).add ((integrable_const _).indicator (hAmeas n ω)))
      (fun ωs => hpt n ω ωs)
  have hT1 := (tendstoInMeasure_iff_norm.mp (hVν f)) (ε / 4) (by positivity)
  have hT2 := hR R1 hR1R
  have hT3 := (tendstoInMeasure_iff_norm.mp (hWV η' hη'pos)) c hcpos
  have hsum := (hT1.add hT2).add hT3
  rw [add_zero, add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) (fun n => ?_)
  refine (measure_mono (fun ω hω => ?_)).trans
    ((measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _))
  simp only [mem_ofPred_eq, mem_union] at hω ⊢
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨h1, h2⟩, h3⟩ := hcon
  rw [Real.norm_eq_abs] at h1 hω h3
  rw [sub_zero, abs_of_nonneg measureReal_nonneg] at h3
  have hA' := measureReal_union_le (μ := κ n ω) {ωs | R1 ≤ ‖V n ω ωs‖}
    {ωs | η' < dist (W n ω ωs - V n ω ωs) 0}
  have hAle : (κ n ω).real (A n ω) ≤ c + c := by
    rw [hA]; linarith
  have hmul : 2 * C * (κ n ω).real (A n ω) ≤ 2 * C * (c + c) :=
    mul_le_mul_of_nonneg_left hAle (by positivity)
  have htri := abs_sub_le (∫ ωs, f (W n ω ωs) ∂(κ n ω)) (∫ ωs, f (V n ω ωs) ∂(κ n ω))
    (∫ y, f y ∂ν)
  have := hint n ω
  linarith

/-- ECON Theorem 10.6.
Bootstrap delta method (general limit): if `θ̂ₙ →p θ`, `aₙ → ∞`, `aₙ(θ̂ₙ* − θ̂ₙ) →d* ν` and `g`
is continuously differentiable near `θ` (and measurable), then
`aₙ(g(θ̂ₙ*) − g(θ̂ₙ)) →d* ν ∘ (Dg(θ))⁻¹`, the law of `G′ξ` for `ξ ∼ ν`. -/
theorem theorem_10_6 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {P : Measure Ω} {κ : ∀ n, Kernel Ω (Ωs n)} [∀ n, IsMarkovKernel (κ n)]
    {θhat : ℕ → Ω → E} {θstar : ∀ n, Ω → Ωs n → E} {θ : E} {a : ℕ → ℝ}
    {ν : Measure E} [IsProbabilityMeasure ν] {g : E → F}
    (hθstar : ∀ n ω, Measurable (θstar n ω)) (hg : Measurable g)
    (ha : Tendsto a atTop atTop)
    (hθhat : TendstoInMeasure P θhat atTop (fun _ => θ))
    (hroot : TendstoInDistStarBC P κ (fun n ω ωs => a n • (θstar n ω ωs - θhat n ω)) ν)
    (hgC1 : ContDiffAt ℝ 1 g θ) :
    TendstoInDistStarBC P κ (fun n ω ωs => a n • (g (θstar n ω ωs) - g (θhat n ω)))
      (ν.map (fderiv ℝ g θ)) := by
  set D : E →L[ℝ] F := fderiv ℝ g θ with hD
  set Z : ∀ n, Ω → Ωs n → E := fun n ω ωs => a n • (θstar n ω ωs - θhat n ω) with hZdef
  have hZmeas : ∀ n ω, Measurable (Z n ω) := fun n ω =>
    ((hθstar n ω).sub measurable_const).const_smul _
  have hDZ : TendstoInDistStarBC P κ (fun n ω ωs => D (Z n ω ωs)) (ν.map D) :=
    ch10c_tendstoInDistStarBC_comp hroot D.continuous
  refine ch10c_tendstoInDistStarBC_of_sub (fun n ω => D.continuous.measurable.comp (hZmeas n ω))
    (fun n ω => ((hg.comp (hθstar n ω)).sub measurable_const).const_smul _) hDZ ?_
  intro η hη
  rw [tendstoInMeasure_iff_norm]
  intro ζ hζ
  obtain ⟨R, hR⟩ := ch10c_tight_of_tendstoInDistStarBC hZmeas hroot (half_pos hζ)
  set R1 : ℝ := max R 1 with hR1
  have hR1pos : 0 < R1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  set c' : ℝ := η / (2 * R1) with hc'
  have hc'pos : 0 < c' := by positivity
  have h2R : c' * (2 * R1) = η := div_mul_cancel₀ η (ne_of_gt (by positivity))
  have hc'R : c' * R1 < η := by
    nlinarith
  have hdiff : ∀ᶠ y in 𝓝 θ, DifferentiableAt ℝ g y :=
    (hgC1.eventually (by simp)).mono fun y hy => hy.differentiableAt (by simp)
  have hcont : ContinuousAt (fderiv ℝ g) θ := hgC1.continuousAt_fderiv (by simp)
  have hclose : ∀ᶠ y in 𝓝 θ, ‖fderiv ℝ g y - D‖ < c' := by
    have := hcont.eventually (Metric.ball_mem_nhds (fderiv ℝ g θ) hc'pos)
    filter_upwards [this] with y hy
    have hy' : dist (fderiv ℝ g y) (fderiv ℝ g θ) < c' := hy
    rwa [dist_eq_norm] at hy'
  obtain ⟨ρ, hρpos, hρ⟩ := Metric.eventually_nhds_iff_ball.mp (hdiff.and hclose)
  have hmv : ∀ x ∈ Metric.ball θ ρ, ∀ y ∈ Metric.ball θ ρ,
      ‖(g y - D y) - (g x - D x)‖ ≤ c' * ‖y - x‖ := by
    intro x hx y hy
    refine Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fun z => g z - D z)
      (fun z hz => ?_) (fun z hz => ?_) (convex_ball θ ρ) hx hy
    · exact (hρ z hz).1.sub D.differentiableAt
    · rw [fderiv_fun_sub (hρ z hz).1 D.differentiableAt, D.fderiv]
      exact (hρ z hz).2.le
  have haev : ∀ᶠ n in atTop, 2 * R1 / ρ ≤ a n := ha.eventually_ge_atTop _
  have hθev := (tendstoInMeasure_iff_norm.mp hθhat) (ρ / 2) (half_pos hρpos)
  have hRev := hR R1 (le_max_left _ _)
  have hsum := hθev.add hRev
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [haev] with n hn
  have hapos : 0 < a n := lt_of_lt_of_le (by positivity) hn
  have hρa : R1 ≤ a n * (ρ / 2) := by
    rw [div_le_iff₀ hρpos] at hn
    nlinarith
  refine (measure_mono (fun ω hω => ?_)).trans (measure_union_le _ _)
  simp only [mem_ofPred_eq, mem_union] at hω ⊢
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hθin : θhat n ω ∈ Metric.ball θ ρ := by
    rw [Metric.mem_ball, dist_eq_norm]; linarith
  have hsub : {ωs | η < dist (a n • (g (θstar n ω ωs) - g (θhat n ω)) - D (Z n ω ωs)) 0}
      ⊆ {ωs | R1 ≤ ‖Z n ω ωs‖} := by
    intro ωs hωs
    simp only [mem_ofPred_eq, dist_zero_right] at hωs ⊢
    have hZn : ‖Z n ω ωs‖ = a n * ‖θstar n ω ωs - θhat n ω‖ := by
      rw [hZdef]; simp only
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hapos]
    by_cases hin : θstar n ω ωs ∈ Metric.ball θ ρ
    · have hexpr : a n • (g (θstar n ω ωs) - g (θhat n ω)) - D (Z n ω ωs)
          = a n • ((g (θstar n ω ωs) - D (θstar n ω ωs)) - (g (θhat n ω) - D (θhat n ω))) := by
        rw [hZdef]; simp only
        rw [D.map_smul, D.map_sub, ← smul_sub]
        congr 1
        abel
      rw [hexpr, norm_smul, Real.norm_eq_abs, abs_of_pos hapos] at hωs
      have hb := hmv _ hθin _ hin
      by_contra hlt
      push Not at hlt
      have : a n * ‖(g (θstar n ω ωs) - D (θstar n ω ωs)) - (g (θhat n ω) - D (θhat n ω))‖
          ≤ c' * ‖Z n ω ωs‖ := by
        rw [hZn]
        calc a n * ‖(g (θstar n ω ωs) - D (θstar n ω ωs)) - (g (θhat n ω) - D (θhat n ω))‖
            ≤ a n * (c' * ‖θstar n ω ωs - θhat n ω‖) :=
              mul_le_mul_of_nonneg_left hb hapos.le
          _ = c' * (a n * ‖θstar n ω ωs - θhat n ω‖) := by ring
      have hc'Z : c' * ‖Z n ω ωs‖ ≤ c' * R1 := mul_le_mul_of_nonneg_left hlt.le hc'pos.le
      linarith
    · rw [Metric.mem_ball, dist_eq_norm, not_lt] at hin
      have htri := norm_sub_le_norm_sub_add_norm_sub (θstar n ω ωs) (θhat n ω) θ
      have hge : ρ / 2 ≤ ‖θstar n ω ωs - θhat n ω‖ := by
        have : ‖θstar n ω ωs - θ‖ ≤ ‖θstar n ω ωs - θhat n ω‖ + ‖θhat n ω - θ‖ := htri
        linarith
      rw [hZn]
      calc R1 ≤ a n * (ρ / 2) := hρa
        _ ≤ a n * ‖θstar n ω ωs - θhat n ω‖ := mul_le_mul_of_nonneg_left hge hapos.le
  have hmono := measureReal_mono (μ := κ n ω) hsub (measure_ne_top _ _)
  rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg] at hω
  change ζ ≤ (κ n ω).real
    {ωs | η < dist (a n • (g (θstar n ω ωs) - g (θhat n ω)) - D (Z n ω ωs)) 0} at hω
  linarith

end General

/-! ### Gaussian limits and Jacobian matrices -/

section Gaussian

/-- ECON Theorem 10.6.
The real inner product on ℝᵐ as a sum of coordinate products. -/
theorem ch10c_real_inner_euclidean {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) :
    (inner ℝ u v : ℝ) = ∑ i, WithLp.ofLp u i * WithLp.ofLp v i := by
  have hdef : (inner ℝ u v : ℝ) = ∑ i, WithLp.ofLp v i * star (WithLp.ofLp u i) := rfl
  rw [hdef]
  exact Finset.sum_congr rfl (fun i _ => by simp [mul_comm])

/-- ECON Theorem 10.6.
The image of the centred Gaussian law `N(0, V)` on `ℝᵖ` under the linear map with matrix `D`
is `N(0, D V Dᵀ)` (adapted from StatLean, Apache-2.0, `map_multivariateGaussian_deriv`). -/
theorem ch10c_map_multivariateGaussian {p q : ℕ} {V : Matrix (Fin p) (Fin p) ℝ}
    {D : Matrix (Fin q) (Fin p) ℝ}
    {L : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin q)} (hV : V.PosSemidef)
    (hL : ∀ v, L v = WithLp.toLp 2 (D.mulVec (WithLp.ofLp v))) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) V).map L
      = multivariateGaussian (0 : EuclideanSpace ℝ (Fin q)) (D * V * D.transpose) := by
  classical
  have hpsd' : (D * V * D.transpose).PosSemidef := by
    have hc := hV.conjTranspose_mul_mul_same (B := D.transpose)
    simpa [Matrix.conjTranspose_transpose] using hc
  refine Measure.ext_of_charFun (funext fun t => ?_)
  set tD : EuclideanSpace ℝ (Fin p) :=
    WithLp.toLp 2 (D.transpose.mulVec (WithLp.ofLp t)) with htD
  have hinner : ∀ y : EuclideanSpace ℝ (Fin p), (inner ℝ (L y) t : ℝ) = inner ℝ y tD := by
    intro y
    rw [ch10c_real_inner_euclidean, ch10c_real_inner_euclidean, hL y]
    simp only [htD, WithLp.ofLp_toLp, Matrix.mulVec, Matrix.transpose_apply, dotProduct,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a _ => by ring))
  have hcf : charFun ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) V).map L) t
      = charFun (multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) V) tD := by
    rw [charFun_apply, charFun_apply,
      integral_map (by fun_prop) (by fun_prop : AEStronglyMeasurable
        (fun z : EuclideanSpace ℝ (Fin q) => Complex.exp ((inner ℝ z t : ℝ) * Complex.I)) _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [hinner y]
  rw [hcf, charFun_multivariateGaussian hV, charFun_multivariateGaussian hpsd']
  have hquad : WithLp.ofLp tD ⬝ᵥ V.mulVec (WithLp.ofLp tD)
      = WithLp.ofLp t ⬝ᵥ (D * V * D.transpose).mulVec (WithLp.ofLp t) := by
    have hu : WithLp.ofLp tD = D.transpose.mulVec (WithLp.ofLp t) := by
      simp only [htD, WithLp.ofLp_toLp]
    rw [hu, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.transpose_transpose,
      Matrix.dotProduct_mulVec, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul,
      Matrix.vecMul_transpose, dotProduct_comm,
      dotProduct_comm (D.mulVec _) (WithLp.ofLp t), Matrix.dotProduct_mulVec]
  rw [hquad]
  simp

/-- ECON Theorem 10.6.
The Jacobian matrix `G(x) = ∂g(x)′/∂x` of `g : ℝᵐ → ℝᵏ` at `x`, an `m × k` matrix with entries
`G(x)ᵢⱼ = ∂gⱼ(x)/∂xᵢ` (read off the Fréchet derivative on the standard basis). -/
def ch10c_jacobian {m k : ℕ} (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin m)) : Matrix (Fin m) (Fin k) ℝ :=
  Matrix.of fun i j => fderiv ℝ g x (EuclideanSpace.single i 1) j

/-- ECON Theorem 10.6.
A continuous linear map between Euclidean spaces acts as multiplication by the transpose of the
matrix of its values on the standard basis. -/
theorem ch10c_clm_apply_eq_mulVec {m k : ℕ}
    (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (v : EuclideanSpace ℝ (Fin m)) :
    L v = WithLp.toLp 2 ((Matrix.of fun i j => L (EuclideanSpace.single i 1) j).transpose.mulVec
      (WithLp.ofLp v)) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr v]
  simp only [map_sum, map_smul, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
  ext j
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- ECON Theorem 10.6.
The Fréchet derivative of `g` at `x` is multiplication by `G(x)ᵀ`. -/
theorem ch10c_fderiv_eq_jacobian_mulVec {m k : ℕ}
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k)) (x v : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ g x v = WithLp.toLp 2 ((ch10c_jacobian g x).transpose.mulVec (WithLp.ofLp v)) :=
  ch10c_clm_apply_eq_mulVec _ v

end Gaussian

section DeltaNormal

variable {Ω : Type*} [MeasurableSpace Ω] {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)]

/-- ECON Theorem 10.6.
Bootstrap delta method, normal case: if `θ̂ₙ →p θ`, `aₙ → ∞`,
`aₙ(θ̂ₙ* − θ̂ₙ) →d* N(0, V)` and `g` is continuously differentiable near `θ`, then
`aₙ(g(θ̂ₙ*) − g(θ̂ₙ)) →d* N(0, G′VG)` with `G = G(θ)` the Jacobian `∂g(θ)′/∂θ`. -/
theorem theorem_10_6_normal {m k : ℕ}
    {P : Measure Ω} {κ : ∀ n, Kernel Ω (Ωs n)} [∀ n, IsMarkovKernel (κ n)]
    {θhat : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    {θstar : ∀ n, Ω → Ωs n → EuclideanSpace ℝ (Fin m)} {θ : EuclideanSpace ℝ (Fin m)}
    {a : ℕ → ℝ} {V : Matrix (Fin m) (Fin m) ℝ}
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k)}
    (hθstar : ∀ n ω, Measurable (θstar n ω)) (hg : Measurable g)
    (ha : Tendsto a atTop atTop)
    (hθhat : TendstoInMeasure P θhat atTop (fun _ => θ))
    (hV : V.PosSemidef)
    (hroot : TendstoInDistStarBC P κ (fun n ω ωs => a n • (θstar n ω ωs - θhat n ω))
      (multivariateGaussian 0 V))
    (hgC1 : ContDiffAt ℝ 1 g θ) :
    TendstoInDistStarBC P κ (fun n ω ωs => a n • (g (θstar n ω ωs) - g (θhat n ω)))
      (multivariateGaussian 0 ((ch10c_jacobian g θ).transpose * V * ch10c_jacobian g θ)) := by
  have h := theorem_10_6 hθstar hg ha hθhat hroot hgC1
  rwa [ch10c_map_multivariateGaussian hV (ch10c_fderiv_eq_jacobian_mulVec g θ),
    Matrix.transpose_transpose] at h

end DeltaNormal

/-! ### Efron's bootstrap of the sample mean -/

section Efron

variable {Ω : Type*} [MeasurableSpace Ω]

/-- ECON Theorem 10.4.
Efron's nonparametric bootstrap at sample size `n` as a Markov kernel: the conditional law of the
index draw `ι : Fin n → Fin n` given the data is `ch10j_efronIndexMeasure n` (independent
uniform draws), whatever the data. -/
def ch10c_efronKernel (Ω : Type*) [MeasurableSpace Ω] (n : ℕ) : Kernel Ω (Fin n → Fin n) :=
  Kernel.const Ω (ch10j_efronIndexMeasure n)

/-- ECON Theorem 10.4.
The Efron kernel is a Markov kernel. -/
instance ch10c_instIsMarkovKernelEfronKernel (n : ℕ) :
    IsMarkovKernel (ch10c_efronKernel Ω n) := by
  unfold ch10c_efronKernel
  infer_instance

/-- ECON Theorem 10.4.
The sample mean `Ȳ = n⁻¹ ∑_{i<n} Yᵢ`. -/
def ch10c_sampleMean {E : Type*} [AddCommGroup E] [Module ℝ E] (Y : ℕ → Ω → E) (n : ℕ)
    (ω : Ω) : E :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, Y i ω

/-- ECON Theorem 10.4.
The bootstrap sample mean `Ȳ* = n⁻¹ ∑_{i<n} Y_{ι(i)}` of the resample drawn with indices `ι`. -/
def ch10c_bootMean {E : Type*} [AddCommGroup E] [Module ℝ E] (Y : ℕ → Ω → E) (n : ℕ)
    (ω : Ω) (ι : Fin n → Fin n) : E :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, Y (ι i) ω

/-- ECON Theorem 10.4.
The centred and scaled bootstrap mean `√n (Ȳ* − Ȳ)`. -/
def ch10c_bootMeanRoot {E : Type*} [AddCommGroup E] [Module ℝ E] (Y : ℕ → Ω → E) (n : ℕ)
    (ω : Ω) (ι : Fin n → Fin n) : E :=
  Real.sqrt n • (ch10c_bootMean Y n ω ι - ch10c_sampleMean Y n ω)

/-- ECON Theorem 10.4.
The bootstrap index measure pushed forward by `ι ↦ (x (ι i))ᵢ` is StatLean's bootstrap
resampling law (`n` independent draws from the empirical measure of `x`). -/
theorem ch10c_efron_map_eq_bootstrapLaw {𝓢 : Type*} [MeasurableSpace 𝓢] {n : ℕ}
    (x : Fin n → 𝓢) :
    (ch10j_efronIndexMeasure n).map (fun ι i => x (ι i))
      = StatLean.HypothesisTesting.bootstrapLaw x := by
  have hfin : IsFiniteMeasure (ch10j_uniformFin n) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨?_⟩
      simp [ch10j_uniformFin]
    · have := ch10j_isProbabilityMeasure_uniformFin hn
      infer_instance
  unfold ch10j_efronIndexMeasure StatLean.HypothesisTesting.bootstrapLaw
  rw [Measure.pi_map_pi (f := fun _ => x) (fun _ => (Measurable.of_discrete).aemeasurable)]
  congr 1
  funext i
  ext s hs
  rw [Measure.map_apply Measurable.of_discrete hs]
  simp [ch10j_uniformFin, StatLean.HypothesisTesting.empiricalMeasure, Measure.dirac_apply' _ hs]
  rfl

/-- ECON Theorem 10.4.
Integrals against StatLean's bootstrap resampling law are integrals over Efron index draws. -/
theorem ch10c_integral_bootstrapLaw {𝓢 F : Type*} [MeasurableSpace 𝓢] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {n : ℕ} (x : Fin n → 𝓢) {φ : (Fin n → 𝓢) → F}
    (hφ : AEStronglyMeasurable φ (StatLean.HypothesisTesting.bootstrapLaw x)) :
    ∫ w, φ w ∂(StatLean.HypothesisTesting.bootstrapLaw x)
      = ∫ ι, φ (fun i => x (ι i)) ∂(ch10j_efronIndexMeasure n) := by
  rw [← ch10c_efron_map_eq_bootstrapLaw x] at hφ ⊢
  exact integral_map (Measurable.of_discrete).aemeasurable hφ

/-- ECON Theorem 10.4.
An integral over a finite measure on a finite discrete space depends measurably on a parameter
when the integrand does. -/
theorem ch10c_measurable_integral_fintype {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Fintype β] [MeasurableSingletonClass β] (μ : Measure β) [IsFiniteMeasure μ]
    {F : α → β → ℝ} (hF : ∀ b, Measurable fun a => F a b) :
    Measurable fun a => ∫ b, F a b ∂μ := by
  have h : ∀ a, ∫ b, F a b ∂μ = ∑ b, μ.real {b} * F a b := fun a => by
    rw [integral_fintype (Integrable.of_finite)]
    simp only [smul_eq_mul]
  simp_rw [h]
  exact Finset.measurable_sum _ (fun b _ => (hF b).const_mul (μ.real {b}))

/-- ECON Theorem 10.4.
StatLean's vector of coordinate means of a sample in `ℝᵏ` is the sample mean. -/
theorem ch10c_meanStatistic_coord {k n : ℕ} (z : Fin n → EuclideanSpace ℝ (Fin k)) :
    StatLean.HypothesisTesting.meanStatistic
        (fun (j : Fin k) (y : EuclideanSpace ℝ (Fin k)) => WithLp.ofLp y j) z
      = (n : ℝ)⁻¹ • ∑ i, z i := by
  ext j
  simp [StatLean.HypothesisTesting.meanStatistic]

/-- ECON Theorem 10.4.
The bootstrap mean root is measurable in the data for each index draw when the observations
are measurable. -/
theorem ch10c_measurable_bootMeanRoot {k : ℕ} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (hmeas : ∀ i, Measurable (Y i)) (n : ℕ) (ι : Fin n → Fin n) :
    Measurable fun ω => ch10c_bootMeanRoot Y n ω ι := by
  unfold ch10c_bootMeanRoot ch10c_bootMean ch10c_sampleMean
  exact (((Finset.measurable_sum _ fun i _ => hmeas _).const_smul ((n : ℝ)⁻¹)).sub
    ((Finset.measurable_sum _ fun i _ => hmeas _).const_smul ((n : ℝ)⁻¹))).const_smul
    (Real.sqrt n)

/-- ECON Theorem 10.4.
Bootstrap CLT: if `Yᵢ ∈ ℝᵏ` are i.i.d. with `E‖Y‖² < ∞` and `S = var Y`, then
`√n (Ȳ* − Ȳ) →d* N(0, S)` under Efron's bootstrap. A singular `S ≥ 0` is allowed. -/
theorem theorem_10_4 {k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → EuclideanSpace ℝ (Fin k)} {S : Matrix (Fin k) (Fin k) ℝ}
    (hmeas : ∀ i, Measurable (Y i)) (hindep : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hL2 : MemLp (Y 0) 2 P)
    (hS : ∀ i j, S i j = cov[fun ω => WithLp.ofLp (Y 0 ω) i,
      fun ω => WithLp.ofLp (Y 0 ω) j; P]) :
    TendstoInDistStarBC P (ch10c_efronKernel Ω) (ch10c_bootMeanRoot Y)
      (multivariateGaussian 0 S) := by
  classical
  intro φ
  -- measurability of the bootstrap integrals in the data
  have hmeasI : ∀ n, AEStronglyMeasurable
      (fun ω => ∫ ι, φ (ch10c_bootMeanRoot Y n ω ι) ∂(ch10c_efronKernel Ω n ω)) P := by
    intro n
    have : Measurable fun ω =>
        ∫ ι, φ (ch10c_bootMeanRoot Y n ω ι) ∂(ch10j_efronIndexMeasure n) :=
      ch10c_measurable_integral_fintype _ fun ι =>
        φ.continuous.measurable.comp (ch10c_measurable_bootMeanRoot hmeas n ι)
    exact this.aestronglyMeasurable
  refine tendstoInMeasure_of_tendsto_ae hmeasI ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- `ℝ⁰` is a point: every probability measure integrates `φ` to `φ 0`
    refine Eventually.of_forall fun ω => tendsto_const_nhds.congr' (Eventually.of_forall
      fun n => ?_)
    have hconst : ∀ (μ : Measure (EuclideanSpace ℝ (Fin 0))) [IsProbabilityMeasure μ],
        ∫ y, φ y ∂μ = φ 0 := by
      intro μ _
      have : (fun y : EuclideanSpace ℝ (Fin 0) => φ y) = fun _ => φ 0 := by
        funext y; rw [Subsingleton.elim y 0]
      rw [this, integral_const, probReal_univ, one_smul]
    have hconst' : ∫ ι, φ (ch10c_bootMeanRoot Y n ω ι) ∂(ch10c_efronKernel Ω n ω) = φ 0 := by
      have : (fun ι => φ (ch10c_bootMeanRoot Y n ω ι)) = fun _ => φ 0 := by
        funext ι; rw [Subsingleton.elim (ch10c_bootMeanRoot Y n ω ι) 0]
      rw [this, integral_const, probReal_univ, one_smul]
    dsimp only
    rw [hconst', hconst]
  -- `k > 0`: StatLean's almost sure bootstrap consistency with `f = id`
  set Q : Measure (EuclideanSpace ℝ (Fin k)) := P.map (Y 0) with hQ
  have hQprob : IsProbabilityMeasure Q := inferInstance
  set h : Fin k → EuclideanSpace ℝ (Fin k) → ℝ := fun j y => WithLp.ofLp y j with hh
  have hhmeas : ∀ j, Measurable (h j) := fun j => by fun_prop
  have hh2 : ∀ j, MemLp (h j) 2 Q := by
    intro j
    rw [hQ, memLp_map_measure_iff (hhmeas j).aestronglyMeasurable (hmeas 0).aemeasurable]
    have := hL2.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) j)
    simpa [hh, Function.comp_def] using this
  have hlaw : HasLaw (Y 0) Q P := ⟨(hmeas 0).aemeasurable, rfl⟩
  have hcovH : ∀ i j, S i j = cov[h i, h j; Q] := by
    intro i j
    rw [hS i j, hQ, covariance_map (hhmeas i).aestronglyMeasurable
      (hhmeas j).aestronglyMeasurable (hmeas 0).aemeasurable]
    rfl
  have hne : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k))) ≠ 0 := by
    intro h0
    have := congrArg (fun L : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) =>
      L (EuclideanSpace.single ⟨0, hk⟩ 1)) h0
    simp at this
  set θ : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun j => ∫ s, h j s ∂Q
  have hcontD : ContinuousAt (fderiv ℝ (id : EuclideanSpace ℝ (Fin k) → _)) θ := by
    have hfd : fderiv ℝ (id : EuclideanSpace ℝ (Fin k) → _)
        = fun _ => ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k)) :=
      funext fun _ => fderiv_id
    rw [hfd]
    exact continuousAt_const
  have hDmat : ∀ v : EuclideanSpace ℝ (Fin k),
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k))) v
        = WithLp.toLp 2 ((1 : Matrix (Fin k) (Fin k) ℝ).mulVec (WithLp.ofLp v)) := by
    intro v
    simp
  have hA := StatLean.HypothesisTesting.smooth_function_of_means_tendsto (P := Q) (h := h)
    (f := id) (Df := ContinuousLinearMap.id ℝ _) (D := 1) (covH := S) hhmeas hh2
    measurable_id (hasFDerivAt_id θ) hne (Eventually.of_forall fun _ => differentiableAt_id)
    hcontD hDmat hcovH φ
  have hB := StatLean.HypothesisTesting.bootstrap_smooth_function_law_consistent (P := Q)
    (Pr := P) (X := Y) (h := h) (f := id) (Df := ContinuousLinearMap.id ℝ _) hmeas hindep hlaw
    hident hhmeas hh2 measurable_id (hasFDerivAt_id θ) hne
    (Eventually.of_forall fun _ => differentiableAt_id) hcontD φ
  filter_upwards [hB] with ω hω
  have hlim := hA.sub hω
  rw [sub_zero] at hlim
  simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] at hlim
  refine hlim.congr' (Eventually.of_forall fun n => ?_)
  simp only [sub_sub_cancel]
  have hFmeas : Measurable fun w : Fin n → EuclideanSpace ℝ (Fin k) =>
      Real.sqrt n • (id (StatLean.HypothesisTesting.meanStatistic h w) -
        id (StatLean.HypothesisTesting.meanStatistic h fun i : Fin n => Y i ω)) := by
    simp only [hh, ch10c_meanStatistic_coord, id]
    fun_prop
  refine (integral_map hFmeas.aemeasurable φ.continuous.aestronglyMeasurable).trans
    ((ch10c_integral_bootstrapLaw _
      (φ.continuous.measurable.comp hFmeas).aestronglyMeasurable).trans ?_)
  simp only [ch10c_efronKernel, Kernel.const_apply]
  congr 1
  funext ι
  simp only [hh, ch10c_meanStatistic_coord, id]
  rfl

end Efron

/-! ### Smooth functions of means -/

section Smooth

variable {Ω : Type*} [MeasurableSpace Ω]

/-- ECON Theorem 10.7.
The covariance matrix of a square-integrable random vector in `ℝᵐ` is positive semidefinite. -/
theorem ch10c_posSemidef_cov {m : ℕ} {P : Measure Ω} [IsFiniteMeasure P]
    {W : Ω → EuclideanSpace ℝ (Fin m)} (hW : MemLp W 2 P) {V : Matrix (Fin m) (Fin m) ℝ}
    (hV : ∀ i j, V i j = cov[fun ω => WithLp.ofLp (W ω) i, fun ω => WithLp.ofLp (W ω) j; P]) :
    V.PosSemidef := by
  classical
  have hX : ∀ i, MemLp (fun ω => WithLp.ofLp (W ω) i) 2 P := fun i => by
    have := hW.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)
    simpa [Function.comp_def] using this
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, hV]
    exact covariance_comm _ _
  · intro x
    have h := covarianceBilin_self_nonneg
      (μ := P.map (fun ω => WithLp.toLp 2 fun i => WithLp.ofLp (W ω) i)) (WithLp.toLp 2 x)
    rw [covarianceBilin_apply_pi hX] at h
    have hrw : dotProduct (star x) (V.mulVec x) = ∑ i, ∑ j, x i * x j * V i j := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hrw]
    simpa [hV] using h

/-- ECON Theorem 10.7.
Weak law of large numbers for the sample mean of i.i.d. integrable vectors in `ℝᵐ`. -/
theorem ch10c_sampleMean_tendstoInMeasure {m : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → EuclideanSpace ℝ (Fin m)} (hmeas : ∀ i, Measurable (W i))
    (hindep : iIndepFun W P) (hident : ∀ i, IdentDistrib (W i) (W 0) P P)
    (hint : Integrable (W 0) P) :
    TendstoInMeasure P (ch10c_sampleMean W) atTop (fun _ => ∫ ω, W 0 ω ∂P) := by
  have hsl := strong_law_ae W hint (fun i j hij => hindep.indepFun hij) hident
  refine tendstoInMeasure_of_tendsto_ae (fun n => ?_) ?_
  · exact ((Finset.measurable_sum _ fun i _ => hmeas _).const_smul
      ((n : ℝ)⁻¹)).aestronglyMeasurable
  · filter_upwards [hsl] with ω hω
    refine hω.congr fun n => ?_
    simp only [ch10c_sampleMean]
    congr 1
    exact (Fin.sum_univ_eq_sum_range (fun i => W i ω) n).symm

/-- ECON Theorem 10.7.
Bootstrap CLT for a smooth function of means: if `Yᵢ` are i.i.d., `E‖h(Y)‖² < ∞`,
`μ = E h(Y)`, `V = var h(Y)` and `g` is continuously differentiable near `μ`, then with
`θ̂ = g(μ̂)` and `θ̂* = g(μ̂*)`, `√n (θ̂* − θ̂) →d* N(0, G′VG)` where `G = G(μ)`. -/
theorem theorem_10_7 {𝓨 : Type*} [MeasurableSpace 𝓨] {m k : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → 𝓨} {h : 𝓨 → EuclideanSpace ℝ (Fin m)}
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k)}
    {μ : EuclideanSpace ℝ (Fin m)} {V : Matrix (Fin m) (Fin m) ℝ}
    (hYmeas : ∀ i, Measurable (Y i)) (hindep : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (hh : Measurable h) (hL2 : MemLp (fun ω => h (Y 0 ω)) 2 P)
    (hμ : μ = ∫ ω, h (Y 0 ω) ∂P)
    (hV : ∀ i j, V i j = cov[fun ω => WithLp.ofLp (h (Y 0 ω)) i,
      fun ω => WithLp.ofLp (h (Y 0 ω)) j; P])
    (hg : Measurable g) (hgC1 : ContDiffAt ℝ 1 g μ) :
    TendstoInDistStarBC P (ch10c_efronKernel Ω)
      (fun n ω ι => Real.sqrt n • (g (ch10c_bootMean (fun i ω => h (Y i ω)) n ω ι) -
        g (ch10c_sampleMean (fun i ω => h (Y i ω)) n ω)))
      (multivariateGaussian 0 ((ch10c_jacobian g μ).transpose * V * ch10c_jacobian g μ)) := by
  set W : ℕ → Ω → EuclideanSpace ℝ (Fin m) := fun i ω => h (Y i ω) with hW
  have hWmeas : ∀ i, Measurable (W i) := fun i => hh.comp (hYmeas i)
  have hWindep : iIndepFun W P := by
    simpa [Function.comp_def] using hindep.comp (fun _ => h) (fun _ => hh)
  have hWident : ∀ i, IdentDistrib (W i) (W 0) P P := fun i => (hident i).comp hh
  have hroot := theorem_10_4 hWmeas hWindep hWident hL2 hV
  have hlln := ch10c_sampleMean_tendstoInMeasure hWmeas hWindep hWident
    (hL2.integrable one_le_two)
  rw [← hμ] at hlln
  have hVpsd := ch10c_posSemidef_cov hL2 hV
  exact theorem_10_6_normal (θhat := ch10c_sampleMean W) (θstar := ch10c_bootMean W)
    (a := fun n => Real.sqrt n) (fun _ _ => Measurable.of_discrete) hg
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) hlln hVpsd hroot hgC1

end Smooth

/-! ### Bootstrap variance from `B` replications at fixed `n` -/

section Replications

/-- ECON Theorem 10.9.
The bootstrap variance estimator from `B` replications `Z(x₁), …, Z(x_B)`:
`(B − 1)⁻¹ ∑_b (Z(x_b) − Z̄)(Z(x_b) − Z̄)′` with `Z̄ = B⁻¹ ∑_b Z(x_b)` (entrywise). -/
def ch10c_bootVarB {S : Type*} {k : ℕ} (Z : S → EuclideanSpace ℝ (Fin k)) (B : ℕ)
    (x : Fin B → S) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => ((B : ℝ) - 1)⁻¹ *
    ∑ b, (WithLp.ofLp (Z (x b)) i - (B : ℝ)⁻¹ * ∑ c, WithLp.ofLp (Z (x c)) i) *
      (WithLp.ofLp (Z (x b)) j - (B : ℝ)⁻¹ * ∑ c, WithLp.ofLp (Z (x c)) j)

/-- ECON Theorem 10.9.
Centred cross products: `∑ (u_b − ū)(v_b − v̄) = ∑ u_b v_b − B⁻¹ (∑ u_b)(∑ v_b)`. -/
theorem ch10c_sum_centered_mul {B : ℕ} (hB : (B : ℝ) ≠ 0) (u v : Fin B → ℝ) :
    ∑ b, (u b - (B : ℝ)⁻¹ * ∑ c, u c) * (v b - (B : ℝ)⁻¹ * ∑ c, v c)
      = ∑ b, u b * v b - (B : ℝ)⁻¹ * (∑ b, u b) * (∑ b, v b) := by
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- ECON Theorem 10.9.
The first `B` coordinates of an i.i.d. sequence with law `μ` are `B` i.i.d. draws from `μ`. -/
theorem ch10c_infinitePi_map_fin {S : Type*} [MeasurableSpace S] (μ : Measure S)
    [IsProbabilityMeasure μ] (B : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => μ)).map (fun (x : ℕ → S) (b : Fin B) => x b)
      = Measure.pi (fun _ : Fin B => μ) := by
  classical
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs)]
  set t : ℕ → Set S := fun i => if h : i < B then s ⟨i, h⟩ else univ with ht
  have hpre : (fun (x : ℕ → S) (b : Fin B) => x b) ⁻¹' (univ.pi s)
      = ((Finset.range B : Finset ℕ) : Set ℕ).pi t := by
    ext x
    simp only [mem_preimage, Set.mem_pi, Finset.coe_range, mem_Iio, mem_univ, true_imp_iff]
    constructor
    · intro hx i hi
      show x i ∈ (if h : i < B then s ⟨i, h⟩ else univ)
      simp only [hi, ↓reduceDIte]
      exact hx ⟨i, hi⟩
    · intro hx b
      have h := hx b b.2
      have h' : x b ∈ (if h : (b : ℕ) < B then s ⟨b, h⟩ else univ) := h
      simp only [b.2, ↓reduceDIte] at h'
      exact h'
  rw [hpre, Measure.infinitePi_pi (fun _ : ℕ => μ) (fun i _ => by
    rw [ht]; dsimp only; split_ifs with h
    · exact hs _
    · exact MeasurableSet.univ)]
  rw [Finset.prod_range]
  refine Finset.prod_congr rfl fun b _ => ?_
  show μ (if h : (b : ℕ) < B then s ⟨b, h⟩ else univ) = μ (s b)
  simp only [b.2, ↓reduceDIte]

/-- ECON Theorem 10.9.
Strong law along an i.i.d. sequence of draws from `μ`: the running mean of `u(x_b)` converges
almost surely under the infinite product measure. -/
theorem ch10c_slln_infinitePi {S : Type*} [MeasurableSpace S] (μ : Measure S)
    [IsProbabilityMeasure μ] {u : S → ℝ} (hu : Measurable u) (hint : Integrable u μ) :
    ∀ᵐ x ∂(Measure.infinitePi (fun _ : ℕ => μ)),
      Tendsto (fun B : ℕ => (B : ℝ)⁻¹ * ∑ b ∈ Finset.range B, u (x b)) atTop
        (𝓝 (∫ s, u s ∂μ)) := by
  set Pinf := Measure.infinitePi (fun _ : ℕ => μ) with hPinf
  have hmap : ∀ b : ℕ, Pinf.map (fun x : ℕ → S => x b) = μ := fun b =>
    Measure.infinitePi_map_eval (fun _ : ℕ => μ) b
  have hXmeas : ∀ b : ℕ, Measurable fun x : ℕ → S => u (x b) := fun b =>
    hu.comp (measurable_pi_apply b)
  have hind : iIndepFun (fun (b : ℕ) (x : ℕ → S) => u (x b)) Pinf :=
    iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ => u) (fun _ => hu)
  have hident : ∀ b : ℕ, IdentDistrib (fun x : ℕ → S => u (x b)) (fun x : ℕ → S => u (x 0))
      Pinf Pinf := by
    intro b
    refine ⟨(hXmeas b).aemeasurable, (hXmeas 0).aemeasurable, ?_⟩
    have h1 : Pinf.map (fun x : ℕ → S => u (x b)) = μ.map u := by
      rw [← hmap b, Measure.map_map hu (measurable_pi_apply b)]
      rfl
    have h2 : Pinf.map (fun x : ℕ → S => u (x 0)) = μ.map u := by
      rw [← hmap 0, Measure.map_map hu (measurable_pi_apply 0)]
      rfl
    rw [h1, h2]
  have hint0 : Integrable (fun x : ℕ → S => u (x 0)) Pinf := by
    have : Integrable u (Pinf.map fun x : ℕ → S => x 0) := by rw [hmap 0]; exact hint
    exact this.comp_measurable (measurable_pi_apply 0)
  have hE : ∫ x, u (x 0) ∂Pinf = ∫ s, u s ∂μ := by
    rw [← hmap 0, integral_map (measurable_pi_apply 0).aemeasurable
      hu.aestronglyMeasurable]
  have hsl := strong_law_ae (fun (b : ℕ) (x : ℕ → S) => u (x b)) hint0
    (fun i j hij => hind.indepFun hij) hident
  rw [hE] at hsl
  filter_upwards [hsl] with x hx
  refine hx.congr fun B => ?_
  simp only [smul_eq_mul]

/-- ECON Theorem 10.9.
First part of Theorem 10.9 (`B → ∞` at fixed `n`): if `Z` is square integrable under the
bootstrap law `μ`, the bootstrap variance estimator from `B` independent replications converges
in `μ^{⊗B}`-probability to `var*[Z]`, entry by entry. -/
theorem ch10c_bootVarB_tendsto {S : Type*} [MeasurableSpace S] {k : ℕ} (μ : Measure S)
    [IsProbabilityMeasure μ] {Z : S → EuclideanSpace ℝ (Fin k)} (hZ : Measurable Z)
    (hZ2 : MemLp Z 2 μ) {ε : ℝ} (hε : 0 < ε) (i j : Fin k) :
    Tendsto (fun B : ℕ => (Measure.pi fun _ : Fin B => μ)
      {x | ε < |ch10c_bootVarB Z B x i j -
        (∫ s, WithLp.ofLp (Z s) i * WithLp.ofLp (Z s) j ∂μ -
          (∫ s, WithLp.ofLp (Z s) i ∂μ) * ∫ s, WithLp.ofLp (Z s) j ∂μ)|}) atTop (𝓝 0) := by
  set Pinf := Measure.infinitePi (fun _ : ℕ => μ) with hPinf
  have hcoordL2 : ∀ l : Fin k, MemLp (fun s => WithLp.ofLp (Z s) l) 2 μ := fun l => by
    have := hZ2.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) l)
    simpa [Function.comp_def] using this
  have hcm : ∀ l : Fin k, Measurable fun s => WithLp.ofLp (Z s) l := fun l => by fun_prop
  have hsi := ch10c_slln_infinitePi μ (hcm i) ((hcoordL2 i).integrable one_le_two)
  have hsj := ch10c_slln_infinitePi μ (hcm j) ((hcoordL2 j).integrable one_le_two)
  have hsij := ch10c_slln_infinitePi μ (u := fun s => WithLp.ofLp (Z s) i * WithLp.ofLp (Z s) j)
    ((hcm i).mul (hcm j))
    ((hcoordL2 i).integrable_mul (hcoordL2 j))
  set c : ℝ := ∫ s, WithLp.ofLp (Z s) i * WithLp.ofLp (Z s) j ∂μ -
    (∫ s, WithLp.ofLp (Z s) i ∂μ) * ∫ s, WithLp.ofLp (Z s) j ∂μ with hc
  -- the estimator along the sequence, as a function on `ℕ → S`
  set F : ℕ → (ℕ → S) → ℝ := fun B x =>
    ch10c_bootVarB Z B (fun b : Fin B => x b) i j with hF
  have hFmeas : ∀ B, Measurable (F B) := by
    intro B
    simp only [hF, ch10c_bootVarB, Matrix.of_apply]
    fun_prop
  have hratio : Tendsto (fun B : ℕ => (B : ℝ) / ((B : ℝ) - 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun B : ℕ => 1 - ((B : ℝ))⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [sub_zero] at h1
    have h2 := h1.inv₀ one_ne_zero
    rw [inv_one] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with B hB
    have hB0 : (B : ℝ) ≠ 0 := by positivity
    have hB1 : (B : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) < B := by exact_mod_cast hB
      linarith
    field_simp
  have hae : ∀ᵐ x ∂Pinf, Tendsto (fun B => F B x) atTop (𝓝 c) := by
    filter_upwards [hsi, hsj, hsij] with x hxi hxj hxij
    have hlim := hratio.mul (hxij.sub (hxi.mul hxj))
    rw [one_mul, ← hc] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with B hB
    have hB0 : (B : ℝ) ≠ 0 := by positivity
    have hB1 : (B : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) < B := by exact_mod_cast hB
      linarith
    simp only [hF, ch10c_bootVarB, Matrix.of_apply]
    rw [ch10c_sum_centered_mul hB0 (fun b : Fin B => WithLp.ofLp (Z (x b)) i)
      (fun b : Fin B => WithLp.ofLp (Z (x b)) j)]
    simp only [Fin.sum_univ_eq_sum_range (fun b => WithLp.ofLp (Z (x b)) i * WithLp.ofLp (Z (x b)) j),
      Fin.sum_univ_eq_sum_range (fun b => WithLp.ofLp (Z (x b)) i),
      Fin.sum_univ_eq_sum_range (fun b => WithLp.ofLp (Z (x b)) j)]
    field_simp
  have hinm : TendstoInMeasure Pinf F atTop (fun _ => c) :=
    tendstoInMeasure_of_tendsto_ae (fun B => (hFmeas B).aestronglyMeasurable) hae
  rw [tendstoInMeasure_iff_norm] at hinm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hinm ε hε)
    (fun _ => zero_le) (fun B => ?_)
  rw [← ch10c_infinitePi_map_fin μ B, Measure.map_apply (by fun_prop)
    (measurableSet_lt measurable_const (by
      simp only [ch10c_bootVarB, Matrix.of_apply]
      fun_prop))]
  refine measure_mono fun x hx => ?_
  simp only [mem_preimage, mem_ofPred_eq, Real.norm_eq_abs] at hx ⊢
  exact hx.le

end Replications

/-! ### Bootstrap variance: definitions and the conditional Vitali argument -/

section Variance

variable {Ω : Type*} [MeasurableSpace Ω] {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)]

/-- ECON Theorem 10.9.
The ideal bootstrap variance `V̂^boot = var*[Zₙ*]`, the conditional covariance matrix of the
bootstrap statistic: `E*[Zᵢ Zⱼ] − E*[Zᵢ] E*[Zⱼ]`. -/
def ch10c_bootCov {k : ℕ} (κ : ∀ n, Kernel Ω (Ωs n))
    (Zs : ∀ n, Ω → Ωs n → EuclideanSpace ℝ (Fin k)) (n : ℕ) (ω : Ω) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j =>
    ∫ ωs, WithLp.ofLp (Zs n ω ωs) i * WithLp.ofLp (Zs n ω ωs) j ∂(κ n ω) -
      (∫ ωs, WithLp.ofLp (Zs n ω ωs) i ∂(κ n ω)) * ∫ ωs, WithLp.ofLp (Zs n ω ωs) j ∂(κ n ω)

/-- ECON Theorem 10.9.
The covariance matrix `var[ξ] = E[ξξ′] − E[ξ]E[ξ]′` of a law `ν` on `ℝᵏ`. -/
def ch10c_lawCov {k : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin k))) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j =>
    ∫ z, WithLp.ofLp z i * WithLp.ofLp z j ∂ν -
      (∫ z, WithLp.ofLp z i ∂ν) * ∫ z, WithLp.ofLp z j ∂ν

/-- ECON Theorem 10.9.
A sequence of nonnegative extended reals tends to `0` if, for every `δ > 0`, it is eventually
bounded by `δ` plus a sequence tending to `0`. -/
theorem ch10c_tendsto_zero_of_forall_le {f : ℕ → ℝ≥0∞}
    (h : ∀ δ : ℝ, 0 < δ → ∃ g : ℕ → ℝ≥0∞, Tendsto g atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, f n ≤ ENNReal.ofReal δ + g n) :
    Tendsto f atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hεtop
  · exact Eventually.of_forall fun _ => le_top
  have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
  obtain ⟨g, hg, hfg⟩ := h (ε.toReal / 2) (half_pos hεr)
  have hg' := (ENNReal.tendsto_nhds_zero.mp hg) (ENNReal.ofReal (ε.toReal / 2))
    (ENNReal.ofReal_pos.mpr (half_pos hεr))
  filter_upwards [hfg, hg'] with n h1 h2
  calc f n ≤ ENNReal.ofReal (ε.toReal / 2) + g n := h1
    _ ≤ ENNReal.ofReal (ε.toReal / 2) + ENNReal.ofReal (ε.toReal / 2) := add_le_add le_rfl h2
    _ = ε := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves,
        ENNReal.ofReal_toReal hεtop]

/-- ECON Theorem 10.9.
Continuous mapping theorem for convergence in probability to a constant. -/
theorem ch10c_tendstoInMeasure_comp {α E F : Type*} [MeasurableSpace α] [PseudoMetricSpace E]
    [PseudoMetricSpace F] {μ : Measure α} {f : ℕ → α → E} {a : E} {h : E → F}
    (hh : ContinuousAt h a) (hf : TendstoInMeasure μ f atTop (fun _ => a)) :
    TendstoInMeasure μ (fun n x => h (f n x)) atTop (fun _ => h a) := by
  rw [tendstoInMeasure_iff_dist] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ, hδh⟩ := Metric.continuousAt_iff.mp hh ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hf δ hδ)
    (fun _ => zero_le) (fun n => measure_mono fun x hx => ?_)
  simp only [mem_ofPred_eq] at hx ⊢
  by_contra hlt
  push Not at hlt
  exact absurd (hδh hlt) (not_lt.mpr hx)

/-- ECON Theorem 10.9.
Joint convergence in probability to constants of two sequences. -/
theorem ch10c_tendstoInMeasure_prod {α E F : Type*} [MeasurableSpace α] [PseudoMetricSpace E]
    [PseudoMetricSpace F] {μ : Measure α} {f : ℕ → α → E} {g : ℕ → α → F} {a : E} {b : F}
    (hf : TendstoInMeasure μ f atTop (fun _ => a)) (hg : TendstoInMeasure μ g atTop (fun _ => b)) :
    TendstoInMeasure μ (fun n x => (f n x, g n x)) atTop (fun _ => (a, b)) := by
  rw [tendstoInMeasure_iff_dist] at hf hg ⊢
  intro ε hε
  have hsum := (hf ε hε).add (hg ε hε)
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) (fun n => (measure_mono fun x hx => ?_).trans (measure_union_le _ _))
  simp only [mem_ofPred_eq, mem_union, Prod.dist_eq, le_max_iff] at hx ⊢
  exact hx

/-- ECON Theorem 10.9.
Convergence in probability of a data-only quantity gives bootstrap convergence in probability
(the content of Theorem 10.1). -/
theorem ch10c_tendstoInProbStar_of_tendstoInMeasure {E : Type*} [PseudoMetricSpace E]
    {P : Measure Ω} {κ : ∀ n, Kernel Ω (Ωs n)} [∀ n, IsMarkovKernel (κ n)]
    {f : ℕ → Ω → E} {c : E} (hf : TendstoInMeasure P f atTop (fun _ => c)) :
    TendstoInProbStar P κ (fun n ω _ => f n ω) (fun _ => c) := by
  intro ε hε
  rw [tendstoInMeasure_iff_dist] at hf
  rw [tendstoInMeasure_iff_norm]
  intro ζ hζ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hf ε hε)
    (fun _ => zero_le) (fun n => measure_mono fun ω hω => ?_)
  simp only [mem_ofPred_eq] at hω ⊢
  by_contra hlt
  push Not at hlt
  have hempty : {ωs : Ωs n | ε < dist (f n ω) c} = ∅ := by
    ext ωs
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
    exact hlt.le
  rw [hempty, measureReal_empty, sub_zero, norm_zero] at hω
  linarith

/-- ECON Theorem 10.9.
The clamp `max (−M) (min M (φ z))` of a continuous real function, as a bounded continuous
function. -/
def ch10c_clamp {E : Type*} [TopologicalSpace E] {φ : E → ℝ} (hφ : Continuous φ) (M : ℝ) :
    E →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun z => max (-M) (min M (φ z)))
    (continuous_const.max (continuous_const.min hφ)) |M| (fun z => by
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · exact le_max_of_le_left (neg_le_neg (le_abs_self M))
      · exact max_le (by linarith [neg_abs_le M, le_abs_self M])
          ((min_le_left _ _).trans (le_abs_self M)))

/-- ECON Theorem 10.9.
The tail of `‖z‖²` above level `M`, `‖z‖² 1{‖z‖² > M}`. -/
def ch10c_sqTail {E : Type*} [NormedAddCommGroup E] (M : ℝ) (z : E) : ℝ :=
  {z : E | M < ‖z‖ ^ 2}.indicator (fun z => ‖z‖ ^ 2) z

/-- ECON Theorem 10.9.
The square tail is nonnegative. -/
theorem ch10c_sqTail_nonneg {E : Type*} [NormedAddCommGroup E] (M : ℝ) (z : E) :
    0 ≤ ch10c_sqTail M z :=
  Set.indicator_nonneg (fun _ _ => sq_nonneg _) z

/-- ECON Theorem 10.9.
The square tail is antitone in the level. -/
theorem ch10c_sqTail_anti {E : Type*} [NormedAddCommGroup E] {M M' : ℝ} (h : M ≤ M') (z : E) :
    ch10c_sqTail M' z ≤ ch10c_sqTail M z := by
  unfold ch10c_sqTail
  by_cases hz : M' < ‖z‖ ^ 2
  · rw [indicator_of_mem (show z ∈ {z : E | M' < ‖z‖ ^ 2} from hz),
      indicator_of_mem (show z ∈ {z : E | M < ‖z‖ ^ 2} from lt_of_le_of_lt h hz)]
  · rw [indicator_of_notMem (show z ∉ {z : E | M' < ‖z‖ ^ 2} from hz)]
    exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) z

/-- ECON Theorem 10.9.
The square tail is bounded by `‖z‖²`. -/
theorem ch10c_sqTail_le {E : Type*} [NormedAddCommGroup E] (M : ℝ) (z : E) :
    ch10c_sqTail M z ≤ ‖z‖ ^ 2 := by
  unfold ch10c_sqTail
  by_cases hz : M < ‖z‖ ^ 2
  · rw [indicator_of_mem (show z ∈ {z : E | M < ‖z‖ ^ 2} from hz)]
  · rw [indicator_of_notMem (show z ∉ {z : E | M < ‖z‖ ^ 2} from hz)]
    exact sq_nonneg _

/-- ECON Theorem 10.9.
The square tail is measurable. -/
theorem ch10c_measurable_sqTail {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (M : ℝ) : Measurable (ch10c_sqTail (E := E) M) := by
  unfold ch10c_sqTail
  exact (measurable_norm.pow_const 2).indicator
    (measurableSet_lt measurable_const (measurable_norm.pow_const 2))

/-- ECON Theorem 10.9.
For a law with finite second moment, the mass of the square tail vanishes. -/
theorem ch10c_tendsto_integral_sqTail {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {ν : Measure E} (hν2 : Integrable (fun z => ‖z‖ ^ 2) ν) :
    Tendsto (fun j : ℕ => ∫ z, ch10c_sqTail (j : ℝ) z ∂ν) atTop (𝓝 0) := by
  have hzero : (0 : ℝ) = ∫ _z : E, (0 : ℝ) ∂ν := by simp
  rw [hzero]
  refine tendsto_integral_of_dominated_convergence (fun z => ‖z‖ ^ 2)
    (fun j => (ch10c_measurable_sqTail (j : ℝ)).aestronglyMeasurable) hν2
    (fun j => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
  · rw [Real.norm_eq_abs, abs_of_nonneg (ch10c_sqTail_nonneg _ z)]
    exact ch10c_sqTail_le _ z
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈‖z‖ ^ 2⌉₊] with j hj
    have hjr : ‖z‖ ^ 2 ≤ (j : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.2 hj)
    unfold ch10c_sqTail
    rw [indicator_of_notMem (show z ∉ {z : E | (j : ℝ) < ‖z‖ ^ 2} from not_lt.mpr hjr)]

/-- ECON Theorem 10.9.
Pointwise truncation bound: if `|φ z| ≤ ‖z‖²` whenever `|φ z| > 1`, then for `M ≥ 1` the clamp
error is at most the square tail. -/
theorem ch10c_abs_sub_clamp_le {E : Type*} [NormedAddCommGroup E] {φ : E → ℝ}
    (hφ : Continuous φ) (hφle : ∀ z, 1 < |φ z| → |φ z| ≤ ‖z‖ ^ 2) {M : ℝ} (hM : 1 ≤ M)
    (z : E) : |φ z - ch10c_clamp hφ M z| ≤ ch10c_sqTail M z := by
  have hcl : ch10c_clamp hφ M z = max (-M) (min M (φ z)) := rfl
  rw [hcl]
  by_cases hz : |φ z| ≤ M
  · rw [abs_le] at hz
    rw [min_eq_right hz.2, max_eq_right hz.1, sub_self, abs_zero]
    exact ch10c_sqTail_nonneg _ _
  · push Not at hz
    have hφz := hφle z (lt_of_le_of_lt hM hz)
    have htail : ch10c_sqTail M z = ‖z‖ ^ 2 := by
      unfold ch10c_sqTail
      rw [indicator_of_mem (show z ∈ {z : E | M < ‖z‖ ^ 2} from lt_of_lt_of_le hz hφz)]
    rw [htail]
    rcases lt_abs.mp hz with h | h
    · rw [min_eq_left h.le, max_eq_right (by linarith)]
      rw [abs_of_nonneg (by linarith)]
      linarith [le_abs_self (φ z)]
    · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      rw [abs_of_nonpos (by linarith)]
      linarith [neg_abs_le (φ z)]

/-- ECON Theorem 10.9.
Conditional Vitali lemma: if `Zₙ* →d* ν`, `‖Zₙ*‖²` is conditionally uniformly integrable in
probability, `E*‖Zₙ*‖² < ∞` with probability tending to one, `ν` has a finite second moment and
`φ` is continuous with `|φ z| ≤ ‖z‖²` whenever `|φ z| > 1`, then `E*[φ(Zₙ*)] →p E[φ(ξ)]`. -/
theorem ch10c_tendstoInMeasure_integral_of_condUI {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} {κ : ∀ n, Kernel Ω (Ωs n)} [∀ n, IsMarkovKernel (κ n)]
    {Z : ∀ n, Ω → Ωs n → E} (hZ : ∀ n ω, Measurable (Z n ω))
    {ν : Measure E} [IsProbabilityMeasure ν] (hd : TendstoInDistStarBC P κ Z ν)
    (hUI : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, ∀ᶠ n in atTop,
      P {ω | ε < ∫ ωs, ch10c_sqTail M (Z n ω ωs) ∂(κ n ω)} ≤ ENNReal.ofReal δ)
    (hint : Tendsto (fun n => P {ω | ¬ Integrable (fun ωs => ‖Z n ω ωs‖ ^ 2) (κ n ω)}) atTop
      (𝓝 0))
    (hν2 : Integrable (fun z => ‖z‖ ^ 2) ν)
    {φ : E → ℝ} (hφ : Continuous φ) (hφle : ∀ z, 1 < |φ z| → |φ z| ≤ ‖z‖ ^ 2) :
    TendstoInMeasure P (fun n ω => ∫ ωs, φ (Z n ω ωs) ∂(κ n ω)) atTop
      (fun _ => ∫ z, φ z ∂ν) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hφbd : ∀ z, |φ z| ≤ 1 + ‖z‖ ^ 2 := fun z => by
    by_cases h1 : 1 < |φ z|
    · linarith [hφle z h1]
    · push Not at h1; nlinarith [sq_nonneg ‖z‖]
  have hφint : ∀ (n : ℕ) (ω : Ω), Integrable (fun ωs => ‖Z n ω ωs‖ ^ 2) (κ n ω) →
      Integrable (fun ωs => φ (Z n ω ωs)) (κ n ω) := by
    intro n ω hW2
    refine Integrable.mono' ((integrable_const 1).add hW2)
      (hφ.measurable.comp (hZ n ω)).aestronglyMeasurable (Eventually.of_forall fun a => ?_)
    rw [Real.norm_eq_abs]
    exact hφbd (Z n ω a)
  have hνφ : Integrable φ ν := by
    refine Integrable.mono' ((integrable_const 1).add hν2)
      hφ.measurable.aestronglyMeasurable (Eventually.of_forall fun a => ?_)
    rw [Real.norm_eq_abs]
    exact hφbd a
  apply ch10c_tendsto_zero_of_forall_le
  intro δ hδ
  obtain ⟨M0, hM0⟩ := hUI (ε / 3) (by positivity) δ hδ
  obtain ⟨j, hj, hjM⟩ := (((ch10c_tendsto_integral_sqTail hν2).eventually
    (gt_mem_nhds (show (0 : ℝ) < ε / 3 by positivity))).and
    (eventually_ge_atTop ⌈max M0 1⌉₊)).exists
  set M : ℝ := (j : ℝ) with hMdef
  have hMmax : max M0 1 ≤ M := (Nat.le_ceil _).trans (Nat.cast_le.2 hjM)
  have hM1 : 1 ≤ M := (le_max_right _ _).trans hMmax
  have hMM0 : M0 ≤ M := (le_max_left _ _).trans hMmax
  set f : E →ᵇ ℝ := ch10c_clamp hφ M with hf
  have hconv := (tendstoInMeasure_iff_norm.mp (hd f)) (ε / 3) (by positivity)
  refine ⟨fun n => P {ω | ε / 3 ≤ ‖∫ ωs, f (Z n ω ωs) ∂(κ n ω) - ∫ y, f y ∂ν‖} +
    P {ω | ¬ Integrable (fun ωs => ‖Z n ω ωs‖ ^ 2) (κ n ω)}, ?_, ?_⟩
  · have := hconv.add hint
    rwa [add_zero] at this
  filter_upwards [hM0] with n hn
  calc P {ω | ε ≤ ‖∫ ωs, φ (Z n ω ωs) ∂(κ n ω) - ∫ z, φ z ∂ν‖}
      ≤ P ({ω | ε / 3 < ∫ ωs, ch10c_sqTail M0 (Z n ω ωs) ∂(κ n ω)} ∪
          ({ω | ε / 3 ≤ ‖∫ ωs, f (Z n ω ωs) ∂(κ n ω) - ∫ y, f y ∂ν‖} ∪
            {ω | ¬ Integrable (fun ωs => ‖Z n ω ωs‖ ^ 2) (κ n ω)})) := by
        refine measure_mono fun ω hω => ?_
        simp only [mem_ofPred_eq, mem_union] at hω ⊢
        by_contra hcon
        push Not at hcon
        obtain ⟨h1, h2, h3⟩ := hcon
        have hWint : Integrable (fun ωs => φ (Z n ω ωs)) (κ n ω) :=
          hφint n ω h3
        have hfint : Integrable (fun ωs => f (Z n ω ωs)) (κ n ω) :=
          ch10c_integrable_bcf_comp f (hZ n ω)
        have hTint : ∀ M', Integrable (fun ωs => ch10c_sqTail M' (Z n ω ωs)) (κ n ω) :=
          fun M' => h3.mono' ((ch10c_measurable_sqTail M').comp (hZ n ω)).aestronglyMeasurable
            (Eventually.of_forall fun ωs => by
              rw [Real.norm_eq_abs, abs_of_nonneg (ch10c_sqTail_nonneg _ _)]
              exact ch10c_sqTail_le _ _)
        -- bootstrap side
        have hA : |∫ ωs, φ (Z n ω ωs) ∂(κ n ω) - ∫ ωs, f (Z n ω ωs) ∂(κ n ω)| ≤ ε / 3 := by
          rw [← integral_sub hWint hfint]
          refine (abs_integral_le_integral_abs).trans ?_
          refine le_trans ?_ h1
          refine (integral_mono (hWint.sub hfint).abs (hTint M) fun ωs =>
            ch10c_abs_sub_clamp_le hφ hφle hM1 _).trans ?_
          exact integral_mono (hTint M) (hTint M0) fun ωs => ch10c_sqTail_anti hMM0 _
        -- limit side
        have hB : |∫ y, f y ∂ν - ∫ z, φ z ∂ν| < ε / 3 := by
          have hfν : Integrable f ν := f.integrable ν
          have hTν : Integrable (ch10c_sqTail M) ν :=
            hν2.mono' (ch10c_measurable_sqTail M).aestronglyMeasurable
              (Eventually.of_forall fun z => by
                rw [Real.norm_eq_abs, abs_of_nonneg (ch10c_sqTail_nonneg _ _)]
                exact ch10c_sqTail_le _ _)
          rw [abs_sub_comm, ← integral_sub hνφ hfν]
          refine lt_of_le_of_lt (abs_integral_le_integral_abs) ?_
          refine lt_of_le_of_lt (integral_mono (hνφ.sub hfν).abs hTν fun z =>
            ch10c_abs_sub_clamp_le hφ hφle hM1 z) ?_
          exact hj
        rw [Real.norm_eq_abs] at hω h2
        have htri := abs_sub_le (∫ ωs, φ (Z n ω ωs) ∂(κ n ω)) (∫ ωs, f (Z n ω ωs) ∂(κ n ω))
          (∫ z, φ z ∂ν)
        have htri2 := abs_sub_le (∫ ωs, f (Z n ω ωs) ∂(κ n ω)) (∫ y, f y ∂ν) (∫ z, φ z ∂ν)
        linarith
    _ ≤ P {ω | ε / 3 < ∫ ωs, ch10c_sqTail M0 (Z n ω ωs) ∂(κ n ω)} +
          (P {ω | ε / 3 ≤ ‖∫ ωs, f (Z n ω ωs) ∂(κ n ω) - ∫ y, f y ∂ν‖} +
            P {ω | ¬ Integrable (fun ωs => ‖Z n ω ωs‖ ^ 2) (κ n ω)}) :=
        (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
    _ ≤ ENNReal.ofReal δ + (P {ω | ε / 3 ≤ ‖∫ ωs, f (Z n ω ωs) ∂(κ n ω) - ∫ y, f y ∂ν‖} +
            P {ω | ¬ Integrable (fun ωs => ‖Z n ω ωs‖ ^ 2) (κ n ω)}) :=
        add_le_add hn le_rfl

/-- ECON Theorem 10.9.
Coordinates of a vector in `ℝᵏ` are bounded by its norm. -/
theorem ch10c_abs_coord_le {k : ℕ} (z : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    |WithLp.ofLp z i| ≤ ‖z‖ := by
  have := PiLp.norm_apply_le z i
  rwa [Real.norm_eq_abs] at this

/-- ECON Theorem 10.9.
Sums of real sequences converging in probability to constants. -/
theorem ch10c_tendstoInMeasure_add {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : ℕ → α → ℝ} {a b : ℝ} (hf : TendstoInMeasure μ f atTop (fun _ => a))
    (hg : TendstoInMeasure μ g atTop (fun _ => b)) :
    TendstoInMeasure μ (fun n x => f n x + g n x) atTop (fun _ => a + b) := by
  rw [tendstoInMeasure_iff_norm] at hf hg ⊢
  intro ε hε
  have hsum := (hf (ε / 2) (half_pos hε)).add (hg (ε / 2) (half_pos hε))
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) (fun n => (measure_mono fun x hx => ?_).trans (measure_union_le _ _))
  simp only [mem_ofPred_eq, mem_union, Real.norm_eq_abs] at hx ⊢
  by_contra hcon
  push Not at hcon
  have := abs_add_le (f n x - a) (g n x - b)
  have heq : f n x + g n x - (a + b) = (f n x - a) + (g n x - b) := by ring
  rw [heq] at hx
  linarith [hcon.1, hcon.2]

/-- ECON Theorem 10.9.
Products of real sequences converging in probability to constants. -/
theorem ch10c_tendstoInMeasure_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : ℕ → α → ℝ} {a b : ℝ} (hf : TendstoInMeasure μ f atTop (fun _ => a))
    (hg : TendstoInMeasure μ g atTop (fun _ => b)) :
    TendstoInMeasure μ (fun n x => f n x * g n x) atTop (fun _ => a * b) := by
  rw [tendstoInMeasure_iff_norm] at hf hg ⊢
  intro ε hε
  set K : ℝ := |a| + |b| + 1 with hK
  have hKpos : 0 < K := by positivity
  set η : ℝ := min 1 (ε / (2 * K)) with hη
  have hηpos : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηK : η * K ≤ ε / 2 := by
    have : η ≤ ε / (2 * K) := min_le_right _ _
    calc η * K ≤ ε / (2 * K) * K := mul_le_mul_of_nonneg_right this hKpos.le
      _ = ε / 2 := by field_simp
  have hsum := (hf η hηpos).add (hg η hηpos)
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) (fun n => (measure_mono fun x hx => ?_).trans (measure_union_le _ _))
  simp only [mem_ofPred_eq, mem_union, Real.norm_eq_abs] at hx ⊢
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have heq : f n x * g n x - a * b = (f n x - a) * g n x + a * (g n x - b) := by ring
  rw [heq] at hx
  have hgb : |g n x| ≤ |b| + 1 := by
    have := abs_sub_abs_le_abs_sub (g n x) b
    linarith
  have hA : |(f n x - a) * g n x| ≤ η * (|b| + 1) := by
    rw [abs_mul]
    exact mul_le_mul h1.le hgb (abs_nonneg _) hηpos.le
  have hB : |a * (g n x - b)| ≤ |a| * η := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h2.le (abs_nonneg _)
  have htri := abs_add_le ((f n x - a) * g n x) (a * (g n x - b))
  have : η * (|b| + 1) + |a| * η = η * K := by rw [hK]; ring
  linarith

/-- ECON Theorem 10.9.
Algebra of limits in probability: if `fₙ →p a`, `gₙ →p b` and `hₙ →p c`, then
`fₙ − gₙ hₙ →p a − b c`. -/
theorem ch10c_tendstoInMeasure_sub_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g h : ℕ → α → ℝ} {a b c : ℝ} (hf : TendstoInMeasure μ f atTop (fun _ => a))
    (hg : TendstoInMeasure μ g atTop (fun _ => b)) (hh : TendstoInMeasure μ h atTop (fun _ => c)) :
    TendstoInMeasure μ (fun n x => f n x - g n x * h n x) atTop (fun _ => a - b * c) := by
  have hgh := ch10c_tendstoInMeasure_mul hg hh
  have hneg : TendstoInMeasure μ (fun n x => -(g n x * h n x)) atTop (fun _ => -(b * c)) := by
    rw [tendstoInMeasure_iff_norm] at hgh ⊢
    intro ε hε
    refine (hgh ε hε).congr fun n => ?_
    congr 1
    ext x
    simp only [mem_ofPred_eq, Real.norm_eq_abs]
    rw [show -(g n x * h n x) - -(b * c) = -(g n x * h n x - b * c) by ring, abs_neg]
  have := ch10c_tendstoInMeasure_add hf hneg
  simpa only [← sub_eq_add_neg] using this
/-- ECON Theorem 10.9.
Second-moment part of Theorem 10.9: under `Zₙ* →d* ν`, conditional uniform integrability in
probability of `‖Zₙ*‖²` and `E*‖Zₙ*‖² < ∞` with probability tending to one, the bootstrap
variance `var*[Zₙ*]` converges in probability to `var[ξ]`, entry by entry. -/
theorem ch10c_bootCov_tendstoInMeasure {k : ℕ} {P : Measure Ω}
    {κ : ∀ n, Kernel Ω (Ωs n)} [∀ n, IsMarkovKernel (κ n)]
    {Zs : ∀ n, Ω → Ωs n → EuclideanSpace ℝ (Fin k)} (hZs : ∀ n ω, Measurable (Zs n ω))
    {ν : Measure (EuclideanSpace ℝ (Fin k))} [IsProbabilityMeasure ν]
    (hd : TendstoInDistStarBC P κ Zs ν)
    (hUI : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, ∀ᶠ n in atTop,
      P {ω | ε < ∫ ωs, ch10c_sqTail M (Zs n ω ωs) ∂(κ n ω)} ≤ ENNReal.ofReal δ)
    (hint : Tendsto (fun n => P {ω | ¬ Integrable (fun ωs => ‖Zs n ω ωs‖ ^ 2) (κ n ω)})
      atTop (𝓝 0))
    (hν2 : Integrable (fun z => ‖z‖ ^ 2) ν) (i j : Fin k) :
    TendstoInMeasure P (fun n ω => ch10c_bootCov κ Zs n ω i j) atTop
      (fun _ => ch10c_lawCov ν i j) := by
  have hcprod : Continuous fun z : EuclideanSpace ℝ (Fin k) => WithLp.ofLp z i * WithLp.ofLp z j :=
    by fun_prop
  have hleprod : ∀ z : EuclideanSpace ℝ (Fin k),
      1 < |WithLp.ofLp z i * WithLp.ofLp z j| → |WithLp.ofLp z i * WithLp.ofLp z j| ≤ ‖z‖ ^ 2 :=
    fun z _ => by
      rw [abs_mul, sq]
      exact mul_le_mul (ch10c_abs_coord_le z i) (ch10c_abs_coord_le z j) (abs_nonneg _)
        (norm_nonneg _)
  have hprod := @ch10c_tendstoInMeasure_integral_of_condUI Ω _ Ωs _ (EuclideanSpace ℝ (Fin k))
    _ _ _ P κ _ Zs hZs ν _ hd hUI hint hν2 (fun z => WithLp.ofLp z i * WithLp.ofLp z j)
    hcprod hleprod
  have hcoord : ∀ l : Fin k, TendstoInMeasure P
      (fun n ω => ∫ ωs, WithLp.ofLp (Zs n ω ωs) l ∂(κ n ω)) atTop
      (fun _ => ∫ z, WithLp.ofLp z l ∂ν) := by
    intro l
    have hcl : Continuous fun z : EuclideanSpace ℝ (Fin k) => WithLp.ofLp z l := by fun_prop
    have hle : ∀ z : EuclideanSpace ℝ (Fin k),
        1 < |WithLp.ofLp z l| → |WithLp.ofLp z l| ≤ ‖z‖ ^ 2 := fun z h1 => by
      have hz := ch10c_abs_coord_le z l
      have hz1 : 1 ≤ ‖z‖ := by linarith
      nlinarith
    exact @ch10c_tendstoInMeasure_integral_of_condUI Ω _ Ωs _ (EuclideanSpace ℝ (Fin k))
      _ _ _ P κ _ Zs hZs ν _ hd hUI hint hν2 (fun z => WithLp.ofLp z l) hcl hle
  have := ch10c_tendstoInMeasure_sub_mul hprod (hcoord i) (hcoord j)
  exact this

end Variance
/-! ### Theorem 10.9 -/

section Thm109

variable {Ω : Type*} [MeasurableSpace Ω] {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)]

/-- ECON Theorem 10.9.
Consistency of the bootstrap variance estimator. Let `Zₙ*` be the normalized bootstrap
statistic, with bootstrap law `κ n ω`, such that `Zₙ* →d* ξ ∼ ν` (10.16), and let `‖Zₙ*‖²` be
conditionally uniformly integrable in probability (`lim_M limsup_n P(E*[‖Zₙ*‖² 1{‖Zₙ*‖² > M}] > ε)
= 0`), with `E*‖Zₙ*‖² < ∞` on events whose probability tends to one. Then
(1) as `B → ∞` at fixed `n`, for every sample with `E*‖Zₙ*‖² < ∞`, the replication estimator
`V̂^{boot,B}` built from `B` independent bootstrap draws converges in bootstrap probability to
`V̂^boot = var*[Zₙ*]`, entry by entry, and
(2) as `n → ∞`, `V̂^boot = var*[Zₙ*] →p* var[ξ]`, entry by entry.
The hypothesis (10.15) is not needed. The condition `E‖ξ‖² < ∞` is the standing convention that makes
`var[ξ]` meaningful. -/
theorem theorem_10_9 {k : ℕ} {P : Measure Ω}
    {κ : ∀ n, Kernel Ω (Ωs n)} [∀ n, IsMarkovKernel (κ n)]
    {Zs : ∀ n, Ω → Ωs n → EuclideanSpace ℝ (Fin k)} (hZs : ∀ n ω, Measurable (Zs n ω))
    {ν : Measure (EuclideanSpace ℝ (Fin k))} [IsProbabilityMeasure ν]
    (hd : TendstoInDistStarBC P κ Zs ν)
    (hUI : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, ∀ᶠ n in atTop,
      P {ω | ε < ∫ ωs, ch10c_sqTail M (Zs n ω ωs) ∂(κ n ω)} ≤ ENNReal.ofReal δ)
    (hint : Tendsto (fun n => P {ω | ¬ Integrable (fun ωs => ‖Zs n ω ωs‖ ^ 2) (κ n ω)})
      atTop (𝓝 0))
    (hν2 : Integrable (fun z => ‖z‖ ^ 2) ν) :
    (∀ n ω, MemLp (Zs n ω) 2 (κ n ω) → ∀ i j : Fin k, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun B : ℕ => (Measure.pi fun _ : Fin B => κ n ω)
        {x | ε < |ch10c_bootVarB (Zs n ω) B x i j - ch10c_bootCov κ Zs n ω i j|})
        atTop (𝓝 0)) ∧
    (∀ i j : Fin k, TendstoInProbStar P κ (fun n ω _ => ch10c_bootCov κ Zs n ω i j)
      (fun _ => ch10c_lawCov ν i j)) := by
  refine ⟨fun n ω hL2 i j ε hε => ?_, fun i j => ?_⟩
  · have h := ch10c_bootVarB_tendsto (κ n ω) (hZs n ω) hL2 hε i j
    simp only [ch10c_bootCov, Matrix.of_apply]
    exact h
  · exact ch10c_tendstoInProbStar_of_tendstoInMeasure
      (ch10c_bootCov_tendstoInMeasure hZs hd hUI hint hν2 i j)

/-- ECON Theorem 10.9.
The limit law has a finite second moment: if `Zₙ* →d* ν`, `‖Zₙ*‖²` is conditionally uniformly
integrable in probability and `E*‖Zₙ*‖² < ∞` with probability tending to one, then
`∫ ‖z‖² dν < ∞` (Fatou over the truncations `min(‖z‖², N)`). -/
theorem theorem_10_9_integrable_sq {Ω : Type*} [MeasurableSpace Ω] {Ωs : ℕ → Type*}
    [∀ n, MeasurableSpace (Ωs n)] {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : ∀ n, Kernel Ω (Ωs n)} [∀ n, IsMarkovKernel (κ n)]
    {Z : ∀ n, Ω → Ωs n → E} (hZ : ∀ n ω, Measurable (Z n ω))
    {ν : Measure E} [IsFiniteMeasure ν] (hd : TendstoInDistStarBC P κ Z ν)
    (hUI : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, ∀ᶠ n in atTop,
      P {ω | ε < ∫ ωs, ch10c_sqTail M (Z n ω ωs) ∂(κ n ω)} ≤ ENNReal.ofReal δ)
    (hint : Tendsto (fun n => P {ω | ¬ Integrable (fun ωs => ‖Z n ω ωs‖ ^ 2) (κ n ω)}) atTop
      (𝓝 0)) :
    Integrable (fun z => ‖z‖ ^ 2) ν := by
  obtain ⟨M0, hM0⟩ := hUI 1 one_pos (1 / 4) (by norm_num)
  set C : ℝ := max M0 0 + 2 with hC
  let f : ℕ → E →ᵇ ℝ := fun N => BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z => min (‖z‖ ^ 2) (N : ℝ)) ((continuous_norm.pow 2).min continuous_const) (N : ℝ)
    (fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) (Nat.cast_nonneg _))]
      exact min_le_right _ _)
  have hf : ∀ N z, f N z = min (‖z‖ ^ 2) (N : ℝ) := fun N z => rfl
  have hq : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 4) := ENNReal.ofReal_pos.mpr (by norm_num)
  have hbound : ∀ N : ℕ, ∫ z, f N z ∂ν ≤ C := by
    intro N
    have h1 := ENNReal.tendsto_nhds_zero.mp
      (tendstoInMeasure_iff_dist.mp (hd (f N)) 1 one_pos) _ hq
    have h2 := ENNReal.tendsto_nhds_zero.mp hint _ hq
    obtain ⟨n, hA, hB, hD⟩ := (hM0.and (h1.and h2)).exists
    set A := {ω | (1 : ℝ) < ∫ ωs, ch10c_sqTail M0 (Z n ω ωs) ∂(κ n ω)} with hAdef
    set B := {ω | (1 : ℝ) ≤ dist (∫ ωs, f N (Z n ω ωs) ∂(κ n ω)) (∫ z, f N z ∂ν)}
      with hBdef
    set D := {ω | ¬ Integrable (fun ωs => ‖Z n ω ωs‖ ^ 2) (κ n ω)} with hDdef
    have hlt : P (A ∪ B ∪ D) < P univ := by
      rw [measure_univ]
      calc P (A ∪ B ∪ D) ≤ P A + P B + P D :=
            (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
        _ ≤ ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) :=
            add_le_add (add_le_add hA hB) hD
        _ < 1 := by
            rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
              ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_one]
            exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    obtain ⟨ω, hω⟩ : ∃ ω, ω ∉ A ∪ B ∪ D := by
      by_contra hcon
      push Not at hcon
      rw [eq_univ_of_forall hcon] at hlt
      exact lt_irrefl _ hlt
    simp only [hAdef, hBdef, hDdef, mem_union, mem_ofPred_eq, not_or, not_lt, not_le,
      not_not] at hω
    obtain ⟨⟨hωA, hωB⟩, hωD⟩ := hω
    have hsqint : Integrable (fun ωs => ch10c_sqTail M0 (Z n ω ωs)) (κ n ω) :=
      hωD.mono' ((ch10c_measurable_sqTail M0).comp (hZ n ω)).aestronglyMeasurable
        (ae_of_all _ fun ωs => by
          rw [Real.norm_eq_abs, abs_of_nonneg (ch10c_sqTail_nonneg _ _)]
          exact ch10c_sqTail_le _ _)
    have hpt : ∀ z : E, f N z ≤ max M0 0 + ch10c_sqTail M0 z := by
      intro z
      rw [hf]
      by_cases hz : M0 < ‖z‖ ^ 2
      · have : ch10c_sqTail M0 z = ‖z‖ ^ 2 := by
          unfold ch10c_sqTail
          rw [indicator_of_mem (show z ∈ {z : E | M0 < ‖z‖ ^ 2} from hz)]
        rw [this]
        linarith [min_le_left (‖z‖ ^ 2) (N : ℝ), le_max_right M0 0]
      · push Not at hz
        linarith [min_le_left (‖z‖ ^ 2) (N : ℝ), le_max_left M0 0, ch10c_sqTail_nonneg M0 z]
    have hE : ∫ ωs, f N (Z n ω ωs) ∂(κ n ω) ≤ max M0 0 + 1 := by
      calc ∫ ωs, f N (Z n ω ωs) ∂(κ n ω)
          ≤ ∫ ωs, (max M0 0 + ch10c_sqTail M0 (Z n ω ωs)) ∂(κ n ω) :=
            integral_mono (ch10c_integrable_bcf_comp (f N) (hZ n ω))
              ((integrable_const _).add hsqint) fun ωs => hpt _
        _ = max M0 0 + ∫ ωs, ch10c_sqTail M0 (Z n ω ωs) ∂(κ n ω) := by
            rw [integral_add (integrable_const _) hsqint, integral_const, probReal_univ,
              one_smul]
        _ ≤ max M0 0 + 1 := by linarith
    rw [Real.dist_eq] at hωB
    have := (abs_sub_lt_iff.mp hωB).2
    linarith
  refine ⟨(continuous_norm.pow 2).aestronglyMeasurable, ?_⟩
  have hlim : ∀ z : E, Tendsto (fun N : ℕ => ENNReal.ofReal (f N z)) atTop
      (𝓝 ‖‖z‖ ^ 2‖ₑ) := by
    intro z
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈‖z‖ ^ 2⌉₊] with N hN
    rw [hf, min_eq_left ((Nat.le_ceil _).trans (Nat.cast_le.mpr hN)),
      Real.enorm_eq_ofReal (sq_nonneg _)]
  have hfatou := lintegral_liminf_le' (μ := ν) (u := atTop)
    (f := fun N z => ENNReal.ofReal (f N z))
    (fun N => (ENNReal.measurable_ofReal.comp (f N).continuous.measurable).aemeasurable)
  have hbd : ∀ N : ℕ, ∫⁻ z, ENNReal.ofReal (f N z) ∂ν ≤ ENNReal.ofReal C := by
    intro N
    rw [← ofReal_integral_eq_lintegral_ofReal ((f N).integrable ν)
      (ae_of_all _ fun z => by
        show (0 : ℝ) ≤ f N z
        rw [hf]
        exact le_min (sq_nonneg _) (Nat.cast_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (hbound N)
  show ∫⁻ z, ‖‖z‖ ^ 2‖ₑ ∂ν < ⊤
  calc ∫⁻ z, ‖‖z‖ ^ 2‖ₑ ∂ν
      = ∫⁻ z, liminf (fun N : ℕ => ENNReal.ofReal (f N z)) atTop ∂ν := by
        refine lintegral_congr fun z => ?_
        exact ((hlim z).liminf_eq).symm
    _ ≤ liminf (fun N : ℕ => ∫⁻ z, ENNReal.ofReal (f N z) ∂ν) atTop := hfatou
    _ ≤ ENNReal.ofReal C := liminf_le_of_frequently_le' (Frequently.of_forall hbd)
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- ECON Theorem 10.9.
Theorem 10.9 without the hypothesis `E‖ξ‖² < ∞`: for a probability measure `P`, the finite
second moment of the limit law follows from conditional uniform integrability in probability
(`theorem_10_9_integrable_sq`), as the remark's proof says. -/
theorem theorem_10_9_noMoment {Ω : Type*} [MeasurableSpace Ω] {Ωs : ℕ → Type*}
    [∀ n, MeasurableSpace (Ωs n)] {k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : ∀ n, Kernel Ω (Ωs n)} [∀ n, IsMarkovKernel (κ n)]
    {Zs : ∀ n, Ω → Ωs n → EuclideanSpace ℝ (Fin k)} (hZs : ∀ n ω, Measurable (Zs n ω))
    {ν : Measure (EuclideanSpace ℝ (Fin k))} [IsProbabilityMeasure ν]
    (hd : TendstoInDistStarBC P κ Zs ν)
    (hUI : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, ∀ᶠ n in atTop,
      P {ω | ε < ∫ ωs, ch10c_sqTail M (Zs n ω ωs) ∂(κ n ω)} ≤ ENNReal.ofReal δ)
    (hint : Tendsto (fun n => P {ω | ¬ Integrable (fun ωs => ‖Zs n ω ωs‖ ^ 2) (κ n ω)})
      atTop (𝓝 0)) :
    (∀ n ω, MemLp (Zs n ω) 2 (κ n ω) → ∀ i j : Fin k, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun B : ℕ => (Measure.pi fun _ : Fin B => κ n ω)
        {x | ε < |ch10c_bootVarB (Zs n ω) B x i j - ch10c_bootCov κ Zs n ω i j|})
        atTop (𝓝 0)) ∧
    (∀ i j : Fin k, TendstoInProbStar P κ (fun n ω _ => ch10c_bootCov κ Zs n ω i j)
      (fun _ => ch10c_lawCov ν i j)) :=
  theorem_10_9 hZs hd hUI hint (theorem_10_9_integrable_sq hZs hd hUI hint)

end Thm109

/-! ### Chebyshev bounds for bounded replications and the trimmed estimator -/

section Trimmed

/-- ECON Theorem 10.11.
Chebyshev bound for the mean of `B` i.i.d. draws of a bounded function: if `|f| ≤ K`, then
`μ^{⊗B}(|B⁻¹ ∑_b f(x_b) − E f| ≥ c) ≤ K² / (B c²)`. -/
theorem ch10c_pi_mean_cheb {S : Type*} [MeasurableSpace S] (μ : Measure S)
    [IsProbabilityMeasure μ] {f : S → ℝ} (hf : Measurable f) {K : ℝ} (hK : ∀ s, |f s| ≤ K)
    {B : ℕ} (hB : 0 < B) {c : ℝ} (hc : 0 < c) :
    (Measure.pi fun _ : Fin B => μ) {x | c ≤ |(B : ℝ)⁻¹ * ∑ b, f (x b) - ∫ s, f s ∂μ|}
      ≤ ENNReal.ofReal (K ^ 2 / (B * c ^ 2)) := by
  set Q := Measure.pi fun _ : Fin B => μ with hQ
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB
  have hB0 : (B : ℝ) ≠ 0 := hBpos.ne'
  have hmp : ∀ b : Fin B, MeasurePreserving (fun x : Fin B → S => x b) Q μ := fun b =>
    measurePreserving_eval (fun _ : Fin B => μ) b
  have hXmeas : ∀ b : Fin B, Measurable fun x : Fin B → S => f (x b) := fun b =>
    hf.comp (measurable_pi_apply b)
  have hXL2 : ∀ b : Fin B, MemLp (fun x : Fin B → S => f (x b)) 2 Q := fun b =>
    MemLp.of_bound (hXmeas b).aestronglyMeasurable K
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hK _)
  have hind : iIndepFun (fun (b : Fin B) (x : Fin B → S) => f (x b)) Q :=
    iIndepFun_pi (μ := fun _ : Fin B => μ) (X := fun _ => f) (fun _ => hf.aemeasurable)
  set A : (Fin B → S) → ℝ := fun x => (B : ℝ)⁻¹ * ∑ b, f (x b) with hA
  have hAmeas : Measurable A := by
    rw [hA]
    exact (Finset.measurable_sum _ fun b _ => hXmeas b).const_mul _
  have hAbd : ∀ x, |A x| ≤ K := by
    intro x
    rw [hA]
    simp only
    rw [abs_mul, abs_of_pos (inv_pos.mpr hBpos)]
    have h1 : |∑ b, f (x b)| ≤ ∑ b : Fin B, K :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => hK _)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    calc (B : ℝ)⁻¹ * |∑ b, f (x b)| ≤ (B : ℝ)⁻¹ * (B * K) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hBpos.le)
      _ = K := by field_simp
  have hAL2 : MemLp A 2 Q := MemLp.of_bound hAmeas.aestronglyMeasurable K
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hAbd x)
  have hcomp : ∀ b : Fin B, ∫ x, f (x b) ∂Q = ∫ s, f s ∂μ := fun b => by
    rw [← (hmp b).map_eq, integral_map (hmp b).measurable.aemeasurable
      hf.aestronglyMeasurable]
  have hEA : ∫ x, A x ∂Q = ∫ s, f s ∂μ := by
    rw [hA]
    simp only
    rw [integral_const_mul, integral_finsetSum _ fun b _ => (hXL2 b).integrable one_le_two]
    simp only [hcomp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hVarf : Var[f; μ] ≤ K ^ 2 := by
    have := variance_le_sq_of_bounded (μ := μ) (a := -K) (b := K)
      (Eventually.of_forall fun s => abs_le.mp (hK s)) hf.aemeasurable
    calc Var[f; μ] ≤ ((K - -K) / 2) ^ 2 := this
      _ = K ^ 2 := by ring
  have hVarX : ∀ b : Fin B, Var[fun x : Fin B → S => f (x b); Q] = Var[f; μ] := fun b => by
    rw [← (hmp b).map_eq, variance_map hf.aemeasurable (hmp b).measurable.aemeasurable]
    rfl
  have hVarA : Var[A; Q] ≤ K ^ 2 / B := by
    have hsum : Var[fun x : Fin B → S => ∑ b, f (x b); Q] = B * Var[f; μ] := by
      have := IndepFun.variance_sum (μ := Q) (X := fun (b : Fin B) (x : Fin B → S) => f (x b))
        (s := Finset.univ) (fun b _ => hXL2 b)
        (fun b _ c _ hbc => hind.indepFun hbc)
      have hfun : (∑ b : Fin B, fun x : Fin B → S => f (x b))
          = fun x : Fin B → S => ∑ b, f (x b) := by
        funext x; simp
      rw [hfun] at this
      rw [this]
      simp only [hVarX, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcm := variance_const_mul ((B : ℝ)⁻¹) (fun x : Fin B → S => ∑ b, f (x b)) Q
    rw [hA]
    rw [hcm, hsum]
    have hVnn : 0 ≤ Var[f; μ] := variance_nonneg _ _
    calc ((B : ℝ)⁻¹) ^ 2 * (B * Var[f; μ]) = Var[f; μ] / B := by field_simp
      _ ≤ K ^ 2 / B := div_le_div_of_nonneg_right hVarf hBpos.le
  have hcheb := meas_ge_le_variance_div_sq hAL2 hc
  rw [hEA] at hcheb
  refine hcheb.trans (ENNReal.ofReal_le_ofReal ?_)
  calc Var[A; Q] / c ^ 2 ≤ K ^ 2 / B / c ^ 2 :=
        div_le_div_of_nonneg_right hVarA (by positivity)
    _ = K ^ 2 / (B * c ^ 2) := by rw [div_div]

end Trimmed

/-! ### Theorem 10.11 -/

section Thm1011

/-- ECON Theorem 10.11.
The mean of `B` reals bounded by `K` is bounded by `K`. -/
theorem ch10c_abs_mean_le {B : ℕ} (hB : 0 < B) {w : Fin B → ℝ} {K : ℝ} (hw : ∀ b, |w b| ≤ K) :
    |(B : ℝ)⁻¹ * ∑ b, w b| ≤ K := by
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB
  rw [abs_mul, abs_of_pos (inv_pos.mpr hBpos)]
  have h1 : |∑ b, w b| ≤ ∑ _b : Fin B, K :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => hw b)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  calc (B : ℝ)⁻¹ * |∑ b, w b| ≤ (B : ℝ)⁻¹ * (B * K) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hBpos.le)
    _ = K := by field_simp

/-- ECON Theorem 10.11.
The replication variance estimator in terms of replication means:
`V̂^{boot,B}_{ij} = B/(B − 1) · (B⁻¹∑ Zᵢ(x_b)Zⱼ(x_b) − (B⁻¹∑ Zᵢ(x_b))(B⁻¹∑ Zⱼ(x_b)))`. -/
theorem ch10c_bootVarB_eq {S : Type*} {k : ℕ} (Z : S → EuclideanSpace ℝ (Fin k)) {B : ℕ}
    (hB : 2 ≤ B) (x : Fin B → S) (i j : Fin k) :
    ch10c_bootVarB Z B x i j = (B : ℝ) / ((B : ℝ) - 1) *
      ((B : ℝ)⁻¹ * ∑ b, WithLp.ofLp (Z (x b)) i * WithLp.ofLp (Z (x b)) j -
        ((B : ℝ)⁻¹ * ∑ b, WithLp.ofLp (Z (x b)) i) * ((B : ℝ)⁻¹ * ∑ b, WithLp.ofLp (Z (x b)) j)) := by
  have hBr : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hB0 : (B : ℝ) ≠ 0 := by positivity
  have hB1 : (B : ℝ) - 1 ≠ 0 := by linarith
  simp only [ch10c_bootVarB, Matrix.of_apply]
  rw [ch10c_sum_centered_mul hB0 (fun b => WithLp.ofLp (Z (x b)) i)
    (fun b => WithLp.ofLp (Z (x b)) j)]
  field_simp

/-- ECON Theorem 10.11.
Chebyshev bound for the replication variance estimator of a bounded statistic: if `‖Z‖ ≤ τ`
and `B ≥ 2`, then `μ^{⊗B}(|V̂^{boot,B}_{ij} − var_μ[Z]_{ij}| ≥ ε) ≤ 256 τ⁴ / (B ε²)`. -/
theorem ch10c_bootVarB_cheb {S : Type*} [MeasurableSpace S] (μ : Measure S)
    [IsProbabilityMeasure μ] {k : ℕ} {Z : S → EuclideanSpace ℝ (Fin k)} (hZ : Measurable Z)
    {τ : ℝ} (hτ : 0 < τ) (hZτ : ∀ s, ‖Z s‖ ≤ τ) {B : ℕ} (hB : 2 ≤ B) {ε : ℝ} (hε : 0 < ε)
    (i j : Fin k) :
    (Measure.pi fun _ : Fin B => μ)
      {x | ε ≤ |ch10c_bootVarB Z B x i j -
        (∫ s, WithLp.ofLp (Z s) i * WithLp.ofLp (Z s) j ∂μ -
          (∫ s, WithLp.ofLp (Z s) i ∂μ) * ∫ s, WithLp.ofLp (Z s) j ∂μ)|}
      ≤ ENNReal.ofReal (256 * τ ^ 4 / (B * ε ^ 2)) := by
  have hBr : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hBpos : (0 : ℝ) < B := by linarith
  have hB0 : 0 < B := by omega
  have hB1pos : (0 : ℝ) < (B : ℝ) - 1 := by linarith
  have hfi : ∀ s, |WithLp.ofLp (Z s) i| ≤ τ := fun s => (ch10c_abs_coord_le _ _).trans (hZτ s)
  have hfj : ∀ s, |WithLp.ofLp (Z s) j| ≤ τ := fun s => (ch10c_abs_coord_le _ _).trans (hZτ s)
  have hfij : ∀ s, |WithLp.ofLp (Z s) i * WithLp.ofLp (Z s) j| ≤ τ ^ 2 := fun s => by
    rw [abs_mul, sq]
    exact mul_le_mul (hfi s) (hfj s) (abs_nonneg _) hτ.le
  have hmi : Measurable fun s => WithLp.ofLp (Z s) i := by fun_prop
  have hmj : Measurable fun s => WithLp.ofLp (Z s) j := by fun_prop
  have hint_le : ∀ {f : S → ℝ} {K : ℝ}, (∀ s, |f s| ≤ K) → |∫ s, f s ∂μ| ≤ K := by
    intro f K hf
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := K)
      (Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; exact hf s)
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at this
  by_cases hbig : 1 ≤ 256 * τ ^ 4 / (B * ε ^ 2)
  · exact prob_le_one.trans (ENNReal.one_le_ofReal.mpr hbig)
  push Not at hbig
  have hsmall : 16 * τ ^ 2 < B * ε := by
    rw [div_lt_one (by positivity)] at hbig
    have h2 : (16 * τ ^ 2) ^ 2 < (B * ε) ^ 2 := by nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h2
  have hτ4 : (0 : ℝ) < 4 * τ := by positivity
  set E1 : Set (Fin B → S) := {x | ε / 4 ≤ |(B : ℝ)⁻¹ *
    ∑ b, (fun s => WithLp.ofLp (Z s) i * WithLp.ofLp (Z s) j) (x b) -
      ∫ s, (fun s => WithLp.ofLp (Z s) i * WithLp.ofLp (Z s) j) s ∂μ|} with hE1
  set E2 : Set (Fin B → S) := {x | ε / (4 * τ) ≤ |(B : ℝ)⁻¹ *
    ∑ b, (fun s => WithLp.ofLp (Z s) i) (x b) - ∫ s, (fun s => WithLp.ofLp (Z s) i) s ∂μ|}
    with hE2
  set E3 : Set (Fin B → S) := {x | ε / (4 * τ) ≤ |(B : ℝ)⁻¹ *
    ∑ b, (fun s => WithLp.ofLp (Z s) j) (x b) - ∫ s, (fun s => WithLp.ofLp (Z s) j) s ∂μ|}
    with hE3
  have hsub : {x : Fin B → S | ε ≤ |ch10c_bootVarB Z B x i j -
      (∫ s, WithLp.ofLp (Z s) i * WithLp.ofLp (Z s) j ∂μ -
        (∫ s, WithLp.ofLp (Z s) i ∂μ) * ∫ s, WithLp.ofLp (Z s) j ∂μ)|} ⊆ E1 ∪ E2 ∪ E3 := by
    intro x hx
    simp only [hE1, hE2, hE3, mem_ofPred_eq, mem_union] at hx ⊢
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨h1, h2⟩, h3⟩ := hcon
    rw [ch10c_bootVarB_eq Z hB x i j] at hx
    have hA : |(B : ℝ)⁻¹ * ∑ b, WithLp.ofLp (Z (x b)) i * WithLp.ofLp (Z (x b)) j| ≤ τ ^ 2 :=
      ch10c_abs_mean_le hB0 fun b => hfij (x b)
    have ha : |(B : ℝ)⁻¹ * ∑ b, WithLp.ofLp (Z (x b)) i| ≤ τ :=
      ch10c_abs_mean_le hB0 fun b => hfi (x b)
    have hb : |(B : ℝ)⁻¹ * ∑ b, WithLp.ofLp (Z (x b)) j| ≤ τ :=
      ch10c_abs_mean_le hB0 fun b => hfj (x b)
    have hβ : |∫ s, WithLp.ofLp (Z s) i ∂μ| ≤ τ := hint_le hfi
    generalize (B : ℝ)⁻¹ * ∑ b, WithLp.ofLp (Z (x b)) i * WithLp.ofLp (Z (x b)) j = A
      at hx h1 hA
    generalize (B : ℝ)⁻¹ * ∑ b, WithLp.ofLp (Z (x b)) i = a at hx h2 ha
    generalize (B : ℝ)⁻¹ * ∑ b, WithLp.ofLp (Z (x b)) j = b' at hx h3 hb
    generalize ∫ s, WithLp.ofLp (Z s) i * WithLp.ofLp (Z s) j ∂μ = α at hx h1
    generalize ∫ s, WithLp.ofLp (Z s) i ∂μ = β at hx h2 hβ
    generalize ∫ s, WithLp.ofLp (Z s) j ∂μ = γ at hx h3
    have hD : (B : ℝ) / ((B : ℝ) - 1) * (A - a * b') - (α - β * γ) =
        (A - a * b') / ((B : ℝ) - 1) + (A - α) - ((a - β) * b' + β * (b' - γ)) := by
      field_simp
      ring
    rw [hD] at hx
    have hAab : |A - a * b'| ≤ 2 * τ ^ 2 := by
      have hab : |a * b'| ≤ τ ^ 2 := by
        rw [abs_mul, sq]
        exact mul_le_mul ha hb (abs_nonneg _) hτ.le
      have := abs_sub (A) (a * b')
      linarith
    have t1 : |(A - a * b') / ((B : ℝ) - 1)| < ε / 4 := by
      rw [abs_div, abs_of_pos hB1pos, div_lt_iff₀ hB1pos]
      have : 2 * ε ≤ B * ε := by nlinarith
      nlinarith
    have t2 : τ * |a - β| < ε / 4 := by
      have := mul_lt_mul_of_pos_left h2 hτ
      have he : τ * (ε / (4 * τ)) = ε / 4 := by field_simp
      linarith
    have t3 : τ * |b' - γ| < ε / 4 := by
      have := mul_lt_mul_of_pos_left h3 hτ
      have he : τ * (ε / (4 * τ)) = ε / 4 := by field_simp
      linarith
    have t4 : |(a - β) * b' + β * (b' - γ)| < ε / 2 := by
      have e1 : |(a - β) * b'| ≤ τ * |a - β| := by
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
      have e2 : |β * (b' - γ)| ≤ τ * |b' - γ| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right hβ (abs_nonneg _)
      have := abs_add_le ((a - β) * b') (β * (b' - γ))
      linarith
    have := abs_sub ((A - a * b') / ((B : ℝ) - 1) + (A - α)) ((a - β) * b' + β * (b' - γ))
    have := abs_add_le ((A - a * b') / ((B : ℝ) - 1)) (A - α)
    linarith
  have hc1 := ch10c_pi_mean_cheb μ (hmi.mul hmj) hfij hB0 (c := ε / 4) (by positivity)
  have hc2 := ch10c_pi_mean_cheb μ hmi hfi hB0 (c := ε / (4 * τ)) (by positivity)
  have hc3 := ch10c_pi_mean_cheb μ hmj hfj hB0 (c := ε / (4 * τ)) (by positivity)
  have hq1 : (τ ^ 2) ^ 2 / (B * (ε / 4) ^ 2) = 16 * τ ^ 4 / (B * ε ^ 2) := by
    field_simp
    ring
  have hq2 : τ ^ 2 / (B * (ε / (4 * τ)) ^ 2) = 16 * τ ^ 4 / (B * ε ^ 2) := by
    field_simp
    ring
  rw [hq1] at hc1
  rw [hq2] at hc2 hc3
  have hnn : 0 ≤ 16 * τ ^ 4 / (B * ε ^ 2) := by positivity
  calc _ ≤ (Measure.pi fun _ : Fin B => μ) (E1 ∪ E2 ∪ E3) := measure_mono hsub
    _ ≤ (Measure.pi fun _ : Fin B => μ) E1 + (Measure.pi fun _ : Fin B => μ) E2 +
        (Measure.pi fun _ : Fin B => μ) E3 :=
      (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
    _ ≤ ENNReal.ofReal (16 * τ ^ 4 / (B * ε ^ 2)) + ENNReal.ofReal (16 * τ ^ 4 / (B * ε ^ 2)) +
        ENNReal.ofReal (16 * τ ^ 4 / (B * ε ^ 2)) :=
      add_le_add (add_le_add hc1 hc2) hc3
    _ = ENNReal.ofReal (48 * τ ^ 4 / (B * ε ^ 2)) := by
      rw [← ENNReal.ofReal_add hnn hnn, ← ENNReal.ofReal_add (by positivity) hnn]
      congr 1
      ring
    _ ≤ ENNReal.ofReal (256 * τ ^ 4 / (B * ε ^ 2)) := by
      refine ENNReal.ofReal_le_ofReal ?_
      gcongr
      norm_num

/-- ECON Theorem 10.11.
The trimmed statistic `Z** = Z 1{‖Z‖ ≤ τ}` (Definition 10.14). -/
def ch10c_trim {k : ℕ} (τ : ℝ) (z : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k) :=
  if ‖z‖ ≤ τ then z else 0

/-- ECON Theorem 10.11.
The trimmed statistic is bounded by the trimming level. -/
theorem ch10c_norm_trim_le {k : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) (z : EuclideanSpace ℝ (Fin k)) :
    ‖ch10c_trim τ z‖ ≤ τ := by
  unfold ch10c_trim
  split_ifs with h
  · exact h
  · simpa using hτ

/-- ECON Theorem 10.11.
Trimming preserves measurability. -/
theorem ch10c_measurable_trim {k : ℕ} (τ : ℝ) :
    Measurable (ch10c_trim (k := k) τ) := by
  unfold ch10c_trim
  exact Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_id
    measurable_const

/-- ECON Theorem 10.11.
Trimmed replication variance at fixed `n`. Let `Zₙ*` have bootstrap law `κ n ω` and let
`Zₙ** = Zₙ* 1{‖Zₙ*‖ ≤ τ}` with `τ > 0`. For every sample `ω`, every entry `(i, j)` and every
`ε > 0`:
(1) for `B ≥ 2`, `P*(|V̂^{boot,B,τ}_{ij} − var*[Zₙ**]_{ij}| ≥ ε) ≤ 256 τ⁴ / (B ε²)`, that is
`V̂^{boot,B,τ} − var*[Zₙ**] = O_{p*}(τ² B^{-1/2})` uniformly in the sample, and
(2) `V̂^{boot,B,τ} →p* var*[Zₙ**]` as `B → ∞`. -/
theorem theorem_10_11 {Ω : Type*} [MeasurableSpace Ω] {Ωs : ℕ → Type*}
    [∀ n, MeasurableSpace (Ωs n)] {k : ℕ} {κ : ∀ n, Kernel Ω (Ωs n)} [∀ n, IsMarkovKernel (κ n)]
    {Zs : ∀ n, Ω → Ωs n → EuclideanSpace ℝ (Fin k)} (hZs : ∀ n ω, Measurable (Zs n ω))
    {τ : ℝ} (hτ : 0 < τ) (n : ℕ) (ω : Ω) (i j : Fin k) {ε : ℝ} (hε : 0 < ε) :
    (∀ B : ℕ, 2 ≤ B → (Measure.pi fun _ : Fin B => κ n ω)
      {x | ε ≤ |ch10c_bootVarB (fun ωs => ch10c_trim τ (Zs n ω ωs)) B x i j -
        ch10c_bootCov κ (fun n ω ωs => ch10c_trim τ (Zs n ω ωs)) n ω i j|}
        ≤ ENNReal.ofReal (256 * τ ^ 4 / (B * ε ^ 2))) ∧
    Tendsto (fun B : ℕ => (Measure.pi fun _ : Fin B => κ n ω)
      {x | ε < |ch10c_bootVarB (fun ωs => ch10c_trim τ (Zs n ω ωs)) B x i j -
        ch10c_bootCov κ (fun n ω ωs => ch10c_trim τ (Zs n ω ωs)) n ω i j|}) atTop (𝓝 0) := by
  have hmeas : Measurable fun ωs => ch10c_trim τ (Zs n ω ωs) :=
    (ch10c_measurable_trim τ).comp (hZs n ω)
  have hbd : ∀ B : ℕ, 2 ≤ B → (Measure.pi fun _ : Fin B => κ n ω)
      {x | ε ≤ |ch10c_bootVarB (fun ωs => ch10c_trim τ (Zs n ω ωs)) B x i j -
        ch10c_bootCov κ (fun n ω ωs => ch10c_trim τ (Zs n ω ωs)) n ω i j|}
        ≤ ENNReal.ofReal (256 * τ ^ 4 / (B * ε ^ 2)) := by
    intro B hB
    have h := ch10c_bootVarB_cheb (κ n ω) hmeas hτ (fun ωs => ch10c_norm_trim_le hτ.le _) hB hε i j
    simp only [ch10c_bootCov, Matrix.of_apply]
    exact h
  refine ⟨hbd, ?_⟩
  have hlim : Tendsto (fun B : ℕ => ENNReal.ofReal (256 * τ ^ 4 / (B * ε ^ 2))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have := tendsto_const_div_atTop_nhds_zero_nat (256 * τ ^ 4 / ε ^ 2)
    refine this.congr fun B => ?_
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop 2] with B hB
  refine le_trans (measure_mono ?_) (hbd B hB)
  intro x hx
  simp only [mem_ofPred_eq] at hx ⊢
  exact hx.le

end Thm1011

/-! ### Theorem 10.8: the bootstrap plug-in covariance -/

section Plugin

variable {Ω : Type*} [MeasurableSpace Ω] {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)]

/-- ECON Theorem 10.8.
Bootstrap convergence in probability of a pair. -/
theorem ch10c_tendstoInProbStar_pair {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {P : Measure Ω} {κ : ∀ n, Kernel Ω (Ωs n)} [∀ n, IsFiniteKernel (κ n)]
    {Z : ∀ n, Ω → Ωs n → E} {W : ∀ n, Ω → Ωs n → F} {c : E} {d : F}
    (hZ : TendstoInProbStar P κ Z (fun _ => c)) (hW : TendstoInProbStar P κ W (fun _ => d)) :
    TendstoInProbStar P κ (fun n ω ωs => (Z n ω ωs, W n ω ωs)) (fun _ => (c, d)) := by
  intro ε hε
  refine ch10_tendstoInMeasure_zero_of_le
    (ch10_tendstoInMeasure_zero_add (hZ ε hε) (hW ε hε)
      (fun _ _ => measureReal_nonneg) (fun _ _ => measureReal_nonneg))
    (fun _ _ => measureReal_nonneg) fun n ω => ?_
  refine (measureReal_mono (s₂ := {ωs | ε < dist (Z n ω ωs) c} ∪
    {ωs | ε < dist (W n ω ωs) d}) (fun ωs hωs => ?_)).trans (measureReal_union_le _ _)
  simp only [mem_ofPred_eq, mem_union, Prod.dist_eq] at hωs ⊢
  by_contra hcon
  push Not at hcon
  exact absurd hωs (not_lt.mpr (max_le hcon.1 hcon.2))

/-- ECON Theorem 10.8.
Products of real bootstrap statistics: `Z →p* a` and `W →p* b` give `Z W →p* a b`. -/
theorem ch10c_tendstoInProbStar_mul {P : Measure Ω} {κ : ∀ n, Kernel Ω (Ωs n)}
    [∀ n, IsFiniteKernel (κ n)] {Z W : ∀ n, Ω → Ωs n → ℝ} {a b : ℝ}
    (hZ : TendstoInProbStar P κ Z (fun _ => a)) (hW : TendstoInProbStar P κ W (fun _ => b)) :
    TendstoInProbStar P κ (fun n ω ωs => Z n ω ωs * W n ω ωs) (fun _ => a * b) := by
  intro ε hε
  set K : ℝ := |a| + |b| + 1 with hK
  have hKpos : 0 < K := by positivity
  set η : ℝ := min 1 (ε / (2 * K)) with hη
  have hηpos : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηK : η * K ≤ ε / 2 := by
    have : η ≤ ε / (2 * K) := min_le_right _ _
    calc η * K ≤ ε / (2 * K) * K := mul_le_mul_of_nonneg_right this hKpos.le
      _ = ε / 2 := by field_simp
  refine ch10_tendstoInMeasure_zero_of_le
    (ch10_tendstoInMeasure_zero_add (hZ η hηpos) (hW η hηpos)
      (fun _ _ => measureReal_nonneg) (fun _ _ => measureReal_nonneg))
    (fun _ _ => measureReal_nonneg) fun n ω => ?_
  refine (measureReal_mono (s₂ := {ωs | η < dist (Z n ω ωs) a} ∪
    {ωs | η < dist (W n ω ωs) b}) (fun ωs hωs => ?_)).trans (measureReal_union_le _ _)
  simp only [mem_ofPred_eq, mem_union, Real.dist_eq] at hωs ⊢
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have heq : Z n ω ωs * W n ω ωs - a * b =
      (Z n ω ωs - a) * W n ω ωs + a * (W n ω ωs - b) := by ring
  rw [heq] at hωs
  have hgb : |W n ω ωs| ≤ |b| + 1 := by
    have := abs_sub_abs_le_abs_sub (W n ω ωs) b
    linarith
  have hA : |(Z n ω ωs - a) * W n ω ωs| ≤ η * (|b| + 1) := by
    rw [abs_mul]
    exact mul_le_mul h1 hgb (abs_nonneg _) hηpos.le
  have hB : |a * (W n ω ωs - b)| ≤ |a| * η := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  have htri := abs_add_le ((Z n ω ωs - a) * W n ω ωs) (a * (W n ω ωs - b))
  have : η * (|b| + 1) + |a| * η = η * K := by rw [hK]; ring
  linarith
/-- ECON Theorem 10.8.
A constant bootstrap statistic converges in bootstrap probability to itself. -/
theorem ch10c_tendstoInProbStar_const {E : Type*} [PseudoMetricSpace E] {P : Measure Ω}
    {κ : ∀ n, Kernel Ω (Ωs n)} (c : E) :
    TendstoInProbStar P κ (fun _ _ _ => c) (fun _ => c) := by
  intro ε hε
  have h0 : ¬ ε < 0 := not_lt.mpr hε.le
  simp only [dist_self, h0, ofPred_false, measureReal_empty]
  rw [tendstoInMeasure_iff_dist]
  intro δ hδ
  have h1 : ¬ δ ≤ 0 := not_le.mpr hδ
  simp [h1]

/-- ECON Theorem 10.8.
Finite sums of real bootstrap statistics converging in bootstrap probability. -/
theorem ch10c_tendstoInProbStar_sum {ι : Type*} {P : Measure Ω} {κ : ∀ n, Kernel Ω (Ωs n)}
    [∀ n, IsFiniteKernel (κ n)] (s : Finset ι) {Z : ι → ∀ n, Ω → Ωs n → ℝ} {c : ι → ℝ}
    (h : ∀ i ∈ s, TendstoInProbStar P κ (Z i) (fun _ => c i)) :
    TendstoInProbStar P κ (fun n ω ωs => ∑ i ∈ s, Z i n ω ωs) (fun _ => ∑ i ∈ s, c i) := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty =>
    intro _
    simpa using ch10c_tendstoInProbStar_const (P := P) (κ := κ) (0 : ℝ)
  | @insert a s ha ih =>
    intro h
    simp only [Finset.sum_insert ha]
    exact ch10_tendstoInProbStar_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- ECON Theorem 10.8.
The bootstrap plug-in covariance `V̂* = n⁻¹ ∑ᵢ (Wᵢ* − μ̂*)(Wᵢ* − μ̂*)′` of the resample
`Wᵢ* = W_{ι i}` (Definition 10.12). -/
def ch10c_bootCovPlugin {m : ℕ} (W : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (n : ℕ) (ω : Ω)
    (ι : Fin n → Fin n) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun a b => (n : ℝ)⁻¹ * ∑ i : Fin n,
    (WithLp.ofLp (W (ι i) ω) a - WithLp.ofLp (ch10c_bootMean W n ω ι) a) *
      (WithLp.ofLp (W (ι i) ω) b - WithLp.ofLp (ch10c_bootMean W n ω ι) b)

/-- ECON Theorem 10.8.
The bootstrap plug-in variance `V̂*_θ = Ĝ*′ V̂* Ĝ*` with `Ĝ* = G(μ̂*)` (Definition 10.12). -/
def ch10c_bootVarTheta {m k : ℕ} (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k))
    (W : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (n : ℕ) (ω : Ω) (ι : Fin n → Fin n) :
    Matrix (Fin k) (Fin k) ℝ :=
  (ch10c_jacobian g (ch10c_bootMean W n ω ι)).transpose * ch10c_bootCovPlugin W n ω ι *
    ch10c_jacobian g (ch10c_bootMean W n ω ι)

omit [MeasurableSpace Ω] in
/-- ECON Theorem 10.8.
Coordinates of the bootstrap mean. -/
theorem ch10c_bootMean_apply {m : ℕ} (W : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (n : ℕ) (ω : Ω)
    (ι : Fin n → Fin n) (c : Fin m) :
    WithLp.ofLp (ch10c_bootMean W n ω ι) c = (n : ℝ)⁻¹ * ∑ i : Fin n, WithLp.ofLp (W (ι i) ω) c := by
  simp [ch10c_bootMean, Finset.sum_apply]

omit [MeasurableSpace Ω] in
/-- ECON Theorem 10.8.
Entries of the bootstrap plug-in covariance: `V̂*_{cd} = n⁻¹ ∑ Wᵢ*_c Wᵢ*_d − μ̂*_c μ̂*_d`. -/
theorem ch10c_bootCovPlugin_apply {m : ℕ} (W : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (n : ℕ)
    (ω : Ω) (ι : Fin n → Fin n) (c d : Fin m) :
    ch10c_bootCovPlugin W n ω ι c d =
      (n : ℝ)⁻¹ * ∑ i : Fin n, WithLp.ofLp (W (ι i) ω) c * WithLp.ofLp (W (ι i) ω) d -
        WithLp.ofLp (ch10c_bootMean W n ω ι) c * WithLp.ofLp (ch10c_bootMean W n ω ι) d := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [ch10c_bootCovPlugin, ch10c_bootMean]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  simp only [ch10c_bootCovPlugin, Matrix.of_apply, ch10c_bootMean_apply]
  have h := ch10c_sum_centered_mul hn0 (fun i => WithLp.ofLp (W (ι i) ω) c)
    (fun i => WithLp.ofLp (W (ι i) ω) d)
  simp only at h
  rw [h]
  ring

/-- ECON Theorem 10.8.
Bootstrap consistency of the plug-in covariance. Under the assumptions of Theorem 10.7 (i.i.d.
data, `E‖h(Y)‖² < ∞`, `μ = E h(Y)`, `V = var h(Y)`, `g` continuously differentiable near `μ`),
the bootstrap plug-in variance `V̂*_θ = G(μ̂*)′ V̂* G(μ̂*)` satisfies `V̂*_θ →p* V_θ = G′VG`,
entry by entry. -/
theorem theorem_10_8 {𝓨 : Type*} [MeasurableSpace 𝓨] {m k : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → 𝓨} {h : 𝓨 → EuclideanSpace ℝ (Fin m)}
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k)}
    {μ : EuclideanSpace ℝ (Fin m)} {V : Matrix (Fin m) (Fin m) ℝ}
    (hindep : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (hh : Measurable h) (hL2 : MemLp (fun ω => h (Y 0 ω)) 2 P)
    (hμ : μ = ∫ ω, h (Y 0 ω) ∂P)
    (hV : ∀ i j, V i j = cov[fun ω => WithLp.ofLp (h (Y 0 ω)) i,
      fun ω => WithLp.ofLp (h (Y 0 ω)) j; P])
    (hgC1 : ContDiffAt ℝ 1 g μ) (a b : Fin k) :
    TendstoInProbStar P (ch10c_efronKernel Ω)
      (fun n ω ι => ch10c_bootVarTheta g (fun i ω => h (Y i ω)) n ω ι a b)
      (fun _ => ((ch10c_jacobian g μ).transpose * V * ch10c_jacobian g μ) a b) := by
  set W : ℕ → Ω → EuclideanSpace ℝ (Fin m) := fun i ω => h (Y i ω) with hW
  have hWindep : iIndepFun W P := by
    simpa [Function.comp_def] using hindep.comp (fun _ => h) (fun _ => hh)
  have hWident : ∀ i, IdentDistrib (W i) (W 0) P P := fun i => (hident i).comp hh
  have hcoordL2 : ∀ c : Fin m, MemLp (fun ω => WithLp.ofLp (W 0 ω) c) 2 P := fun c => by
    have := hL2.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) c)
    simpa [Function.comp_def] using this
  -- bootstrap weak law for the mean
  have hUI : UniformIntegrable W 1 P :=
    MemLp.uniformIntegrable_of_identDistrib le_rfl ENNReal.one_ne_top
      (hL2.mono_exponent (by norm_num)) hWident
  have hmean : ∀ i, ∫ ω, W i ω ∂P = μ := fun i => (hWident i).integral_eq.trans hμ.symm
  have hM : TendstoInProbStar P (ch10c_efronKernel Ω)
      (fun n ω ι => ch10c_bootMean W n ω ι) (fun _ => μ) :=
    (theorem_10_2 (fun i j hij => hWindep.indepFun hij) hUI hmean).2
  have hMc : ∀ c : Fin m, TendstoInProbStar P (ch10c_efronKernel Ω)
      (fun n ω ι => WithLp.ofLp (ch10c_bootMean W n ω ι) c) (fun _ => WithLp.ofLp μ c) :=
    fun c => theorem_10_3 hM (g := fun v : EuclideanSpace ℝ (Fin m) => WithLp.ofLp v c)
      (by fun_prop)
  have hμc : ∀ c : Fin m, WithLp.ofLp μ c = ∫ ω, WithLp.ofLp (W 0 ω) c ∂P := fun c => by
    have := (EuclideanSpace.proj (𝕜 := ℝ) c : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).integral_comp_comm
      (hL2.integrable one_le_two)
    rw [hμ]
    simpa using this.symm
  -- bootstrap weak law for the cross products
  have hA : ∀ c d : Fin m, TendstoInProbStar P (ch10c_efronKernel Ω)
      (fun n ω ι => (n : ℝ)⁻¹ * ∑ i : Fin n,
        WithLp.ofLp (W (ι i) ω) c * WithLp.ofLp (W (ι i) ω) d)
      (fun _ => ∫ ω, WithLp.ofLp (W 0 ω) c * WithLp.ofLp (W 0 ω) d ∂P) := by
    intro c d
    set e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1 with he
    set φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin 1) :=
      fun w => (WithLp.ofLp w c * WithLp.ofLp w d) • e with hφ
    have hφm : Measurable φ := by
      rw [hφ]
      exact (Measurable.mul (by fun_prop) (by fun_prop)).smul_const e
    set X : ℕ → Ω → EuclideanSpace ℝ (Fin 1) := fun i ω => φ (W i ω) with hX
    have hXindep : iIndepFun X P := by
      simpa [Function.comp_def] using hWindep.comp (fun _ => φ) (fun _ => hφm)
    have hXident : ∀ i, IdentDistrib (X i) (X 0) P P := fun i => (hWident i).comp hφm
    have hprod : Integrable (fun ω => WithLp.ofLp (W 0 ω) c * WithLp.ofLp (W 0 ω) d) P :=
      (hcoordL2 c).integrable_mul (hcoordL2 d)
    have hXint : MemLp (X 0) 1 P := memLp_one_iff_integrable.mpr (hprod.smul_const e)
    have h2 := (theorem_10_2 (fun i j hij => hXindep.indepFun hij)
      (MemLp.uniformIntegrable_of_identDistrib le_rfl ENNReal.one_ne_top hXint hXident)
      (fun i => (hXident i).integral_eq)).2
    have h3 := theorem_10_3 h2 (g := fun v : EuclideanSpace ℝ (Fin 1) => WithLp.ofLp v 0)
      (by fun_prop)
    have hpt : ∀ (n : ℕ) (ω : Ω) (ι : Fin n → Fin n),
        WithLp.ofLp (ch10_bootstrapMean (fun i : Fin n => X i ω) ι) 0 =
          (n : ℝ)⁻¹ * ∑ i : Fin n, WithLp.ofLp (W (ι i) ω) c * WithLp.ofLp (W (ι i) ω) d := by
      intro n ω ι
      simp [ch10_bootstrapMean, ch10_sampleMean, ch10_resample, hX, hφ, he, Finset.sum_apply]
    have hlim : WithLp.ofLp (∫ ω, X 0 ω ∂P) 0 =
        ∫ ω, WithLp.ofLp (W 0 ω) c * WithLp.ofLp (W 0 ω) d ∂P := by
      simp only [hX, hφ]
      rw [integral_smul_const]
      simp [he]
    intro ε hε
    have h4 := h3 ε hε
    simp only [hpt, hlim] at h4
    exact h4
  -- entries of the plug-in covariance
  have hent : ∀ c d : Fin m, TendstoInProbStar P (ch10c_efronKernel Ω)
      (fun n ω ι => ch10c_bootCovPlugin W n ω ι c d) (fun _ => V c d) := by
    intro c d
    have h1 := ch10_tendstoInProbStar_add (hA c d)
      (ch10c_tendstoInProbStar_mul (ch10c_tendstoInProbStar_const (P := P)
        (κ := ch10c_efronKernel Ω) (-1 : ℝ)) (ch10c_tendstoInProbStar_mul (hMc c) (hMc d)))
    have hVcd : V c d = (∫ ω, WithLp.ofLp (W 0 ω) c * WithLp.ofLp (W 0 ω) d ∂P) -
        WithLp.ofLp μ c * WithLp.ofLp μ d := by
      rw [hV, covariance_eq_sub (hcoordL2 c) (hcoordL2 d), hμc c, hμc d]
      rfl
    simp only [ch10c_bootCovPlugin_apply, hVcd]
    simpa only [neg_one_mul, ← sub_eq_add_neg] using h1
  -- entries of the Jacobian
  have hJ : ∀ (c : Fin m) (a : Fin k), TendstoInProbStar P (ch10c_efronKernel Ω)
      (fun n ω ι => ch10c_jacobian g (ch10c_bootMean W n ω ι) c a)
      (fun _ => ch10c_jacobian g μ c a) := by
    intro c a
    have h1 : ContinuousAt (fderiv ℝ g) μ :=
      (hgC1.fderiv_right (m := 0) (by norm_num)).continuousAt
    have h2 : Continuous fun L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k) =>
        WithLp.ofLp (L (EuclideanSpace.single c 1)) a := by fun_prop
    have h3 : ContinuousAt (fun v => ch10c_jacobian g v c a) μ := by
      simp only [ch10c_jacobian, Matrix.of_apply]
      exact ContinuousAt.comp (f := fderiv ℝ g) h2.continuousAt h1
    exact theorem_10_3 (g := fun v => ch10c_jacobian g v c a) hM h3
  have hsum := ch10c_tendstoInProbStar_sum Finset.univ (fun d _ =>
    ch10c_tendstoInProbStar_mul
      (ch10c_tendstoInProbStar_sum Finset.univ (fun c _ =>
        ch10c_tendstoInProbStar_mul (hJ c a) (hent c d)))
      (hJ d b))
  simp only [ch10c_bootVarTheta, Matrix.mul_apply, Matrix.transpose_apply]
  exact hsum

end Plugin

/-! ### Result (10.13): variance consistency for the bootstrap mean -/

section MeanVar

variable {Ω : Type*} [MeasurableSpace Ω]

/-- ECON Result (10.13 variance consistency for the mean).
The normalized bootstrap mean of scalar data, `Zₙ* = √n (Ȳ* − Ȳ)`. -/
def ch10c_bootRootScalar (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (ι : Fin n → Fin n) : ℝ :=
  Real.sqrt n * (ch10_bootstrapMean (fun i : Fin n => Y i ω) ι -
    ch10_sampleMean (fun i : Fin n => Y i ω))

/-- ECON Result (10.13 variance consistency for the mean).
Jensen's inequality for an average: `(n⁻¹ ∑ wⱼ)² ≤ n⁻¹ ∑ wⱼ²`. -/
theorem ch10c_sq_mean_le {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ) :
    ((n : ℝ)⁻¹ * ∑ j, w j) ^ 2 ≤ (n : ℝ)⁻¹ * ∑ j, w j ^ 2 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := w)
  rw [Finset.card_univ, Fintype.card_fin] at h
  rw [mul_pow]
  calc ((n : ℝ)⁻¹) ^ 2 * (∑ j, w j) ^ 2 ≤ ((n : ℝ)⁻¹) ^ 2 * (n * ∑ j, w j ^ 2) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = (n : ℝ)⁻¹ * ∑ j, w j ^ 2 := by field_simp

/-- ECON Result (10.13 variance consistency for the mean).
The second central sample moment: `μ̂₂ = n⁻¹ ∑ zⱼ² − z̄²`. -/
theorem ch10c_centralMoment_two {n : ℕ} (hn : 0 < n) (z : Fin n → ℝ) :
    ch10_sampleCentralMoment z 2 = (n : ℝ)⁻¹ * ∑ j, z j ^ 2 - ((n : ℝ)⁻¹ * ∑ j, z j) ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  simp only [ch10_sampleCentralMoment, ch10_sampleMean, smul_eq_mul]
  have h := ch10c_sum_centered_mul hn0 z z
  simp only [← sq] at h
  rw [h]
  ring

/-- ECON Result (10.13 variance consistency for the mean).
`(a − b)⁴ ≤ 8a⁴ + 8b⁴`. -/
theorem ch10c_sub_pow_four_le (a b : ℝ) : (a - b) ^ 4 ≤ 8 * a ^ 4 + 8 * b ^ 4 := by
  have h1 : (a - b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a + b)]
  have h2 : ((a - b) ^ 2) ^ 2 ≤ (2 * a ^ 2 + 2 * b ^ 2) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg _) h1 2
  have h3 : (2 * a ^ 2 + 2 * b ^ 2) ^ 2 ≤ 8 * a ^ 4 + 8 * b ^ 4 := by
    nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
  calc (a - b) ^ 4 = ((a - b) ^ 2) ^ 2 := by ring
    _ ≤ _ := h2.trans h3

/-- ECON Result (10.13 variance consistency for the mean).
The fourth central sample moment is at most `16 n⁻¹ ∑ zⱼ⁴`. -/
theorem ch10c_centralMoment_four_le {n : ℕ} (hn : 0 < n) (z : Fin n → ℝ) :
    ch10_sampleCentralMoment z 4 ≤ 16 * ((n : ℝ)⁻¹ * ∑ j, z j ^ 4) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hm : ch10_sampleMean z = (n : ℝ)⁻¹ * ∑ j, z j := by
    simp [ch10_sampleMean]
  have hm4 : ch10_sampleMean z ^ 4 ≤ (n : ℝ)⁻¹ * ∑ j, z j ^ 4 := by
    have h1 := ch10c_sq_mean_le hn z
    have h2 := ch10c_sq_mean_le hn (fun j => z j ^ 2)
    rw [hm]
    calc ((n : ℝ)⁻¹ * ∑ j, z j) ^ 4 = (((n : ℝ)⁻¹ * ∑ j, z j) ^ 2) ^ 2 := by ring
      _ ≤ ((n : ℝ)⁻¹ * ∑ j, z j ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
      _ ≤ (n : ℝ)⁻¹ * ∑ j, (z j ^ 2) ^ 2 := h2
      _ = (n : ℝ)⁻¹ * ∑ j, z j ^ 4 := by
        congr 1
        exact Finset.sum_congr rfl fun j _ => by ring
  have hsum : ∑ j, (z j - ch10_sampleMean z) ^ 4 ≤
      ∑ j, (8 * z j ^ 4 + 8 * ch10_sampleMean z ^ 4) :=
    Finset.sum_le_sum fun j _ => ch10c_sub_pow_four_le _ _
  have hsplit : (n : ℝ)⁻¹ * ∑ j, (8 * z j ^ 4 + 8 * ch10_sampleMean z ^ 4) =
      8 * ((n : ℝ)⁻¹ * ∑ j, z j ^ 4) + 8 * ch10_sampleMean z ^ 4 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  unfold ch10_sampleCentralMoment
  calc (n : ℝ)⁻¹ * ∑ j, (z j - ch10_sampleMean z) ^ 4
      ≤ (n : ℝ)⁻¹ * ∑ j, (8 * z j ^ 4 + 8 * ch10_sampleMean z ^ 4) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ 16 * ((n : ℝ)⁻¹ * ∑ j, z j ^ 4) := by rw [hsplit]; linarith

/-- ECON Result (10.13 variance consistency for the mean).
Deterministic bound on the conditional fourth moment of `Zₙ* = √n (Ȳ* − Ȳ)`, from (10.14):
`E*[Zₙ*⁴] = κ̂₄ / n + 3κ̂₂² ≤ 16 n⁻² ∑ Yⱼ⁴ + 3 (n⁻¹ ∑ Yⱼ²)²`. -/
theorem ch10c_bootRoot_fourth_le {n : ℕ} (hn : 0 < n) (z : Fin n → ℝ) :
    ∫ ι, (Real.sqrt n * (ch10_bootstrapMean z ι - ch10_sampleMean z)) ^ 4
        ∂(ch10j_efronIndexMeasure n) ≤
      16 * (((n : ℝ) ^ 2)⁻¹ * ∑ j, z j ^ 4) + 3 * ((n : ℝ)⁻¹ * ∑ j, z j ^ 2) ^ 2 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have h4 := ((result_10_11_moments_bootstrap_mean z
    (fun _ : Fin n => (0 : EuclideanSpace ℝ (Fin 0))) z).2.2 hn).2.2.2.1
  have hc := (result_10_10_conditional_moments_bootstrap_draw ⟨0, hn⟩ z
    (fun _ : Fin n => (0 : EuclideanSpace ℝ (Fin 0))) z).2.2.2
  rw [h4, hc.2.1, hc.2.2.2.1]
  have hμ2 := ch10c_centralMoment_two hn z
  have hμ4 := ch10c_centralMoment_four_le hn z
  have hμ2nn : 0 ≤ ch10_sampleCentralMoment z 2 := by
    unfold ch10_sampleCentralMoment
    positivity
  have hμ2le : ch10_sampleCentralMoment z 2 ≤ (n : ℝ)⁻¹ * ∑ j, z j ^ 2 := by
    rw [hμ2]
    nlinarith [sq_nonneg ((n : ℝ)⁻¹ * ∑ j, z j)]
  have hsq : ch10_sampleCentralMoment z 2 ^ 2 ≤ ((n : ℝ)⁻¹ * ∑ j, z j ^ 2) ^ 2 :=
    pow_le_pow_left₀ hμ2nn hμ2le 2
  have hdiv : (ch10_sampleCentralMoment z 4 - 3 * ch10_sampleCentralMoment z 2 ^ 2) / n ≤
      16 * ((n : ℝ)⁻¹ * ∑ j, z j ^ 4) / n :=
    div_le_div_of_nonneg_right (by nlinarith) hnpos.le
  have he : 16 * ((n : ℝ)⁻¹ * ∑ j, z j ^ 4) / n = 16 * (((n : ℝ) ^ 2)⁻¹ * ∑ j, z j ^ 4) := by
    field_simp
  linarith

/-- ECON Result (10.13 variance consistency for the mean).
Weak law of large numbers for i.i.d. integrable real data, averaging over `Fin n`. -/
theorem ch10c_tendstoInMeasure_mean_real {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hmeas : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hint : Integrable (X 0) P) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ i : Fin n, X i ω) atTop
      (fun _ => ∫ ω, X 0 ω ∂P) := by
  have hsl := strong_law_ae X hint (fun i j hij => hindep.indepFun hij) hident
  refine tendstoInMeasure_of_tendsto_ae (fun n => ?_) ?_
  · exact ((Finset.measurable_sum _ fun i _ => hmeas _).const_mul _).aestronglyMeasurable
  · filter_upwards [hsl] with ω hω
    refine hω.congr fun n => ?_
    simp only [smul_eq_mul]
    congr 1
    exact (Fin.sum_univ_eq_sum_range (fun i => X i ω) n).symm

/-- ECON Result (10.13 variance consistency for the mean).
Variance consistency for the bootstrap mean. Let `Yᵢ` be i.i.d. real with `E[Y²] < ∞`, and
`Zₙ* = √n (Ȳ* − Ȳ)` under Efron's bootstrap. Then
(1) `E*[Zₙ*⁴] = O_p(1)` (the bound (10.17)),
(2) `Zₙ*²` is conditionally uniformly integrable in probability, in the form used by
Theorem 10.9, and
(3) the bootstrap variance is consistent: `var*[Zₙ*] →p var[Y]`. -/
theorem result_10_13_variance_consistency_mean {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} (hmeas : ∀ i, Measurable (Y i)) (hindep : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hL2 : MemLp (Y 0) 2 P) :
    (∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ᶠ n in atTop,
      P {ω | C < ∫ ι, ch10c_bootRootScalar Y n ω ι ^ 4 ∂(ch10c_efronKernel Ω n ω)}
        ≤ ENNReal.ofReal δ) ∧
    (∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, ∀ᶠ n in atTop,
      P {ω | ε < ∫ ι, ch10c_sqTail M (ch10c_bootRootScalar Y n ω ι) ∂(ch10c_efronKernel Ω n ω)}
        ≤ ENNReal.ofReal δ) ∧
    TendstoInMeasure P (fun n ω => ∫ ι, ch10c_bootRootScalar Y n ω ι ^ 2 ∂(ch10c_efronKernel Ω n ω) -
        (∫ ι, ch10c_bootRootScalar Y n ω ι ∂(ch10c_efronKernel Ω n ω)) ^ 2) atTop
      (fun _ => Var[Y 0; P]) := by
  -- the three laws of large numbers
  have hsqmeas : ∀ i, Measurable fun ω => Y i ω ^ 2 := fun i => (hmeas i).pow_const 2
  have hsqident : ∀ i, IdentDistrib (fun ω => Y i ω ^ 2) (fun ω => Y 0 ω ^ 2) P P :=
    fun i => (hident i).comp (measurable_id.pow_const 2)
  have hsqindep : iIndepFun (fun i ω => Y i ω ^ 2) P := by
    simpa [Function.comp_def] using
      hindep.comp (fun _ (x : ℝ) => x ^ 2) (fun _ => measurable_id.pow_const 2)
  have hsqint : Integrable (fun ω => Y 0 ω ^ 2) P := hL2.integrable_sq
  have hS2 := ch10c_tendstoInMeasure_mean_real hsqmeas hsqindep hsqident hsqint
  have hS1 := ch10c_tendstoInMeasure_mean_real hmeas hindep hident (hL2.integrable one_le_two)
  have hT : TendstoInMeasure P (fun (n : ℕ) ω => ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, Y i ω ^ 4) atTop
      (fun _ => (0 : ℝ)) := by
    have hUI : UniformIntegrable (fun i ω => Y i ω ^ 2) 1 P :=
      MemLp.uniformIntegrable_of_identDistrib le_rfl ENNReal.one_ne_top
        (memLp_one_iff_integrable.mpr hsqint) hsqident
    have h := theorem_10_20 (r := 2) (by norm_num) hUI
    refine h.congr' (Eventually.of_forall fun n => Eventually.of_forall fun ω => ?_)
      (Eventually.of_forall fun _ => rfl)
    simp only
    rw [Real.rpow_neg (Nat.cast_nonneg n), Real.rpow_two,
      ← Fin.sum_univ_eq_sum_range (fun i => ‖Y i ω ^ 2‖ ^ (2 : ℝ)) n]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _)]
    ring
  -- the deterministic fourth-moment bound
  set m2 : ℝ := ∫ ω, Y 0 ω ^ 2 ∂P with hm2
  have hbound : ∀ n : ℕ, 0 < n → ∀ ω,
      ∫ ι, ch10c_bootRootScalar Y n ω ι ^ 4 ∂(ch10c_efronKernel Ω n ω) ≤
        16 * (((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, Y i ω ^ 4) +
          3 * ((n : ℝ)⁻¹ * ∑ i : Fin n, Y i ω ^ 2) ^ 2 := fun n hn ω =>
    ch10c_bootRoot_fourth_le hn (fun i : Fin n => Y i ω)
  have hO : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ᶠ n in atTop,
      P {ω | C < ∫ ι, ch10c_bootRootScalar Y n ω ι ^ 4 ∂(ch10c_efronKernel Ω n ω)}
        ≤ ENNReal.ofReal δ := by
    intro δ hδ
    refine ⟨16 + 3 * (|m2| + 1) ^ 2, ?_⟩
    have hδ2 : (0 : ℝ≥0∞) < ENNReal.ofReal (δ / 2) := ENNReal.ofReal_pos.mpr (by positivity)
    have hTe := ENNReal.tendsto_nhds_zero.mp (tendstoInMeasure_iff_dist.mp hT 1 one_pos) _ hδ2
    have hSe := ENNReal.tendsto_nhds_zero.mp (tendstoInMeasure_iff_dist.mp hS2 1 one_pos) _ hδ2
    filter_upwards [eventually_gt_atTop 0, hTe, hSe] with n hn h1 h2
    calc P {ω | 16 + 3 * (|m2| + 1) ^ 2 <
          ∫ ι, ch10c_bootRootScalar Y n ω ι ^ 4 ∂(ch10c_efronKernel Ω n ω)}
        ≤ P ({ω | 1 ≤ dist (((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, Y i ω ^ 4) 0} ∪
            {ω | 1 ≤ dist ((n : ℝ)⁻¹ * ∑ i : Fin n, Y i ω ^ 2) m2}) := by
          refine measure_mono fun ω hω => ?_
          simp only [mem_ofPred_eq, mem_union, Real.dist_eq, sub_zero] at hω ⊢
          by_contra hcon
          push Not at hcon
          obtain ⟨hc1, hc2⟩ := hcon
          have hb := hbound n hn ω
          have hT1 := (le_abs_self _).trans_lt hc1
          have habs : |(n : ℝ)⁻¹ * ∑ i : Fin n, Y i ω ^ 2| ≤ |m2| + 1 := by
            have := abs_sub_abs_le_abs_sub ((n : ℝ)⁻¹ * ∑ i : Fin n, Y i ω ^ 2) m2
            linarith
          obtain ⟨hl, hr⟩ := abs_le.mp habs
          have hsq := sq_le_sq' hl hr
          linarith
      _ ≤ P {ω | 1 ≤ dist (((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, Y i ω ^ 4) 0} +
          P {ω | 1 ≤ dist ((n : ℝ)⁻¹ * ∑ i : Fin n, Y i ω ^ 2) m2} := measure_union_le _ _
      _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := add_le_add h1 h2
      _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  -- conditional uniform integrability from the fourth moment
  have hUIc : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, ∀ᶠ n in atTop,
      P {ω | ε < ∫ ι, ch10c_sqTail M (ch10c_bootRootScalar Y n ω ι) ∂(ch10c_efronKernel Ω n ω)}
        ≤ ENNReal.ofReal δ := by
    intro ε hε δ hδ
    obtain ⟨C, hC⟩ := hO δ hδ
    refine ⟨max 1 (C / ε), ?_⟩
    filter_upwards [hC] with n hn
    refine le_trans (measure_mono fun ω hω => ?_) hn
    simp only [mem_ofPred_eq] at hω ⊢
    have hMpos : 0 < max 1 (C / ε) := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hpt : ∀ x : ℝ, ch10c_sqTail (max 1 (C / ε)) x ≤ x ^ 4 / max 1 (C / ε) := by
      intro x
      unfold ch10c_sqTail
      rw [Set.indicator_apply]
      split_ifs with hx
      · simp only [mem_ofPred_eq, Real.norm_eq_abs, sq_abs] at hx
        rw [le_div_iff₀ hMpos, Real.norm_eq_abs, sq_abs]
        nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx.le)]
      · positivity
    have hle : ∫ ι, ch10c_sqTail (max 1 (C / ε)) (ch10c_bootRootScalar Y n ω ι)
          ∂(ch10c_efronKernel Ω n ω) ≤
        ∫ ι, ch10c_bootRootScalar Y n ω ι ^ 4 / max 1 (C / ε) ∂(ch10c_efronKernel Ω n ω) :=
      integral_mono Integrable.of_finite Integrable.of_finite fun ι => hpt _
    rw [integral_div] at hle
    have hCM : C ≤ ε * max 1 (C / ε) := by
      calc C = ε * (C / ε) := by field_simp
        _ ≤ ε * max 1 (C / ε) := mul_le_mul_of_nonneg_left (le_max_right _ _) hε.le
    have h1 := lt_of_lt_of_le hω hle
    rw [lt_div_iff₀ hMpos] at h1
    linarith
  -- variance consistency through the closed form `var*[Zₙ*] = μ̂₂`
  have hvar : ∀ n : ℕ, 0 < n → ∀ ω,
      ∫ ι, ch10c_bootRootScalar Y n ω ι ^ 2 ∂(ch10c_efronKernel Ω n ω) -
        (∫ ι, ch10c_bootRootScalar Y n ω ι ∂(ch10c_efronKernel Ω n ω)) ^ 2 =
      (n : ℝ)⁻¹ * ∑ i : Fin n, Y i ω ^ 2 -
        ((n : ℝ)⁻¹ * ∑ i : Fin n, Y i ω) * ((n : ℝ)⁻¹ * ∑ i : Fin n, Y i ω) := by
    intro n hn ω
    have h2 : ∫ ι, ch10c_bootRootScalar Y n ω ι ^ 2 ∂(ch10c_efronKernel Ω n ω) =
        ch10_sampleCumulant (fun i : Fin n => Y i ω) 2 :=
      ((result_10_11_moments_bootstrap_mean (fun i : Fin n => Y i ω)
        (fun _ : Fin n => (0 : EuclideanSpace ℝ (Fin 0))) (fun i : Fin n => Y i ω)).2.2 hn).2.1
    have hc := (result_10_10_conditional_moments_bootstrap_draw ⟨0, hn⟩ (fun i : Fin n => Y i ω)
      (fun _ : Fin n => (0 : EuclideanSpace ℝ (Fin 0))) (fun i : Fin n => Y i ω)).2.2.2.2.1
    have hbm : ∫ ι, ch10_bootstrapMean (fun i : Fin n => Y i ω) ι ∂(ch10c_efronKernel Ω n ω) =
        ch10_sampleMean (fun i : Fin n => Y i ω) :=
      ch10_integral_bootstrapMean (fun i : Fin n => Y i ω)
    have h1 : ∫ ι, ch10c_bootRootScalar Y n ω ι ∂(ch10c_efronKernel Ω n ω) = 0 := by
      simp only [ch10c_bootRootScalar]
      rw [integral_const_mul, integral_sub Integrable.of_finite (integrable_const _), hbm,
        integral_const]
      simp
    rw [h1, h2, hc, ch10c_centralMoment_two hn]
    ring
  have hlim := ch10c_tendstoInMeasure_sub_mul hS2 hS1 hS1
  have hV : Var[Y 0; P] = (∫ ω, Y 0 ω ^ 2 ∂P) - (∫ ω, Y 0 ω ∂P) * ∫ ω, Y 0 ω ∂P := by
    rw [variance_eq_sub hL2]
    simp only [Pi.pow_apply]
    ring
  refine ⟨hO, hUIc, hlim.congr' ?_ (Eventually.of_forall fun _ => hV.symm)⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact Eventually.of_forall fun ω => (hvar n hn ω).symm

end MeanVar
end Hansen_METRICS.Ch10
