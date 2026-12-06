import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Data.Matrix.Basic
import StatLean.ConcentrationInequalities.Maximal.FiniteMaximal
import StatLean.ConcentrationInequalities.Symmetrization.Symmetrization
import Hansen_PSE.Common.KolmogorovMaximal
import Hansen_PSE.Ch05.UnivariateNormalAndMills
import Hansen_PSE.Ch09.UniformIntegrabilityAndMoments

/-!
ECON Appendix B, Part B: Tail, Concentration, Moment, and Maximal Inequalities (`B.36`-`B.52`).

Lean 4 formalization of `Result (Markov's Inequality (standard form) B.36)` through
`Result (Billingsley's Inequality B.52)` (including `Definition (B.4 Rademacher random variable)`
and both linear and quadratic Whittle inequalities `B.48`-`B.49`) from Bruce E. Hansen (2022),
*Econometrics*, Appendix B, Section B.4.
-/

set_option autoImplicit false

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Finset Real
open StatLean.ConcentrationInequalities
open scoped ENNReal NNReal Topology Matrix

namespace Hansen_METRICS.AppB

/-! ### B.36: Markov's Inequality (Standard Form) -/

/-- ECON Result (Markov's Inequality (standard form) B.36).
Standard Markov tail inequality `(B.36)` for a random element `X` taking values in `α` (in
particular `EuclideanSpace ℝ (Fin k)`), a nonnegative measurable function `g : α → ℝ`, and `ε > 0`:
gives both the extended Lebesgue integral (`lintegral`, requiring no integrability condition) bound
`μ {ω | ε < g (X ω)} ≤ ofReal ε⁻¹ * ∫⁻ ω, ofReal (g (X ω)) ∂μ` and, when `g ∘ X` is integrable,
the Bochner expectation bound `μ.real {ω | ε < g (X ω)} ≤ ε⁻¹ * ∫ ω, g (X ω) ∂μ`. -/
theorem result_markov_s_inequality_standard
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {μ : Measure Ω}
    {X : Ω → α} {g : α → ℝ} (hX : AEMeasurable X μ) (hg_meas : Measurable g)
    (hg_nn : ∀ x, 0 ≤ g x) {ε : ℝ} (hε : 0 < ε) :
    (μ {ω | ε < g (X ω)} ≤
        ENNReal.ofReal ε⁻¹ * ∫⁻ ω, ENNReal.ofReal (g (X ω)) ∂μ) ∧
      (Integrable (g ∘ X) μ → [IsFiniteMeasure μ] →
        μ.real {ω | ε < g (X ω)} ≤ ε⁻¹ * ∫ ω, g (X ω) ∂μ) := by
  have hf_aem : AEMeasurable (fun ω => ENNReal.ofReal (g (X ω))) μ :=
    (ENNReal.measurable_ofReal.comp hg_meas).comp_aemeasurable hX
  have hsub : {ω : Ω | ε < g (X ω)} ⊆ {ω : Ω | ENNReal.ofReal ε ≤ ENNReal.ofReal (g (X ω))} := by
    intro ω hω
    exact ENNReal.ofReal_le_ofReal (le_of_lt hω)
  have hmarkov := mul_meas_ge_le_lintegral₀ hf_aem (ENNReal.ofReal ε)
  have hε_ne0 : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.mpr hε).ne'
  have hε_netop : ENNReal.ofReal ε ≠ ⊤ := ENNReal.ofReal_ne_top
  have h1 : μ {ω | ε < g (X ω)} ≤
      ENNReal.ofReal ε⁻¹ * ∫⁻ ω, ENNReal.ofReal (g (X ω)) ∂μ := by
    have hle : ENNReal.ofReal ε * μ {ω | ε < g (X ω)} ≤
        ∫⁻ ω, ENNReal.ofReal (g (X ω)) ∂μ :=
      (mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans hmarkov
    rw [ENNReal.ofReal_inv_of_pos hε, mul_comm, ← div_eq_mul_inv]
    exact (ENNReal.le_div_iff_mul_le (Or.inl hε_ne0) (Or.inl hε_netop)).mpr (by rwa [mul_comm])
  refine ⟨h1, fun hint _ => ?_⟩
  have hsub_r : {ω : Ω | ε < g (X ω)} ⊆ {ω : Ω | ε ≤ g (X ω)} :=
    fun _ (h : ε < g (X _)) => le_of_lt h
  have hm_real : ε * μ.real {ω | ε ≤ g (X ω)} ≤ ∫ ω, g (X ω) ∂μ :=
    mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω => hg_nn (X ω)) hint ε
  have hmono_r : μ.real {ω | ε < g (X ω)} ≤ μ.real {ω | ε ≤ g (X ω)} :=
    measureReal_mono hsub_r (measure_ne_top μ _)
  rw [← div_eq_inv_mul, le_div_iff₀' hε]
  exact (mul_le_mul_of_nonneg_left hmono_r hε.le).trans hm_real

/-! ### B.37: Markov's Inequality (Strong Form) -/

/-- ECON Result (Markov's Inequality (strong form) B.37).
Strong (truncated) Markov tail inequality `(B.37)` (with the printed slip `ε⁻¹` restored):
for a random element `X : Ω → α`, a nonnegative measurable function `g : α → ℝ`, and `ε > 0`,
`μ {ω | ε < g (X ω)} ≤ ofReal ε⁻¹ * ∫⁻ ω, {g(X) > ε}.indicator (ofReal ∘ g ∘ X) ω ∂μ`, and under
`Integrable (g ∘ X) μ`, `μ.real {ω | ε < g (X ω)} ≤ ε⁻¹ * ∫ ω, {g(X) > ε}.indicator (g ∘ X) ω ∂μ`. -/
theorem result_markov_s_inequality_strong
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {μ : Measure Ω}
    {X : Ω → α} {g : α → ℝ} (hX : AEMeasurable X μ) (hg_meas : Measurable g)
    (hg_nn : ∀ x, 0 ≤ g x) {ε : ℝ} (hε : 0 < ε) :
    (μ {ω | ε < g (X ω)} ≤
        ENNReal.ofReal ε⁻¹ *
          ∫⁻ ω, {ω' | ε < g (X ω')}.indicator (fun ω' => ENNReal.ofReal (g (X ω'))) ω ∂μ) ∧
      (Integrable (g ∘ X) μ → [IsFiniteMeasure μ] →
        μ.real {ω | ε < g (X ω)} ≤
          ε⁻¹ * ∫ ω, {ω' | ε < g (X ω')}.indicator (fun ω' => g (X ω')) ω ∂μ) := by
  let S : Set Ω := {ω' | ε < g (X ω')}
  let T : Set α := {x | ε < g x}
  have hT_meas : MeasurableSet T := measurableSet_lt measurable_const hg_meas
  let φ_enn : α → ℝ≥0∞ := T.indicator fun x => ENNReal.ofReal (g x)
  have hφ_enn_meas : Measurable φ_enn := (ENNReal.measurable_ofReal.comp hg_meas).indicator hT_meas
  have hcomp_enn : (fun ω => S.indicator (fun ω' => ENNReal.ofReal (g (X ω'))) ω) = φ_enn ∘ X := by
    ext ω
    by_cases hω : ω ∈ S
    · have hx : X ω ∈ T := hω
      simp [φ_enn, Function.comp_apply, Set.indicator_of_mem hω, Set.indicator_of_mem hx]
    · have hx : X ω ∉ T := hω
      simp [φ_enn, Function.comp_apply, Set.indicator_of_notMem hω, Set.indicator_of_notMem hx]
  have hf_aem : AEMeasurable (fun ω => S.indicator (fun ω' => ENNReal.ofReal (g (X ω'))) ω) μ := by
    rw [hcomp_enn]
    exact hφ_enn_meas.comp_aemeasurable hX
  have hset_eq : {ω | ENNReal.ofReal ε ≤
      S.indicator (fun ω' => ENNReal.ofReal (g (X ω'))) ω} = S := by
    ext ω
    by_cases hω : ω ∈ S
    · have hlt : ε < g (X ω) := hω
      simp only [Set.mem_ofPred_eq, Set.indicator_of_mem hω, hω, iff_true]
      exact ENNReal.ofReal_le_ofReal hlt.le
    · simp only [Set.mem_ofPred_eq, Set.indicator_of_notMem hω, hω, iff_false]
      exact not_le_of_gt (ENNReal.ofReal_pos.mpr hε)
  have hmarkov := mul_meas_ge_le_lintegral₀ hf_aem (ENNReal.ofReal ε)
  rw [hset_eq] at hmarkov
  have hε_ne0 : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.mpr hε).ne'
  have hε_netop : ENNReal.ofReal ε ≠ ⊤ := ENNReal.ofReal_ne_top
  have h1 : μ S ≤ ENNReal.ofReal ε⁻¹ *
      ∫⁻ ω, S.indicator (fun ω' => ENNReal.ofReal (g (X ω'))) ω ∂μ := by
    rw [ENNReal.ofReal_inv_of_pos hε, mul_comm, ← div_eq_mul_inv]
    exact (ENNReal.le_div_iff_mul_le (Or.inl hε_ne0) (Or.inl hε_netop)).mpr (by rwa [mul_comm])
  refine ⟨h1, fun hint _ => ?_⟩
  let φ_r : α → ℝ := T.indicator g
  have hφ_r_meas : Measurable φ_r := hg_meas.indicator hT_meas
  have hcomp_r : (fun ω => S.indicator (fun ω' => g (X ω')) ω) = φ_r ∘ X := by
    ext ω
    by_cases hω : ω ∈ S
    · have hx : X ω ∈ T := hω
      simp [φ_r, Function.comp_apply, Set.indicator_of_mem hω, Set.indicator_of_mem hx]
    · have hx : X ω ∉ T := hω
      simp [φ_r, Function.comp_apply, Set.indicator_of_notMem hω, Set.indicator_of_notMem hx]
  have hind_int : Integrable (fun ω => S.indicator (fun ω' => g (X ω')) ω) μ := by
    refine hint.mono' ?_ (Eventually.of_forall fun ω => ?_)
    · rw [hcomp_r]
      exact (hφ_r_meas.comp_aemeasurable hX).aestronglyMeasurable
    · by_cases hω : ω ∈ S
      · simp [Set.indicator_of_mem hω, Function.comp_apply, abs_of_nonneg (hg_nn (X ω))]
      · simp only [Set.indicator_of_notMem hω, norm_zero, Function.comp_apply]
        exact hg_nn (X ω)
  have hset_r : {ω | ε ≤ S.indicator (fun ω' => g (X ω')) ω} = S := by
    ext ω
    by_cases hω : ω ∈ S
    · have hlt : ε < g (X ω) := hω
      simp [hω, hlt.le]
    · simp [hω, not_le_of_gt hε]
  have hm_real := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω => Set.indicator_nonneg (fun ω' _ => hg_nn (X ω')) ω) hind_int ε
  rw [hset_r] at hm_real
  rw [← div_eq_inv_mul, le_div_iff₀' hε]
  exact hm_real

/-- ECON Result (Markov's Inequality (strong form) B.37).
Sign-free form of `(B.37)`: nonnegativity of `g` is not needed,
because on `{g(X) > ε}` with `ε > 0` the integrand is automatically positive. Same conclusion as
`result_markov_s_inequality_strong` without `hg_nn`. -/
theorem result_markov_s_inequality_strong_any_sign
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {μ : Measure Ω}
    {X : Ω → α} {g : α → ℝ} (hX : AEMeasurable X μ) (hg_meas : Measurable g)
    {ε : ℝ} (hε : 0 < ε) :
    (μ {ω | ε < g (X ω)} ≤
        ENNReal.ofReal ε⁻¹ *
          ∫⁻ ω, {ω' | ε < g (X ω')}.indicator (fun ω' => ENNReal.ofReal (g (X ω'))) ω ∂μ) ∧
      (Integrable (g ∘ X) μ → [IsFiniteMeasure μ] →
        μ.real {ω | ε < g (X ω)} ≤
          ε⁻¹ * ∫ ω, {ω' | ε < g (X ω')}.indicator (fun ω' => g (X ω')) ω ∂μ) := by
  obtain ⟨h1, h2⟩ := result_markov_s_inequality_strong (g := fun x => max (g x) 0) hX
    (hg_meas.max measurable_const) (fun x => le_max_right _ _) hε
  have hset : {ω | ε < max (g (X ω)) 0} = {ω | ε < g (X ω)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, lt_max_iff]
    exact ⟨fun h => h.resolve_right (not_lt.mpr hε.le), Or.inl⟩
  rw [hset] at h1 h2
  have hpt_enn : ∀ ω, {ω' | ε < g (X ω')}.indicator
      (fun ω' => ENNReal.ofReal (max (g (X ω')) 0)) ω =
      {ω' | ε < g (X ω')}.indicator (fun ω' => ENNReal.ofReal (g (X ω'))) ω := by
    intro ω
    by_cases hω : ε < g (X ω)
    · have hmem : ω ∈ {ω' | ε < g (X ω')} := hω
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem,
        max_eq_left (hε.le.trans hω.le)]
    · have hmem : ω ∉ {ω' | ε < g (X ω')} := hω
      rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]
  have hpt_r : ∀ ω, {ω' | ε < g (X ω')}.indicator (fun ω' => max (g (X ω')) 0) ω =
      {ω' | ε < g (X ω')}.indicator (fun ω' => g (X ω')) ω := by
    intro ω
    by_cases hω : ε < g (X ω)
    · have hmem : ω ∈ {ω' | ε < g (X ω')} := hω
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem,
        max_eq_left (hε.le.trans hω.le)]
    · have hmem : ω ∉ {ω' | ε < g (X ω')} := hω
      rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]
  refine ⟨h1.trans_eq (congrArg (ENNReal.ofReal ε⁻¹ * ·) (lintegral_congr hpt_enn)),
    fun hint _ => ?_⟩
  have hint' : Integrable ((fun x => max (g x) 0) ∘ X) μ := hint.pos_part
  exact (h2 hint').trans_eq
    (congrArg (ε⁻¹ * ·) (integral_congr_ae (Eventually.of_forall hpt_r)))

/-! ### B.38: Chebyshev's Inequality -/

/-- ECON Result (Chebyshev's Inequality B.38).
Chebyshev's inequality `(B.38)`: for a square-integrable real random variable `X` (`MemLp X 2 μ`)
on a finite-measure (in particular probability) space and any `ε > 0`,
`μ {ω | ε < |X ω - μ[X]|} ≤ μ {ω | ε ≤ |X ω - μ[X]|} ≤ ofReal (ε⁻² * Var[X; μ])`. -/
theorem result_chebyshev_s_inequality_b
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → ℝ} (hX : MemLp X 2 μ) {ε : ℝ} (hε : 0 < ε) :
    μ {ω | ε < |X ω - μ[X]|} ≤ ENNReal.ofReal (ε⁻¹ ^ 2 * Var[X; μ]) ∧
      μ {ω | ε ≤ |X ω - μ[X]|} ≤ ENNReal.ofReal (ε⁻¹ ^ 2 * Var[X; μ]) := by
  have hclosed : μ {ω | ε ≤ |X ω - μ[X]|} ≤ ENNReal.ofReal (ε⁻¹ ^ 2 * Var[X; μ]) := by
    rw [inv_pow, ← div_eq_inv_mul]
    exact meas_ge_le_variance_div_sq hX hε
  have hsub : {ω : Ω | ε < |X ω - μ[X]|} ⊆ {ω : Ω | ε ≤ |X ω - μ[X]|} :=
    fun _ (h : ε < _) => le_of_lt h
  exact ⟨(measure_mono hsub).trans hclosed, hclosed⟩

/-! ### B.39: Gaussian Tail Inequality (Chernoff Bound) -/

/-- ECON Result (Gaussian Tail Inequality (Chernoff Bound) B.39).
Gaussian Chernoff upper-tail inequality `(B.39)`: if `X ~ N(0, 1)` (`HasLaw X (gaussianReal 0 1) μ`)
and `0 < t`, then `μ {ω | t < X ω} ≤ ofReal (exp (-t^2 / 2))`. -/
theorem result_gaussian_tail_inequality_chernoff
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) μ) {t : ℝ} (ht : 0 < t) :
    μ {ω | t < X ω} ≤ ENNReal.ofReal (Real.exp (-t ^ 2 / 2)) := by
  have hint : Integrable (fun ω => Real.exp (t * X ω)) μ := by
    have hmgf : 0 < mgf X μ t := by
      rw [mgf_gaussianReal hX t]
      exact Real.exp_pos _
    exact (mgf_pos_iff (μ := μ)).mp hmgf
  have hch := measure_ge_le_exp_mul_mgf (μ := μ) (X := X) t ht.le hint
  rw [mgf_gaussianReal hX t] at hch
  have hexp_eq : Real.exp (-t * t) * Real.exp (0 * t + (1 : ℝ≥0) * t ^ 2 / 2) =
      Real.exp (-t ^ 2 / 2) := by
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp_eq] at hch
  have hmono : μ {ω | t < X ω} ≤ μ {ω | t ≤ X ω} :=
    measure_mono fun _ (h : t < X _) => le_of_lt h
  calc μ {ω | t < X ω}
      ≤ μ {ω | t ≤ X ω} := hmono
    _ = ENNReal.ofReal (μ.real {ω | t ≤ X ω}) :=
        (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
    _ ≤ ENNReal.ofReal (Real.exp (-t ^ 2 / 2)) := ENNReal.ofReal_le_ofReal hch

/-! ### B.40: Bernstein's Inequality -/

/-- Elementary quadratic upper bound `exp u ≤ 1 + u + u^2` valid for all `u ≤ 1 / 2`. -/
private lemma exp_le_one_add_add_sq {u : ℝ} (hu : u ≤ 1 / 2) :
    Real.exp u ≤ 1 + u + u ^ 2 := by
  have hexp_half_le_two : Real.exp (1 / 2) ≤ 2 := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1 / 2)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    linarith
  let f1 : ℝ → ℝ := fun x => 1 + 2 * x - Real.exp x
  have hf1_deriv : ∀ x : ℝ, HasDerivAt f1 (2 - Real.exp x) x := by
    intro x
    have h := ((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).const_mul 2)).sub
      (Real.hasDerivAt_exp x)
    exact h.congr_deriv (by ring)
  have hf1_mono : MonotoneOn f1 (Set.Iic (1 / 2 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic (1 / 2))
      (fun x _ => (hf1_deriv x).continuousAt.continuousWithinAt)
      (fun x _ => (hf1_deriv x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Iic] at hx
    rw [(hf1_deriv x).deriv]
    have hexp_le : Real.exp x ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (mem_Iio.mp hx).le
    linarith
  let f0 : ℝ → ℝ := fun x => 1 + x + x ^ 2 - Real.exp x
  have hf0_deriv : ∀ x : ℝ, HasDerivAt f0 (f1 x) x := by
    intro x
    have h := (((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).add
      (hasDerivAt_pow 2 x)).sub (Real.hasDerivAt_exp x)
    exact h.congr_deriv (by dsimp [f1]; ring)
  have hf1_0 : f1 0 = 0 := by simp [f1]
  have hf0_0 : f0 0 = 0 := by simp [f0]
  rcases le_total 0 u with hu0 | hu0
  · have hf0_mono : MonotoneOn f0 (Set.Icc (0 : ℝ) (1 / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
        (fun x _ => (hf0_deriv x).continuousAt.continuousWithinAt)
        (fun x _ => (hf0_deriv x).differentiableAt.differentiableWithinAt) fun x hx => ?_
      rw [interior_Icc] at hx
      rw [(hf0_deriv x).deriv, ← hf1_0]
      exact hf1_mono (by norm_num : (0 : ℝ) ∈ Set.Iic (1 / 2))
        (Set.mem_Iic.mpr hx.2.le) hx.1.le
    have hle := hf0_mono (Set.left_mem_Icc.mpr (by norm_num)) ⟨hu0, hu⟩ hu0
    rw [hf0_0] at hle
    dsimp [f0] at hle
    linarith
  · have hf0_anti : AntitoneOn f0 (Set.Iic (0 : ℝ)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Iic 0)
        (fun x _ => (hf0_deriv x).continuousAt.continuousWithinAt)
        (fun x _ => (hf0_deriv x).differentiableAt.differentiableWithinAt) fun x hx => ?_
      rw [interior_Iic] at hx
      rw [(hf0_deriv x).deriv, ← hf1_0]
      exact hf1_mono (Set.mem_Iic.mpr ((mem_Iio.mp hx).le.trans (by norm_num)))
        (by norm_num : (0 : ℝ) ∈ Set.Iic (1 / 2)) (mem_Iio.mp hx).le
    have hle := hf0_anti (Set.mem_Iic.mpr hu0) (Set.mem_Iic.mpr le_rfl) hu0
    rw [hf0_0] at hle
    dsimp [f0] at hle
    linarith

/-- One-sided heterogeneous-variance Bernstein upper-tail bound `(B.54)`. -/
private lemma bernstein_one_sided
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {X : Fin n → Ω → ℝ} {M ε : ℝ}
    (hindep : iIndepFun X μ)
    (hmeas : ∀ i, AEMeasurable (X i) μ)
    (hmean : ∀ i, μ[X i] = 0)
    (hbdd : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ M)
    (hε : 0 < ε) :
    μ.real {ω | ε < ∑ i : Fin n, X i ω} ≤
      Real.exp (-ε ^ 2 / (4 * (∑ i : Fin n, ∫ ω, (X i ω) ^ 2 ∂μ) + 4 * M * ε)) := by
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hempty : {ω : Ω | ε < ∑ i : Fin 0, X i ω} = ∅ := by
      ext ω; simp [not_lt_of_gt hε]
    rw [hempty, measureReal_empty]
    exact (Real.exp_pos _).le
  have i0 : Fin n := ⟨0, hn_pos⟩
  have hM_nn : 0 ≤ M := by
    obtain ⟨ω, hω⟩ := (hbdd i0).exists
    exact (abs_nonneg _).trans hω
  set σ2 : ℝ := ∑ i : Fin n, ∫ ω, (X i ω) ^ 2 ∂μ
  have hσ2_nn : 0 ≤ σ2 := Finset.sum_nonneg fun i _ => integral_nonneg fun ω => sq_nonneg _
  have hX_L2 : ∀ i : Fin n, MemLp (X i) 2 μ := fun i =>
    memLp_of_bounded (a := -M) (b := M)
      ((hbdd i).mono fun ω h => abs_le.mp h) (hmeas i).aestronglyMeasurable 2
  have hX_int : ∀ i : Fin n, Integrable (X i) μ := fun i => (hX_L2 i).integrable one_le_two
  rcases eq_or_lt_of_le hM_nn with hM0 | hM_pos
  · have hX0 : ∀ i : Fin n, X i =ᵐ[μ] 0 := fun i =>
      (hbdd i).mono fun ω h => abs_eq_zero.mp (le_antisymm (hM0 ▸ h) (abs_nonneg _))
    have hsum0 : ∀ᵐ ω ∂μ, ¬ (ε < ∑ i : Fin n, X i ω) := by
      filter_upwards [ae_all_iff.mpr hX0] with ω hω
      simp [hω, not_lt_of_gt hε]
    have hnull : μ {ω | ε < ∑ i : Fin n, X i ω} = 0 := by
      have hset : {ω | ε < ∑ i : Fin n, X i ω} = {a | ¬¬ε < ∑ i : Fin n, X i a} := by
        ext a; simp
      rw [hset]
      exact ae_iff.mp hsum0
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
    exact (Real.exp_pos _).le
  rcases eq_or_lt_of_le hσ2_nn with hσ0 | hσ_pos
  · have hXi0 : ∀ i : Fin n, X i =ᵐ[μ] 0 := by
      intro i
      have hi_le : ∫ ω, (X i ω) ^ 2 ∂μ ≤ 0 := by
        have := Finset.single_le_sum (f := fun j : Fin n => ∫ ω, (X j ω) ^ 2 ∂μ)
          (fun j _ => integral_nonneg fun ω => sq_nonneg (X j ω)) (Finset.mem_univ i)
        linarith
      have hi_eq : ∫ ω, (X i ω) ^ 2 ∂μ = 0 :=
        le_antisymm hi_le (integral_nonneg fun ω => sq_nonneg _)
      have hae_sq := (integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun ω => sq_nonneg (X i ω)) (hX_L2 i).integrable_sq).mp hi_eq
      exact hae_sq.mono fun ω hω => sq_eq_zero_iff.mp hω
    have hsum0 : ∀ᵐ ω ∂μ, ¬ (ε < ∑ i : Fin n, X i ω) := by
      filter_upwards [ae_all_iff.mpr hXi0] with ω hω
      simp [hω, not_lt_of_gt hε]
    have hnull : μ {ω | ε < ∑ i : Fin n, X i ω} = 0 := by
      have hset : {ω | ε < ∑ i : Fin n, X i ω} = {a | ¬¬ε < ∑ i : Fin n, X i a} := by
        ext a; simp
      rw [hset]
      exact ae_iff.mp hsum0
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
    exact (Real.exp_pos _).le
  -- Main case: `0 < M` and `0 < σ2`
  set D : ℝ := 2 * σ2 + 2 * M * ε
  have hD_pos : 0 < D := by positivity
  set t : ℝ := ε / D
  have ht_pos : 0 < t := div_pos hε hD_pos
  have htM : t * M ≤ 1 / 2 := by
    dsimp [t, D]
    rw [div_mul_eq_mul_div, div_le_iff₀ hD_pos]
    linarith
  have hmgf_i : ∀ i : Fin n, mgf (X i) μ t ≤ Real.exp (t ^ 2 * ∫ ω, (X i ω) ^ 2 ∂μ) := by
    intro i
    have hexp_int : Integrable (fun ω => Real.exp (t * X i ω)) μ :=
      integrable_exp_mul_of_mem_Icc (hmeas i)
        ((hbdd i).mono fun ω h => abs_le.mp h)
    have h12_int : Integrable (fun ω => 1 + t * X i ω) μ :=
      (integrable_const 1).add ((hX_int i).const_mul t)
    have h2_int : Integrable (fun ω => t ^ 2 * (X i ω) ^ 2) μ :=
      (hX_L2 i).integrable_sq.const_mul (t ^ 2)
    have hquad_int : Integrable (fun ω => (1 + t * X i ω) + t ^ 2 * (X i ω) ^ 2) μ :=
      h12_int.add h2_int
    have hpt : ∀ᵐ ω ∂μ, Real.exp (t * X i ω) ≤ (1 + t * X i ω) + t ^ 2 * (X i ω) ^ 2 := by
      filter_upwards [hbdd i] with ω hω
      have htx : t * X i ω ≤ 1 / 2 := by
        calc t * X i ω ≤ t * |X i ω| := mul_le_mul_of_nonneg_left (le_abs_self _) ht_pos.le
          _ ≤ t * M := mul_le_mul_of_nonneg_left hω ht_pos.le
          _ ≤ 1 / 2 := htM
      have hq := exp_le_one_add_add_sq htx
      linarith [show (t * X i ω) ^ 2 = t ^ 2 * (X i ω) ^ 2 from mul_pow t (X i ω) 2]
    have hle1 : mgf (X i) μ t ≤ 1 + t ^ 2 * ∫ ω, (X i ω) ^ 2 ∂μ := by
      calc mgf (X i) μ t = ∫ ω, Real.exp (t * X i ω) ∂μ := rfl
        _ ≤ ∫ ω, ((1 + t * X i ω) + t ^ 2 * (X i ω) ^ 2) ∂μ :=
            integral_mono_ae hexp_int hquad_int hpt
        _ = 1 + t ^ 2 * ∫ ω, (X i ω) ^ 2 ∂μ := by
            rw [integral_add h12_int h2_int,
              integral_add (integrable_const 1) ((hX_int i).const_mul t),
              integral_const, probReal_univ, smul_eq_mul, one_mul,
              integral_const_mul, hmean i, mul_zero, add_zero, integral_const_mul]
    exact hle1.trans (by linarith [Real.add_one_le_exp (t ^ 2 * ∫ ω, (X i ω) ^ 2 ∂μ)])
  -- Multiply MGF bounds via `iIndepFun.mgf_sum₀`
  let Y : Fin n → Ω → ℝ := fun i => (hmeas i).mk (X i)
  have hXY : ∀ i, X i =ᵐ[μ] Y i := fun i => (hmeas i).ae_eq_mk
  have hY_meas : ∀ i, Measurable (Y i) := fun i => (hmeas i).measurable_mk
  have hY_indep : iIndepFun Y μ := hindep.congr hXY
  have hY_exp_int : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun ω => Real.exp (t * Y i ω)) μ := by
    intro i _
    refine (integrable_exp_mul_of_mem_Icc (t := t) (hmeas i)
      ((hbdd i).mono fun ω h => abs_le.mp h)).congr ?_
    filter_upwards [hXY i] with ω hω
    rw [hω]
  have hsum_exp_int : Integrable (fun ω => Real.exp (t * (∑ i : Fin n, Y i) ω)) μ :=
    hY_indep.integrable_exp_mul_sum hY_meas hY_exp_int
  have hmgf_sum : mgf (∑ i : Fin n, Y i) μ t ≤ Real.exp (t ^ 2 * σ2) := by
    rw [hY_indep.mgf_sum hY_meas Finset.univ]
    calc (∏ i : Fin n, mgf (Y i) μ t)
        = ∏ i : Fin n, mgf (X i) μ t :=
          Finset.prod_congr rfl fun i _ => mgf_congr (hXY i).symm
      _ ≤ ∏ i : Fin n, Real.exp (t ^ 2 * ∫ ω, (X i ω) ^ 2 ∂μ) :=
          Finset.prod_le_prod₀ (fun _ _ => mgf_nonneg) fun i _ => hmgf_i i
      _ = Real.exp (t ^ 2 * σ2) := by
          rw [← Real.exp_sum, ← Finset.mul_sum]
  have hch := measure_ge_le_exp_mul_mgf (μ := μ) (X := ∑ i : Fin n, Y i) ε ht_pos.le hsum_exp_int
  have hset_Y : μ.real {ω | ε < ∑ i : Fin n, X i ω} ≤
      μ.real {ω | ε ≤ (∑ i : Fin n, Y i) ω} := by
    have hae_sum : ∀ᵐ ω ∂μ, (∑ i : Fin n, X i ω) = (∑ i : Fin n, Y i) ω := by
      filter_upwards [ae_all_iff.mpr hXY] with ω hω
      simp [hω]
    have hcongr : μ.real {ω | ε < ∑ i : Fin n, X i ω} =
        μ.real {ω | ε < (∑ i : Fin n, Y i) ω} := by
      rw [measureReal_def, measureReal_def]
      congr 1
      refine measure_congr ?_
      filter_upwards [hae_sum] with ω hω
      exact propext (by simp [hω])
    rw [hcongr]
    exact measureReal_mono (fun _ (h : ε < _) => le_of_lt h) (measure_ne_top μ _)
  have hexp_bound : -t * ε + t ^ 2 * σ2 ≤ -ε ^ 2 / (4 * σ2 + 4 * M * ε) := by
    have h2D : 4 * σ2 + 4 * M * ε = 2 * D := by dsimp [D]; ring
    rw [h2D]
    dsimp [t]
    have hdiff : (-ε / D * ε + (ε / D) ^ 2 * σ2) - (-ε ^ 2 / (2 * D)) =
        -(ε ^ 2 * (2 * M * ε)) / (2 * D ^ 2) := by
      field_simp [hD_pos.ne']
      ring
    have hneg : -(ε ^ 2 * (2 * M * ε)) / (2 * D ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
    have hrw : -(ε / D) * ε = -ε / D * ε := by ring
    linarith
  calc μ.real {ω | ε < ∑ i : Fin n, X i ω}
      ≤ μ.real {ω | ε ≤ (∑ i : Fin n, Y i) ω} := hset_Y
    _ ≤ Real.exp (-t * ε) * mgf (∑ i : Fin n, Y i) μ t := hch
    _ ≤ Real.exp (-t * ε) * Real.exp (t ^ 2 * σ2) :=
        mul_le_mul_of_nonneg_left hmgf_sum (Real.exp_pos _).le
    _ = Real.exp (-t * ε + t ^ 2 * σ2) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-ε ^ 2 / (4 * σ2 + 4 * M * ε)) := Real.exp_le_exp.mpr hexp_bound

/-- ECON Result (Bernstein's Inequality B.40).
Bernstein's two-sided exponential tail inequality `(B.40)`: if `X : Fin n → Ω → ℝ` are mutually
independent with `𝔼[X_i] = 0` and `|X_i| ≤ M` a.s., then for any `ε > 0`,
`μ {ω | ε < |∑_{i=1}^n X_i(ω)|} ≤ ofReal (2 * exp (-ε^2 / (4 * σ̄^2 + 4 * M * ε)))`
where `σ̄^2 = ∑_i 𝔼[X_i^2]`. -/
theorem result_bernstein_s_inequality_b
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {X : Fin n → Ω → ℝ} {M ε : ℝ}
    (hindep : iIndepFun X μ)
    (hmeas : ∀ i, AEMeasurable (X i) μ)
    (hmean : ∀ i, μ[X i] = 0)
    (hbdd : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ M)
    (hε : 0 < ε) :
    μ {ω | ε < |∑ i : Fin n, X i ω|} ≤
      ENNReal.ofReal
        (2 * Real.exp (-ε ^ 2 / (4 * (∑ i : Fin n, ∫ ω, (X i ω) ^ 2 ∂μ) + 4 * M * ε))) := by
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  have hpos := bernstein_one_sided hindep hmeas hmean hbdd hε
  let Xneg : Fin n → Ω → ℝ := fun i ω => -X i ω
  have hneg_indep : iIndepFun Xneg μ :=
    hindep.comp (fun _ x => -x) (fun _ => measurable_neg)
  have hneg_meas : ∀ i, AEMeasurable (Xneg i) μ := fun i => (hmeas i).neg
  have hneg_mean : ∀ i, μ[Xneg i] = 0 := fun i => by
    dsimp [Xneg]; rw [integral_neg, hmean i, neg_zero]
  have hneg_bdd : ∀ i, ∀ᵐ ω ∂μ, |Xneg i ω| ≤ M := fun i => by
    filter_upwards [hbdd i] with ω hω
    simpa [Xneg, abs_neg] using hω
  have hneg := bernstein_one_sided hneg_indep hneg_meas hneg_mean hneg_bdd hε
  have hsq_eq : (∑ i : Fin n, ∫ ω, (Xneg i ω) ^ 2 ∂μ) =
      ∑ i : Fin n, ∫ ω, (X i ω) ^ 2 ∂μ := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Xneg]
  rw [hsq_eq] at hneg
  have hunion : {ω : Ω | ε < |∑ i : Fin n, X i ω|} =
      {ω : Ω | ε < ∑ i : Fin n, X i ω} ∪ {ω : Ω | ε < ∑ i : Fin n, Xneg i ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, lt_abs, Xneg, Finset.sum_neg_distrib]
  rw [hunion]
  calc μ ({ω : Ω | ε < ∑ i : Fin n, X i ω} ∪ {ω : Ω | ε < ∑ i : Fin n, Xneg i ω})
      ≤ μ {ω : Ω | ε < ∑ i : Fin n, X i ω} + μ {ω : Ω | ε < ∑ i : Fin n, Xneg i ω} :=
        measure_union_le _ _
    _ = ENNReal.ofReal (μ.real {ω : Ω | ε < ∑ i : Fin n, X i ω}) +
          ENNReal.ofReal (μ.real {ω : Ω | ε < ∑ i : Fin n, Xneg i ω}) := by
        rw [measureReal_def, measureReal_def,
          ENNReal.ofReal_toReal (measure_ne_top μ _),
          ENNReal.ofReal_toReal (measure_ne_top μ _)]
    _ ≤ ENNReal.ofReal
          (Real.exp (-ε ^ 2 / (4 * (∑ i : Fin n, ∫ ω, (X i ω) ^ 2 ∂μ) + 4 * M * ε))) +
        ENNReal.ofReal
          (Real.exp (-ε ^ 2 / (4 * (∑ i : Fin n, ∫ ω, (X i ω) ^ 2 ∂μ) + 4 * M * ε))) :=
        add_le_add (ENNReal.ofReal_le_ofReal hpos) (ENNReal.ofReal_le_ofReal hneg)
    _ = ENNReal.ofReal
          (2 * Real.exp (-ε ^ 2 / (4 * (∑ i : Fin n, ∫ ω, (X i ω) ^ 2 ∂μ) + 4 * M * ε))) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]

/-! ### B.41: Bernstein's Inequality for Vectors -/

private lemma euclidean_norm_le_sum_abs {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    ‖v‖ ≤ ∑ j : Fin m, |v j| := by
  have hnn : 0 ≤ ∑ j : Fin m, |v j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨hnn, ?_⟩
  have hsq : (∑ j : Fin m, ‖v j‖ ^ 2) = ∑ j : Fin m, |v j| ^ 2 := by
    refine Finset.sum_congr rfl fun j _ => by simp [Real.norm_eq_abs]
  rw [hsq]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _

/-- ECON Result (Bernstein's Inequality for Vectors B.41).
Vector Bernstein inequality `(B.41)` under the book's coordinatewise bound `|X_{j,i}| ≤ M` a.s.:
if `X : Fin n → Ω → EuclideanSpace ℝ (Fin m)` are mutually independent across `i` with
`𝔼[X_i] = 0` and `|X_i(ω)_j| ≤ M` a.s. for all `i, j`, and `σ̄^2 = ⨆_j ∑_i 𝔼[X_{j,i}^2]`, then
for any `ε > 0`,
`μ {ω | ε < ‖∑_{i=1}^n X_i(ω)‖} ≤ ofReal (2 * m * exp (-ε^2 / (4 * m^2 * σ̄^2 + 4 * m * M * ε)))`. -/
theorem result_bernstein_s_inequality_vectors
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m n : ℕ}
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin m)} {M ε : ℝ}
    (hindep : iIndepFun X μ)
    (hmeas : ∀ i, AEMeasurable (X i) μ)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hbdd : ∀ i (j : Fin m), ∀ᵐ ω ∂μ, |X i ω j| ≤ M)
    (hε : 0 < ε) :
    μ {ω | ε < ‖∑ i : Fin n, X i ω‖} ≤
      ENNReal.ofReal (2 * (m : ℝ) * Real.exp
        (-ε ^ 2 / (4 * (m : ℝ) ^ 2 *
          (⨆ j : Fin m, ∑ i : Fin n, ∫ ω, (X i ω j) ^ 2 ∂μ) + 4 * (m : ℝ) * M * ε))) := by
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hzero : ∀ ω, ‖∑ i : Fin n, X i ω‖ = 0 := by
      intro ω
      rw [EuclideanSpace.norm_eq]
      simp
    have hempty : {ω : Ω | ε < ‖∑ i : Fin n, X i ω‖} = ∅ := by
      ext ω; simp [hzero ω, not_lt_of_gt hε]
    simp [hempty]
  have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm_pos
  set σ2_max : ℝ := ⨆ j : Fin m, ∑ i : Fin n, ∫ ω, (X i ω j) ^ 2 ∂μ
  have hσ2_j_le : ∀ j : Fin m, (∑ i : Fin n, ∫ ω, (X i ω j) ^ 2 ∂μ) ≤ σ2_max :=
    fun j => le_ciSup (f := fun k : Fin m => ∑ i : Fin n, ∫ ω, (X i ω k) ^ 2 ∂μ)
      (Finite.bddAbove_range _) j
  have hσ2_max_nn : 0 ≤ σ2_max :=
    (Finset.sum_nonneg fun i _ => integral_nonneg fun ω => sq_nonneg (X i ω ⟨0, hm_pos⟩)).trans
      (hσ2_j_le ⟨0, hm_pos⟩)
  -- Inclusion `{ε < ‖∑ X_i‖} ⊆ ⋃ j : Fin m, {ε / m < |∑_i X_{j,i}|}`
  have hsub : {ω : Ω | ε < ‖∑ i : Fin n, X i ω‖} ⊆
      ⋃ j : Fin m, {ω : Ω | ε / (m : ℝ) < |∑ i : Fin n, X i ω j|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hω ⊢
    by_contra hall
    push Not at hall
    have h1 := euclidean_norm_le_sum_abs (∑ i : Fin n, X i ω)
    have hcoord : ∀ j : Fin m, (∑ i : Fin n, X i ω) j = ∑ i : Fin n, X i ω j := fun j => by
      change EuclideanSpace.proj j (∑ i : Fin n, X i ω) = _
      rw [map_sum]
      rfl
    simp_rw [hcoord] at h1
    have h2 : (∑ j : Fin m, |∑ i : Fin n, X i ω j|) ≤ ∑ _j : Fin m, (ε / (m : ℝ)) :=
      Finset.sum_le_sum fun j _ => hall j
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ ε hm_r.ne'] at h2
    linarith
  -- Per-coordinate Bernstein bound
  have hcoord_bound : ∀ j : Fin m,
      μ {ω : Ω | ε / (m : ℝ) < |∑ i : Fin n, X i ω j|} ≤
        ENNReal.ofReal (2 * Real.exp
          (-ε ^ 2 / (4 * (m : ℝ) ^ 2 * σ2_max + 4 * (m : ℝ) * M * ε))) := by
    intro j
    let proj_j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := EuclideanSpace.proj j
    have hindep_j : iIndepFun (fun i ω => X i ω j) μ :=
      hindep.comp (fun _ v => proj_j v) (fun _ => proj_j.continuous.measurable)
    have hmeas_j : ∀ i, AEMeasurable (fun ω => X i ω j) μ :=
      fun i => proj_j.continuous.measurable.comp_aemeasurable (hmeas i)
    have hmean_j : ∀ i, (∫ ω, X i ω j ∂μ) = 0 := by
      intro i
      by_cases hint_i : Integrable (X i) μ
      · have hcomm := proj_j.integral_comp_comm hint_i
        change (∫ ω, proj_j (X i ω) ∂μ) = proj_j (∫ ω, X i ω ∂μ) at hcomm
        rw [hmean i, map_zero] at hcomm
        exact hcomm
      · -- Note `|X i ω j| ≤ M` for all `j` implies `X i` IS integrable!
        have hM_nn_i : 0 ≤ M := by
          obtain ⟨ω, hω⟩ := (hbdd i j).exists
          exact (abs_nonneg _).trans hω
        exfalso
        refine hint_i (Integrable.of_bound (hmeas i).aestronglyMeasurable ((m : ℝ) * M) ?_)
        filter_upwards [ae_all_iff.mpr (hbdd i)] with ω hω
        refine (euclidean_norm_le_sum_abs (X i ω)).trans ?_
        calc (∑ k : Fin m, |X i ω k|) ≤ ∑ _k : Fin m, M := Finset.sum_le_sum fun k _ => hω k
          _ = (m : ℝ) * M := by simp [Finset.sum_const, nsmul_eq_mul]
    have hb_j := result_bernstein_s_inequality_b hindep_j hmeas_j hmean_j
      (fun i => hbdd i j) (div_pos hε hm_r)
    refine hb_j.trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have h0a : (∑ i : Fin 0, ∫ ω, (X i ω j) ^ 2 ∂μ) = 0 := by simp
      have h0b : σ2_max = 0 := by simp [σ2_max]
      rw [h0a, h0b]
      have hrew : -(ε / (m : ℝ)) ^ 2 / (4 * 0 + 4 * M * (ε / (m : ℝ))) =
          -ε ^ 2 / (4 * (m : ℝ) ^ 2 * 0 + 4 * (m : ℝ) * M * ε) := by
        by_cases hM0 : M = 0
        · simp [hM0]
        · field_simp [hm_r.ne', hM0, hε.ne']
      rw [hrew]
    · have hM_nn : 0 ≤ M := by
        obtain ⟨ω, hω⟩ := (hbdd ⟨0, hn_pos⟩ j).exists
        exact (abs_nonneg _).trans hω
      set vj := ∑ i : Fin n, ∫ ω, (X i ω j) ^ 2 ∂μ
      have hvj_nn : 0 ≤ vj := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
      have hvj_le : vj ≤ σ2_max := hσ2_j_le j
      by_cases hd0 : 4 * vj + 4 * M * (ε / (m : ℝ)) = 0
      · -- Both `vj = 0` and `M = 0`
        have hM0 : M = 0 := by
          by_contra hM_ne
          have hM_pos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hM_ne)
          have : 0 < 4 * vj + 4 * M * (ε / (m : ℝ)) :=
            add_pos_of_nonneg_of_pos (by positivity) (by positivity)
          linarith
        subst hM0
        simp only [mul_zero, zero_mul, add_zero] at hd0 ⊢
        -- Wait: if `M = 0`, `X i ω k = 0` a.e. for all `i, k`, so `σ2_max = 0` too!
        have hσ0 : σ2_max = 0 := by
          refine le_antisymm ?_ hσ2_max_nn
          refine ciSup_le fun k => ?_
          have hk0 : ∀ i : Fin n, ∫ ω, (X i ω k) ^ 2 ∂μ = 0 := fun i => by
            refine integral_eq_zero_of_ae ?_
            filter_upwards [hbdd i k] with ω hω
            have hx0 : X i ω k = 0 := abs_eq_zero.mp (le_antisymm hω (abs_nonneg _))
            simp [hx0]
          simp [hk0]
        rw [hσ0, hd0]
        simp
      · have hd1_pos : 0 < 4 * vj + 4 * M * (ε / (m : ℝ)) :=
          lt_of_le_of_ne (by positivity) (Ne.symm hd0)
        have hd2_pos : 0 < 4 * (m : ℝ) ^ 2 * σ2_max + 4 * (m : ℝ) * M * ε := by
          have : (m : ℝ) ^ 2 * (4 * vj + 4 * M * (ε / (m : ℝ))) ≤
              4 * (m : ℝ) ^ 2 * σ2_max + 4 * (m : ℝ) * M * ε := by
            have hmul : 4 * (m : ℝ) ^ 2 * M * (ε / (m : ℝ)) = 4 * (m : ℝ) * M * ε := by
              field_simp [hm_r.ne']
            nlinarith
          exact lt_of_lt_of_le (by positivity) this
        have hrew1 : -(ε / (m : ℝ)) ^ 2 / (4 * vj + 4 * M * (ε / (m : ℝ))) =
            -(ε ^ 2 / (4 * (m : ℝ) ^ 2 * vj + 4 * (m : ℝ) * M * ε)) := by
          have hden : (m : ℝ) ^ 2 * (4 * vj + 4 * M * (ε / (m : ℝ))) =
              4 * (m : ℝ) ^ 2 * vj + 4 * (m : ℝ) * M * ε := by
            field_simp [hm_r.ne']
          rw [neg_div, div_pow, div_div, hden]
        rw [hrew1, neg_div, neg_le_neg_iff]
        have hd1'_pos : 0 < 4 * (m : ℝ) ^ 2 * vj + 4 * (m : ℝ) * M * ε := by
          have hden : (m : ℝ) ^ 2 * (4 * vj + 4 * M * (ε / (m : ℝ))) =
              4 * (m : ℝ) ^ 2 * vj + 4 * (m : ℝ) * M * ε := by
            field_simp [hm_r.ne']
          rw [← hden]
          positivity
        exact div_le_div_of_nonneg_left (sq_nonneg ε) hd1'_pos (by nlinarith)
  calc μ {ω : Ω | ε < ‖∑ i : Fin n, X i ω‖}
      ≤ μ (⋃ j : Fin m, {ω : Ω | ε / (m : ℝ) < |∑ i : Fin n, X i ω j|}) :=
        measure_mono hsub
    _ ≤ ∑ j : Fin m, μ {ω : Ω | ε / (m : ℝ) < |∑ i : Fin n, X i ω j|} :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ _j : Fin m, ENNReal.ofReal (2 * Real.exp
          (-ε ^ 2 / (4 * (m : ℝ) ^ 2 * σ2_max + 4 * (m : ℝ) * M * ε))) :=
        Finset.sum_le_sum fun j _ => hcoord_bound j
    _ = ENNReal.ofReal (2 * (m : ℝ) * Real.exp
          (-ε ^ 2 / (4 * (m : ℝ) ^ 2 * σ2_max + 4 * (m : ℝ) * M * ε))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_nsmul,
          nsmul_eq_mul]
        congr 1
        ring

/-! ### B.42: von Bahr-Esseen Inequality -/

/-- Subadditivity `(∑_{i ∈ s} a_i)^r ≤ ∑_{i ∈ s} a_i^r` for `0 ≤ r ≤ 1` and `0 ≤ a_i`. -/
private lemma rpow_finset_sum_le_sum_rpow {ι : Type*} (s : Finset ι) {f : ι → ℝ} {r : ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (∑ i ∈ s, f i) ^ r ≤ ∑ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hr0.ne']
  | insert i s hi ih =>
    have hf_s : ∀ j ∈ s, 0 ≤ f j := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hfi : 0 ≤ f i := hf i (Finset.mem_insert_self i s)
    have hsum_nn : 0 ≤ ∑ j ∈ s, f j := Finset.sum_nonneg hf_s
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (Real.rpow_add_le_add_rpow hfi hsum_nn hr0.le hr1).trans
      (add_le_add_right (ih hf_s) _)

/-- Core scalar inequality for von Bahr-Esseen (`1 < r ≤ 2`):
`|1 + t|^r ≤ 1 + r * t + 2 * |t|^r` for all `t : ℝ`. -/
private lemma one_add_abs_rpow_le {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) (t : ℝ) :
    |1 + t| ^ r ≤ 1 + r * t + 2 * |t| ^ r := by
  have hr0 : 0 < r := by linarith
  have hr_sub_pos : 0 < r - 1 := by linarith
  have hr_sub_le1 : r - 1 ≤ 1 := by linarith
  rcases le_or_gt 0 t with ht0 | ht_neg
  · -- Case `0 ≤ t`
    rw [abs_of_nonneg (by linarith), abs_of_nonneg ht0]
    let φ : ℝ → ℝ := fun u => 1 + r * u + u ^ r - (1 + u) ^ r
    have hφ_cont : ContinuousOn φ (Set.Ici 0) :=
      (((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).add
        (continuousOn_id.rpow_const fun _ _ => Or.inr hr0.le)).sub
        ((continuousOn_const.add continuousOn_id).rpow_const fun _ _ => Or.inr hr0.le))
    have hφ_deriv : ∀ u > 0, HasDerivAt φ
        (r + r * u ^ (r - 1) - r * (1 + u) ^ (r - 1)) u := by
      intro u hu
      have hd1 : HasDerivAt (fun x => 1 + r * x) r u := by
        have h := (hasDerivAt_const u (1 : ℝ)).fun_add ((hasDerivAt_id u).const_mul r)
        exact h.congr_deriv (by ring)
      have hd2 : HasDerivAt (fun x => x ^ r) (r * u ^ (r - 1)) u := by
        simpa using (hasDerivAt_id u).rpow_const (p := r) (Or.inl hu.ne')
      have hd3 : HasDerivAt (fun x => (1 + x) ^ r) (r * (1 + u) ^ (r - 1)) u := by
        have h := ((hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id u)).rpow_const
          (p := r) (Or.inl (by dsimp; linarith))
        exact h.congr_deriv (by dsimp; ring)
      exact (hd1.fun_add hd2).fun_sub hd3
    have hφ_mono : MonotoneOn φ (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hφ_cont
        (fun u hu => (hφ_deriv u (mem_Ioi.mp (by rwa [interior_Ici] at hu))).differentiableAt.differentiableWithinAt)
        fun u hu => ?_
      rw [interior_Ici] at hu
      have hu_pos : 0 < u := mem_Ioi.mp hu
      rw [(hφ_deriv u hu_pos).deriv]
      have hsub := Real.rpow_add_le_add_rpow zero_le_one hu_pos.le hr_sub_pos.le hr_sub_le1
      rw [Real.one_rpow] at hsub
      nlinarith
    have h0 : φ 0 ≤ φ t := hφ_mono (Set.mem_Ici.mpr le_rfl) ht0 ht0
    have hφ0 : φ 0 = 0 := by simp [φ, Real.zero_rpow hr0.ne']
    rw [hφ0] at h0
    dsimp [φ] at h0
    have htr_nn : 0 ≤ t ^ r := Real.rpow_nonneg ht0 r
    linarith
  · -- Case `t < 0`: set `s = -t > 0`
    set s : ℝ := -t
    have hs_pos : 0 < s := by dsimp [s]; linarith
    have ht_eq : t = -s := by dsimp [s]; ring
    rw [ht_eq, abs_neg, abs_of_pos hs_pos]
    rcases le_or_gt s 1 with hs1 | hs_gt1
    · -- Case `0 < s ≤ 1`: `1 + (-s) = 1 - s ≥ 0`
      rw [show 1 + -s = 1 - s from by ring, abs_of_nonneg (by linarith)]
      let ψ : ℝ → ℝ := fun u => 1 - r * u + 2 * u ^ r - (1 - u) ^ r
      have hψ_cont : ContinuousOn ψ (Set.Icc 0 1) :=
        (((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).add
          (continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ => Or.inr hr0.le))).sub
          ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ => Or.inr hr0.le))
      have hψ_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt ψ
          (-r + 2 * (r * u ^ (r - 1)) + r * (1 - u) ^ (r - 1)) u := by
        intro u hu
        have hd1 : HasDerivAt (fun x => 1 - r * x) (-r) u := by
          have h := (hasDerivAt_const u (1 : ℝ)).fun_sub ((hasDerivAt_id u).const_mul r)
          exact h.congr_deriv (by ring)
        have hd2 : HasDerivAt (fun x => 2 * x ^ r) (2 * (r * u ^ (r - 1))) u := by
          have h := ((hasDerivAt_id u).rpow_const (p := r) (Or.inl hu.1.ne')).const_mul 2
          exact h.congr_deriv (by dsimp; ring)
        have hd3 : HasDerivAt (fun x => (1 - x) ^ r) (-(r * (1 - u) ^ (r - 1))) u := by
          have hsub_d : HasDerivAt (fun x => 1 - x) (-1) u := by
            have h := (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
            exact h.congr_deriv (by ring)
          have hrp := hsub_d.rpow_const (p := r) (Or.inl (by linarith [hu.2]))
          exact hrp.congr_deriv (by ring)
        exact ((hd1.fun_add hd2).fun_sub hd3).congr_deriv (by ring)
      have hψ_mono : MonotoneOn ψ (Set.Icc 0 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hψ_cont
          (fun u hu => (hψ_deriv u (by rwa [interior_Icc] at hu)).differentiableAt.differentiableWithinAt)
          fun u hu => ?_
        rw [interior_Icc] at hu
        rw [(hψ_deriv u hu).deriv]
        have hu1 : 0 < u := hu.1
        have hu2 : u < 1 := hu.2
        have h1 : 1 ≤ u ^ (r - 1) + (1 - u) ^ (r - 1) := by
          have h := Real.rpow_add_le_add_rpow (a := u) (b := 1 - u)
            hu1.le (by linarith) hr_sub_pos.le hr_sub_le1
          have hsum1 : u + (1 - u) = 1 := by ring
          rwa [hsum1, Real.one_rpow] at h
        have hu_nn : 0 ≤ u ^ (r - 1) := Real.rpow_nonneg hu1.le _
        nlinarith
      have hle := hψ_mono (Set.left_mem_Icc.mpr zero_le_one) ⟨hs_pos.le, hs1⟩ hs_pos.le
      have hψ0 : ψ 0 = 0 := by simp [ψ, Real.zero_rpow hr0.ne']
      rw [hψ0] at hle
      dsimp [ψ] at hle
      linarith
    · -- Case `1 < s`: `|1 + (-s)| = s - 1`
      have habs : |1 + -s| = s - 1 := by
        rw [show 1 + -s = -(s - 1) from by ring, abs_neg, abs_of_pos (by linarith)]
      rw [habs]
      let h : ℝ → ℝ := fun u => 1 - r * u + 2 * u ^ r - (u - 1) ^ r
      have hh_cont : ContinuousOn h (Set.Ici 1) :=
        (((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).add
          (continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ => Or.inr hr0.le))).sub
          ((continuousOn_id.sub continuousOn_const).rpow_const fun _ _ => Or.inr hr0.le))
      have hh_deriv : ∀ u > 1, HasDerivAt h
          (-r + 2 * (r * u ^ (r - 1)) - r * (u - 1) ^ (r - 1)) u := by
        intro u hu
        have hu0 : (u : ℝ) ≠ 0 := by linarith
        have hd1 : HasDerivAt (fun x => 1 - r * x) (-r) u := by
          have hd := (hasDerivAt_const u (1 : ℝ)).fun_sub ((hasDerivAt_id u).const_mul r)
          exact hd.congr_deriv (by ring)
        have hd2 : HasDerivAt (fun x => 2 * x ^ r) (2 * (r * u ^ (r - 1))) u := by
          have hd := ((hasDerivAt_id u).rpow_const (p := r) (Or.inl hu0)).const_mul 2
          exact hd.congr_deriv (by dsimp; ring)
        have hd3 : HasDerivAt (fun x => (x - 1) ^ r) (r * (u - 1) ^ (r - 1)) u := by
          have hsub_d : HasDerivAt (fun x => x - 1) 1 u := by
            have hd := (hasDerivAt_id u).fun_sub (hasDerivAt_const u (1 : ℝ))
            exact hd.congr_deriv (by ring)
          have hrp := hsub_d.rpow_const (p := r) (Or.inl (by linarith))
          exact hrp.congr_deriv (by ring)
        exact (hd1.fun_add hd2).fun_sub hd3
      have hh_mono : MonotoneOn h (Set.Ici 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 1) hh_cont
          (fun u hu => (hh_deriv u (mem_Ioi.mp (by rwa [interior_Ici] at hu))).differentiableAt.differentiableWithinAt)
          fun u hu => ?_
        rw [interior_Ici] at hu
        have hu1 : 1 < u := mem_Ioi.mp hu
        rw [(hh_deriv u hu1).deriv]
        have hge1 : 1 ≤ u ^ (r - 1) := Real.one_le_rpow hu1.le hr_sub_pos.le
        have hle_u : (u - 1) ^ (r - 1) ≤ u ^ (r - 1) :=
          Real.rpow_le_rpow (by linarith) (by linarith) hr_sub_pos.le
        nlinarith
      have hle := hh_mono (Set.mem_Ici.mpr le_rfl) hs_gt1.le hs_gt1.le
      have hh1 : h 1 = 3 - r := by
        simp [h, Real.zero_rpow hr0.ne']
        ring
      rw [hh1] at hle
      dsimp [h] at hle
      linarith

/-- Homogeneous two-variable inequality for von Bahr-Esseen (`1 < r ≤ 2`). -/
private lemma abs_add_rpow_le_bahr_esseen {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) (a b : ℝ) :
    |a + b| ^ r ≤ |a| ^ r + r * |a| ^ (r - 1) * (if 0 ≤ a then 1 else -1) * b + 2 * |b| ^ r := by
  have hr0 : 0 < r := by linarith
  have hr_sub_pos : 0 < r - 1 := by linarith
  rcases eq_or_ne a 0 with rfl | ha
  · simp only [zero_add, abs_zero, Real.zero_rpow hr0.ne', Real.zero_rpow hr_sub_pos.ne',
      mul_zero, zero_mul]
    linarith [Real.rpow_nonneg (abs_nonneg b) r]
  · have ha_pos : 0 < |a| := abs_pos.mpr ha
    have har_pos : 0 < |a| ^ r := Real.rpow_pos_of_pos ha_pos r
    set t : ℝ := b / a
    have hmain := mul_le_mul_of_nonneg_left (one_add_abs_rpow_le hr1 hr2 t) har_pos.le
    have hab : |a + b| ^ r = |a| ^ r * |1 + t| ^ r := by
      have h1 : a + b = a * (1 + t) := by dsimp [t]; field_simp [ha]
      rw [h1, abs_mul, Real.mul_rpow ha_pos.le (abs_nonneg _)]
    have hbt : |a| ^ r * |t| ^ r = |b| ^ r := by
      rw [← Real.mul_rpow ha_pos.le (abs_nonneg _), ← abs_mul]
      congr 2
      dsimp [t]; field_simp [ha]
    have hlin : |a| ^ r * (r * t) = r * |a| ^ (r - 1) * (if 0 ≤ a then 1 else -1) * b := by
      have har_split : |a| ^ r = |a| ^ (r - 1) * |a| := by
        conv_lhs => rw [show r = (r - 1) + 1 from by ring, Real.rpow_add ha_pos, Real.rpow_one]
      rw [har_split]
      rcases lt_or_gt_of_ne ha with ha_neg | ha_gt
      · have hcond : ¬ 0 ≤ a := not_le.mpr ha_neg
        rw [ite_eq_right_iff.mpr fun h => absurd h hcond, abs_of_neg ha_neg]
        dsimp [t]
        field_simp [ha]
      · rw [ite_eq_left_iff.mpr fun h => absurd ha_gt.le h, abs_of_pos ha_gt]
        dsimp [t]
        field_simp [ha]
    linarith

/-- ECON Result (Bahr-Esseen Inequality B.42).
von Bahr-Esseen inequality `(B.42)`: if `0 < r ≤ 2` and `X : Fin n → Ω → ℝ` are mutually
independent real random variables in `L^r(μ)` with `𝔼[X_i] = 0`, then
`𝔼|∑_{i=1}^n X_i|^r ≤ 2 * ∑_{i=1}^n 𝔼|X_i|^r`. -/
theorem result_bahr_esseen_inequality_b
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {X : Fin n → Ω → ℝ} {r : ℝ}
    (hr0 : 0 < r) (hr2 : r ≤ 2)
    (hindep : iIndepFun X μ)
    (hLp : ∀ i, MemLp (X i) (ENNReal.ofReal r) μ)
    (hmean : ∀ i, μ[X i] = 0) :
    ∫ ω, |∑ i : Fin n, X i ω| ^ r ∂μ ≤ 2 * ∑ i : Fin n, ∫ ω, |X i ω| ^ r ∂μ := by
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  have hInt_r : ∀ i : Fin n, Integrable (fun ω => |X i ω| ^ r) μ := by
    intro i
    have h := (hLp i).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hr0).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hr0.le] at h
    simpa only [Real.norm_eq_abs] using h
  rcases le_or_gt r 1 with hr1 | hr1
  · -- Regime `0 < r ≤ 1`: pointwise `c_r` subadditivity
    have hpt : ∀ ω, |∑ i : Fin n, X i ω| ^ r ≤ ∑ i : Fin n, |X i ω| ^ r := by
      intro ω
      calc |∑ i : Fin n, X i ω| ^ r
          ≤ (∑ i : Fin n, |X i ω|) ^ r :=
            Real.rpow_le_rpow (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) hr0.le
        _ ≤ ∑ i : Fin n, |X i ω| ^ r :=
            rpow_finset_sum_le_sum_rpow Finset.univ (fun _ _ => abs_nonneg _) hr0 hr1
    have hcont : Continuous (fun x : ℝ => |x| ^ r) :=
      continuous_abs.rpow_const fun _ => Or.inr hr0.le
    have hsum_aem : AEStronglyMeasurable (fun ω => ∑ i : Fin n, X i ω) μ := by
      have heq : (fun ω => ∑ i : Fin n, X i ω) = ∑ i : Fin n, X i := by ext ω; simp
      rw [heq]
      exact Finset.aestronglyMeasurable_sum Finset.univ fun i _ => (hLp i).aestronglyMeasurable
    have hLHS_int : Integrable (fun ω => |∑ i : Fin n, X i ω| ^ r) μ := by
      refine (integrable_finsetSum Finset.univ fun i _ => hInt_r i).mono'
        (hcont.comp_aestronglyMeasurable hsum_aem) (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]
      exact hpt ω
    have h1 : ∫ ω, |∑ i : Fin n, X i ω| ^ r ∂μ ≤ ∑ i : Fin n, ∫ ω, |X i ω| ^ r ∂μ := by
      rw [← integral_finsetSum Finset.univ fun i _ => hInt_r i]
      exact integral_mono hLHS_int (integrable_finsetSum Finset.univ fun i _ => hInt_r i) hpt
    have hnn : 0 ≤ ∑ i : Fin n, ∫ ω, |X i ω| ^ r ∂μ :=
      Finset.sum_nonneg fun i _ => integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) r
    linarith
  · -- Regime `1 < r ≤ 2`: pass to measurable `Y_i` and induct on `s : Finset (Fin n)`
    let Y : Fin n → Ω → ℝ := fun i => (hLp i).aestronglyMeasurable.mk (X i)
    have hXY : ∀ i, X i =ᵐ[μ] Y i := fun i => (hLp i).aestronglyMeasurable.ae_eq_mk
    have hY_meas : ∀ i, Measurable (Y i) :=
      fun i => (hLp i).aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hY_indep : iIndepFun Y μ := hindep.congr hXY
    have hY_Lp : ∀ i, MemLp (Y i) (ENNReal.ofReal r) μ := fun i => by
      rw [MemLp, ← eLpNorm_congr_ae (hXY i)]
      exact hLp i
    have hY_mean : ∀ i, μ[Y i] = 0 := fun i =>
      (integral_congr_ae (hXY i).symm).trans (hmean i)
    have hY_int1 : ∀ i, Integrable (Y i) μ := fun i =>
      (hY_Lp i).integrable (by rw [ENNReal.one_le_ofReal]; exact hr1.le)
    have hY_int_r : ∀ i, Integrable (fun ω => |Y i ω| ^ r) μ := fun i => by
      refine (hInt_r i).congr ?_
      filter_upwards [hXY i] with ω hω
      rw [hω]
    have hfinset : ∀ s : Finset (Fin n),
        ∫ ω, |∑ i ∈ s, Y i ω| ^ r ∂μ ≤ 2 * ∑ i ∈ s, ∫ ω, |Y i ω| ^ r ∂μ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [Real.zero_rpow hr0.ne']
      | insert i₀ s hi₀ ih =>
        let S : Ω → ℝ := fun ω => ∑ j ∈ s, Y j ω
        have hS_eq : S = ∑ j ∈ s, Y j := by ext ω; simp [S]
        have hS_meas : Measurable S := Finset.measurable_sum s fun j _ => hY_meas j
        have hS_Lp : MemLp S (ENNReal.ofReal r) μ :=
          memLp_finsetSum s fun j _ => hY_Lp j
        have hS_int_r : Integrable (fun ω => |S ω| ^ r) μ := by
          have h := hS_Lp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hr0).ne'
            ENNReal.ofReal_ne_top
          rw [ENNReal.toReal_ofReal hr0.le] at h
          simpa only [Real.norm_eq_abs] using h
        have hSY_Lp : MemLp (fun ω => S ω + Y i₀ ω) (ENNReal.ofReal r) μ :=
          hS_Lp.add (hY_Lp i₀)
        have hSY_int_r : Integrable (fun ω => |S ω + Y i₀ ω| ^ r) μ := by
          have h := hSY_Lp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hr0).ne'
            ENNReal.ofReal_ne_top
          rw [ENNReal.toReal_ofReal hr0.le] at h
          simpa only [Real.norm_eq_abs] using h
        have hind_SY : IndepFun S (Y i₀) μ := by
          rw [hS_eq]
          exact hY_indep.indepFun_finsetSum_of_notMem hY_meas hi₀
        let ψ : ℝ → ℝ := fun u => r * |u| ^ (r - 1) * (if 0 ≤ u then 1 else -1)
        have hψ_meas : Measurable ψ :=
          ((measurable_const.mul (continuous_abs.measurable.pow_const (r - 1))).mul
            (Measurable.ite (measurableSet_le measurable_const measurable_id)
              measurable_const measurable_const))
        have hψS_int : Integrable (fun ω => ψ (S ω)) μ := by
          refine ((integrable_const r).add (hS_int_r.const_mul r)).mono'
            (hψ_meas.comp hS_meas).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
          change |ψ (S ω)| ≤ r + r * |S ω| ^ r
          dsimp [ψ]
          have hsign : |if 0 ≤ S ω then (1 : ℝ) else -1| = 1 := by split_ifs <;> norm_num
          rw [abs_mul, abs_mul, hsign, mul_one, abs_of_pos hr0,
            abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
          by_cases h1 : |S ω| ≤ 1
          · have hle1 : |S ω| ^ (r - 1) ≤ 1 := Real.rpow_le_one (abs_nonneg _) h1 (by linarith)
            have hnn : 0 ≤ |S ω| ^ r := Real.rpow_nonneg (abs_nonneg _) r
            nlinarith
          · have hgt1 : 1 < |S ω| := not_le.mp h1
            have hle_r : |S ω| ^ (r - 1) ≤ |S ω| ^ r :=
              Real.rpow_le_rpow_of_exponent_le hgt1.le (by linarith)
            nlinarith
        have hind_ψY : IndepFun (ψ ∘ S) (Y i₀) μ := hind_SY.comp hψ_meas measurable_id
        have hcross_int : Integrable (fun ω => ψ (S ω) * Y i₀ ω) μ :=
          hind_ψY.integrable_mul hψS_int (hY_int1 i₀)
        have hcross_zero : ∫ ω, ψ (S ω) * Y i₀ ω ∂μ = 0 := by
          have heq := hind_ψY.integral_fun_mul_eq_mul_integral hψS_int.aestronglyMeasurable
            (hY_int1 i₀).aestronglyMeasurable
          simp only [Function.comp_apply, hY_mean i₀, mul_zero] at heq
          exact heq
        have hpt : ∀ ω, |∑ i ∈ insert i₀ s, Y i ω| ^ r ≤
            (|S ω| ^ r + ψ (S ω) * Y i₀ ω) + 2 * |Y i₀ ω| ^ r := by
          intro ω
          rw [Finset.sum_insert hi₀, add_comm (Y i₀ ω) (S ω)]
          exact abs_add_rpow_le_bahr_esseen hr1 hr2 (S ω) (Y i₀ ω)
        have h12_int : Integrable (fun ω => |S ω| ^ r + ψ (S ω) * Y i₀ ω) μ :=
          hS_int_r.add hcross_int
        have h3_int : Integrable (fun ω => 2 * |Y i₀ ω| ^ r) μ := (hY_int_r i₀).const_mul 2
        have hRHS_int : Integrable (fun ω =>
            (|S ω| ^ r + ψ (S ω) * Y i₀ ω) + 2 * |Y i₀ ω| ^ r) μ :=
          h12_int.add h3_int
        have hLHS_ins : Integrable (fun ω => |∑ i ∈ insert i₀ s, Y i ω| ^ r) μ := by
          refine hSY_int_r.congr (Eventually.of_forall fun ω => ?_)
          dsimp
          rw [Finset.sum_insert hi₀, add_comm]
        calc ∫ ω, |∑ i ∈ insert i₀ s, Y i ω| ^ r ∂μ
            ≤ ∫ ω, ((|S ω| ^ r + ψ (S ω) * Y i₀ ω) + 2 * |Y i₀ ω| ^ r) ∂μ :=
              integral_mono hLHS_ins hRHS_int hpt
          _ = (∫ ω, |S ω| ^ r ∂μ) + 2 * ∫ ω, |Y i₀ ω| ^ r ∂μ := by
              rw [integral_add h12_int h3_int,
                integral_add hS_int_r hcross_int, hcross_zero, add_zero, integral_const_mul]
          _ ≤ 2 * (∑ i ∈ s, ∫ ω, |Y i ω| ^ r ∂μ) + 2 * ∫ ω, |Y i₀ ω| ^ r ∂μ :=
              add_le_add_left ih _
          _ = 2 * ∑ i ∈ insert i₀ s, ∫ ω, |Y i ω| ^ r ∂μ := by
              rw [Finset.sum_insert hi₀]; ring
    have hLHS_congr : (∫ ω, |∑ i : Fin n, X i ω| ^ r ∂μ) =
        ∫ ω, |∑ i : Fin n, Y i ω| ^ r ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_all_iff.mpr hXY] with ω hω
      simp [hω]
    have hRHS_congr : (∑ i : Fin n, ∫ ω, |X i ω| ^ r ∂μ) =
        ∑ i : Fin n, ∫ ω, |Y i ω| ^ r ∂μ := by
      refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
      filter_upwards [hXY i] with ω hω
      rw [hω]
    rw [hLHS_congr, hRHS_congr]
    exact hfinset Finset.univ

/-- ECON Result (Bahr-Esseen Inequality B.42).
The `0 < r ≤ 1` regime of `(B.42)`: Loève's `c_r` inequality
gives `𝔼|∑ X_i|^r ≤ ∑ 𝔼|X_i|^r ≤ 2 ∑ 𝔼|X_i|^r` for arbitrary `L^r` random variables, with no
independence, no centring (the mean need not exist), and on any measure space. -/
theorem result_bahr_esseen_inequality_b_le_one
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {X : Fin n → Ω → ℝ} {r : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hLp : ∀ i, MemLp (X i) (ENNReal.ofReal r) μ) :
    ∫ ω, |∑ i : Fin n, X i ω| ^ r ∂μ ≤ ∑ i : Fin n, ∫ ω, |X i ω| ^ r ∂μ ∧
      ∫ ω, |∑ i : Fin n, X i ω| ^ r ∂μ ≤ 2 * ∑ i : Fin n, ∫ ω, |X i ω| ^ r ∂μ := by
  have hInt_r : ∀ i : Fin n, Integrable (fun ω => |X i ω| ^ r) μ := by
    intro i
    have h := (hLp i).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hr0).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hr0.le] at h
    simpa only [Real.norm_eq_abs] using h
  have hsub : ∀ (s : Finset (Fin n)) (f : Fin n → ℝ), (∀ i ∈ s, 0 ≤ f i) →
      (∑ i ∈ s, f i) ^ r ≤ ∑ i ∈ s, (f i) ^ r := by
    classical
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp [Real.zero_rpow hr0.ne']
    | insert i s hi ih =>
      have hf_s : ∀ j ∈ s, 0 ≤ f j := fun j hj => hf j (Finset.mem_insert_of_mem hj)
      have hfi : 0 ≤ f i := hf i (Finset.mem_insert_self i s)
      have hsum_nn : 0 ≤ ∑ j ∈ s, f j := Finset.sum_nonneg hf_s
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (Real.rpow_add_le_add_rpow hfi hsum_nn hr0.le hr1).trans
        (add_le_add_right (ih hf_s) _)
  have hpt : ∀ ω, |∑ i : Fin n, X i ω| ^ r ≤ ∑ i : Fin n, |X i ω| ^ r := fun ω =>
    (Real.rpow_le_rpow (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) hr0.le).trans
      (hsub Finset.univ (fun i => |X i ω|) (fun _ _ => abs_nonneg _))
  have hcont : Continuous (fun x : ℝ => |x| ^ r) :=
    continuous_abs.rpow_const fun _ => Or.inr hr0.le
  have hsum_aem : AEStronglyMeasurable (fun ω => ∑ i : Fin n, X i ω) μ := by
    have heq : (fun ω => ∑ i : Fin n, X i ω) = ∑ i : Fin n, X i := by ext ω; simp
    rw [heq]
    exact Finset.aestronglyMeasurable_sum Finset.univ fun i _ => (hLp i).aestronglyMeasurable
  have hLHS_int : Integrable (fun ω => |∑ i : Fin n, X i ω| ^ r) μ := by
    refine (integrable_finsetSum Finset.univ fun i _ => hInt_r i).mono'
      (hcont.comp_aestronglyMeasurable hsum_aem) (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]
    exact hpt ω
  have h1 : ∫ ω, |∑ i : Fin n, X i ω| ^ r ∂μ ≤ ∑ i : Fin n, ∫ ω, |X i ω| ^ r ∂μ := by
    rw [← integral_finsetSum Finset.univ fun i _ => hInt_r i]
    exact integral_mono hLHS_int (integrable_finsetSum Finset.univ fun i _ => hInt_r i) hpt
  have hnn : 0 ≤ ∑ i : Fin n, ∫ ω, |X i ω| ^ r ∂μ :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) r
  exact ⟨h1, by linarith⟩

/-! ### Definition B.4 & B.43: Rademacher Random Variables and Exponential Inequality -/

/-- ECON Definition (B.4 Rademacher random variable).
A real random variable `ε : Ω → ℝ` is Rademacher under `μ` if its pushforward law is
`½ δ₁ + ½ δ₋₁` (`HasLaw ε radLaw μ`). -/
def IsRademacher {Ω : Type*} [MeasurableSpace Ω] (ε : Ω → ℝ) (μ : Measure Ω) : Prop :=
  HasLaw ε radLaw μ

private lemma isRademacher_ae_pm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ε : Ω → ℝ} (hε : IsRademacher ε μ) :
    ∀ᵐ ω ∂μ, ε ω = 1 ∨ ε ω = -1 := by
  have hpm : ∀ᵐ x ∂(μ.map ε), x = 1 ∨ x = -1 := by
    rw [hε.map_eq]
    exact radLaw_ae_pm
  exact (ae_map_iff hε.aemeasurable
    (by measurability : MeasurableSet {x : ℝ | x = 1 ∨ x = -1})).mp hpm

private lemma isRademacher_integral_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {ε : Ω → ℝ} (hε : IsRademacher ε μ) :
    ∫ ω, ε ω ∂μ = 0 := by
  have h := integral_map hε.aemeasurable (f := (id : ℝ → ℝ))
    (by rw [hε.map_eq]; exact aestronglyMeasurable_id)
  rw [hε.map_eq] at h
  simpa using h.symm.trans radLaw_integral_id

private lemma isRademacher_mgf_eq_cosh {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ε : Ω → ℝ} (hε : IsRademacher ε μ) (a : ℝ) :
    mgf ε μ a = Real.cosh a := by
  rw [← mgf_id_map hε.aemeasurable, hε.map_eq, mgf]
  simp only [id_eq]
  rw [radLaw_integral (fun x => Real.exp (a * x)), Real.cosh_eq]
  ring_nf

/-- Joint pushforward of `n` mutually independent Rademacher variables equals `signVec n`. -/
private lemma iIndepFun_isRademacher_map_eq_signVec
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {ε : Fin n → Ω → ℝ} (hindep : iIndepFun ε μ) (hrad : ∀ i, IsRademacher (ε i) μ) :
    μ.map (fun ω i => ε i ω) = signVec n := by
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  have hpi := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hrad i).aemeasurable)).mp hindep
  rw [hpi, signVec]
  exact congrArg Measure.pi (funext fun i => (hrad i).map_eq)

/-- ECON Result (Exponential Inequality B.43).
Sub-Gaussian exponential moment inequality `(B.43)` for mutually independent Rademacher random
variables `ε : Fin n → Ω → ℝ` and real constants `a : Fin n → ℝ`:
`𝔼[exp (∑_{i=1}^n a_i * ε_i)] ≤ exp ((∑_{i=1}^n a_i^2) / 2)`. -/
theorem result_exponential_inequality_b_43
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {ε : Fin n → Ω → ℝ} (hindep : iIndepFun ε μ) (hrad : ∀ i, IsRademacher (ε i) μ)
    (a : Fin n → ℝ) :
    ∫ ω, Real.exp (∑ i : Fin n, a i * ε i ω) ∂μ ≤
      Real.exp ((∑ i : Fin n, (a i) ^ 2) / 2) := by
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  let Y : Fin n → Ω → ℝ := fun i ω => a i * ε i ω
  have hY_indep : iIndepFun Y μ :=
    hindep.comp (fun i x => a i * x) (fun i => measurable_id.const_mul (a i))
  have hY_aem : ∀ i, AEMeasurable (Y i) μ :=
    fun i => (hrad i).aemeasurable.const_mul (a i)
  have hlhs : (∫ ω, Real.exp (∑ i : Fin n, a i * ε i ω) ∂μ) =
      mgf (∑ i : Fin n, Y i) μ 1 := by
    simp [mgf, Y]
  rw [hlhs, hY_indep.mgf_sum₀ hY_aem Finset.univ]
  calc (∏ i : Fin n, mgf (Y i) μ 1)
      = ∏ i : Fin n, Real.cosh (a i) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        dsimp [Y]
        rw [mgf_const_mul, mul_one, isRademacher_mgf_eq_cosh (hrad i) (a i)]
    _ ≤ ∏ i : Fin n, Real.exp ((a i) ^ 2 / 2) :=
        Finset.prod_le_prod₀ (fun i _ => (Real.cosh_pos _).le)
          fun i _ => Real.cosh_le_exp_half_sq (a i)
    _ = Real.exp ((∑ i : Fin n, (a i) ^ 2) / 2) := by
        rw [← Real.exp_sum, Finset.sum_div]

/-! ### B.44: Symmetrization Inequality -/

private lemma convexOn_abs_rpow' {r : ℝ} (hr : 1 ≤ r) :
    ConvexOn ℝ Set.univ (fun z : ℝ => |z| ^ r) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have h1 : |a * x + b * y| ≤ a * |x| + b * |y| := by
    calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
      _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have h2 : |a * x + b * y| ^ r ≤ (a * |x| + b * |y|) ^ r :=
    Real.rpow_le_rpow (abs_nonneg _) h1 (by linarith)
  have h3 := (convexOn_rpow hr).2 (abs_nonneg x) (abs_nonneg y) ha hb hab
  simp only [smul_eq_mul] at h3
  exact h2.trans h3

private lemma abs_sub_rpow_le_two_rpow {r : ℝ} (hr : 1 ≤ r) (u v : ℝ) :
    |u - v| ^ r ≤ (2 : ℝ) ^ (r - 1) * (|u| ^ r + |v| ^ r) := by
  have hconv_fn := (convexOn_abs_rpow' hr).2
  have hj := @hconv_fn u trivial (-v) trivial
    (1 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul, abs_neg] at hj
  have hrew : |(1 / 2 : ℝ) * u + (1 / 2 : ℝ) * (-v)| ^ r =
      (2 : ℝ) ^ (-r) * |u - v| ^ r := by
    have h1 : (1 / 2 : ℝ) * u + (1 / 2 : ℝ) * (-v) = (2 : ℝ)⁻¹ * (u - v) := by ring
    rw [h1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹),
      Real.mul_rpow (by positivity) (abs_nonneg _), Real.inv_rpow zero_le_two,
      Real.rpow_neg zero_le_two]
  rw [hrew] at hj
  have hmul := mul_le_mul_of_nonneg_left hj (Real.rpow_nonneg zero_le_two r)
  rw [← mul_assoc, ← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero, one_mul] at hmul
  have h2r : (2 : ℝ) ^ r * (1 / 2 : ℝ) = (2 : ℝ) ^ (r - 1) := by
    rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add zero_lt_two, sub_eq_add_neg]
  calc |u - v| ^ r
      ≤ (2 : ℝ) ^ r * ((1 / 2 : ℝ) * |u| ^ r + (1 / 2 : ℝ) * |v| ^ r) := hmul
    _ = ((2 : ℝ) ^ r * (1 / 2 : ℝ)) * (|u| ^ r + |v| ^ r) := by ring
    _ = (2 : ℝ) ^ (r - 1) * (|u| ^ r + |v| ^ r) := by rw [h2r]

private lemma abs_sum_rpow_le {ι : Type*} (s : Finset ι) {r : ℝ} (hr : 1 ≤ r) (f : ι → ℝ) :
    |∑ i ∈ s, f i| ^ r ≤ (max (s.card : ℝ) 1) ^ (r - 1) * ∑ i ∈ s, |f i| ^ r := by
  have hr0 : 0 < r := by linarith
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp [Real.zero_rpow hr0.ne']
  have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hne.card_pos
  have hcard_ge1 : (1 : ℝ) ≤ s.card := by exact_mod_cast hne.card_pos
  rw [max_eq_left hcard_ge1]
  have hj := (convexOn_abs_rpow' hr).map_sum_le
    (t := s) (w := fun _ => (s.card : ℝ)⁻¹) (p := f)
    (fun _ _ => inv_nonneg.mpr hcard_pos.le)
    (by simp [Finset.sum_const, nsmul_eq_mul, hcard_pos.ne'])
    (fun _ _ => trivial)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hj
  have hrew : |(s.card : ℝ)⁻¹ * ∑ i ∈ s, f i| ^ r =
      (s.card : ℝ) ^ (-r) * |∑ i ∈ s, f i| ^ r := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hcard_pos),
      Real.mul_rpow (inv_nonneg.mpr hcard_pos.le) (abs_nonneg _),
      Real.inv_rpow hcard_pos.le, Real.rpow_neg hcard_pos.le]
  rw [hrew] at hj
  have hmul := mul_le_mul_of_nonneg_left hj (Real.rpow_nonneg hcard_pos.le r)
  rw [← mul_assoc, ← Real.rpow_add hcard_pos, add_neg_cancel, Real.rpow_zero, one_mul,
    ← mul_assoc] at hmul
  have hpow : (s.card : ℝ) ^ r * (s.card : ℝ)⁻¹ = (s.card : ℝ) ^ (r - 1) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hcard_pos, sub_eq_add_neg]
  rwa [hpow] at hmul

/-- ECON Result (Symmetrization Inequality B.44).
Rademacher `L^r` symmetrization inequality `(B.44)` (`r ≥ 1`): if `X : Fin n → Ω → ℝ` are mutually
independent `L^r` random variables with `𝔼[X_i] = 0`, `ε : Fin n → Ω → ℝ` are mutually independent
Rademacher random variables, and `(X_1, …, X_n)` is jointly independent of `(ε_1, …, ε_n)`, then
`𝔼|∑_{i=1}^n X_i|^r ≤ 2^r * 𝔼|∑_{i=1}^n X_i * ε_i|^r`. -/
theorem result_symmetrization_inequality_b_44
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {X ε : Fin n → Ω → ℝ} {r : ℝ} (hr : 1 ≤ r)
    (hX_indep : iIndepFun X μ)
    (hε_indep : iIndepFun ε μ)
    (hrad : ∀ i, IsRademacher (ε i) μ)
    (hjoint : IndepFun (fun ω i => X i ω) (fun ω i => ε i ω) μ)
    (hLp : ∀ i, MemLp (X i) (ENNReal.ofReal r) μ)
    (hmean : ∀ i, μ[X i] = 0) :
    ∫ ω, |∑ i : Fin n, X i ω| ^ r ∂μ ≤
      (2 : ℝ) ^ r * ∫ ω, |∑ i : Fin n, X i ω * ε i ω| ^ r ∂μ := by
  have : IsProbabilityMeasure μ := hX_indep.isProbabilityMeasure
  have hr0 : 0 < r := by linarith
  -- Pass to measurable versions `X'` and `ε'`
  let X' : Fin n → Ω → ℝ := fun i => (hLp i).aestronglyMeasurable.mk (X i)
  have hXX' : ∀ i, X i =ᵐ[μ] X' i := fun i => (hLp i).aestronglyMeasurable.ae_eq_mk
  have hX'_meas : ∀ i, Measurable (X' i) :=
    fun i => (hLp i).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  let ε' : Fin n → Ω → ℝ := fun i => (hrad i).aemeasurable.mk (ε i)
  have hεε' : ∀ i, ε i =ᵐ[μ] ε' i := fun i => (hrad i).aemeasurable.ae_eq_mk
  have hε'_meas : ∀ i, Measurable (ε' i) := fun i => (hrad i).aemeasurable.measurable_mk
  have hX'_indep : iIndepFun X' μ := hX_indep.congr hXX'
  have hε'_indep : iIndepFun ε' μ := hε_indep.congr hεε'
  have hrad' : ∀ i, IsRademacher (ε' i) μ := fun i =>
    ⟨(hε'_meas i).aemeasurable, (Measure.map_congr (hεε' i).symm).trans (hrad i).map_eq⟩
  have hjoint' : IndepFun (fun ω i => X' i ω) (fun ω i => ε' i ω) μ := by
    refine hjoint.congr ?_ ?_
    · filter_upwards [ae_all_iff.mpr hXX'] with ω hω
      exact funext hω
    · filter_upwards [ae_all_iff.mpr hεε'] with ω hω
      exact funext hω
  -- Push forward to `ν_vec = Measure.pi ν` and `signVec n`
  let ν : Fin n → Measure ℝ := fun i => μ.map (X' i)
  have hν_prob : ∀ i, IsProbabilityMeasure (ν i) := fun i => by
    dsimp [ν]
    have : AEMeasurable (X' i) μ := (hX'_meas i).aemeasurable
    infer_instance
  let ν_vec : Measure (Fin n → ℝ) := Measure.pi ν
  have hmap_X : μ.map (fun ω i => X' i ω) = ν_vec :=
    (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hX'_meas i).aemeasurable)).mp hX'_indep
  have hmap_ε : μ.map (fun ω i => ε' i ω) = signVec n :=
    iIndepFun_isRademacher_map_eq_signVec hε'_indep hrad'
  have hmeas_Xtup : Measurable (fun ω : Ω => fun i : Fin n => X' i ω) :=
    Measurable.of_eval hX'_meas
  have hmeas_εtup : Measurable (fun ω : Ω => fun i : Fin n => ε' i ω) :=
    Measurable.of_eval hε'_meas
  have hmap_prod : μ.map (fun ω => (fun i => X' i ω, fun i => ε' i ω)) =
      ν_vec.prod (signVec n) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hmeas_Xtup.aemeasurable
      hmeas_εtup.aemeasurable).mp hjoint', hmap_X, hmap_ε]
  -- Coordinate integrability and mean zero under `ν_vec`
  have hInt_r_coord : ∀ i : Fin n, Integrable (fun x : Fin n → ℝ => |x i| ^ r) ν_vec := by
    intro i
    have h1 : Integrable (fun ω => |X' i ω| ^ r) μ := by
      have h := (hLp i).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hr0).ne' ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal hr0.le] at h
      refine (by simpa only [Real.norm_eq_abs] using h : Integrable (fun ω => |X i ω| ^ r) μ).congr ?_
      filter_upwards [hXX' i] with ω hω; rw [hω]
    have hemp := measurePreserving_eval ν i
    have hid : IdentDistrib (Function.eval i) (X' i) ν_vec μ :=
      ⟨(measurable_pi_apply i).aemeasurable, (hX'_meas i).aemeasurable, hemp.map_eq⟩
    exact (hid.comp (continuous_abs.rpow_const fun _ => Or.inr hr0.le).measurable).symm.integrable_snd h1
  have hmean_coord : ∀ i : Fin n, Integrable (fun x : Fin n → ℝ => x i) ν_vec ∧
      ∫ x, x i ∂ν_vec = 0 := by
    intro i
    have hXi_int : Integrable (X' i) μ :=
      ((hLp i).integrable (by rw [ENNReal.one_le_ofReal]; exact hr)).congr (hXX' i)
    have hemp := measurePreserving_eval ν i
    have hid : IdentDistrib (Function.eval i) (X' i) ν_vec μ :=
      ⟨(measurable_pi_apply i).aemeasurable, (hX'_meas i).aemeasurable, hemp.map_eq⟩
    refine ⟨hid.symm.integrable_snd hXi_int, ?_⟩
    exact hid.integral_eq.trans ((integral_congr_ae (hXX' i).symm).trans (hmean i))
  -- Rewrite LHS and RHS as integrals over `ν_vec` and `ν_vec.prod (signVec n)`
  let g_lhs : (Fin n → ℝ) → ℝ := fun x => |∑ i : Fin n, x i| ^ r
  have hg_lhs_meas : Measurable g_lhs :=
    (continuous_abs.measurable.comp
      (Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i)).pow_const r
  let g_rhs : (Fin n → ℝ) × (Fin n → ℝ) → ℝ :=
    fun p => |∑ i : Fin n, p.1 i * p.2 i| ^ r
  have hg_rhs_meas : Measurable g_rhs :=
    (continuous_abs.measurable.comp
      (Finset.measurable_sum Finset.univ fun i _ =>
        ((measurable_pi_apply i).comp measurable_fst).mul
          ((measurable_pi_apply i).comp measurable_snd))).pow_const r
  have hLHS_eq : ∫ ω, |∑ i : Fin n, X i ω| ^ r ∂μ = ∫ x, g_lhs x ∂ν_vec := by
    have hcongr : ∫ ω, |∑ i : Fin n, X i ω| ^ r ∂μ = ∫ ω, g_lhs (fun i => X' i ω) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_all_iff.mpr hXX'] with ω hω
      simp [g_lhs, hω]
    rw [hcongr, ← hmap_X, integral_map hmeas_Xtup.aemeasurable
      (by rw [hmap_X]; exact hg_lhs_meas.aestronglyMeasurable)]
  have hRHS_eq : ∫ ω, |∑ i : Fin n, X i ω * ε i ω| ^ r ∂μ =
      ∫ p, g_rhs p ∂(ν_vec.prod (signVec n)) := by
    have hcongr : ∫ ω, |∑ i : Fin n, X i ω * ε i ω| ^ r ∂μ =
        ∫ ω, g_rhs (fun i => X' i ω, fun i => ε' i ω) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_all_iff.mpr hXX', ae_all_iff.mpr hεε'] with ω hω1 hω2
      simp [g_rhs, hω1, hω2]
    rw [hcongr, ← hmap_prod, integral_map (hmeas_Xtup.prodMk hmeas_εtup).aemeasurable
      (by rw [hmap_prod]; exact hg_rhs_meas.aestronglyMeasurable)]
  rw [hLHS_eq, hRHS_eq]
  -- Integrability of `g_lhs`, `g_diff`, and `g_rhs`
  have hg_lhs_int : Integrable g_lhs ν_vec := by
    refine ((integrable_finsetSum Finset.univ fun i _ => hInt_r_coord i).const_mul
      ((max (n : ℝ) 1) ^ (r - 1))).mono' hg_lhs_meas.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]
    simpa [Finset.card_univ, Fintype.card_fin] using abs_sum_rpow_le Finset.univ hr x
  let g_diff : (Fin n → ℝ) × (Fin n → ℝ) → ℝ :=
    fun w => |∑ i : Fin n, (w.1 i - w.2 i)| ^ r
  have hg_diff_meas : Measurable g_diff :=
    (continuous_abs.measurable.comp
      (Finset.measurable_sum Finset.univ fun i _ =>
        ((measurable_pi_apply i).comp measurable_fst).sub
          ((measurable_pi_apply i).comp measurable_snd))).pow_const r
  have hg_diff_int : Integrable g_diff (ν_vec.prod ν_vec) := by
    have hdom : Integrable (fun w : (Fin n → ℝ) × (Fin n → ℝ) =>
        (2 : ℝ) ^ (r - 1) * (g_lhs w.1 + g_lhs w.2)) (ν_vec.prod ν_vec) :=
      ((hg_lhs_int.comp_fst ν_vec).add (hg_lhs_int.comp_snd ν_vec)).const_mul _
    refine hdom.mono' hg_diff_meas.aestronglyMeasurable (Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]
    dsimp [g_diff, g_lhs]
    rw [Finset.sum_sub_distrib]
    exact abs_sub_rpow_le_two_rpow hr _ _
  have hg_rhs_int : Integrable g_rhs (ν_vec.prod (signVec n)) := by
    have hdom : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
        (max (n : ℝ) 1) ^ (r - 1) * ∑ i : Fin n, |p.1 i| ^ r) (ν_vec.prod (signVec n)) :=
      ((integrable_finsetSum Finset.univ fun i _ => hInt_r_coord i).const_mul _).comp_fst (signVec n)
    have hpm : ∀ᵐ p ∂(ν_vec.prod (signVec n)), ∀ i, p.2 i = 1 ∨ p.2 i = -1 :=
      (measurePreserving_snd (μ := ν_vec)
        (ν := signVec n)).quasiMeasurePreserving.tendsto_ae.eventually (signVec_ae_pm n)
    refine hdom.mono' hg_rhs_meas.aestronglyMeasurable ?_
    filter_upwards [hpm] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]
    have hle := abs_sum_rpow_le Finset.univ hr (fun i => p.1 i * p.2 i)
    simp only [Finset.card_univ, Fintype.card_fin] at hle
    refine hle.trans (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases hp i with h1 | h1 <;> simp [h1]
  -- Step 1: Jensen `∫ g_lhs ≤ ∫ g_diff`
  have hstep1 : ∫ x, g_lhs x ∂ν_vec ≤ ∫ w, g_diff w ∂(ν_vec.prod ν_vec) := by
    rw [integral_prod _ hg_diff_int]
    refine integral_mono hg_lhs_int hg_diff_int.integral_prod_left fun x => ?_
    have hsub_int : ∀ i : Fin n, Integrable (fun y : Fin n → ℝ => x i - y i) ν_vec :=
      fun i => (integrable_const (x i)).sub (hmean_coord i).1
    have hlin_int : Integrable (fun y : Fin n → ℝ => ∑ i : Fin n, (x i - y i)) ν_vec :=
      integrable_finsetSum Finset.univ fun i _ => hsub_int i
    have hlin_eq : ∫ y : Fin n → ℝ, (∑ i : Fin n, (x i - y i)) ∂ν_vec = ∑ i : Fin n, x i := by
      rw [integral_finsetSum Finset.univ fun i _ => hsub_int i]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_sub (integrable_const (x i)) (hmean_coord i).1, (hmean_coord i).2, sub_zero,
        integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hslice_int : Integrable (fun y : Fin n → ℝ => g_diff (x, y)) ν_vec := by
      have hdom_y : Integrable (fun y : Fin n → ℝ =>
          (2 : ℝ) ^ (r - 1) * (g_lhs x + g_lhs y)) ν_vec :=
        ((integrable_const (g_lhs x)).add hg_lhs_int).const_mul _
      refine hdom_y.mono'
        (hg_diff_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]
      dsimp [g_diff, g_lhs]
      rw [Finset.sum_sub_distrib]
      exact abs_sub_rpow_le_two_rpow hr _ _
    have hj := ConvexOn.map_integral_le (convexOn_abs_rpow' hr)
      ((continuous_abs.rpow_const fun _ => Or.inr hr0.le).continuousOn) isClosed_univ
      (Eventually.of_forall fun _ => trivial) hlin_int hslice_int
    dsimp [g_lhs]
    rwa [hlin_eq] at hj
  -- Step 2: Sign-flip invariance via `measurePreserving_condSwap`
  let g_flip : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) → ℝ :=
    fun q => |∑ i : Fin n, (q.1.1 i - q.1.2 i) * q.2 i| ^ r
  have hg_flip_meas : Measurable g_flip :=
    (continuous_abs.measurable.comp
      (Finset.measurable_sum Finset.univ fun i _ =>
        (((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)).sub
          ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst))).mul
        ((measurable_pi_apply i).comp measurable_snd))).pow_const r
  have hmp1 : MeasurePreserving
      (Prod.map (Prod.fst : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ)) (id : (Fin n → ℝ) → (Fin n → ℝ)))
      ((ν_vec.prod ν_vec).prod (signVec n)) (ν_vec.prod (signVec n)) :=
    (measurePreserving_fst (μ := ν_vec) (ν := ν_vec)).prod (MeasurePreserving.id (signVec n))
  have hmp2 : MeasurePreserving
      (Prod.map (Prod.snd : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ)) (id : (Fin n → ℝ) → (Fin n → ℝ)))
      ((ν_vec.prod ν_vec).prod (signVec n)) (ν_vec.prod (signVec n)) :=
    (measurePreserving_snd (μ := ν_vec) (ν := ν_vec)).prod (MeasurePreserving.id (signVec n))
  have hg1_int : Integrable (fun q : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) =>
      g_rhs (q.1.1, q.2)) ((ν_vec.prod ν_vec).prod (signVec n)) :=
    hmp1.integrable_comp_of_integrable hg_rhs_int
  have hg2_int : Integrable (fun q : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) =>
      g_rhs (q.1.2, q.2)) ((ν_vec.prod ν_vec).prod (signVec n)) :=
    hmp2.integrable_comp_of_integrable hg_rhs_int
  have hg_flip_dom : Integrable (fun q : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) =>
      (2 : ℝ) ^ (r - 1) * (g_rhs (q.1.1, q.2) + g_rhs (q.1.2, q.2)))
      ((ν_vec.prod ν_vec).prod (signVec n)) :=
    (hg1_int.add hg2_int).const_mul _
  have hg_flip_pt : ∀ q : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ),
      g_flip q ≤ (2 : ℝ) ^ (r - 1) * (g_rhs (q.1.1, q.2) + g_rhs (q.1.2, q.2)) := by
    intro q
    dsimp [g_flip, g_rhs]
    have hsub_sum : (∑ i : Fin n, (q.1.1 i - q.1.2 i) * q.2 i) =
        (∑ i : Fin n, q.1.1 i * q.2 i) - ∑ i : Fin n, q.1.2 i * q.2 i := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => sub_mul _ _ _
    rw [hsub_sum]
    exact abs_sub_rpow_le_two_rpow hr _ _
  have hg_flip_int : Integrable g_flip ((ν_vec.prod ν_vec).prod (signVec n)) := by
    refine hg_flip_dom.mono' hg_flip_meas.aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]
    exact hg_flip_pt q
  have hstep2 : ∫ w, g_diff w ∂(ν_vec.prod ν_vec) =
      ∫ q, g_flip q ∂((ν_vec.prod ν_vec).prod (signVec n)) := by
    rw [integral_prod_symm _ hg_flip_int]
    have hae_eq : (fun c : Fin n → ℝ => ∫ w, g_flip (w, c) ∂(ν_vec.prod ν_vec)) =ᵐ[signVec n]
        fun _ => ∫ w, g_diff w ∂(ν_vec.prod ν_vec) := by
      filter_upwards [signVec_ae_pm n] with c hc
      classical
      let σ : Fin n → Bool := fun i => decide (c i = 1)
      let F_swap : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ) :=
        fun w => (fun i => if σ i then w.1 i else w.2 i,
                  fun i => if σ i then w.2 i else w.1 i)
      have hF_mp : MeasurePreserving F_swap (ν_vec.prod ν_vec) (ν_vec.prod ν_vec) :=
        measurePreserving_condSwap ν σ
      have hmap : ∫ w, g_diff w ∂(ν_vec.prod ν_vec) =
          ∫ w, g_diff (F_swap w) ∂(ν_vec.prod ν_vec) := by
        conv_lhs => rw [← hF_mp.map_eq]
        exact integral_map hF_mp.measurable.aemeasurable
          (by rw [hF_mp.map_eq]; exact hg_diff_meas.aestronglyMeasurable)
      rw [hmap]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      dsimp [g_flip, g_diff, F_swap]
      congr 2
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases hc i with hci | hci
      · have hσi : σ i = true := by simp [σ, hci]
        simp [hσi, hci]
      · have hσi : σ i = false := by
          simp only [σ, hci]
          exact decide_eq_false (by norm_num)
        simp [hσi, hci]
    rw [integral_congr_ae hae_eq, integral_const, probReal_univ, smul_eq_mul, one_mul]
  -- Step 3: Triangle / `c_r` bound and marginalization
  have hint_eq1 : ∫ q, g_rhs (q.1.1, q.2) ∂((ν_vec.prod ν_vec).prod (signVec n)) =
      ∫ p, g_rhs p ∂(ν_vec.prod (signVec n)) := by
    conv_rhs => rw [← hmp1.map_eq]
    exact (integral_map hmp1.measurable.aemeasurable
      (by rw [hmp1.map_eq]; exact hg_rhs_meas.aestronglyMeasurable)).symm
  have hint_eq2 : ∫ q, g_rhs (q.1.2, q.2) ∂((ν_vec.prod ν_vec).prod (signVec n)) =
      ∫ p, g_rhs p ∂(ν_vec.prod (signVec n)) := by
    conv_rhs => rw [← hmp2.map_eq]
    exact (integral_map hmp2.measurable.aemeasurable
      (by rw [hmp2.map_eq]; exact hg_rhs_meas.aestronglyMeasurable)).symm
  have hstep3 : ∫ q, g_flip q ∂((ν_vec.prod ν_vec).prod (signVec n)) ≤
      (2 : ℝ) ^ r * ∫ p, g_rhs p ∂(ν_vec.prod (signVec n)) := by
    calc ∫ q, g_flip q ∂((ν_vec.prod ν_vec).prod (signVec n))
        ≤ ∫ q, (2 : ℝ) ^ (r - 1) * (g_rhs (q.1.1, q.2) + g_rhs (q.1.2, q.2))
            ∂((ν_vec.prod ν_vec).prod (signVec n)) :=
          integral_mono hg_flip_int hg_flip_dom hg_flip_pt
      _ = (2 : ℝ) ^ (r - 1) * (2 * ∫ p, g_rhs p ∂(ν_vec.prod (signVec n))) := by
          rw [integral_const_mul, integral_add hg1_int hg2_int, hint_eq1, hint_eq2, two_mul]
      _ = (2 : ℝ) ^ r * ∫ p, g_rhs p ∂(ν_vec.prod (signVec n)) := by
          have h2 : (2 : ℝ) ^ (r - 1) * 2 = (2 : ℝ) ^ r := by
            nth_rw 2 [← Real.rpow_one (2 : ℝ)]
            rw [← Real.rpow_add zero_lt_two]
            congr 1; ring
          rw [← mul_assoc, h2]
  exact hstep1.trans (hstep2.trans_le hstep3)

/-! ### B.45: Khintchine's Inequality -/

private lemma signVec_mgf_le {n : ℕ} (b : Fin n → ℝ) (t : ℝ) :
    mgf (fun s : Fin n → ℝ => ∑ i : Fin n, b i * s i) (signVec n) t ≤
      Real.exp (t ^ 2 * (∑ i : Fin n, (b i) ^ 2) / 2) := by
  let Y : Fin n → (Fin n → ℝ) → ℝ := fun i s => b i * s i
  have hindep : iIndepFun Y (signVec n) :=
    (iIndepFun_eval_signVec n).comp (fun i x => b i * x) (fun i => measurable_id.const_mul (b i))
  have hY_meas : ∀ i, Measurable (Y i) := fun i => measurable_const.mul (measurable_pi_apply i)
  have heq : (fun s : Fin n → ℝ => ∑ i : Fin n, b i * s i) = ∑ i : Fin n, Y i := by
    ext s; simp [Y]
  rw [heq, hindep.mgf_sum hY_meas Finset.univ]
  calc (∏ i : Fin n, mgf (Y i) (signVec n) t)
      = ∏ i : Fin n, Real.cosh (t * b i) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        dsimp [Y]
        rw [mgf_const_mul]
        have hmp := measurePreserving_eval_signVec n i
        rw [← mgf_id_map hmp.measurable.aemeasurable, hmp.map_eq, mgf]
        simp only [id_eq]
        rw [radLaw_integral (fun x => Real.exp ((b i * t) * x)), Real.cosh_eq]
        ring_nf
    _ ≤ ∏ i : Fin n, Real.exp ((t * b i) ^ 2 / 2) :=
        Finset.prod_le_prod₀ (fun _ _ => (Real.cosh_pos _).le)
          fun i _ => Real.cosh_le_exp_half_sq _
    _ = Real.exp (t ^ 2 * (∑ i : Fin n, (b i) ^ 2) / 2) := by
        rw [← Real.exp_sum]
        congr 1
        rw [Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by ring

/-! ### Part 1 of B.45: `0 < r ≤ 2` (`K_r = 1`) -/

private lemma khintchine_le_two_signVec {n : ℕ} {r : ℝ} (hr0 : 0 < r) (hr2 : r ≤ 2)
    (a : Fin n → ℝ) :
    ∫ s, |∑ i : Fin n, a i * s i| ^ r ∂(signVec n) ≤ (∑ i : Fin n, (a i) ^ 2) ^ (r / 2) := by
  let S : (Fin n → ℝ) → ℝ := fun s => ∑ i : Fin n, a i * s i
  have hS_meas : Measurable S :=
    Finset.measurable_sum Finset.univ fun i _ => measurable_const.mul (measurable_pi_apply i)
  let M : ℝ := ∑ i : Fin n, |a i|
  have hS_bdd : ∀ᵐ s ∂(signVec n), |S s| ≤ M := by
    filter_upwards [signVec_ae_pm n] with s hs
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rcases hs i with h1 | h1 <;> simp [h1]
  have hS_L2 : MemLp S 2 (signVec n) :=
    memLp_of_bounded (a := -M) (b := M) (hS_bdd.mono fun _ h => abs_le.mp h)
      hS_meas.aestronglyMeasurable 2
  have hSr_int : Integrable (fun s => |S s| ^ r) (signVec n) := by
    refine Integrable.of_bound
      ((continuous_abs.rpow_const fun _ => Or.inr hr0.le).comp_aestronglyMeasurable
        hS_meas.aestronglyMeasurable) ((max M 1) ^ r) ?_
    filter_upwards [hS_bdd] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]
    exact Real.rpow_le_rpow (abs_nonneg _) (hs.trans (le_max_left M 1)) hr0.le
  -- Compute `∫ (S s)^2 ∂(signVec n) = ∑ (a i)^2`
  have hS2_eq : ∫ s, (S s) ^ 2 ∂(signVec n) = ∑ i : Fin n, (a i) ^ 2 := by
    let Y : Fin n → (Fin n → ℝ) → ℝ := fun i s => a i * s i
    have hindep : iIndepFun Y (signVec n) :=
      (iIndepFun_eval_signVec n).comp (fun i x => a i * x) (fun i => measurable_id.const_mul (a i))
    have hY_L2 : ∀ i : Fin n, MemLp (Y i) 2 (signVec n) := fun i => by
      refine memLp_of_bounded (a := -|a i|) (b := |a i|) ?_
        (measurable_const.mul (measurable_pi_apply i)).aestronglyMeasurable 2
      filter_upwards [signVec_ae_pm n] with s hs
      rw [Set.mem_Icc, ← abs_le]
      rcases hs i with h1 | h1 <;> simp [Y, h1]
    have hY_mean : ∀ i : Fin n, ∫ s, Y i s ∂(signVec n) = 0 := fun i => by
      dsimp [Y]
      rw [integral_const_mul]
      have hmp := measurePreserving_eval_signVec n i
      have hid : ∫ s, s i ∂(signVec n) = ∫ x, x ∂radLaw := by
        conv_rhs => rw [← hmp.map_eq]
        exact (integral_map hmp.measurable.aemeasurable
          (by rw [hmp.map_eq]; exact aestronglyMeasurable_id)).symm
      rw [hid, radLaw_integral_id, mul_zero]
    have hS_mean : ∫ s, S s ∂(signVec n) = 0 := by
      dsimp [S]
      rw [integral_finsetSum Finset.univ fun i _ => (hY_L2 i).integrable one_le_two]
      exact Finset.sum_eq_zero fun i _ => hY_mean i
    have hvar_S : Var[S; signVec n] = ∫ s, (S s) ^ 2 ∂(signVec n) := by
      rw [variance_eq_integral hS_meas.aemeasurable, hS_mean]
      simp
    have hcongr_var : Var[S; signVec n] = Var[∑ i : Fin n, Y i; signVec n] :=
      variance_congr (Eventually.of_forall fun s => (Finset.sum_apply s Finset.univ Y).symm)
    rw [← hvar_S, hcongr_var,
      IndepFun.variance_sum (fun i _ => hY_L2 i) (fun i _ j _ hij => hindep.indepFun hij)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [variance_eq_integral (measurable_const.mul (measurable_pi_apply i)).aemeasurable, hY_mean i]
    simp only [sub_zero]
    dsimp [Y]
    simp_rw [mul_pow]
    rw [integral_const_mul]
    have h1 : ∫ s : Fin n → ℝ, (s i) ^ 2 ∂(signVec n) = 1 := by
      have hae : (fun s : Fin n → ℝ => (s i) ^ 2) =ᵐ[signVec n] fun _ => (1 : ℝ) := by
        filter_upwards [signVec_ae_pm n] with s hs
        rcases hs i with h | h <;> simp [h]
      rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [h1, mul_one]
  -- Apply Jensen to `u ↦ u ^ (2 / r)` (`1 ≤ 2 / r`)
  have hp_ge1 : 1 ≤ 2 / r := (one_le_div hr0).mpr hr2
  have hj := ConvexOn.map_integral_le (convexOn_rpow hp_ge1)
    (continuousOn_id.rpow_const fun _ _ => Or.inr (by positivity)) isClosed_Ici
    (Eventually.of_forall fun s => Real.rpow_nonneg (abs_nonneg (S s)) r) hSr_int
    (by
      refine hS_L2.integrable_sq.congr (Eventually.of_forall fun s => ?_)
      dsimp
      rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hr0.ne', Real.rpow_two, sq_abs])
  have hrhs_eq : (∫ s, (|S s| ^ r) ^ (2 / r) ∂(signVec n)) = ∑ i : Fin n, (a i) ^ 2 := by
    rw [← hS2_eq]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    dsimp
    rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hr0.ne', Real.rpow_two, sq_abs]
  rw [hrhs_eq] at hj
  have hInt_nn : 0 ≤ ∫ s, |S s| ^ r ∂(signVec n) :=
    integral_nonneg fun s => Real.rpow_nonneg (abs_nonneg _) r
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hInt_nn _) hj (by positivity : 0 ≤ r / 2)
  have hexp1 : 2 / r * (r / 2) = 1 := by field_simp [hr0.ne']
  rwa [← Real.rpow_mul hInt_nn, hexp1, Real.rpow_one] at hpow

/-! ### Part 2 of B.45: Sub-Gaussian Bound `2^{r/2 + 1} Γ(r/2 + 1)` for All `r > 0` -/

private lemma khintchine_subgaussian_signVec {n : ℕ} {r : ℝ} (hr0 : 0 < r) (a : Fin n → ℝ) :
    ∫ s, |∑ i : Fin n, a i * s i| ^ r ∂(signVec n) ≤
      ((2 : ℝ) ^ (r / 2 + 1) * Real.Gamma (r / 2 + 1)) * (∑ i : Fin n, (a i) ^ 2) ^ (r / 2) := by
  set v : ℝ := ∑ i : Fin n, (a i) ^ 2
  have hv_nn : 0 ≤ v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases eq_or_lt_of_le hv_nn with hv0 | hv_pos
  · have ha0 : ∀ i : Fin n, a i = 0 := by
      intro i
      have hle : (a i) ^ 2 ≤ 0 := by
        have := Finset.single_le_sum (fun j _ => sq_nonneg (a j)) (Finset.mem_univ i)
        linarith
      exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
    simp [ha0, Real.zero_rpow hr0.ne']
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _)
      (Real.Gamma_nonneg_of_nonneg (by positivity)))
      (Real.rpow_nonneg hv_nn _)
  · set σ : ℝ := Real.sqrt v
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hv_pos
    let b : Fin n → ℝ := fun i => a i / σ
    have hb_sum : ∑ i : Fin n, (b i) ^ 2 = 1 := by
      dsimp [b, σ]
      simp_rw [div_pow, Real.sq_sqrt hv_pos.le, div_eq_mul_inv]
      rw [← Finset.sum_mul, show ∑ i : Fin n, (a i) ^ 2 = v from rfl, mul_inv_cancel₀ hv_pos.ne']
    let S : (Fin n → ℝ) → ℝ := fun s => ∑ i : Fin n, b i * s i
    have hS_meas : Measurable S :=
      Finset.measurable_sum Finset.univ fun i _ => measurable_const.mul (measurable_pi_apply i)
    let M : ℝ := ∑ i : Fin n, |b i|
    have hS_bdd : ∀ᵐ s ∂(signVec n), |S s| ≤ M := by
      filter_upwards [signVec_ae_pm n] with s hs
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rcases hs i with h1 | h1 <;> simp [h1]
    have hSr_int : Integrable (fun s => |S s| ^ r) (signVec n) := by
      refine Integrable.of_bound
        ((continuous_abs.rpow_const fun _ => Or.inr hr0.le).comp_aestronglyMeasurable
          hS_meas.aestronglyMeasurable) ((max M 1) ^ r) ?_
      filter_upwards [hS_bdd] with s hs
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]
      exact Real.rpow_le_rpow (abs_nonneg _) (hs.trans (le_max_left M 1)) hr0.le
    -- Two-sided sub-Gaussian tail `(signVec n).real {u < |S|^r} ≤ 2 * exp (-(1/2) * u^(2/r))`
    have htail : ∀ u > (0 : ℝ),
        (signVec n).real {s | u < |S s| ^ r} ≤ 2 * Real.exp (-(1 / 2 : ℝ) * u ^ (2 / r)) := by
      intro u hu
      set t : ℝ := u ^ (1 / r)
      have ht_pos : 0 < t := Real.rpow_pos_of_pos hu (1 / r)
      have hset_t : {s : Fin n → ℝ | u < |S s| ^ r} ⊆ {s | t ≤ S s} ∪ {s | t ≤ -S s} := by
        intro s hs
        simp only [Set.mem_ofPred_eq, Set.mem_union] at hs ⊢
        have hlt_t : t < |S s| := by
          have hp := Real.rpow_lt_rpow hu.le hs (one_div_pos.mpr hr0)
          rwa [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hr0.ne', Real.rpow_one] at hp
        rcases le_total 0 (S s) with hnn | hnp
        · rw [abs_of_nonneg hnn] at hlt_t
          exact Or.inl hlt_t.le
        · rw [abs_of_nonpos hnp] at hlt_t
          exact Or.inr hlt_t.le
      have hexp_pos_int : Integrable (fun s => Real.exp (t * S s)) (signVec n) :=
        integrable_exp_mul_of_mem_Icc (a := -M) (b := M) hS_meas.aemeasurable
          (hS_bdd.mono fun _ h => abs_le.mp h)
      have hexp_neg_int : Integrable (fun s => Real.exp (t * (-S s))) (signVec n) :=
        integrable_exp_mul_of_mem_Icc (a := -M) (b := M) hS_meas.neg.aemeasurable
          (hS_bdd.mono fun _ h => abs_le.mp (by rwa [abs_neg]))
      have hch_pos := measure_ge_le_exp_mul_mgf (μ := signVec n) (X := S) t ht_pos.le hexp_pos_int
      have hch_neg := measure_ge_le_exp_mul_mgf (μ := signVec n) (X := fun s => -S s) t ht_pos.le
        hexp_neg_int
      have hmgf_pos : mgf S (signVec n) t ≤ Real.exp (t ^ 2 / 2) := by
        have hm := signVec_mgf_le b t
        rwa [hb_sum, mul_one] at hm
      have hmgf_neg : mgf (fun s => -S s) (signVec n) t ≤ Real.exp (t ^ 2 / 2) := by
        have hrew : (fun s : Fin n → ℝ => -S s) = fun s => ∑ i : Fin n, (-b i) * s i := by
          ext s; simp [S, neg_mul, Finset.sum_neg_distrib]
        rw [hrew]
        have hbn : (∑ i : Fin n, (-b i) ^ 2) = 1 := by simp_rw [neg_sq]; exact hb_sum
        have hm := signVec_mgf_le (fun i => -b i) t
        rwa [hbn, mul_one] at hm
      have ht2 : -(1 / 2 : ℝ) * u ^ (2 / r) = -t ^ 2 / 2 := by
        dsimp [t]
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hu.le]
        push_cast
        ring_nf
      have hexp_prod : Real.exp (-t * t) * Real.exp (t ^ 2 / 2) = Real.exp (-t ^ 2 / 2) := by
        rw [← Real.exp_add]
        congr 1; ring
      have hb1 : (signVec n).real {s | t ≤ S s} ≤ Real.exp (-t ^ 2 / 2) :=
        hch_pos.trans ((mul_le_mul_of_nonneg_left hmgf_pos (Real.exp_pos _).le).trans_eq hexp_prod)
      have hb2 : (signVec n).real {s | t ≤ -S s} ≤ Real.exp (-t ^ 2 / 2) :=
        hch_neg.trans ((mul_le_mul_of_nonneg_left hmgf_neg (Real.exp_pos _).le).trans_eq hexp_prod)
      rw [ht2]
      calc (signVec n).real {s | u < |S s| ^ r}
          ≤ (signVec n).real ({s | t ≤ S s} ∪ {s | t ≤ -S s}) :=
            measureReal_mono hset_t (measure_ne_top _ _)
        _ ≤ (signVec n).real {s | t ≤ S s} + (signVec n).real {s | t ≤ -S s} :=
            measureReal_union_le _ _
        _ ≤ 2 * Real.exp (-t ^ 2 / 2) := by linarith
    -- Layer-cake + Gamma integral evaluation
    have hlc := hSr_int.integral_eq_integral_meas_lt
      (Eventually.of_forall fun s => Real.rpow_nonneg (abs_nonneg (S s)) r)
    have hp_pos : 0 < 2 / r := div_pos zero_lt_two hr0
    have hgamma_eq := integral_exp_neg_mul_rpow hp_pos (by norm_num : (0 : ℝ) < 1 / 2)
    have hgamma_pos : 0 < (1 / 2 : ℝ) ^ (-1 / (2 / r)) * Real.Gamma (1 / (2 / r) + 1) :=
      mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.Gamma_pos_of_pos (by positivity))
    have hexp_intOn : IntegrableOn (fun u : ℝ => Real.exp (-(1 / 2 : ℝ) * u ^ (2 / r)))
        (Set.Ioi 0) volume := by
      by_contra hnot
      change ¬ Integrable _ _ at hnot
      rw [integral_undef hnot] at hgamma_eq
      linarith
    have hlhs_intOn : IntegrableOn
        (fun u : ℝ => ((signVec n) {s | u < |S s| ^ r}).toReal) (Set.Ioi 0) volume := by
      have hmeas_lc : AEStronglyMeasurable
          (fun u : ℝ => ((signVec n) {s | u < |S s| ^ r}).toReal) (volume.restrict (Set.Ioi 0)) := by
        have hanti : Antitone (fun u : ℝ => ((signVec n) {s | u < |S s| ^ r}).toReal) := by
          intro u₁ u₂ hu
          exact ENNReal.toReal_mono (measure_ne_top _ _)
            (measure_mono fun _ (h : u₂ < _) => lt_of_le_of_lt hu h)
        exact hanti.measurable.aestronglyMeasurable
      refine (hexp_intOn.const_mul 2).mono' hmeas_lc ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact htail u hu
    have hS_bound : ∫ s, |S s| ^ r ∂(signVec n) ≤
        (2 : ℝ) ^ (r / 2 + 1) * Real.Gamma (r / 2 + 1) := by
      rw [hlc]
      calc (∫ u in Set.Ioi (0 : ℝ), ((signVec n) {s | u < |S s| ^ r}).toReal)
          ≤ ∫ u in Set.Ioi (0 : ℝ), 2 * Real.exp (-(1 / 2 : ℝ) * u ^ (2 / r)) := by
            refine setIntegral_mono_on hlhs_intOn (hexp_intOn.const_mul 2) measurableSet_Ioi
              fun u hu => htail u hu
        _ = 2 * ((1 / 2 : ℝ) ^ (-1 / (2 / r)) * Real.Gamma (1 / (2 / r) + 1)) := by
            rw [integral_const_mul, hgamma_eq]
        _ = (2 : ℝ) ^ (r / 2 + 1) * Real.Gamma (r / 2 + 1) := by
            have h1 : 1 / (2 / r) = r / 2 := by field_simp [hr0.ne']
            have h2 : -1 / (2 / r) = -(r / 2) := by field_simp [hr0.ne']
            rw [h1, h2]
            have hpow : (1 / 2 : ℝ) ^ (-(r / 2)) = (2 : ℝ) ^ (r / 2) := by
              rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg_one,
                ← Real.rpow_mul zero_le_two]
              congr 1; ring
            rw [hpow, ← mul_assoc]
            congr 1
            nth_rw 1 [← Real.rpow_one (2 : ℝ)]
            rw [← Real.rpow_add zero_lt_two]
            congr 1; ring
    -- Rescale back from `b_i = a_i / σ` to `a_i`
    have hscale : (∫ s, |∑ i : Fin n, a i * s i| ^ r ∂(signVec n)) =
        v ^ (r / 2) * ∫ s, |S s| ^ r ∂(signVec n) := by
      have hpt : ∀ s : Fin n → ℝ, |∑ i : Fin n, a i * s i| ^ r = v ^ (r / 2) * |S s| ^ r := by
        intro s
        have hsum : (∑ i : Fin n, a i * s i) = σ * S s := by
          dsimp [S, b]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          field_simp [hσ_pos.ne']
        have hσr : σ ^ r = v ^ (r / 2) := by
          dsimp [σ]
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hv_pos.le]
          congr 1; ring
        rw [hsum, abs_mul, abs_of_pos hσ_pos, Real.mul_rpow hσ_pos.le (abs_nonneg _), hσr]
      simp_rw [hpt]
      exact integral_const_mul _ _
    rw [hscale, mul_comm]
    exact mul_le_mul_of_nonneg_right hS_bound (Real.rpow_nonneg hv_pos.le _)

/-! ### Part 3 of B.45: Sharp Gaussian Constant `2^{r/2} Γ((r+1)/2) / √π` for `r ≥ 3` -/

private lemma hasDerivAt_abs_rpow {p : ℝ} (hp : 1 < p) (t : ℝ) :
    HasDerivAt (fun x : ℝ => |x| ^ p)
      (p * (if 0 ≤ t then 1 else -1) * |t| ^ (p - 1)) t := by
  have hp0 : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · have hcond : ¬ 0 ≤ t := not_le.mpr ht_neg
    rw [ite_eq_right_iff.mpr fun h => absurd h hcond, abs_of_neg ht_neg]
    have hd : HasDerivAt (fun x : ℝ => (-x) ^ p) (-p * (-t) ^ (p - 1)) t := by
      have h := (hasDerivAt_id t).fun_neg.rpow_const (p := p) (Or.inl (by dsimp; linarith))
      exact h.congr_deriv (by dsimp; ring)
    have hev : (fun x : ℝ => (-x) ^ p) =ᶠ[𝓝 t] (fun x : ℝ => |x| ^ p) := by
      filter_upwards [Iio_mem_nhds ht_neg] with x hx
      rw [abs_of_neg (mem_Iio.mp hx)]
    exact (hd.congr_of_eventuallyEq hev.symm).congr_deriv (by ring)
  · simp only [le_refl, ↓reduceIte, abs_zero, Real.zero_rpow hp1_pos.ne', mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [zero_add, abs_zero, Real.zero_rpow hp0.ne', sub_zero, smul_eq_mul]
    have hcont : ContinuousAt (fun x : ℝ => |x| ^ (p - 1)) 0 :=
      (continuous_abs.rpow_const fun _ => Or.inr hp1_pos.le).continuousAt
    have hlim0 : Tendsto (fun x : ℝ => |x| ^ (p - 1)) (𝓝[≠] 0) (𝓝 0) := by
      simpa [Real.zero_rpow hp1_pos.ne'] using hcont.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlim0
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx_pos : 0 < |x| := abs_pos.mpr hx
    rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (Real.rpow_nonneg hx_pos.le p)]
    have hpow : |x|⁻¹ * |x| ^ p = |x| ^ (p - 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hx_pos]
      congr 1; ring
    exact hpow.le
  · rw [ite_eq_left_iff.mpr fun h => absurd ht_pos.le h, abs_of_pos ht_pos]
    have hd : HasDerivAt (fun x : ℝ => x ^ p) (p * t ^ (p - 1)) t := by
      simpa using (hasDerivAt_id t).rpow_const (p := p) (Or.inl ht_pos.ne')
    have hev : (fun x : ℝ => x ^ p) =ᶠ[𝓝 t] (fun x : ℝ => |x| ^ p) := by
      filter_upwards [Ioi_mem_nhds ht_pos] with x hx
      rw [abs_of_pos (mem_Ioi.mp hx)]
    exact (hd.congr_of_eventuallyEq hev.symm).congr_deriv (by ring)

private lemma hasDerivAt_sign_abs_rpow {p : ℝ} (hp : 1 < p) (t : ℝ) :
    HasDerivAt (fun x : ℝ => (if 0 ≤ x then (1 : ℝ) else -1) * |x| ^ p)
      (p * |t| ^ (p - 1)) t := by
  have hp0 : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · rw [abs_of_neg ht_neg]
    have hd : HasDerivAt (fun x : ℝ => -((-x) ^ p)) (p * (-t) ^ (p - 1)) t := by
      have h := ((hasDerivAt_id t).fun_neg.rpow_const (p := p) (Or.inl (by dsimp; linarith))).fun_neg
      exact h.congr_deriv (by dsimp; ring)
    have hev : (fun x : ℝ => -((-x) ^ p)) =ᶠ[𝓝 t]
        (fun x : ℝ => (if 0 ≤ x then (1 : ℝ) else -1) * |x| ^ p) := by
      filter_upwards [Iio_mem_nhds ht_neg] with x hx
      have hx_neg : x < 0 := mem_Iio.mp hx
      have hcond : ¬ 0 ≤ x := not_le.mpr hx_neg
      simp [hcond, abs_of_neg hx_neg]
    exact hd.congr_of_eventuallyEq hev.symm
  · simp only [abs_zero, Real.zero_rpow hp1_pos.ne', mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [zero_add, abs_zero, Real.zero_rpow hp0.ne', mul_zero, sub_zero, smul_eq_mul]
    have hcont : ContinuousAt (fun x : ℝ => |x| ^ (p - 1)) 0 :=
      (continuous_abs.rpow_const fun _ => Or.inr hp1_pos.le).continuousAt
    have hlim0 : Tendsto (fun x : ℝ => |x| ^ (p - 1)) (𝓝[≠] 0) (𝓝 0) := by
      simpa [Real.zero_rpow hp1_pos.ne'] using hcont.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlim0
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx_pos : 0 < |x| := abs_pos.mpr hx
    have hsign : |if 0 ≤ x then (1 : ℝ) else -1| = 1 := by split_ifs <;> norm_num
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_inv, hsign, one_mul,
      abs_of_nonneg (Real.rpow_nonneg hx_pos.le p)]
    have hpow : |x|⁻¹ * |x| ^ p = |x| ^ (p - 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hx_pos]
      congr 1; ring
    exact hpow.le
  · rw [abs_of_pos ht_pos]
    have hd : HasDerivAt (fun x : ℝ => x ^ p) (p * t ^ (p - 1)) t := by
      simpa using (hasDerivAt_id t).rpow_const (p := p) (Or.inl ht_pos.ne')
    have hev : (fun x : ℝ => x ^ p) =ᶠ[𝓝 t]
        (fun x : ℝ => (if 0 ≤ x then (1 : ℝ) else -1) * |x| ^ p) := by
      filter_upwards [Ioi_mem_nhds ht_pos] with x hx
      have hx_pos : 0 < x := mem_Ioi.mp hx
      simp [hx_pos.le, abs_of_pos hx_pos]
    exact hd.congr_of_eventuallyEq hev.symm

/-- Whittle (1960, Lemma 1): for `r > 3` and any `s : ℝ`, `u ↦ |s + √u|^r + |s - √u|^r` is convex
on `[0, ∞)`. -/
private lemma whittle_convexOn_sqrt {r : ℝ} (hr3 : 3 < r) (s : ℝ) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun u => |s + Real.sqrt u| ^ r + |s - Real.sqrt u| ^ r) := by
  let f : ℝ → ℝ := fun t => |t| ^ r
  let f1 : ℝ → ℝ := fun t => r * ((if 0 ≤ t then (1 : ℝ) else -1) * |t| ^ (r - 1))
  let f2 : ℝ → ℝ := fun t => r * (r - 1) * |t| ^ (r - 2)
  let f3 : ℝ → ℝ := fun t =>
    r * (r - 1) * (r - 2) * (if 0 ≤ t then (1 : ℝ) else -1) * |t| ^ (r - 3)
  have hf_d : ∀ t : ℝ, HasDerivAt f (f1 t) t := fun t =>
    (hasDerivAt_abs_rpow (by linarith) t).congr_deriv (by dsimp [f1]; ring)
  have hf1_d : ∀ t : ℝ, HasDerivAt f1 (f2 t) t := fun t =>
    ((hasDerivAt_sign_abs_rpow (by linarith) t).const_mul r).congr_deriv
      (by dsimp [f2]; rw [show r - 1 - 1 = r - 2 from by ring]; ring)
  have hf2_d : ∀ t : ℝ, HasDerivAt f2 (f3 t) t := fun t =>
    ((hasDerivAt_abs_rpow (by linarith) t).const_mul (r * (r - 1))).congr_deriv
      (by dsimp [f3]; rw [show r - 2 - 1 = r - 3 from by ring]; ring)
  have hf3_mono : Monotone f3 := by
    intro t₁ t₂ ht
    dsimp [f3]
    have hr1 : 0 < r - 1 := by linarith
    have hr2 : 0 < r - 2 := by linarith
    have hr3_pos : 0 < r - 3 := by linarith
    have hc : 0 < r * (r - 1) * (r - 2) := by positivity
    by_cases h1 : 0 ≤ t₁
    · have h2 : 0 ≤ t₂ := h1.trans ht
      rw [ite_eq_left_iff.mpr fun h => absurd h1 h, ite_eq_left_iff.mpr fun h => absurd h2 h,
        abs_of_nonneg h1, abs_of_nonneg h2]
      have hp := Real.rpow_le_rpow h1 ht hr3_pos.le
      nlinarith
    · rw [ite_eq_right_iff.mpr fun h => absurd h h1]
      by_cases h2 : 0 ≤ t₂
      · rw [ite_eq_left_iff.mpr fun h => absurd h2 h]
        have hp1 : 0 ≤ |t₁| ^ (r - 3) := Real.rpow_nonneg (abs_nonneg _) _
        have hp2 : 0 ≤ |t₂| ^ (r - 3) := Real.rpow_nonneg (abs_nonneg _) _
        nlinarith
      · rw [ite_eq_right_iff.mpr fun h => absurd h h2]
        have ht1_neg : t₁ < 0 := not_le.mp h1
        have ht2_neg : t₂ < 0 := not_le.mp h2
        rw [abs_of_neg ht1_neg, abs_of_neg ht2_neg]
        have hp := Real.rpow_le_rpow (by linarith) (by linarith : -t₂ ≤ -t₁) hr3_pos.le
        nlinarith
  let h : ℝ → ℝ := fun x => f (s + x) + f (s - x)
  let h1 : ℝ → ℝ := fun x => f1 (s + x) - f1 (s - x)
  let h2 : ℝ → ℝ := fun x => f2 (s + x) + f2 (s - x)
  have hh_d : ∀ x : ℝ, HasDerivAt h (h1 x) x := by
    intro x
    have hp := (hf_d (s + x)).comp x ((hasDerivAt_const x s).fun_add (hasDerivAt_id x))
    have hm := (hf_d (s - x)).comp x ((hasDerivAt_const x s).fun_sub (hasDerivAt_id x))
    exact (hp.fun_add hm).congr_deriv (by dsimp [h1]; ring)
  have hh1_d : ∀ x : ℝ, HasDerivAt h1 (h2 x) x := by
    intro x
    have hp := (hf1_d (s + x)).comp x ((hasDerivAt_const x s).fun_add (hasDerivAt_id x))
    have hm := (hf1_d (s - x)).comp x ((hasDerivAt_const x s).fun_sub (hasDerivAt_id x))
    exact (hp.fun_sub hm).congr_deriv (by dsimp [h2]; ring)
  have hh2_d : ∀ x : ℝ, HasDerivAt h2 (f3 (s + x) - f3 (s - x)) x := by
    intro x
    have hp := (hf2_d (s + x)).comp x ((hasDerivAt_const x s).fun_add (hasDerivAt_id x))
    have hm := (hf2_d (s - x)).comp x ((hasDerivAt_const x s).fun_sub (hasDerivAt_id x))
    exact (hp.fun_add hm).congr_deriv (by ring)
  -- `ψ(x) = x * h2 x - h1 x ≥ 0` on `[0, ∞)`
  let ψ : ℝ → ℝ := fun x => x * h2 x - h1 x
  have hψ_d : ∀ x : ℝ, HasDerivAt ψ (x * (f3 (s + x) - f3 (s - x))) x := by
    intro x
    exact (((hasDerivAt_id x).fun_mul (hh2_d x)).fun_sub (hh1_d x)).congr_deriv (by dsimp; ring)
  have hψ_nn : ∀ x : ℝ, 0 ≤ x → 0 ≤ ψ x := by
    intro x hx
    have hψ_mono : MonotoneOn ψ (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun y _ => (hψ_d y).continuousAt.continuousWithinAt)
        (fun y _ => (hψ_d y).differentiableAt.differentiableWithinAt) fun y hy => ?_
      rw [interior_Ici] at hy
      rw [(hψ_d y).deriv]
      have hy_pos : 0 < y := mem_Ioi.mp hy
      exact mul_nonneg hy_pos.le (sub_nonneg.mpr (hf3_mono (by linarith)))
    have h0 : ψ 0 = 0 := by simp [ψ, h1]
    exact h0 ▸ hψ_mono (Set.mem_Ici.mpr le_rfl) hx hx
  -- Apply `convexOn_of_hasDerivWithinAt2_nonneg` to `G(u) = h (√u)` on `[0, ∞)`
  let G : ℝ → ℝ := fun u => h (Real.sqrt u)
  let G1 : ℝ → ℝ := fun u => h1 (Real.sqrt u) / (2 * Real.sqrt u)
  let G2 : ℝ → ℝ := fun u => ψ (Real.sqrt u) / (4 * u * Real.sqrt u)
  have hG_cont : ContinuousOn G (Set.Ici 0) := by
    have hf_cont : Continuous f := continuous_abs.rpow_const fun _ => Or.inr (by linarith)
    have hh_cont : Continuous h :=
      (hf_cont.comp (continuous_const.add continuous_id)).add
        (hf_cont.comp (continuous_const.sub continuous_id))
    exact (hh_cont.comp Real.continuous_sqrt).continuousOn
  refine convexOn_of_hasDerivWithinAt2_nonneg (f' := G1) (f'' := G2) (convex_Ici 0) hG_cont ?_ ?_ ?_
  · intro u hu
    rw [interior_Ici] at hu
    have hu_pos : 0 < u := mem_Ioi.mp hu
    have hd := (hh_d (Real.sqrt u)).comp u (Real.hasDerivAt_sqrt hu_pos.ne')
    exact (hd.congr_deriv (by dsimp [G1]; ring)).hasDerivWithinAt
  · intro u hu
    rw [interior_Ici] at hu
    have hu_pos : 0 < u := mem_Ioi.mp hu
    have hsu_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
    have hd_num := (hh1_d (Real.sqrt u)).comp u (Real.hasDerivAt_sqrt hu_pos.ne')
    have hd_den := (Real.hasDerivAt_sqrt hu_pos.ne').const_mul 2
    have hquot := hd_num.fun_div hd_den (by positivity)
    refine (hquot.congr_deriv ?_).hasDerivWithinAt
    dsimp [G2, ψ]
    have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu_pos.le
    field_simp [hu_pos.ne', hsu_pos.ne']
    rw [hsq]
    ring
  · intro u hu
    rw [interior_Ici] at hu
    have hu_pos : 0 < u := mem_Ioi.mp hu
    dsimp [G2]
    exact div_nonneg (hψ_nn (Real.sqrt u) (Real.sqrt_nonneg u)) (by positivity)

/-- Pointwise 4-point Rademacher inequality `(B.73)` for `r > 3`. -/
private lemma whittle_four_point_le {r : ℝ} (hr3 : 3 < r) (s α β : ℝ) :
    (|s + α + β| ^ r + |s + α - β| ^ r + |s - α + β| ^ r + |s - α - β| ^ r) ≤
      |s + 2 * Real.sqrt ((α ^ 2 + β ^ 2) / 2)| ^ r + 2 * |s| ^ r +
        |s - 2 * Real.sqrt ((α ^ 2 + β ^ 2) / 2)| ^ r := by
  set m : ℝ := Real.sqrt ((α ^ 2 + β ^ 2) / 2)
  have hm_nn : 0 ≤ m := Real.sqrt_nonneg _
  set c : ℝ := 2 * (α ^ 2 + β ^ 2)
  have hc_nn : 0 ≤ c := by dsimp [c]; positivity
  set u1 : ℝ := (α + β) ^ 2
  set u2 : ℝ := (α - β) ^ 2
  have hu1_nn : 0 ≤ u1 := sq_nonneg _
  have hu2_nn : 0 ≤ u2 := sq_nonneg _
  have hsum_c : u1 + u2 = c := by dsimp [u1, u2, c]; ring
  let G : ℝ → ℝ := fun u => |s + Real.sqrt u| ^ r + |s - Real.sqrt u| ^ r
  have hconv := whittle_convexOn_sqrt hr3 s
  -- Identify `G u1`, `G u2`, `G c`, `G 0`
  have habs_symm : ∀ x : ℝ, |s + (|x|)| ^ r + |s - (|x|)| ^ r = |s + x| ^ r + |s - x| ^ r := by
    intro x
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx, sub_neg_eq_add, show s + -x = s - x from by ring, add_comm]
  have hGu1 : G u1 = |s + α + β| ^ r + |s - α - β| ^ r := by
    dsimp [G, u1]
    rw [Real.sqrt_sq_eq_abs, habs_symm (α + β)]
    have h1 : s + (α + β) = s + α + β := by ring
    have h2 : s - (α + β) = s - α - β := by ring
    rw [h1, h2]
  have hGu2 : G u2 = |s + α - β| ^ r + |s - α + β| ^ r := by
    dsimp [G, u2]
    rw [Real.sqrt_sq_eq_abs, habs_symm (α - β)]
    have h1 : s + (α - β) = s + α - β := by ring
    have h2 : s - (α - β) = s - α + β := by ring
    rw [h1, h2]
  have hGc : G c = |s + 2 * m| ^ r + |s - 2 * m| ^ r := by
    dsimp [G]
    have hsqrt_c : Real.sqrt c = 2 * m := by
      have hcm : c = (2 * m) ^ 2 := by
        dsimp [c, m]
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        ring
      rw [hcm, Real.sqrt_sq (by positivity)]
    rw [hsqrt_c]
  have hG0 : G 0 = 2 * |s| ^ r := by
    dsimp [G]
    rw [Real.sqrt_zero, add_zero, sub_zero, two_mul]
  rcases eq_or_lt_of_le hc_nn with hc0 | hc_pos
  · have hu1_0 : u1 = 0 := by linarith
    have hu2_0 : u2 = 0 := by linarith
    have h1 : G u1 + G u2 = G c + G 0 := by rw [hu1_0, hu2_0, ← hc0]
    linarith
  · have hj1 : G ((u1 / c) • c + (1 - u1 / c) • 0) ≤
        (u1 / c) • G c + (1 - u1 / c) • G 0 :=
      hconv.2 (Set.mem_Ici.mpr hc_nn) (Set.mem_Ici.mpr le_rfl)
        (div_nonneg hu1_nn hc_pos.le)
        (sub_nonneg.mpr ((div_le_one hc_pos).mpr (by linarith)))
        (by ring)
    have hj2 : G ((u2 / c) • c + (1 - u2 / c) • 0) ≤
        (u2 / c) • G c + (1 - u2 / c) • G 0 :=
      hconv.2 (Set.mem_Ici.mpr hc_nn) (Set.mem_Ici.mpr le_rfl)
        (div_nonneg hu2_nn hc_pos.le)
        (sub_nonneg.mpr ((div_le_one hc_pos).mpr (by linarith)))
        (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, div_mul_cancel₀ _ hc_pos.ne'] at hj1 hj2
    have hsum_G : G u1 + G u2 ≤ G c + G 0 := by
      have hadd := add_le_add hj1 hj2
      have h1 : u1 / c * G c + (1 - u1 / c) * G 0 + (u2 / c * G c + (1 - u2 / c) * G 0) =
          ((u1 + u2) / c) * G c + (2 - (u1 + u2) / c) * G 0 := by ring
      rw [h1, hsum_c, div_self hc_pos.ne'] at hadd
      linarith
    linarith

/-- Pairwise RMS replacement `F b ≤ F b'` on `signVec n` for `r > 3`. -/
private lemma signVec_rpow_pair_replace_le {n : ℕ} {r : ℝ} (hr3 : 3 < r)
    (b : Fin n → ℝ) (i j : Fin n) (hij : i ≠ j) :
    ∫ c, |∑ k : Fin n, b k * c k| ^ r ∂(signVec n) ≤
      ∫ c, |∑ k : Fin n,
        (if k = i ∨ k = j then Real.sqrt (((b i) ^ 2 + (b j) ^ 2) / 2) else b k) * c k| ^ r
        ∂(signVec n) := by
  classical
  set m : ℝ := Real.sqrt (((b i) ^ 2 + (b j) ^ 2) / 2)
  let R_set : Finset (Fin n) := (Finset.univ.erase i).erase j
  let S : (Fin n → ℝ) → ℝ := fun c => ∑ k ∈ R_set, b k * c k
  have hS_meas : Measurable S :=
    Finset.measurable_sum R_set fun k _ => measurable_const.mul (measurable_pi_apply k)
  -- Block independence of `(S, c_i, c_j)` via pushforward onto `ℝ × ℝ × ℝ`
  let P_set : Finset (Fin n) := {i, j}
  have hdisj : Disjoint R_set P_set := by
    rw [Finset.disjoint_left]
    intro k hkR hkP
    simp only [R_set, Finset.mem_erase, P_set, Finset.mem_insert, Finset.mem_singleton] at hkR hkP
    rcases hkP with rfl | rfl
    · exact hkR.2.1 rfl
    · exact hkR.1 rfl
  have hind_blocks : IndepFun (fun (c : Fin n → ℝ) (k : R_set) => c k)
      (fun (c : Fin n → ℝ) (k : P_set) => c k) (signVec n) :=
    (iIndepFun_eval_signVec n).indepFun_finset R_set P_set hdisj (fun k => measurable_pi_apply k)
  let φ_S : (R_set → ℝ) → ℝ := fun u => ∑ k : R_set, b k.1 * u k
  have hφ_S_meas : Measurable φ_S :=
    Finset.measurable_sum Finset.univ fun k _ => measurable_const.mul (measurable_pi_apply k)
  have hS_comp : S = φ_S ∘ (fun (c : Fin n → ℝ) (k : R_set) => c k) := by
    ext c
    simp only [S, φ_S, Function.comp_apply, Finset.univ_eq_attach]
    exact (Finset.sum_attach R_set fun k => b k * c k).symm
  let φ_P : (P_set → ℝ) → ℝ × ℝ := fun v =>
    (v ⟨i, Finset.mem_insert_self i {j}⟩,
     v ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩)
  have hφ_P_meas : Measurable φ_P :=
    (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have hind_SP : IndepFun S (fun c : Fin n → ℝ => (c i, c j)) (signVec n) := by
    rw [hS_comp]
    exact hind_blocks.comp hφ_S_meas hφ_P_meas
  -- Joint law of `(c i, c j)` is `radLaw.prod radLaw`
  have hind_ij : IndepFun (fun c : Fin n → ℝ => c i) (fun c : Fin n → ℝ => c j) (signVec n) :=
    (iIndepFun_eval_signVec n).indepFun hij
  have hmap_ij : (signVec n).map (fun c : Fin n → ℝ => (c i, c j)) = radLaw.prod radLaw := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
      (measurable_pi_apply j).aemeasurable).mp hind_ij,
      (measurePreserving_eval_signVec n i).map_eq,
      (measurePreserving_eval_signVec n j).map_eq]
  let μ_S : Measure ℝ := (signVec n).map S
  have : IsProbabilityMeasure μ_S := by
    dsimp [μ_S]
    have : AEMeasurable S (signVec n) := hS_meas.aemeasurable
    infer_instance
  have hmap_triple : (signVec n).map (fun c : Fin n → ℝ => (S c, (c i, c j))) =
      μ_S.prod (radLaw.prod radLaw) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hS_meas.aemeasurable
      ((measurable_pi_apply i).prodMk (measurable_pi_apply j)).aemeasurable).mp hind_SP, hmap_ij]
  -- Evaluate `∫ c, |S c + α * c i + β * c j|^r ∂(signVec n)` for arbitrary `(α, β)`
  have heval : ∀ α β : ℝ,
      Integrable (fun s : ℝ =>
        (1 / 4 : ℝ) * (|s + α + β| ^ r + |s + α - β| ^ r + |s - α + β| ^ r + |s - α - β| ^ r)) μ_S ∧
      ∫ c, |S c + α * c i + β * c j| ^ r ∂(signVec n) =
        ∫ s, (1 / 4 : ℝ) * (|s + α + β| ^ r + |s + α - β| ^ r +
          |s - α + β| ^ r + |s - α - β| ^ r) ∂μ_S := by
    intro α β
    have hr0 : 0 < r := by linarith
    let H : ℝ × (ℝ × ℝ) → ℝ := fun q => |q.1 + α * q.2.1 + β * q.2.2| ^ r
    have hH_cont : Continuous H :=
      (((continuous_fst.add (continuous_const.mul (continuous_fst.comp continuous_snd))).add
        (continuous_const.mul (continuous_snd.comp continuous_snd))).abs).rpow_const
        fun _ => Or.inr hr0.le
    let M_S : ℝ := (∑ k ∈ R_set, |b k|) + |α| + |β|
    have hH_bdd : ∀ᵐ c ∂(signVec n), |S c + α * c i + β * c j| ^ r ≤ (max M_S 1) ^ r := by
      filter_upwards [signVec_ae_pm n] with c hc
      refine Real.rpow_le_rpow (abs_nonneg _) ?_ hr0.le
      refine (abs_add_three (S c) (α * c i) (β * c j)).trans ?_
      have hS_le : |S c| ≤ ∑ k ∈ R_set, |b k| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rcases hc k with h1 | h1 <;> simp [h1]
      have hi_le : |α * c i| = |α| := by rcases hc i with h1 | h1 <;> simp [h1]
      have hj_le : |β * c j| = |β| := by rcases hc j with h1 | h1 <;> simp [h1]
      rw [hi_le, hj_le]
      dsimp [M_S]
      linarith [le_max_left M_S 1]
    have hH_int_sv : Integrable (fun c => H (S c, (c i, c j))) (signVec n) := by
      refine Integrable.of_bound
        (hH_cont.measurable.comp
          (hS_meas.prodMk ((measurable_pi_apply i).prodMk (measurable_pi_apply j)))).aestronglyMeasurable
        ((max M_S 1) ^ r) ?_
      filter_upwards [hH_bdd] with c hc
      change |(|S c + α * c i + β * c j| ^ r)| ≤ (max M_S 1) ^ r
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]
      exact hc
    have hH_int_prod : Integrable H (μ_S.prod (radLaw.prod radLaw)) := by
      rw [← hmap_triple]
      exact (integrable_map_measure
        (by rw [hmap_triple]; exact hH_cont.aestronglyMeasurable)
        (hS_meas.prodMk ((measurable_pi_apply i).prodMk (measurable_pi_apply j))).aemeasurable).mpr
        hH_int_sv
    have hmap_int : ∫ c, H (S c, (c i, c j)) ∂(signVec n) =
        ∫ q, H q ∂(μ_S.prod (radLaw.prod radLaw)) := by
      conv_rhs => rw [← hmap_triple]
      exact (integral_map
        (hS_meas.prodMk ((measurable_pi_apply i).prodMk (measurable_pi_apply j))).aemeasurable
        (by rw [hmap_triple]; exact hH_cont.aestronglyMeasurable)).symm
    have hinner : ∀ s : ℝ, ∫ p : ℝ × ℝ, H (s, p) ∂(radLaw.prod radLaw) =
        (1 / 4 : ℝ) * (|s + α + β| ^ r + |s + α - β| ^ r +
          |s - α + β| ^ r + |s - α - β| ^ r) := by
      intro s
      have hslice_int : Integrable (fun p : ℝ × ℝ => H (s, p)) (radLaw.prod radLaw) := by
        refine Integrable.of_bound
          (hH_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
          ((|s| + |α| + |β|) ^ r) ?_
        have hpm1 : ∀ᵐ p : ℝ × ℝ ∂(radLaw.prod radLaw), (p.1 = 1 ∨ p.1 = -1) ∧ (p.2 = 1 ∨ p.2 = -1) :=
          (measurePreserving_fst.quasiMeasurePreserving.tendsto_ae.eventually radLaw_ae_pm).and
            (measurePreserving_snd.quasiMeasurePreserving.tendsto_ae.eventually radLaw_ae_pm)
        filter_upwards [hpm1] with p ⟨hp1, hp2⟩
        change |(|s + α * p.1 + β * p.2| ^ r)| ≤ (|s| + |α| + |β|) ^ r
        rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]
        refine Real.rpow_le_rpow (abs_nonneg _) ?_ hr0.le
        refine (abs_add_three s (α * p.1) (β * p.2)).trans ?_
        have h1 : |α * p.1| = |α| := by rcases hp1 with h | h <;> simp [h]
        have h2 : |β * p.2| = |β| := by rcases hp2 with h | h <;> simp [h]
        linarith
      rw [integral_prod _ hslice_int]
      simp_rw [radLaw_integral]
      dsimp [H]
      have r1 : s + α * 1 + β * 1 = s + α + β := by ring
      have r2 : s + α * 1 + β * (-1) = s + α - β := by ring
      have r3 : s + α * (-1) + β * 1 = s - α + β := by ring
      have r4 : s + α * (-1) + β * (-1) = s - α - β := by ring
      rw [r1, r2, r3, r4]
      ring
    have hslice_S_int := hH_int_prod.integral_prod_left
    simp_rw [hinner] at hslice_S_int
    refine ⟨hslice_S_int, ?_⟩
    rw [hmap_int, integral_prod _ hH_int_prod]
    simp_rw [hinner]
  -- Decompose both sums into `S c + ...`
  have hsum_orig : ∀ c : Fin n → ℝ,
      (∑ k : Fin n, b k * c k) = S c + b i * c i + b j * c j := by
    intro c
    have hi_erase_j : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
    have h1 : (∑ k : Fin n, b k * c k) =
        b j * c j + ∑ k ∈ Finset.univ.erase j, b k * c k :=
      (Finset.add_sum_erase Finset.univ (fun k => b k * c k) (Finset.mem_univ j)).symm
    have h2 : (∑ k ∈ Finset.univ.erase j, b k * c k) =
        b i * c i + ∑ k ∈ (Finset.univ.erase j).erase i, b k * c k :=
      (Finset.add_sum_erase (Finset.univ.erase j) (fun k => b k * c k) hi_erase_j).symm
    have hR_eq : (Finset.univ.erase j).erase i = R_set := by
      ext k; simp [R_set, and_comm]
    rw [h1, h2, hR_eq]
    dsimp [S]
    ring
  let b' : Fin n → ℝ := fun k => if k = i ∨ k = j then m else b k
  have hsum_new : ∀ c : Fin n → ℝ,
      (∑ k : Fin n, b' k * c k) = S c + m * c i + m * c j := by
    intro c
    have hi_erase_j : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
    have h1 : (∑ k : Fin n, b' k * c k) =
        b' j * c j + ∑ k ∈ Finset.univ.erase j, b' k * c k :=
      (Finset.add_sum_erase Finset.univ (fun k => b' k * c k) (Finset.mem_univ j)).symm
    have h2 : (∑ k ∈ Finset.univ.erase j, b' k * c k) =
        b' i * c i + ∑ k ∈ (Finset.univ.erase j).erase i, b' k * c k :=
      (Finset.add_sum_erase (Finset.univ.erase j) (fun k => b' k * c k) hi_erase_j).symm
    have hR_eq : (Finset.univ.erase j).erase i = R_set := by
      ext k; simp [R_set, and_comm]
    have hS_b' : (∑ k ∈ R_set, b' k * c k) = S c := by
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [R_set, Finset.mem_erase] at hk
      have hnot : ¬ (k = i ∨ k = j) := by tauto
      simp [b', hnot]
    have hbi' : b' i = m := by simp [b']
    have hbj' : b' j = m := by simp [b']
    rw [h1, h2, hR_eq, hS_b', hbi', hbj']
    ring
  simp_rw [hsum_orig]
  change _ ≤ ∫ c, |∑ k : Fin n, b' k * c k| ^ r ∂(signVec n)
  simp_rw [hsum_new]
  rw [(heval (b i) (b j)).2, (heval m m).2]
  refine integral_mono (heval (b i) (b j)).1 (heval m m).1 fun s => ?_
  have hw := whittle_four_point_le hr3 s (b i) (b j)
  have hm_simp : |s + m - m| ^ r + |s - m + m| ^ r = 2 * |s| ^ r := by
    have h1 : s + m - m = s := by ring
    have h2 : s - m + m = s := by ring
    rw [h1, h2, two_mul]
  have hm2 : s + m + m = s + 2 * m := by ring
  have hm2' : s - m - m = s - 2 * m := by ring
  dsimp only
  rw [hm2, hm2']
  linarith

/-- Continuity of `b ↦ ∫ c, |∑ k, b k * c k|^r ∂(signVec n)` for `r > 0`. -/
private lemma continuous_signVec_rpow {n : ℕ} {r : ℝ} (hr0 : 0 < r) :
    Continuous (fun b : Fin n → ℝ => ∫ c, |∑ k : Fin n, b k * c k| ^ r ∂(signVec n)) := by
  rw [continuous_iff_continuousAt]
  intro b₀
  refine continuousAt_of_dominated
    (bound := fun _ : Fin n → ℝ => ((max (n : ℝ) 1) * (‖b₀‖ + 1)) ^ r)
    ?_ ?_ (integrable_const _) ?_
  · refine Eventually.of_forall fun b => ?_
    exact (((continuous_finsetSum Finset.univ fun k _ =>
      (continuous_apply k).const_smul (b k)).abs).rpow_const
      fun _ => Or.inr hr0.le).aestronglyMeasurable
  · refine eventually_nhds_iff.mpr ⟨Metric.ball b₀ 1, fun b hb => ?_, Metric.isOpen_ball,
      Metric.mem_ball_self zero_lt_one⟩
    have hnorm_b : ‖b‖ ≤ ‖b₀‖ + 1 := by
      have hd : ‖b - b₀‖ < 1 := Metric.mem_ball.mp hb
      have := norm_sub_norm_le b b₀
      linarith
    filter_upwards [signVec_ae_pm n] with c hc
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]
    refine Real.rpow_le_rpow (abs_nonneg _) ?_ hr0.le
    calc |∑ k : Fin n, b k * c k|
        ≤ ∑ k : Fin n, |b k * c k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin n, (‖b₀‖ + 1) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hck : |b k * c k| = |b k| := by rcases hc k with h | h <;> simp [h]
          rw [hck]
          exact (norm_le_pi_norm b k).trans hnorm_b
      _ = (n : ℝ) * (‖b₀‖ + 1) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (max (n : ℝ) 1) * (‖b₀‖ + 1) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · filter_upwards with c
    exact (((continuous_finsetSum Finset.univ fun k _ =>
      (continuous_apply k).mul continuous_const).abs).rpow_const
      fun _ => Or.inr hr0.le).continuousAt

/-- Compactness argument for `(B.72)`: for `r > 3`, `n ≥ 1`, and `∑ b_i^2 = 1`,
`∫ |∑ b_i c_i|^r ∂(signVec n) ≤ ∫ |n^{-1/2} ∑ c_i|^r ∂(signVec n)`. -/
private lemma whittle_equal_weights_bound {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr3 : 3 < r)
    {b : Fin n → ℝ} (hb_sq : ∑ i : Fin n, (b i) ^ 2 = 1) :
    ∫ c, |∑ i : Fin n, b i * c i| ^ r ∂(signVec n) ≤
      ∫ c, |∑ i : Fin n, (Real.sqrt (n : ℝ))⁻¹ * c i| ^ r ∂(signVec n) := by
  have hr0 : 0 < r := by linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let F : (Fin n → ℝ) → ℝ := fun u => ∫ c, |∑ i : Fin n, u i * c i| ^ r ∂(signVec n)
  have hF_cont : Continuous F := continuous_signVec_rpow hr0
  -- Step 1: Replace `b i` by `|b i|` without changing `F` (via `signVec_map_mul_pm`)
  let b_abs : Fin n → ℝ := fun i => |b i|
  have hF_abs : F b = F b_abs := by
    let sgn : Fin n → ℝ := fun i => if 0 ≤ b i then 1 else -1
    have hsgn_pm : ∀ i, sgn i = 1 ∨ sgn i = -1 := fun i => by dsimp [sgn]; split_ifs <;> simp
    have hmap_sgn := signVec_map_mul_pm hsgn_pm
    have hrew : ∀ c : Fin n → ℝ, (∑ i : Fin n, b i * c i) =
        ∑ i : Fin n, b_abs i * (sgn i * c i) := by
      intro c
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [b_abs, sgn]
      by_cases h : 0 ≤ b i
      · simp [h, abs_of_nonneg h]
      · have hneg : b i < 0 := not_le.mp h
        simp [h, abs_of_neg hneg]
    dsimp [F]
    simp_rw [hrew]
    let f_sgn : (Fin n → ℝ) → (Fin n → ℝ) := fun s i => sgn i * s i
    have hf_sgn_meas : Measurable f_sgn :=
      Measurable.of_eval fun i => measurable_const.mul (measurable_pi_apply i)
    have hmap_f : (signVec n).map f_sgn = signVec n := hmap_sgn
    conv_rhs => rw [← hmap_f]
    have hg_meas : Measurable (fun c : Fin n → ℝ => |∑ i : Fin n, b_abs i * c i| ^ r) :=
      (continuous_abs.measurable.comp
        (Finset.measurable_sum Finset.univ fun i _ =>
          measurable_const.mul (measurable_pi_apply i))).pow_const r
    exact (integral_map hf_sgn_meas.aemeasurable
      (by rw [hmap_f]; exact hg_meas.aestronglyMeasurable)).symm
  -- Step 2: Maximize `F` on `K = {u | (∀ i, 0 ≤ u i) ∧ ∑ u_i^2 = 1}`, then maximize `L(u) = ∑ u_i`
  let K : Set (Fin n → ℝ) := {u | (∀ i, 0 ≤ u i) ∧ ∑ i : Fin n, (u i) ^ 2 = 1}
  let u_unif : Fin n → ℝ := fun _ => (Real.sqrt (n : ℝ))⁻¹
  have hu_unif_K : u_unif ∈ K := by
    refine ⟨fun _ => inv_nonneg.mpr (Real.sqrt_nonneg _), ?_⟩
    simp [u_unif, Finset.sum_const, nsmul_eq_mul, inv_pow, Real.sq_sqrt hn_pos.le, hn_pos.ne']
  have hb_abs_K : b_abs ∈ K := by
    refine ⟨fun i => abs_nonneg _, ?_⟩
    simpa [b_abs, sq_abs] using hb_sq
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {u : Fin n → ℝ | ∀ i, 0 ≤ u i} := by
      have heq : {u : Fin n → ℝ | ∀ i, 0 ≤ u i} = ⋂ i : Fin n, {u | 0 ≤ u i} := by ext u; simp
      rw [heq]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {u : Fin n → ℝ | ∑ i : Fin n, (u i) ^ 2 = 1} :=
      isClosed_eq (continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).pow 2)
        continuous_const
    exact h1.inter h2
  have hK_bdd : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun u hu => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hsq_le : (u i) ^ 2 ≤ 1 := by
      rw [← hu.2]
      exact Finset.single_le_sum (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i)
    rw [Real.norm_eq_abs]
    exact abs_le_one_iff_mul_self_le_one.mpr (by linarith [sq (u i)])
  have hK_comp : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  obtain ⟨u_max, hu_max_K, hu_max_spec⟩ :=
    hK_comp.exists_isMaxOn ⟨u_unif, hu_unif_K⟩ hF_cont.continuousOn
  let K_opt : Set (Fin n → ℝ) := {u ∈ K | F u_max ≤ F u}
  have hK_opt_comp : IsCompact K_opt :=
    hK_comp.inter_right (isClosed_le continuous_const hF_cont)
  let L : (Fin n → ℝ) → ℝ := fun u => ∑ i : Fin n, u i
  have hL_cont : Continuous L := continuous_finsetSum Finset.univ fun i _ => continuous_apply i
  obtain ⟨u_star, hu_star_opt, hu_star_L⟩ :=
    hK_opt_comp.exists_isMaxOn ⟨u_max, hu_max_K, le_rfl⟩ hL_cont.continuousOn
  -- Show all coordinates of `u_star` are equal
  have hu_star_const : ∀ i j : Fin n, u_star i = u_star j := by
    intro i j
    by_contra hij_val
    have hij : i ≠ j := fun h => hij_val (congrArg u_star h)
    set m : ℝ := Real.sqrt (((u_star i) ^ 2 + (u_star j) ^ 2) / 2)
    let u' : Fin n → ℝ := fun k => if k = i ∨ k = j then m else u_star k
    have hu'_K : u' ∈ K := by
      refine ⟨fun k => ?_, ?_⟩
      · dsimp [u']
        split_ifs
        · exact Real.sqrt_nonneg _
        · exact hu_star_opt.1.1 k
      · classical
        let R_set : Finset (Fin n) := (Finset.univ.erase j).erase i
        have hi_ej : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
        have hsplit : ∀ v : Fin n → ℝ,
            (∑ k : Fin n, (v k) ^ 2) = (v j) ^ 2 + (v i) ^ 2 + ∑ k ∈ R_set, (v k) ^ 2 := by
          intro v
          rw [← Finset.add_sum_erase Finset.univ (fun k => (v k) ^ 2) (Finset.mem_univ j),
            ← Finset.add_sum_erase (Finset.univ.erase j) (fun k => (v k) ^ 2) hi_ej, add_assoc]
        rw [hsplit u']
        have h1 := hu_star_opt.1.2
        rw [hsplit u_star] at h1
        have hR_eq : (∑ k ∈ R_set, (u' k) ^ 2) = ∑ k ∈ R_set, (u_star k) ^ 2 := by
          refine Finset.sum_congr rfl fun k hk => ?_
          simp only [R_set, Finset.mem_erase] at hk
          have hnot : ¬ (k = i ∨ k = j) := by tauto
          simp [u', hnot]
        have hm_sq : m ^ 2 = ((u_star i) ^ 2 + (u_star j) ^ 2) / 2 :=
          Real.sq_sqrt (by positivity)
        have hui : u' i = m := by simp [u']
        have huj : u' j = m := by simp [u']
        rw [hui, huj, hR_eq, hm_sq]
        linarith
    have hF_le : F u_star ≤ F u' := signVec_rpow_pair_replace_le hr3 u_star i j hij
    have hu'_opt : u' ∈ K_opt := ⟨hu'_K, hu_star_opt.2.trans hF_le⟩
    have hL_le : L u' ≤ L u_star := hu_star_L hu'_opt
    -- Contradiction: `2 * m > u_star i + u_star j` since `u_star i ≠ u_star j` and `0 ≤ u_star`
    have h2m_gt : u_star i + u_star j < 2 * m := by
      have hnn_sum : 0 ≤ u_star i + u_star j := add_nonneg (hu_star_opt.1.1 i) (hu_star_opt.1.1 j)
      have hsq_lt : (u_star i + u_star j) ^ 2 < (2 * m) ^ 2 := by
        have hm_sq : (2 * m) ^ 2 = 2 * ((u_star i) ^ 2 + (u_star j) ^ 2) := by
          dsimp [m]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
        rw [hm_sq]
        have hpos_diff : 0 < (u_star i - u_star j) ^ 2 :=
          sq_pos_of_ne_zero (sub_ne_zero.mpr hij_val)
        nlinarith
      nlinarith [Real.sqrt_nonneg (((u_star i) ^ 2 + (u_star j) ^ 2) / 2)]
    classical
    let R_set : Finset (Fin n) := (Finset.univ.erase j).erase i
    have hi_ej : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
    have hsplitL : ∀ v : Fin n → ℝ,
        L v = v j + v i + ∑ k ∈ R_set, v k := by
      intro v
      dsimp [L]
      rw [← Finset.add_sum_erase Finset.univ v (Finset.mem_univ j),
        ← Finset.add_sum_erase (Finset.univ.erase j) v hi_ej, add_assoc]
    have hR_L : (∑ k ∈ R_set, u' k) = ∑ k ∈ R_set, u_star k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [R_set, Finset.mem_erase] at hk
      have hnot : ¬ (k = i ∨ k = j) := by tauto
      simp [u', hnot]
    have hui : u' i = m := by simp [u']
    have huj : u' j = m := by simp [u']
    rw [hsplitL u', hsplitL u_star, hui, huj, hR_L] at hL_le
    linarith
  -- Hence `u_star = u_unif`
  have hu_star_eq : u_star = u_unif := by
    let i0 : Fin n := ⟨0, hn⟩
    have hconst : ∀ i, u_star i = u_star i0 := fun i => hu_star_const i i0
    have hsq1 := hu_star_opt.1.2
    simp_rw [hconst] at hsq1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsq1
    have hval_sq : (u_star i0) ^ 2 = (n : ℝ)⁻¹ := by
      field_simp [hn_pos.ne']
      linarith
    have hval : u_star i0 = (Real.sqrt (n : ℝ))⁻¹ := by
      have h1 : u_star i0 = Real.sqrt ((n : ℝ)⁻¹) := by
        rw [← hval_sq, Real.sqrt_sq (hu_star_opt.1.1 i0)]
      rwa [Real.sqrt_inv] at h1
    ext i
    rw [hconst i, hval]
  calc F b = F b_abs := hF_abs
    _ ≤ F u_max := hu_max_spec hb_abs_K
    _ ≤ F u_star := hu_star_opt.2
    _ = F u_unif := by rw [hu_star_eq]

private lemma signVec_coord_mean_zero (m : ℕ) (i : Fin m) :
    ∫ c : Fin m → ℝ, c i ∂(signVec m) = 0 := by
  have hmp := measurePreserving_eval_signVec m i
  conv_lhs => rw [show (∫ c : Fin m → ℝ, c i ∂(signVec m)) = ∫ x, x ∂radLaw from by
    conv_rhs => rw [← hmp.map_eq]
    exact (integral_map hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact aestronglyMeasurable_id)).symm]
  exact radLaw_integral_id

private lemma signVec_coord_var_one (m : ℕ) (i : Fin m) :
    Var[fun c : Fin m → ℝ => c i; signVec m] = 1 := by
  rw [variance_eq_integral (measurable_pi_apply i).aemeasurable, signVec_coord_mean_zero m i]
  simp only [sub_zero]
  have hae : (fun c : Fin m → ℝ => (c i) ^ 2) =ᵐ[signVec m] fun _ => (1 : ℝ) := by
    filter_upwards [signVec_ae_pm m] with c hc
    rcases hc i with h | h <;> simp [h]
  rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, one_mul]

private lemma signVec_coord_abs_rpow_int (m : ℕ) (i : Fin m) {R_top : ℝ} (hR : 0 ≤ R_top) :
    Integrable (fun c : Fin m → ℝ => |c i| ^ R_top) (signVec m) ∧
      (∫ c : Fin m → ℝ, |c i| ^ R_top ∂(signVec m)) ≤ 1 := by
  have hint : Integrable (fun c : Fin m → ℝ => |c i| ^ R_top) (signVec m) := by
    refine Integrable.of_bound
      ((continuous_abs.rpow_const fun _ => Or.inr hR).comp_aestronglyMeasurable
        (measurable_pi_apply i).aestronglyMeasurable) 1 ?_
    filter_upwards [signVec_ae_pm m] with c hc
    rcases hc i with h | h <;> simp [h]
  refine ⟨hint, ?_⟩
  have hae : (fun c : Fin m → ℝ => |c i| ^ R_top) =ᵐ[signVec m] fun _ => (1 : ℝ) := by
    filter_upwards [signVec_ae_pm m] with c hc
    rcases hc i with h | h <;> simp [h]
  rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, one_mul]

private lemma signVec_sample_mean_zero (m : ℕ) :
    (∫ c' : Fin m → ℝ, ((m : ℝ)⁻¹ * ∑ i : Fin m, c' i) ∂(signVec m)) = 0 := by
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ => by
    refine Integrable.of_bound (measurable_pi_apply i).aestronglyMeasurable 1 ?_
    filter_upwards [signVec_ae_pm m] with s hs
    rcases hs i with h | h <;> simp [h]]
  rw [Finset.sum_eq_zero fun i _ => signVec_coord_mean_zero m i, mul_zero]

/-- CLT moment limit for equal-weight Rademacher sums (`r > 0`). -/
private lemma signVec_equal_weights_tendsto {r : ℝ} (hr0 : 0 < r) :
    Tendsto (fun m : ℕ =>
        ∫ c : Fin m → ℝ, |∑ i : Fin m, (Real.sqrt (m : ℝ))⁻¹ * c i| ^ r ∂(signVec m))
      atTop (𝓝 ((2 : ℝ) ^ (r / 2) * Real.Gamma ((r + 1) / 2) / Real.sqrt Real.pi)) := by
  set R_top : ℝ := max (r + 1) 3
  have hR_nn : 0 ≤ R_top := le_trans (by norm_num) (le_max_right _ _)
  have hr_plus : 2 < R_top := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hsr : r < R_top := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hZ_law : HasLaw (id : ℝ → ℝ) (gaussianReal 0 ⟨1, zero_le_one⟩) (gaussianReal 0 1) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hvar_lim : Tendsto (fun m : ℕ =>
      (m : ℝ)⁻¹ * ∑ i : Fin m, Var[fun c : Fin m → ℝ => c i; signVec m]) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp_rw [signVec_coord_var_one]
    simp [Finset.sum_const, nsmul_eq_mul, hm_pos]
  have ht910 := Hansen_PSE.Ch09.theorem_9_10 hr_plus hr0 hsr zero_le_one
    (fun m i => measurable_pi_apply i)
    (fun m => iIndepFun_eval_signVec m)
    (fun m i => (signVec_coord_abs_rpow_int m i hR_nn).1)
    (fun m i => (signVec_coord_abs_rpow_int m i hR_nn).2)
    hvar_lim hZ_law
  have hZ_val : (∫ x : ℝ, |id x| ^ r ∂(gaussianReal 0 1)) =
      (2 : ℝ) ^ (r / 2) * Real.Gamma ((r + 1) / 2) / Real.sqrt Real.pi := by
    have h := (Hansen_PSE.Ch05.theorem_5_4 hr0).2
    simp only [id_eq]
    linarith [show (2 : ℝ) ^ (r / 2) / Real.sqrt Real.pi * Real.Gamma ((r + 1) / 2) =
      (2 : ℝ) ^ (r / 2) * Real.Gamma ((r + 1) / 2) / Real.sqrt Real.pi from by ring]
  rw [hZ_val] at ht910
  refine ht910.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  refine integral_congr_ae (Eventually.of_forall fun c => ?_)
  have hinner_eq :
      Real.sqrt (m : ℝ) * ((m : ℝ)⁻¹ * ∑ i : Fin m, c i -
        ∫ c' : Fin m → ℝ, ((m : ℝ)⁻¹ * ∑ i : Fin m, c' i) ∂(signVec m)) =
      ∑ i : Fin m, (Real.sqrt (m : ℝ))⁻¹ * c i := by
    rw [signVec_sample_mean_zero m, sub_zero, ← mul_assoc]
    have hsq_m : Real.sqrt (m : ℝ) * (m : ℝ)⁻¹ = (Real.sqrt (m : ℝ))⁻¹ := by
      rw [inv_eq_one_div, inv_eq_one_div, mul_one_div,
        div_eq_div_iff hm_pos.ne' (Real.sqrt_pos.mpr hm_pos).ne', one_mul,
        ← sq, Real.sq_sqrt hm_pos.le]
    rw [hsq_m, Finset.mul_sum]
  dsimp only
  rw [hinner_eq]

private lemma signVec_equal_weights_double {m : ℕ} {r : ℝ} (hm : 1 ≤ m) (hr3 : 3 < r) :
    (∫ c : Fin m → ℝ, |∑ i : Fin m, (Real.sqrt (m : ℝ))⁻¹ * c i| ^ r ∂(signVec m)) ≤
      ∫ c : Fin (2 * m) → ℝ,
        |∑ i : Fin (2 * m), (Real.sqrt ((2 * m : ℕ) : ℝ))⁻¹ * c i| ^ r ∂(signVec (2 * m)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let b_pad : Fin (2 * m) → ℝ := fun k => if k.1 < m then (Real.sqrt (m : ℝ))⁻¹ else 0
  let emb : Fin m ↪ Fin (2 * m) :=
    ⟨fun i => ⟨i.1, by omega⟩, fun i₁ i₂ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hmap_f : Finset.univ.map emb = Finset.univ.filter (fun k : Fin (2 * m) => k.1 < m) := by
    ext k
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, emb]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ i.2, fun hk => ⟨⟨k.1, hk⟩, Fin.ext rfl⟩⟩
  have hb_pad_sq : ∑ k : Fin (2 * m), (b_pad k) ^ 2 = 1 := by
    have hsub : (∑ k : Fin (2 * m), (b_pad k) ^ 2) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m) => k.1 < m), (Real.sqrt (m : ℝ))⁻¹ ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp [b_pad]; split_ifs <;> ring
    have hcard : (Finset.univ.filter (fun k : Fin (2 * m) => k.1 < m)).card = m := by
      rw [← hmap_f, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    rw [hsub, Finset.sum_const, hcard, nsmul_eq_mul, inv_pow, Real.sq_sqrt hm_pos.le,
      mul_inv_cancel₀ hm_pos.ne']
  have hAm_eq :
      (∫ c : Fin m → ℝ, |∑ i : Fin m, (Real.sqrt (m : ℝ))⁻¹ * c i| ^ r ∂(signVec m)) =
        ∫ c : Fin (2 * m) → ℝ, |∑ k : Fin (2 * m), b_pad k * c k| ^ r ∂(signVec (2 * m)) := by
    let ε_sub : Fin m → (Fin (2 * m) → ℝ) → ℝ := fun i c => c (emb i)
    have hind_sub : iIndepFun ε_sub (signVec (2 * m)) :=
      (iIndepFun_eval_signVec (2 * m)).precomp emb.injective
    have hrad_sub : ∀ i : Fin m, IsRademacher (ε_sub i) (signVec (2 * m)) := fun i =>
      ⟨(measurable_pi_apply (emb i)).aemeasurable,
        (measurePreserving_eval_signVec (2 * m) (emb i)).map_eq⟩
    have hmap_sub := iIndepFun_isRademacher_map_eq_signVec hind_sub hrad_sub
    have hsum_eq : ∀ c : Fin (2 * m) → ℝ,
        (∑ k : Fin (2 * m), b_pad k * c k) = ∑ i : Fin m, (Real.sqrt (m : ℝ))⁻¹ * ε_sub i c := by
      intro c
      have h1 : (∑ k : Fin (2 * m), b_pad k * c k) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m) => k.1 < m), (Real.sqrt (m : ℝ))⁻¹ * c k := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp [b_pad]; split_ifs <;> ring
      rw [h1, ← hmap_f, Finset.sum_map]
    simp_rw [hsum_eq]
    conv_lhs => rw [← hmap_sub]
    have hg_meas : Measurable (fun c : Fin m → ℝ => |∑ i : Fin m, (Real.sqrt (m : ℝ))⁻¹ * c i| ^ r) :=
      (continuous_abs.measurable.comp
        (Finset.measurable_sum Finset.univ fun i _ =>
          measurable_const.mul (measurable_pi_apply i))).pow_const r
    exact integral_map (Measurable.of_eval fun i => measurable_pi_apply (emb i)).aemeasurable
      (by rw [hmap_sub]; exact hg_meas.aestronglyMeasurable)
  rw [hAm_eq]
  exact whittle_equal_weights_bound (by omega) hr3 hb_pad_sq

/-- Sharp Gaussian bound for `r > 3` via `A_n ≤ A_{2^k n} → E|Z|^r = 2^{r/2} Γ((r+1)/2) / √π`. -/
private lemma khintchine_gt_three_signVec {n : ℕ} {r : ℝ} (hr3 : 3 < r) (a : Fin n → ℝ) :
    ∫ c, |∑ i : Fin n, a i * c i| ^ r ∂(signVec n) ≤
      ((2 : ℝ) ^ (r / 2) * Real.Gamma ((r + 1) / 2) / Real.sqrt Real.pi) *
        (∑ i : Fin n, (a i) ^ 2) ^ (r / 2) := by
  have hr0 : 0 < r := by linarith
  have hconst_nn : 0 ≤ (2 : ℝ) ^ (r / 2) * Real.Gamma ((r + 1) / 2) / Real.sqrt Real.pi :=
    div_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _)
      (Real.Gamma_nonneg_of_nonneg (by positivity))) (Real.sqrt_nonneg _)
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp [Real.zero_rpow (by positivity : r / 2 ≠ 0), Real.zero_rpow hr0.ne']
  set v : ℝ := ∑ i : Fin n, (a i) ^ 2
  have hv_nn : 0 ≤ v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases eq_or_lt_of_le hv_nn with hv0 | hv_pos
  · have ha0 : ∀ i : Fin n, a i = 0 := by
      intro i
      have hle : (a i) ^ 2 ≤ 0 := by
        have := Finset.single_le_sum (fun j _ => sq_nonneg (a j)) (Finset.mem_univ i)
        linarith
      exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
    simp only [ha0, zero_mul, Finset.sum_const_zero, abs_zero, Real.zero_rpow hr0.ne',
      integral_zero]
    exact mul_nonneg hconst_nn (Real.rpow_nonneg hv_nn _)
  -- Normalize `b_i = a_i / √v`
  set σ : ℝ := Real.sqrt v
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hv_pos
  let b : Fin n → ℝ := fun i => a i / σ
  have hb_sq : ∑ i : Fin n, (b i) ^ 2 = 1 := by
    dsimp [b, σ]
    simp_rw [div_pow, Real.sq_sqrt hv_pos.le, div_eq_mul_inv]
    rw [← Finset.sum_mul, show ∑ i : Fin n, (a i) ^ 2 = v from rfl, mul_inv_cancel₀ hv_pos.ne']
  let A : ℕ → ℝ := fun m =>
    ∫ c : Fin m → ℝ, |∑ i : Fin m, (Real.sqrt (m : ℝ))⁻¹ * c i| ^ r ∂(signVec m)
  have hstep_b : ∫ c, |∑ i : Fin n, b i * c i| ^ r ∂(signVec n) ≤ A n :=
    whittle_equal_weights_bound hn_pos hr3 hb_sq
  have hA_pow2 : ∀ k : ℕ, A n ≤ A (2 ^ k * n) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hm1 : 1 ≤ 2 ^ k * n := Nat.mul_pos (Nat.pow_pos two_pos) hn_pos
      have h2 : 2 ^ (k + 1) * n = 2 * (2 ^ k * n) := by ring
      rw [h2]
      exact ih.trans (signVec_equal_weights_double hm1 hr3)
  have hsubseq_top : Tendsto (fun k : ℕ => 2 ^ k * n) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_right (2 ^ k) hn_pos)
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hAn_le : A n ≤ (2 : ℝ) ^ (r / 2) * Real.Gamma ((r + 1) / 2) / Real.sqrt Real.pi :=
    le_of_tendsto_of_tendsto tendsto_const_nhds
      ((signVec_equal_weights_tendsto hr0).comp hsubseq_top)
      (Eventually.of_forall hA_pow2)
  have hscale : (∫ c, |∑ i : Fin n, a i * c i| ^ r ∂(signVec n)) =
      v ^ (r / 2) * ∫ c, |∑ i : Fin n, b i * c i| ^ r ∂(signVec n) := by
    have hpt : ∀ c : Fin n → ℝ, |∑ i : Fin n, a i * c i| ^ r =
        v ^ (r / 2) * |∑ i : Fin n, b i * c i| ^ r := by
      intro c
      have hsum : (∑ i : Fin n, a i * c i) = σ * ∑ i : Fin n, b i * c i := by
        dsimp [b]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by field_simp [hσ_pos.ne']
      have hσr : σ ^ r = v ^ (r / 2) := by
        dsimp [σ]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hv_pos.le]; congr 1; ring
      rw [hsum, abs_mul, abs_of_pos hσ_pos, Real.mul_rpow hσ_pos.le (abs_nonneg _), hσr]
    simp_rw [hpt]
    exact integral_const_mul _ _
  rw [hscale, mul_comm]
  exact mul_le_mul_of_nonneg_right (hstep_b.trans hAn_le) (Real.rpow_nonneg hv_pos.le _)

/-- Extend the sharp Gaussian bound from `r > 3` to `r ≥ 3` by right-continuity at `r = 3`. -/
private lemma khintchine_ge_three_signVec {n : ℕ} {r : ℝ} (hr3 : 3 ≤ r) (a : Fin n → ℝ) :
    ∫ c, |∑ i : Fin n, a i * c i| ^ r ∂(signVec n) ≤
      ((2 : ℝ) ^ (r / 2) * Real.Gamma ((r + 1) / 2) / Real.sqrt Real.pi) *
        (∑ i : Fin n, (a i) ^ 2) ^ (r / 2) := by
  rcases lt_or_eq_of_le hr3 with hgt | rfl
  · exact khintchine_gt_three_signVec hgt a
  · -- Sequence `r_k = 3 + (k + 1 : ℝ)⁻¹ → 3` from above
    let rk : ℕ → ℝ := fun k => 3 + ((k : ℝ) + 1)⁻¹
    have hrk_gt3 : ∀ k : ℕ, 3 < rk k := fun k => by
      dsimp [rk]
      have : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      linarith [inv_pos.mpr this]
    have hrk_le4 : ∀ k : ℕ, rk k ≤ 4 := fun k => by
      dsimp [rk]
      have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hinv : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
      linarith
    have hrk_lim : Tendsto rk atTop (𝓝 3) := by
      have h0 : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.add h0
    -- LHS convergence by DCT on `signVec n`
    let M : ℝ := max (∑ i : Fin n, |a i|) 1
    have hlhs_lim : Tendsto (fun k : ℕ => ∫ c, |∑ i : Fin n, a i * c i| ^ (rk k) ∂(signVec n))
        atTop (𝓝 (∫ c, |∑ i : Fin n, a i * c i| ^ (3 : ℝ) ∂(signVec n))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => M ^ (4 : ℝ))
        (fun k => ?_) (integrable_const _) (fun k => ?_) ?_
      · exact (((continuous_finsetSum Finset.univ fun i _ =>
          (continuous_apply i).const_smul (a i)).abs).rpow_const
          fun _ => Or.inr (by linarith [hrk_gt3 k])).aestronglyMeasurable
      · filter_upwards [signVec_ae_pm n] with c hc
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        have hle_M : |∑ i : Fin n, a i * c i| ≤ M := by
          refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)).trans
            (le_max_left _ _)
          rcases hc i with h | h <;> simp [h]
        calc |∑ i : Fin n, a i * c i| ^ (rk k)
            ≤ M ^ (rk k) := Real.rpow_le_rpow (abs_nonneg _) hle_M (by linarith [hrk_gt3 k])
          _ ≤ M ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (le_max_right _ _) (hrk_le4 k)
      · filter_upwards with c
        by_cases hz : ∑ i : Fin n, a i * c i = 0
        · simp only [hz, abs_zero, Real.zero_rpow (by norm_num : (3 : ℝ) ≠ 0)]
          refine tendsto_const_nhds.congr' (Eventually.of_forall fun k => ?_)
          exact (Real.zero_rpow (by linarith [hrk_gt3 k])).symm
        · exact (Real.continuousAt_const_rpow (abs_pos.mpr hz).ne').tendsto.comp hrk_lim
    -- RHS convergence by continuity of `2^(s/2)`, `Gamma ((s+1)/2)`, and `v^(s/2)`
    set v : ℝ := ∑ i : Fin n, (a i) ^ 2
    have hv_nn : 0 ≤ v := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hrhs_lim : Tendsto (fun k : ℕ =>
        ((2 : ℝ) ^ (rk k / 2) * Real.Gamma ((rk k + 1) / 2) / Real.sqrt Real.pi) * v ^ (rk k / 2))
        atTop (𝓝 (((2 : ℝ) ^ ((3 : ℝ) / 2) * Real.Gamma (((3 : ℝ) + 1) / 2) / Real.sqrt Real.pi) *
          v ^ ((3 : ℝ) / 2))) := by
      have h1 : Tendsto (fun k => (2 : ℝ) ^ (rk k / 2)) atTop (𝓝 ((2 : ℝ) ^ ((3 : ℝ) / 2))) :=
        (Real.continuousAt_const_rpow two_ne_zero).tendsto.comp (hrk_lim.div_const 2)
      have h2 : Tendsto (fun k => Real.Gamma ((rk k + 1) / 2)) atTop
          (𝓝 (Real.Gamma (((3 : ℝ) + 1) / 2))) := by
        have hpos : (0 : ℝ) < ((3 : ℝ) + 1) / 2 := by norm_num
        have hcont_G : ContinuousAt Real.Gamma (((3 : ℝ) + 1) / 2) :=
          Real.differentiableOn_Gamma_Ioi.continuousOn.continuousAt (Ioi_mem_nhds hpos)
        exact hcont_G.tendsto.comp ((hrk_lim.add tendsto_const_nhds).div_const 2)
      have h3 : Tendsto (fun k => v ^ (rk k / 2)) atTop (𝓝 (v ^ ((3 : ℝ) / 2))) := by
        rcases eq_or_lt_of_le hv_nn with hv0 | hv_pos
        · simp only [← hv0, Real.zero_rpow (by norm_num : (3 : ℝ) / 2 ≠ 0)]
          refine tendsto_const_nhds.congr' (Eventually.of_forall fun k => ?_)
          exact (Real.zero_rpow (by linarith [hrk_gt3 k])).symm
        · exact (Real.continuousAt_const_rpow hv_pos.ne').tendsto.comp (hrk_lim.div_const 2)
      exact ((h1.mul h2).div_const _).mul h3
    exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim
      (Eventually.of_forall fun k => khintchine_gt_three_signVec (hrk_gt3 k) a)

/-- ECON Result (Khintchine's Inequality B.45).
Explicit Khintchine constant `K_r` for `r > 0`: equals `1` for `r ≤ 2`, the sharp Gaussian constant
`2^{r/2} * Γ((r + 1) / 2) / √π` for `r ≥ 3` (via Whittle's convexity and the CLT), and the explicit
sub-Gaussian constant `2^{r/2 + 1} * Γ(r / 2 + 1)` on `2 < r < 3`. -/
def khintchineConst (r : ℝ) : ℝ :=
  if r ≤ 2 then 1
  else if 3 ≤ r then (2 : ℝ) ^ (r / 2) * Real.Gamma ((r + 1) / 2) / Real.sqrt Real.pi
  else (2 : ℝ) ^ (r / 2 + 1) * Real.Gamma (r / 2 + 1)

private lemma khintchineConst_pos {r : ℝ} (hr : 0 < r) : 0 < khintchineConst r := by
  dsimp [khintchineConst]
  split_ifs with h1 h2
  · exact zero_lt_one
  · exact div_pos (mul_pos (Real.rpow_pos_of_pos two_pos _)
      (Real.Gamma_pos_of_pos (by positivity))) (Real.sqrt_pos.mpr Real.pi_pos)
  · exact mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.Gamma_pos_of_pos (by positivity))

/-- ECON Result (Khintchine's Inequality B.45).
Khintchine's inequality `(B.45)`: for mutually independent Rademacher random variables
`ε : Fin n → Ω → ℝ`, any `r > 0`, and any real numbers `a : Fin n → ℝ`,
`𝔼|∑_{i=1}^n a_i * ε_i|^r ≤ khintchineConst r * (∑_{i=1}^n a_i^2)^{r / 2}` (where
`khintchineConst r = 1` for `r ≤ 2` and `2^{r/2} * Γ((r + 1) / 2) / √π` for `r ≥ 3`), and moreover
the universal sub-Gaussian bound `2^{r/2 + 1} * Γ(r / 2 + 1) * (∑ a_i^2)^{r / 2}` holds for all
`r > 0`. -/
theorem result_khintchine_s_inequality_b
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {ε : Fin n → Ω → ℝ} {r : ℝ} (hr : 0 < r)
    (hindep : iIndepFun ε μ) (hrad : ∀ i, IsRademacher (ε i) μ)
    (a : Fin n → ℝ) :
    ∫ ω, |∑ i : Fin n, a i * ε i ω| ^ r ∂μ ≤
        khintchineConst r * (∑ i : Fin n, (a i) ^ 2) ^ (r / 2) ∧
      ∫ ω, |∑ i : Fin n, a i * ε i ω| ^ r ∂μ ≤
        ((2 : ℝ) ^ (r / 2 + 1) * Real.Gamma (r / 2 + 1)) *
          (∑ i : Fin n, (a i) ^ 2) ^ (r / 2) := by
  have hmap := iIndepFun_isRademacher_map_eq_signVec hindep hrad
  have hg_meas : Measurable (fun c : Fin n → ℝ => |∑ i : Fin n, a i * c i| ^ r) :=
    (continuous_abs.measurable.comp
      (Finset.measurable_sum Finset.univ fun i _ =>
        measurable_const.mul (measurable_pi_apply i))).pow_const r
  have hlhs_eq : (∫ ω, |∑ i : Fin n, a i * ε i ω| ^ r ∂μ) =
      ∫ c, |∑ i : Fin n, a i * c i| ^ r ∂(signVec n) := by
    conv_rhs => rw [← hmap]
    exact (integral_map (AEMeasurable.of_eval fun i => (hrad i).aemeasurable)
      (by rw [hmap]; exact hg_meas.aestronglyMeasurable)).symm
  rw [hlhs_eq]
  refine ⟨?_, khintchine_subgaussian_signVec hr a⟩
  dsimp [khintchineConst]
  split_ifs with h1 h2
  · simpa using khintchine_le_two_signVec hr h1 a
  · exact khintchine_ge_three_signVec h2 a
  · exact khintchine_subgaussian_signVec hr a

/-! ### B.46: Maximal Khintchine Inequality -/

/-- ECON Result (Maximal Khintchine Inequality B.46).
Maximal Khintchine inequality `(B.46)` (with the printed slip `a_i^2` corrected to `a_{j,i}^2`):
if `ε : Fin n → Ω → ℝ` are mutually independent Rademacher random variables, `2 ≤ J`, and
`a : Fin J → Fin n → ℝ`, then
`𝔼[⨆_{j < J} |∑_{i=1}^n a_{j,i} * ε_i|] ≤ 2 * √(log J) * ⨆_{j < J} √(∑_{i=1}^n a_{j,i}^2)`. -/
theorem result_maximal_khintchine_inequality_b
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {J n : ℕ}
    (hJ : 2 ≤ J) {ε : Fin n → Ω → ℝ}
    (hindep : iIndepFun ε μ) (hrad : ∀ i, IsRademacher (ε i) μ)
    (a : Fin J → Fin n → ℝ) :
    ∫ ω, (⨆ j : Fin J, |∑ i : Fin n, a j i * ε i ω|) ∂μ ≤
      2 * Real.sqrt (Real.log J) *
        (⨆ j : Fin J, Real.sqrt (∑ i : Fin n, (a j i) ^ 2)) := by
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  have hJ_pos : 0 < J := by omega
  have : Nonempty (Fin J) := Fin.pos_iff_nonempty.mp hJ_pos
  have : NeZero (2 * J) := ⟨by omega⟩
  set σ : ℝ := ⨆ j : Fin J, Real.sqrt (∑ i : Fin n, (a j i) ^ 2)
  have hσ_nn : 0 ≤ σ :=
    (Real.sqrt_nonneg _).trans
      (le_ciSup (f := fun j : Fin J => Real.sqrt (∑ i : Fin n, (a j i) ^ 2))
        (Finite.bddAbove_range _) ⟨0, hJ_pos⟩)
  let σ2 : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  -- Build `2 * J` signed sums `Z k` covering `± ∑_i a_{j,i} ε_i`
  let coeff : Fin (2 * J) → Fin n → ℝ := fun k i =>
    if hk : k.1 < J then a ⟨k.1, hk⟩ i else -a ⟨k.1 - J, by omega⟩ i
  let Z : Fin (2 * J) → Ω → ℝ := fun k ω => ∑ i : Fin n, coeff k i * ε i ω
  have hZ_mean : ∀ k : Fin (2 * J), ∫ ω, Z k ω ∂μ = 0 := by
    intro k
    dsimp [Z]
    have hint_i : ∀ i : Fin n, Integrable (fun ω => coeff k i * ε i ω) μ := by
      intro i
      refine Integrable.of_bound ((hrad i).aemeasurable.const_mul _).aestronglyMeasurable
        |coeff k i| ?_
      filter_upwards [isRademacher_ae_pm (hrad i)] with ω hω
      rcases hω with h1 | h1 <;> simp [h1]
    rw [integral_finsetSum Finset.univ fun i _ => hint_i i]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_const_mul, isRademacher_integral_zero (hrad i), mul_zero]
  have hZ_sg : ∀ k : Fin (2 * J), IsSubGaussian (Z k) σ2 μ := by
    intro k
    rw [isSubGaussian_iff]
    simp only [hZ_mean k, sub_zero]
    refine ⟨fun t => ?_, fun t => ?_⟩
    · have hmeas_Zk : AEMeasurable (Z k) μ := by
        have heq : Z k = ∑ i : Fin n, fun ω => coeff k i * ε i ω := by ext ω; simp [Z]
        rw [heq]
        exact Finset.aemeasurable_sum Finset.univ fun i _ =>
          (hrad i).aemeasurable.const_mul (coeff k i)
      let M_k : ℝ := ∑ i : Fin n, |coeff k i|
      refine integrable_exp_mul_of_mem_Icc (a := -M_k) (b := M_k) hmeas_Zk ?_
      filter_upwards [ae_all_iff.mpr fun i => isRademacher_ae_pm (hrad i)] with ω hω
      rw [Set.mem_Icc, ← abs_le]
      dsimp [Z, M_k]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rcases hω i with h1 | h1 <;> simp [h1]
    · have hexp_b43 := result_exponential_inequality_b_43 hindep hrad (fun i => t * coeff k i)
      have hmgf_eq : mgf (Z k) μ t = ∫ ω, Real.exp (∑ i : Fin n, (t * coeff k i) * ε i ω) ∂μ := by
        dsimp [mgf, Z]
        congr 1 with ω
        rw [Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hmgf_eq]
      refine hexp_b43.trans (Real.exp_le_exp.mpr ?_)
      have hsq_le : (∑ i : Fin n, (coeff k i) ^ 2) ≤ σ ^ 2 := by
        have hidx : ∃ j : Fin J, (∑ i : Fin n, (coeff k i) ^ 2) = ∑ i : Fin n, (a j i) ^ 2 := by
          by_cases hk : k.1 < J
          · refine ⟨⟨k.1, hk⟩, Finset.sum_congr rfl fun i _ => ?_⟩
            simp [coeff, hk]
          · refine ⟨⟨k.1 - J, by omega⟩, Finset.sum_congr rfl fun i _ => ?_⟩
            simp [coeff, hk]
        obtain ⟨j, hj⟩ := hidx
        rw [hj]
        have hj_le : Real.sqrt (∑ i : Fin n, (a j i) ^ 2) ≤ σ :=
          le_ciSup (f := fun j' : Fin J => Real.sqrt (∑ i : Fin n, (a j' i) ^ 2))
            (Finite.bddAbove_range _) j
        have hnn_sum : 0 ≤ ∑ i : Fin n, (a j i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        calc (∑ i : Fin n, (a j i) ^ 2)
            = (Real.sqrt (∑ i : Fin n, (a j i) ^ 2)) ^ 2 := (Real.sq_sqrt hnn_sum).symm
          _ ≤ σ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hj_le 2
      have hsum_t : (∑ i : Fin n, (t * coeff k i) ^ 2) =
          t ^ 2 * ∑ i : Fin n, (coeff k i) ^ 2 := by
        simp_rw [mul_pow]
        rw [← Finset.mul_sum]
      rw [hsum_t]
      change (t ^ 2 * ∑ i : Fin n, (coeff k i) ^ 2) / 2 ≤ σ ^ 2 * t ^ 2 / 2
      nlinarith
  have hsup_eq : ∀ ω : Ω,
      (⨆ j : Fin J, |∑ i : Fin n, a j i * ε i ω|) = ⨆ k : Fin (2 * J), Z k ω := by
    intro ω
    refine le_antisymm ?_ ?_
    · refine ciSup_le fun j => ?_
      rcases le_total 0 (∑ i : Fin n, a j i * ε i ω) with hnn | hnp
      · rw [abs_of_nonneg hnn]
        let k_pos : Fin (2 * J) := ⟨j.1, by omega⟩
        have hZk : Z k_pos ω = ∑ i : Fin n, a j i * ε i ω := by
          dsimp [Z, coeff, k_pos]
          simp [j.2]
        rw [← hZk]
        exact le_ciSup (f := fun k : Fin (2 * J) => Z k ω) (Finite.bddAbove_range _) k_pos
      · rw [abs_of_nonpos hnp]
        let k_neg : Fin (2 * J) := ⟨j.1 + J, by omega⟩
        have hZk : Z k_neg ω = -(∑ i : Fin n, a j i * ε i ω) := by
          have hnot : ¬ (j.1 + J < J) := by omega
          have hsub : j.1 + J - J = j.1 := by omega
          dsimp [Z, coeff, k_neg]
          simp [hnot, hsub, neg_mul, Finset.sum_neg_distrib]
        rw [← hZk]
        exact le_ciSup (f := fun k : Fin (2 * J) => Z k ω) (Finite.bddAbove_range _) k_neg
    · refine ciSup_le fun k => ?_
      by_cases hk : k.1 < J
      · let j : Fin J := ⟨k.1, hk⟩
        have hZk : Z k ω = ∑ i : Fin n, a j i * ε i ω := by
          dsimp [Z, coeff, j]; simp [hk]
        rw [hZk]
        exact (le_abs_self _).trans
          (le_ciSup (f := fun j' : Fin J => |∑ i : Fin n, a j' i * ε i ω|)
            (Finite.bddAbove_range _) j)
      · let j : Fin J := ⟨k.1 - J, by omega⟩
        have hZk : Z k ω = -(∑ i : Fin n, a j i * ε i ω) := by
          dsimp [Z, coeff, j]; simp [hk, neg_mul, Finset.sum_neg_distrib]
        rw [hZk]
        exact (neg_le_abs _).trans
          (le_ciSup (f := fun j' : Fin J => |∑ i : Fin n, a j' i * ε i ω|)
            (Finite.bddAbove_range _) j)
  simp_rw [hsup_eq]
  have hmax := expectation_max_le hZ_mean hZ_sg
  have hsqrt_σ : Real.sqrt (σ2 : ℝ) = σ := Real.sqrt_sq hσ_nn
  rw [hsqrt_σ] at hmax
  have hlog_bound : Real.sqrt (2 * Real.log ((2 * J : ℕ) : ℝ)) ≤ 2 * Real.sqrt (Real.log J) := by
    have hJ2 : (2 : ℝ) ≤ J := by exact_mod_cast hJ
    have hJ_pos_r : (0 : ℝ) < J := by positivity
    have hlogJ_nn : 0 ≤ Real.log J := Real.log_nonneg (by linarith)
    have hlog2_le : Real.log 2 ≤ Real.log J := Real.log_le_log zero_lt_two hJ2
    have hcast : ((2 * J : ℕ) : ℝ) = 2 * (J : ℝ) := by push_cast; ring
    rw [hcast, Real.log_mul two_ne_zero hJ_pos_r.ne']
    calc Real.sqrt (2 * (Real.log 2 + Real.log J))
        ≤ Real.sqrt (4 * Real.log J) := Real.sqrt_le_sqrt (by linarith)
      _ = 2 * Real.sqrt (Real.log J) := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 from by norm_num,
            Real.sqrt_sq zero_le_two]
  calc ∫ ω, ⨆ k : Fin (2 * J), Z k ω ∂μ
      ≤ σ * Real.sqrt (2 * Real.log ((2 * J : ℕ) : ℝ)) := hmax
    _ ≤ σ * (2 * Real.sqrt (Real.log J)) := mul_le_mul_of_nonneg_left hlog_bound hσ_nn
    _ = 2 * Real.sqrt (Real.log J) * σ := by ring

/-- ECON Result (Marcinkiewicz-Zygmund Inequality B.47).
Explicit Marcinkiewicz-Zygmund constant `M_r = 2^r * K_r`. -/
def mzConst (r : ℝ) : ℝ :=
  (2 : ℝ) ^ r * khintchineConst r

private lemma mzConst_pos {r : ℝ} (hr : 0 < r) : 0 < mzConst r :=
  mul_pos (Real.rpow_pos_of_pos two_pos r) (khintchineConst_pos hr)

/-- ECON Result (Rosenthal's Inequality B.50).
Explicit Rosenthal constant `R_r`: `1` for `r ≤ 2` and `2^{r(r-2)/8} * M_r` for `r > 2`. -/
def rosenthalConst (r : ℝ) : ℝ :=
  if r ≤ 2 then 1 else (2 : ℝ) ^ (r * (r - 2) / 8) * mzConst r

/-! ### Private Lp / Convexity / Cauchy-Schwarz Helpers for B.47-B.50 -/

private lemma convexOn_abs_rpow_b {r : ℝ} (hr : 1 ≤ r) :
    ConvexOn ℝ Set.univ (fun z : ℝ => |z| ^ r) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have h1 : |a * x + b * y| ≤ a * |x| + b * |y| := by
    calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
      _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have h2 : |a * x + b * y| ^ r ≤ (a * |x| + b * |y|) ^ r :=
    Real.rpow_le_rpow (abs_nonneg _) h1 (by linarith)
  have h3 := (convexOn_rpow hr).2 (abs_nonneg x) (abs_nonneg y) ha hb hab
  simp only [smul_eq_mul] at h3
  exact h2.trans h3

private lemma rpow_finset_sum_le_const_mul_sum_rpow {ι : Type*} (s : Finset ι)
    {f : ι → ℝ} {p : ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) (hp : 0 < p) :
    (∑ i ∈ s, f i) ^ p ≤ (max (s.card : ℝ) 1) ^ (max (p - 1) 0) * ∑ i ∈ s, (f i) ^ p := by
  classical
  rcases le_or_gt p 1 with hp1 | hp1
  · have hexp : max (p - 1) 0 = 0 := max_eq_right (by linarith)
    rw [hexp, Real.rpow_zero, one_mul]
    induction s using Finset.induction_on with
    | empty => simp [Real.zero_rpow hp.ne']
    | insert i s hi ih =>
      have hf_s : ∀ j ∈ s, 0 ≤ f j := fun j hj => hf j (Finset.mem_insert_of_mem hj)
      have hfi : 0 ≤ f i := hf i (Finset.mem_insert_self i s)
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (Real.rpow_add_le_add_rpow hfi (Finset.sum_nonneg hf_s) hp.le hp1).trans
        (add_le_add_right (ih hf_s) _)
  · have hexp : max (p - 1) 0 = p - 1 := max_eq_left (by linarith)
    rw [hexp]
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp [Real.zero_rpow hp.ne']
    have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hne.card_pos
    have hcard_ge1 : (1 : ℝ) ≤ s.card := by exact_mod_cast hne.card_pos
    rw [max_eq_left hcard_ge1]
    have hj := (convexOn_rpow hp1.le).map_sum_le
      (t := s) (w := fun _ => (s.card : ℝ)⁻¹) (p := f)
      (fun _ _ => inv_nonneg.mpr hcard_pos.le)
      (by simp [Finset.sum_const, nsmul_eq_mul, hcard_pos.ne'])
      (fun i hi => Set.mem_Ici.mpr (hf i hi))
    simp only [smul_eq_mul, ← Finset.mul_sum] at hj
    have hrew : ((s.card : ℝ)⁻¹ * ∑ i ∈ s, f i) ^ p =
        (s.card : ℝ) ^ (-p) * (∑ i ∈ s, f i) ^ p := by
      rw [Real.mul_rpow (inv_nonneg.mpr hcard_pos.le) (Finset.sum_nonneg hf),
        Real.inv_rpow hcard_pos.le, Real.rpow_neg hcard_pos.le]
    rw [hrew] at hj
    have hmul := mul_le_mul_of_nonneg_left hj (Real.rpow_nonneg hcard_pos.le p)
    rw [← mul_assoc, ← Real.rpow_add hcard_pos, add_neg_cancel, Real.rpow_zero, one_mul,
      ← mul_assoc] at hmul
    have hpow : (s.card : ℝ) ^ p * (s.card : ℝ)⁻¹ = (s.card : ℝ) ^ (p - 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hcard_pos, sub_eq_add_neg]
    rwa [hpow] at hmul

/-- Minkowski's inequality in `L^p` (`1 ≤ p`) for nonnegative summands `W_i ≥ 0`:
`∫ (∑_i W_i)^p ∂μ ≤ (∑_i (∫ W_i^p ∂μ)^{1/p})^p`. -/
private lemma integral_sum_nonneg_rpow_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {W : Fin n → Ω → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hmeas : ∀ i, AEStronglyMeasurable (W i) μ)
    (hnn : ∀ i ω, 0 ≤ W i ω)
    (hint : ∀ i, Integrable (fun ω => (W i ω) ^ p) μ) :
    Integrable (fun ω => (∑ i : Fin n, W i ω) ^ p) μ ∧
      ∫ ω, (∑ i : Fin n, W i ω) ^ p ∂μ ≤
        (∑ i : Fin n, (∫ ω, (W i ω) ^ p ∂μ) ^ (1 / p)) ^ p := by
  have hp0 : 0 < p := by linarith
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp_netop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hsum_aem : AEStronglyMeasurable (fun ω => ∑ i : Fin n, W i ω) μ := by
    have heq : (fun ω => ∑ i : Fin n, W i ω) = ∑ i : Fin n, W i := by ext ω; simp
    rw [heq]
    exact Finset.aestronglyMeasurable_sum Finset.univ fun i _ => hmeas i
  have hsum_int : Integrable (fun ω => (∑ i : Fin n, W i ω) ^ p) μ := by
    refine ((integrable_finsetSum Finset.univ fun i _ => hint i).const_mul
      ((max (n : ℝ) 1) ^ (max (p - 1) 0))).mono'
      (((continuous_id.rpow_const fun _ => Or.inr hp0.le).comp_aestronglyMeasurable hsum_aem))
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Finset.sum_nonneg fun i _ => hnn i ω) p)]
    simpa [Finset.card_univ, Fintype.card_fin] using
      rpow_finset_sum_le_const_mul_sum_rpow Finset.univ (fun i _ => hnn i ω) hp0
  refine ⟨hsum_int, ?_⟩
  -- Express `eLpNorm` of nonnegative `f` with `Integrable (f^p)` as `ofReal ((∫ f^p)^(1/p))`
  have heLp_eq : ∀ {f : Ω → ℝ}, AEStronglyMeasurable f μ → (∀ ω, 0 ≤ f ω) →
      Integrable (fun ω => (f ω) ^ p) μ →
      eLpNorm f (ENNReal.ofReal p) μ = ENNReal.ofReal ((∫ ω, (f ω) ^ p ∂μ) ^ (1 / p)) := by
    intro f _hf_meas hf_nn hf_int
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne0 hp_netop]
    · rw [ENNReal.toReal_ofReal hp0.le]
      have hlint : (∫⁻ ω, ‖f ω‖ₑ ^ p ∂μ) = ENNReal.ofReal (∫ ω, (f ω) ^ p ∂μ) := by
        rw [ofReal_integral_eq_lintegral_ofReal hf_int
          (Eventually.of_forall fun ω => Real.rpow_nonneg (hf_nn ω) p)]
        refine lintegral_congr fun ω => ?_
        have hen : ‖f ω‖ₑ = ENNReal.ofReal (f ω) := by
          rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hf_nn ω)]
        rw [hen, ENNReal.ofReal_rpow_of_nonneg (hf_nn ω) hp0.le]
      rw [hlint, ENNReal.ofReal_rpow_of_nonneg
        (integral_nonneg fun ω => Real.rpow_nonneg (hf_nn ω) p) (by positivity)]
    · exact _hf_meas
  have hmink := eLpNorm_sum_le (s := (Finset.univ : Finset (Fin n))) (f := W) (μ := μ)
    (p := ENNReal.ofReal p) (by rw [ENNReal.one_le_ofReal]; exact hp)
  have hsum_fn : eLpNorm (∑ i : Fin n, W i) (ENNReal.ofReal p) μ =
      eLpNorm (fun ω => ∑ i : Fin n, W i ω) (ENNReal.ofReal p) μ :=
    eLpNorm_congr_ae (Eventually.of_forall fun ω => Finset.sum_apply ω Finset.univ W)
  rw [hsum_fn, heLp_eq hsum_aem (fun ω => Finset.sum_nonneg fun i _ => hnn i ω) hsum_int] at hmink
  have hrhs_sum : (∑ i : Fin n, eLpNorm (W i) (ENNReal.ofReal p) μ) =
      ENNReal.ofReal (∑ i : Fin n, (∫ ω, (W i ω) ^ p ∂μ) ^ (1 / p)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ =>
      Real.rpow_nonneg (integral_nonneg fun ω => Real.rpow_nonneg (hnn i ω) p) _]
    exact Finset.sum_congr rfl fun i _ => heLp_eq (hmeas i) (hnn i) (hint i)
  rw [hrhs_sum] at hmink
  have hsum_rhs_nn : 0 ≤ ∑ i : Fin n, (∫ ω, (W i ω) ^ p ∂μ) ^ (1 / p) :=
    Finset.sum_nonneg fun i _ =>
      Real.rpow_nonneg (integral_nonneg fun ω => Real.rpow_nonneg (hnn i ω) p) _
  have hle_real : (∫ ω, (∑ i : Fin n, W i ω) ^ p ∂μ) ^ (1 / p) ≤
      ∑ i : Fin n, (∫ ω, (W i ω) ^ p ∂μ) ^ (1 / p) :=
    (ENNReal.ofReal_le_ofReal_iff hsum_rhs_nn).mp hmink
  have hint_nn : 0 ≤ ∫ ω, (∑ i : Fin n, W i ω) ^ p ∂μ :=
    integral_nonneg fun ω => Real.rpow_nonneg (Finset.sum_nonneg fun i _ => hnn i ω) p
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hint_nn _) hle_real hp0.le
  rwa [← Real.rpow_mul hint_nn, one_div_mul_cancel hp0.ne', Real.rpow_one] at hpow

/-- Elementary Cauchy-Schwarz inequality for nonnegative square-integrable functions `U, V ≥ 0`. -/
private lemma integral_mul_nonneg_le_sqrt_mul_sqrt
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {U V : Ω → ℝ}
    (hU_meas : AEStronglyMeasurable U μ) (hV_meas : AEStronglyMeasurable V μ)
    (hU_nn : ∀ ω, 0 ≤ U ω) (hV_nn : ∀ ω, 0 ≤ V ω)
    (hU2 : Integrable (fun ω => (U ω) ^ 2) μ) (hV2 : Integrable (fun ω => (V ω) ^ 2) μ) :
    Integrable (fun ω => U ω * V ω) μ ∧
      ∫ ω, U ω * V ω ∂μ ≤
        Real.sqrt (∫ ω, (U ω) ^ 2 ∂μ) * Real.sqrt (∫ ω, (V ω) ^ 2 ∂μ) := by
  have hUV_int : Integrable (fun ω => U ω * V ω) μ := by
    refine ((hU2.add hV2).div_const 2).mono' (hU_meas.mul hV_meas)
      (Eventually.of_forall fun ω => ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hU_nn ω) (hV_nn ω))]
    nlinarith [sq_nonneg (U ω - V ω)]
  refine ⟨hUV_int, ?_⟩
  set a := Real.sqrt (∫ ω, (U ω) ^ 2 ∂μ)
  set b := Real.sqrt (∫ ω, (V ω) ^ 2 ∂μ)
  have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
  have hb_nn : 0 ≤ b := Real.sqrt_nonneg _
  rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
  · have hU2_0 : ∫ ω, (U ω) ^ 2 ∂μ = 0 := by
      have hsq : a ^ 2 = ∫ ω, (U ω) ^ 2 ∂μ := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
      rw [← ha0] at hsq; linarith
    have hU_ae0 := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun ω => sq_nonneg (U ω)) hU2).mp hU2_0
    have hUV_ae0 : (fun ω => U ω * V ω) =ᵐ[μ] 0 :=
      hU_ae0.mono fun ω hω => by simp [sq_eq_zero_iff.mp hω]
    rw [integral_eq_zero_of_ae hUV_ae0, ← ha0, zero_mul]
  rcases eq_or_lt_of_le hb_nn with hb0 | hb_pos
  · have hV2_0 : ∫ ω, (V ω) ^ 2 ∂μ = 0 := by
      have hsq : b ^ 2 = ∫ ω, (V ω) ^ 2 ∂μ := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
      rw [← hb0] at hsq; linarith
    have hV_ae0 := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun ω => sq_nonneg (V ω)) hV2).mp hV2_0
    have hUV_ae0 : (fun ω => U ω * V ω) =ᵐ[μ] 0 :=
      hV_ae0.mono fun ω hω => by simp [sq_eq_zero_iff.mp hω]
    rw [integral_eq_zero_of_ae hUV_ae0, ← hb0, mul_zero]
  have hab_pos : 0 < a * b := mul_pos ha_pos hb_pos
  have hU2_ne0 : (∫ ω, (U ω) ^ 2 ∂μ) ≠ 0 := by
    intro h0; simp [a, h0] at ha_pos
  have hV2_ne0 : (∫ ω, (V ω) ^ 2 ∂μ) ≠ 0 := by
    intro h0; simp [b, h0] at hb_pos
  have hpt : ∀ ω, U ω * V ω / (a * b) ≤ ((U ω) ^ 2 / a ^ 2 + (V ω) ^ 2 / b ^ 2) / 2 := by
    intro ω
    have hdiff : 0 ≤ (U ω / a - V ω / b) ^ 2 := sq_nonneg _
    have hexp : (U ω / a - V ω / b) ^ 2 =
        (U ω) ^ 2 / a ^ 2 + (V ω) ^ 2 / b ^ 2 - 2 * (U ω * V ω / (a * b)) := by
      field_simp [ha_pos.ne', hb_pos.ne']
      ring
    linarith
  have hdom : Integrable (fun ω => ((U ω) ^ 2 / a ^ 2 + (V ω) ^ 2 / b ^ 2) / 2) μ :=
    ((hU2.div_const _).add (hV2.div_const _)).div_const 2
  have hle := integral_mono (hUV_int.div_const (a * b)) hdom hpt
  have hrhs1 : ∫ ω, ((U ω) ^ 2 / a ^ 2 + (V ω) ^ 2 / b ^ 2) / 2 ∂μ = 1 := by
    rw [integral_div, integral_add (hU2.div_const _) (hV2.div_const _),
      integral_div, integral_div,
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
      div_self hU2_ne0, div_self hV2_ne0]
    norm_num
  rw [integral_div, hrhs1, div_le_one hab_pos] at hle
  exact hle

/-! ### B.47: Marcinkiewicz-Zygmund Inequality -/

/-- ECON Result (Marcinkiewicz-Zygmund Inequality B.47).
Marcinkiewicz-Zygmund inequality `(B.47)`: if `1 ≤ r` and `X : Fin n → Ω → ℝ` are mutually
independent `L^r(μ)` random variables with `𝔼[X_i] = 0`, then
`𝔼|∑_{i=1}^n X_i|^r ≤ mzConst r * 𝔼[(∑_{i=1}^n X_i^2)^{r / 2}]` with `mzConst r = 2^r * khintchineConst r`. -/
theorem result_marcinkiewicz_zygmund_inequality_b
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {X : Fin n → Ω → ℝ} {r : ℝ} (hr : 1 ≤ r)
    (hindep : iIndepFun X μ)
    (hLp : ∀ i, MemLp (X i) (ENNReal.ofReal r) μ)
    (hmean : ∀ i, μ[X i] = 0) :
    ∫ ω, |∑ i : Fin n, X i ω| ^ r ∂μ ≤
      mzConst r * ∫ ω, (∑ i : Fin n, (X i ω) ^ 2) ^ (r / 2) ∂μ := by
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  have hr0 : 0 < r := by linarith
  -- Pass to measurable versions `Y_i`
  let Y : Fin n → Ω → ℝ := fun i => (hLp i).aestronglyMeasurable.mk (X i)
  have hXY : ∀ i, X i =ᵐ[μ] Y i := fun i => (hLp i).aestronglyMeasurable.ae_eq_mk
  have hY_meas : ∀ i, Measurable (Y i) :=
    fun i => (hLp i).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hY_indep : iIndepFun Y μ := hindep.congr hXY
  have hY_Lp : ∀ i, MemLp (Y i) (ENNReal.ofReal r) μ := fun i => by
    rw [MemLp, ← eLpNorm_congr_ae (hXY i)]
    exact hLp i
  have hY_mean : ∀ i, μ[Y i] = 0 := fun i => (integral_congr_ae (hXY i).symm).trans (hmean i)
  have hY_int_r : ∀ i, Integrable (fun ω => |Y i ω| ^ r) μ := fun i => by
    have h := (hY_Lp i).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hr0).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hr0.le] at h
    simpa only [Real.norm_eq_abs] using h
  -- Product space `μ.prod (signVec n)`
  let P_prod : Measure (Ω × (Fin n → ℝ)) := μ.prod (signVec n)
  let Y_p : Fin n → Ω × (Fin n → ℝ) → ℝ := fun i p => Y i p.1
  let ε_p : Fin n → Ω × (Fin n → ℝ) → ℝ := fun i p => p.2 i
  have hYp_indep : iIndepFun Y_p P_prod := by
    have hmp := measurePreserving_fst (μ := μ) (ν := signVec n)
    refine (iIndepFun_iff_map_fun_eq_pi_map
      (fun i => ((hY_meas i).comp measurable_fst).aemeasurable)).mpr ?_
    change P_prod.map (fun p i => Y i p.1) = Measure.pi fun i => P_prod.map (Y_p i)
    have h1 : P_prod.map (fun p i => Y i p.1) = (P_prod.map Prod.fst).map (fun ω i => Y i ω) :=
      (Measure.map_map (Measurable.of_eval hY_meas) measurable_fst).symm
    rw [h1, hmp.map_eq,
      (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hY_meas i).aemeasurable)).mp hY_indep]
    refine congrArg Measure.pi (funext fun i => ?_)
    have h2 : P_prod.map (Y_p i) = (P_prod.map Prod.fst).map (Y i) :=
      (Measure.map_map (hY_meas i) measurable_fst).symm
    rw [h2, hmp.map_eq]
  have hεp_indep : iIndepFun ε_p P_prod := by
    have hmp := measurePreserving_snd (μ := μ) (ν := signVec n)
    refine (iIndepFun_iff_map_fun_eq_pi_map
      (fun i => ((measurable_pi_apply i).comp measurable_snd).aemeasurable)).mpr ?_
    change P_prod.map (fun p i => p.2 i) = Measure.pi fun i => P_prod.map (ε_p i)
    have h1 : P_prod.map (fun p i => p.2 i) = (P_prod.map Prod.snd).map id :=
      (Measure.map_map measurable_id measurable_snd).symm
    rw [h1, hmp.map_eq, Measure.map_id, signVec]
    refine congrArg Measure.pi (funext fun i => ?_)
    have h2 : P_prod.map (ε_p i) = (P_prod.map Prod.snd).map (fun c => c i) :=
      (Measure.map_map (measurable_pi_apply i) measurable_snd).symm
    rw [h2, hmp.map_eq, (measurePreserving_eval_signVec n i).map_eq]
  have hεp_rad : ∀ i, IsRademacher (ε_p i) P_prod := fun i => by
    refine ⟨((measurable_pi_apply i).comp measurable_snd).aemeasurable, ?_⟩
    have hmp := measurePreserving_snd (μ := μ) (ν := signVec n)
    have h2 : P_prod.map (ε_p i) = (P_prod.map Prod.snd).map (fun c => c i) :=
      (Measure.map_map (measurable_pi_apply i) measurable_snd).symm
    rw [h2, hmp.map_eq, (measurePreserving_eval_signVec n i).map_eq]
  have hjoint_p : IndepFun (fun p i => Y_p i p) (fun p i => ε_p i p) P_prod := by
    have hfst_snd : IndepFun (Prod.fst : Ω × (Fin n → ℝ) → Ω)
        (Prod.snd : Ω × (Fin n → ℝ) → Fin n → ℝ) P_prod := by
      refine (indepFun_iff_map_prod_eq_prod_map_map
        measurable_fst.aemeasurable measurable_snd.aemeasurable).mpr ?_
      have hid : P_prod.map (fun p => (p.1, p.2)) = P_prod := Measure.map_id
      rw [hid, (measurePreserving_fst (μ := μ) (ν := signVec n)).map_eq,
        (measurePreserving_snd (μ := μ) (ν := signVec n)).map_eq]
    exact hfst_snd.comp (Measurable.of_eval hY_meas) measurable_id
  have hYp_Lp : ∀ i, MemLp (Y_p i) (ENNReal.ofReal r) P_prod := fun i =>
    (hY_Lp i).comp_measurePreserving (measurePreserving_fst (μ := μ) (ν := signVec n))
  have hYp_mean : ∀ i, P_prod[Y_p i] = 0 := fun i => by
    have hmp := measurePreserving_fst (μ := μ) (ν := signVec n)
    conv_lhs => rw [show P_prod[Y_p i] = ∫ ω, Y i ω ∂μ from by
      conv_rhs => rw [← hmp.map_eq]
      exact (integral_map hmp.measurable.aemeasurable
        (by rw [hmp.map_eq]; exact (hY_meas i).aestronglyMeasurable)).symm]
    exact hY_mean i
  -- Step 1: Symmetrization `B.44`
  have hsym := result_symmetrization_inequality_b_44 hr hYp_indep hεp_indep hεp_rad hjoint_p hYp_Lp hYp_mean
  have hlhs_p : (∫ p, |∑ i : Fin n, Y_p i p| ^ r ∂P_prod) = ∫ ω, |∑ i : Fin n, Y i ω| ^ r ∂μ := by
    have hmp := measurePreserving_fst (μ := μ) (ν := signVec n)
    have hg_m : Measurable (fun ω => |∑ i : Fin n, Y i ω| ^ r) :=
      (continuous_abs.measurable.comp
        (Finset.measurable_sum Finset.univ fun i _ => hY_meas i)).pow_const r
    conv_rhs => rw [← hmp.map_eq]
    exact (integral_map hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact hg_m.aestronglyMeasurable)).symm
  rw [hlhs_p] at hsym
  -- Step 2: Fubini + conditional Khintchine `B.45`
  have hprod_int : Integrable (fun p : Ω × (Fin n → ℝ) => |∑ i : Fin n, Y i p.1 * p.2 i| ^ r) P_prod := by
    have hdom_μ : Integrable (fun ω : Ω =>
        (max (n : ℝ) 1) ^ (max (r - 1) 0) * ∑ i : Fin n, |Y i ω| ^ r) μ :=
      (integrable_finsetSum Finset.univ fun i _ => hY_int_r i).const_mul _
    have hdom_p : Integrable (fun p : Ω × (Fin n → ℝ) =>
        (max (n : ℝ) 1) ^ (max (r - 1) 0) * ∑ i : Fin n, |Y i p.1| ^ r) P_prod :=
      ((measurePreserving_fst (μ := μ) (ν := signVec n)).integrable_comp
        hdom_μ.aestronglyMeasurable).mpr hdom_μ
    have hm_p : Measurable (fun p : Ω × (Fin n → ℝ) => |∑ i : Fin n, Y i p.1 * p.2 i| ^ r) :=
      (continuous_abs.measurable.comp
        (Finset.measurable_sum Finset.univ fun i _ =>
          ((hY_meas i).comp measurable_fst).mul ((measurable_pi_apply i).comp measurable_snd))).pow_const r
    have hpm : ∀ᵐ p ∂P_prod, ∀ i, p.2 i = 1 ∨ p.2 i = -1 :=
      (measurePreserving_snd (μ := μ)
        (ν := signVec n)).quasiMeasurePreserving.tendsto_ae.eventually (signVec_ae_pm n)
    refine hdom_p.mono' hm_p.aestronglyMeasurable ?_
    filter_upwards [hpm] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]
    calc |∑ i : Fin n, Y i p.1 * p.2 i| ^ r
        ≤ (∑ i : Fin n, |Y i p.1 * p.2 i|) ^ r :=
          Real.rpow_le_rpow (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) hr0.le
      _ ≤ (max (n : ℝ) 1) ^ (max (r - 1) 0) * ∑ i : Fin n, |Y i p.1 * p.2 i| ^ r := by
          simpa [Finset.card_univ, Fintype.card_fin] using
            rpow_finset_sum_le_const_mul_sum_rpow Finset.univ
              (fun i _ => abs_nonneg (Y i p.1 * p.2 i)) hr0
      _ = (max (n : ℝ) 1) ^ (max (r - 1) 0) * ∑ i : Fin n, |Y i p.1| ^ r := by
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rcases hp i with h1 | h1 <;> simp [h1]
  have hquad_int : Integrable (fun ω => (∑ i : Fin n, (Y i ω) ^ 2) ^ (r / 2)) μ := by
    have hdom : Integrable (fun ω =>
        (max (n : ℝ) 1) ^ (max (r / 2 - 1) 0) * ∑ i : Fin n, |Y i ω| ^ r) μ :=
      (integrable_finsetSum Finset.univ fun i _ => hY_int_r i).const_mul _
    have hm_q : Measurable (fun ω => (∑ i : Fin n, (Y i ω) ^ 2) ^ (r / 2)) :=
      (Finset.measurable_sum Finset.univ fun i _ => (hY_meas i).pow_const 2).pow_const (r / 2)
    refine hdom.mono' hm_q.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) _)]
    have hle := rpow_finset_sum_le_const_mul_sum_rpow Finset.univ
      (f := fun i : Fin n => (Y i ω) ^ 2) (fun _ _ => sq_nonneg _) (by positivity : 0 < r / 2)
    simp only [Finset.card_univ, Fintype.card_fin] at hle
    refine hle.trans (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _),
      mul_div_cancel₀ r two_ne_zero]
  have hcond_kh : ∫ p, |∑ i : Fin n, Y_p i p * ε_p i p| ^ r ∂P_prod ≤
      khintchineConst r * ∫ ω, (∑ i : Fin n, (Y i ω) ^ 2) ^ (r / 2) ∂μ := by
    change ∫ p, |∑ i : Fin n, Y i p.1 * p.2 i| ^ r ∂(μ.prod (signVec n)) ≤ _
    rw [integral_prod _ hprod_int, ← integral_const_mul]
    refine integral_mono hprod_int.integral_prod_left (hquad_int.const_mul _) fun ω => ?_
    exact (result_khintchine_s_inequality_b hr0 (iIndepFun_eval_signVec n)
      (fun i => ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval_signVec n i).map_eq⟩)
      (fun i => Y i ω)).1
  -- Transfer back from `Y` to `X`
  have hlhs_XY : ∫ ω, |∑ i : Fin n, X i ω| ^ r ∂μ = ∫ ω, |∑ i : Fin n, Y i ω| ^ r ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.mpr hXY] with ω hω
    simp [hω]
  have hrhs_XY : ∫ ω, (∑ i : Fin n, (X i ω) ^ 2) ^ (r / 2) ∂μ =
      ∫ ω, (∑ i : Fin n, (Y i ω) ^ 2) ^ (r / 2) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.mpr hXY] with ω hω
    simp [hω]
  rw [hlhs_XY, hrhs_XY]
  dsimp [mzConst]
  calc ∫ ω, |∑ i : Fin n, Y i ω| ^ r ∂μ
      ≤ (2 : ℝ) ^ r * ∫ p, |∑ i : Fin n, Y_p i p * ε_p i p| ^ r ∂P_prod := hsym
    _ ≤ (2 : ℝ) ^ r * (khintchineConst r * ∫ ω, (∑ i : Fin n, (Y i ω) ^ 2) ^ (r / 2) ∂μ) :=
        mul_le_mul_of_nonneg_left hcond_kh (Real.rpow_nonneg zero_le_two r)
    _ = ((2 : ℝ) ^ r * khintchineConst r) * ∫ ω, (∑ i : Fin n, (Y i ω) ^ 2) ^ (r / 2) ∂μ :=
        (mul_assoc _ _ _).symm

/-! ### B.48 & B.49: Whittle's Linear and Quadratic Inequalities -/

/-- ECON Result (Whittle's Inequalities B.48).
Linear Whittle inequality `(B.48)`: if `2 ≤ r` and `X : Fin n → Ω → ℝ` are mutually independent
`L^r(μ)` random variables with `𝔼[X_i] = 0` and `𝔼|X_i|^r ≤ B`, then for any `a : Fin n → ℝ`,
`𝔼|∑_{i=1}^n a_i * X_i|^r ≤ mzConst r * B * (∑_{i=1}^n a_i^2)^{r / 2}`. -/
theorem result_whittle_linear_b_48
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {X : Fin n → Ω → ℝ} {r B : ℝ} (hr : 2 ≤ r)
    (hindep : iIndepFun X μ)
    (hLp : ∀ i, MemLp (X i) (ENNReal.ofReal r) μ)
    (hmean : ∀ i, μ[X i] = 0)
    (hB : ∀ i, ∫ ω, |X i ω| ^ r ∂μ ≤ B)
    (a : Fin n → ℝ) :
    ∫ ω, |∑ i : Fin n, a i * X i ω| ^ r ∂μ ≤
      mzConst r * B * (∑ i : Fin n, (a i) ^ 2) ^ (r / 2) := by
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  have hr0 : 0 < r := by linarith
  have hr1 : 1 ≤ r := by linarith
  have hp1 : 1 ≤ r / 2 := by linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp [Real.zero_rpow hr0.ne', Real.zero_rpow (by positivity : r / 2 ≠ 0)]
  have hB_nn : 0 ≤ B :=
    (integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg (X ⟨0, hn_pos⟩ ω)) r).trans
      (hB ⟨0, hn_pos⟩)
  -- Apply `B.47` to `Y_i = a_i * X_i`
  let Y : Fin n → Ω → ℝ := fun i ω => a i * X i ω
  have hY_indep : iIndepFun Y μ :=
    hindep.comp (fun i x => a i * x) (fun i => measurable_id.const_mul (a i))
  have hY_Lp : ∀ i, MemLp (Y i) (ENNReal.ofReal r) μ := fun i => (hLp i).const_mul (a i)
  have hY_mean : ∀ i, μ[Y i] = 0 := fun i => by
    dsimp [Y]; rw [integral_const_mul, hmean i, mul_zero]
  have hmz := result_marcinkiewicz_zygmund_inequality_b hr1 hY_indep hY_Lp hY_mean
  -- Apply Minkowski in `L^{r/2}` to `W_i(ω) = (Y_i ω)^2 = a_i^2 * (X_i ω)^2`
  let W : Fin n → Ω → ℝ := fun i ω => (Y i ω) ^ 2
  have hW_aem : ∀ i, AEStronglyMeasurable (W i) μ := fun i =>
    (continuous_pow 2).comp_aestronglyMeasurable (hY_Lp i).aestronglyMeasurable
  have hX_int_r : ∀ i, Integrable (fun ω => |X i ω| ^ r) μ := fun i => by
    have h := (hLp i).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hr0).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hr0.le] at h
    simpa only [Real.norm_eq_abs] using h
  have hW_pow : ∀ i ω, (W i ω) ^ (r / 2) = |a i| ^ r * |X i ω| ^ r := by
    intro i ω
    dsimp [W, Y]
    have h2r : 2 * (r / 2) = r := by ring
    rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _), h2r,
      abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  have hW_int : ∀ i, Integrable (fun ω => (W i ω) ^ (r / 2)) μ := fun i => by
    simp_rw [hW_pow i]
    exact (hX_int_r i).const_mul _
  have hmink := (integral_sum_nonneg_rpow_le hp1 hW_aem (fun i ω => sq_nonneg _) hW_int).2
  have hterm_le : ∀ i : Fin n,
      (∫ ω, (W i ω) ^ (r / 2) ∂μ) ^ (1 / (r / 2)) ≤ (a i) ^ 2 * B ^ (2 / r) := by
    intro i
    simp_rw [hW_pow i]
    rw [integral_const_mul]
    have h1r2 : 1 / (r / 2) = 2 / r := by field_simp [hr0.ne']
    rw [h1r2, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _)
      (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ 2 hr0.ne', Real.rpow_two, sq_abs]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)
        (hB i) (by positivity))
      (sq_nonneg _)
  have hsum_W_le : ∫ ω, (∑ i : Fin n, W i ω) ^ (r / 2) ∂μ ≤
      B * (∑ i : Fin n, (a i) ^ 2) ^ (r / 2) := by
    have hsum1 : (∑ i : Fin n, (∫ ω, (W i ω) ^ (r / 2) ∂μ) ^ (1 / (r / 2))) ≤
        (∑ i : Fin n, (a i) ^ 2) * B ^ (2 / r) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => hterm_le i
    have hsum_nn : 0 ≤ ∑ i : Fin n, (∫ ω, (W i ω) ^ (r / 2) ∂μ) ^ (1 / (r / 2)) :=
      Finset.sum_nonneg fun i _ =>
        Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (sq_nonneg _) _) _
    have hp_le := Real.rpow_le_rpow hsum_nn hsum1 (by positivity : 0 ≤ r / 2)
    rw [Real.mul_rpow (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.rpow_nonneg hB_nn _),
      ← Real.rpow_mul hB_nn, show 2 / r * (r / 2) = 1 from by field_simp [hr0.ne'],
      Real.rpow_one, mul_comm _ B] at hp_le
    exact hmink.trans hp_le
  calc ∫ ω, |∑ i : Fin n, a i * X i ω| ^ r ∂μ
      ≤ mzConst r * ∫ ω, (∑ i : Fin n, W i ω) ^ (r / 2) ∂μ := hmz
    _ ≤ mzConst r * (B * (∑ i : Fin n, (a i) ^ 2) ^ (r / 2)) :=
        mul_le_mul_of_nonneg_left hsum_W_le (mzConst_pos hr0).le
    _ = mzConst r * B * (∑ i : Fin n, (a i) ^ 2) ^ (r / 2) := (mul_assoc _ _ _).symm

/-- ECON Result (Whittle's Inequalities B.48).
Quadratic Whittle inequality `(B.49)`: if `2 ≤ r` and `X : Fin n → Ω → ℝ` are mutually independent
`L^{2r}(μ)` random variables with `𝔼[X_i] = 0` and `𝔼|X_i|^{2r} ≤ B₂`, then for any matrix
`A : Matrix (Fin n) (Fin n) ℝ`,
`𝔼|X' A X - 𝔼[X' A X]|^r ≤ 4^r * khintchineConst r * (mzConst (2 * r))^{1/2} * B₂ * (tr(Aᵀ A))^{r / 2}`. -/
theorem result_whittle_quadratic_b_49
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {X : Fin n → Ω → ℝ} {r B₂ : ℝ} (hr : 2 ≤ r)
    (hindep : iIndepFun X μ)
    (hLp : ∀ i, MemLp (X i) (ENNReal.ofReal (2 * r)) μ)
    (hmean : ∀ i, μ[X i] = 0)
    (hB₂ : ∀ i, ∫ ω, |X i ω| ^ (2 * r) ∂μ ≤ B₂)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    ∫ ω, |((fun i => X i ω) ⬝ᵥ A *ᵥ (fun i => X i ω)) -
        ∫ ω', ((fun i => X i ω') ⬝ᵥ A *ᵥ (fun i => X i ω')) ∂μ| ^ r ∂μ ≤
      (4 : ℝ) ^ r * khintchineConst r * (mzConst (2 * r)) ^ ((1 : ℝ) / 2) * B₂ *
        (Matrix.trace (Aᵀ * A)) ^ (r / 2) := by
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  have hr0 : 0 < r := by linarith
  have hr1 : 1 ≤ r := by linarith
  have hp1 : 1 ≤ r / 2 := by linarith
  have h2r_ge2 : 2 ≤ 2 * r := by linarith
  have h2r_pos : 0 < 2 * r := by linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have htr0 : Matrix.trace (Aᵀ * A) = 0 := by simp [Matrix.trace]
    rw [htr0]
    simp [dotProduct, Matrix.mulVec, Real.zero_rpow hr0.ne',
      Real.zero_rpow (by positivity : r / 2 ≠ 0)]
  have hB₂_nn : 0 ≤ B₂ :=
    (integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg (X ⟨0, hn_pos⟩ ω)) (2 * r)).trans
      (hB₂ ⟨0, hn_pos⟩)
  -- Symmetrize `A` to `Asym = (1 / 2) • (A + Aᵀ)`
  let Asym : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • (A + Aᵀ)
  have hAsym_sym : ∀ i j : Fin n, Asym i j = Asym j i := fun i j => by
    dsimp [Asym]; ring
  have hquad_sym : ∀ x : Fin n → ℝ, (x ⬝ᵥ A *ᵥ x) = (x ⬝ᵥ Asym *ᵥ x) := by
    intro x
    have htr_quad : (x ⬝ᵥ Aᵀ *ᵥ x) = (x ⬝ᵥ A *ᵥ x) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    dsimp [Asym]
    rw [Matrix.smul_mulVec, dotProduct_smul, Matrix.add_mulVec, dotProduct_add, htr_quad]
    simp [smul_eq_mul]
    ring
  have htr_Asym_le : Matrix.trace (Asymᵀ * Asym) ≤ Matrix.trace (Aᵀ * A) := by
    have htr_eq : ∀ M : Matrix (Fin n) (Fin n) ℝ,
        Matrix.trace (Mᵀ * M) = ∑ i : Fin n, ∑ j : Fin n, (M j i) ^ 2 := by
      intro M
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (sq (M j i)).symm
    rw [htr_eq Asym, htr_eq A]
    have hpt_ij : ∀ i j : Fin n, (Asym j i) ^ 2 ≤ ((A j i) ^ 2 + (A i j) ^ 2) / 2 := by
      intro i j
      dsimp [Asym]
      nlinarith [sq_nonneg (A j i - A i j)]
    calc (∑ i : Fin n, ∑ j : Fin n, (Asym j i) ^ 2)
        ≤ ∑ i : Fin n, ∑ j : Fin n, (((A j i) ^ 2 + (A i j) ^ 2) / 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt_ij i j
      _ = ((∑ i : Fin n, ∑ j : Fin n, (A j i) ^ 2) +
            ∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2) / 2 := by
          simp_rw [← Finset.sum_div, Finset.sum_add_distrib]
      _ = ∑ i : Fin n, ∑ j : Fin n, (A j i) ^ 2 := by
          rw [Finset.sum_comm (f := fun i j : Fin n => (A i j) ^ 2)]
          ring
  have htr_Asym_nn : 0 ≤ Matrix.trace (Asymᵀ * Asym) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
  -- Pass to measurable versions `Y_i` and push forward to `ν_vec = Measure.pi ν`
  let Y : Fin n → Ω → ℝ := fun i => (hLp i).aestronglyMeasurable.mk (X i)
  have hXY : ∀ i, X i =ᵐ[μ] Y i := fun i => (hLp i).aestronglyMeasurable.ae_eq_mk
  have hY_meas : ∀ i, Measurable (Y i) :=
    fun i => (hLp i).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hY_indep : iIndepFun Y μ := hindep.congr hXY
  have hY_Lp2r : ∀ i, MemLp (Y i) (ENNReal.ofReal (2 * r)) μ := fun i => by
    rw [MemLp, ← eLpNorm_congr_ae (hXY i)]
    exact hLp i
  let ν : Fin n → Measure ℝ := fun i => μ.map (Y i)
  have hν_prob : ∀ i, IsProbabilityMeasure (ν i) := fun i => by
    dsimp [ν]; have : AEMeasurable (Y i) μ := (hY_meas i).aemeasurable; infer_instance
  let ν_vec : Measure (Fin n → ℝ) := Measure.pi ν
  have hmap_Y : μ.map (fun ω i => Y i ω) = ν_vec :=
    (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hY_meas i).aemeasurable)).mp hY_indep
  -- Coordinate `2r`-moments and mean zero under `ν_vec`
  have hcoord_Lp2r : ∀ i : Fin n, MemLp (fun x : Fin n → ℝ => x i) (ENNReal.ofReal (2 * r)) ν_vec := by
    intro i
    have hemp := measurePreserving_eval ν i
    have hid : IdentDistrib (Function.eval i) (Y i) ν_vec μ :=
      ⟨(measurable_pi_apply i).aemeasurable, (hY_meas i).aemeasurable, hemp.map_eq⟩
    exact hid.symm.memLp_snd (hY_Lp2r i)
  have hcoord_int2r : ∀ i : Fin n,
      Integrable (fun x : Fin n → ℝ => |x i| ^ (2 * r)) ν_vec ∧
        ∫ x, |x i| ^ (2 * r) ∂ν_vec ≤ B₂ := by
    intro i
    have h := (hcoord_Lp2r i).integrable_norm_rpow (ENNReal.ofReal_pos.mpr h2r_pos).ne'
      ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal h2r_pos.le] at h
    have hint_i : Integrable (fun x : Fin n → ℝ => |x i| ^ (2 * r)) ν_vec := by
      simpa only [Real.norm_eq_abs] using h
    have hemp := measurePreserving_eval ν i
    have hid : IdentDistrib (Function.eval i) (Y i) ν_vec μ :=
      ⟨(measurable_pi_apply i).aemeasurable, (hY_meas i).aemeasurable, hemp.map_eq⟩
    have hid_r := hid.comp (continuous_abs.rpow_const fun _ => Or.inr h2r_pos.le).measurable
    have heq_X : ∫ ω, |Y i ω| ^ (2 * r) ∂μ = ∫ ω, |X i ω| ^ (2 * r) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hXY i] with ω hω; rw [hω]
    exact ⟨hint_i, (hid_r.integral_eq.trans heq_X).trans_le (hB₂ i)⟩
  have hcoord_mean : ∀ i : Fin n, ∫ x : Fin n → ℝ, x i ∂ν_vec = 0 := by
    intro i
    have hemp := measurePreserving_eval ν i
    have hid : IdentDistrib (Function.eval i) (Y i) ν_vec μ :=
      ⟨(measurable_pi_apply i).aemeasurable, (hY_meas i).aemeasurable, hemp.map_eq⟩
    exact hid.integral_eq.trans ((integral_congr_ae (hXY i).symm).trans (hmean i))
  -- Quadratic form `Q x = x ⬝ᵥ Asym *ᵥ x` on `ν_vec`
  let Q : (Fin n → ℝ) → ℝ := fun x => x ⬝ᵥ Asym *ᵥ x
  have hQ_cont : Continuous Q := by
    dsimp [Q, dotProduct, Matrix.mulVec]
    exact continuous_finsetSum Finset.univ fun i _ =>
      (continuous_apply i).mul (continuous_finsetSum Finset.univ fun j _ =>
        continuous_const.mul (continuous_apply j))
  -- Envelope `|Q x|^p ≤ C * ∑_i |x_i|^{2p}` (`p = 1` and `p = r`)
  have hQ_int1 : Integrable Q ν_vec := by
    have hcoord_L2 : ∀ i : Fin n, MemLp (fun x : Fin n → ℝ => x i) 2 ν_vec := fun i =>
      (hcoord_Lp2r i).mono_exponent (by
        have : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
        rw [this]; exact ENNReal.ofReal_le_ofReal (by linarith))
    dsimp [Q, dotProduct, Matrix.mulVec]
    refine integrable_finsetSum Finset.univ fun i _ => ?_
    simp_rw [Finset.mul_sum]
    refine integrable_finsetSum Finset.univ fun j _ => ?_
    have hmul : Integrable (fun x : Fin n → ℝ => x i * x j) ν_vec :=
      (hcoord_L2 i).integrable_mul (hcoord_L2 j)
    exact (hmul.const_mul (Asym i j)).congr (Eventually.of_forall fun x => by dsimp; ring)
  have hQ_int_r : Integrable (fun x => |Q x| ^ r) ν_vec := by
    let C_A : ℝ := 2 * ∑ i : Fin n, ∑ j : Fin n, |Asym i j|
    have hCA_nn : 0 ≤ C_A := by dsimp [C_A]; positivity
    have hQ_pt : ∀ x : Fin n → ℝ, |Q x| ≤ C_A * ∑ k : Fin n, (x k) ^ 2 := by
      intro x
      calc |Q x|
          ≤ ∑ i : Fin n, ∑ j : Fin n, |Asym i j| * (2 * ∑ k : Fin n, (x k) ^ 2) := by
            dsimp [Q, dotProduct, Matrix.mulVec]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            rw [Finset.mul_sum]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
            rw [show x i * (Asym i j * x j) = Asym i j * (x i * x j) from by ring, abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hsq_ij : |x i * x j| ≤ (x i) ^ 2 + (x j) ^ 2 := by
              rw [abs_mul]
              nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
            have hi_le : (x i) ^ 2 ≤ ∑ k : Fin n, (x k) ^ 2 :=
              Finset.single_le_sum (fun k _ => sq_nonneg (x k)) (Finset.mem_univ i)
            have hj_le : (x j) ^ 2 ≤ ∑ k : Fin n, (x k) ^ 2 :=
              Finset.single_le_sum (fun k _ => sq_nonneg (x k)) (Finset.mem_univ j)
            linarith
        _ = C_A * ∑ k : Fin n, (x k) ^ 2 := by
            have hpull : ∀ i : Fin n,
                (∑ j : Fin n, |Asym i j| * (2 * ∑ k : Fin n, (x k) ^ 2)) =
                  (∑ j : Fin n, |Asym i j|) * (2 * ∑ k : Fin n, (x k) ^ 2) :=
              fun i => (Finset.sum_mul _ _ _).symm
            simp_rw [hpull]
            rw [← Finset.sum_mul]
            dsimp [C_A]
            ring
    let C_tot : ℝ := C_A ^ r * (max (n : ℝ) 1) ^ (max (r - 1) 0)
    have hdom : Integrable (fun x : Fin n → ℝ => C_tot * ∑ k : Fin n, |x k| ^ (2 * r)) ν_vec :=
      (integrable_finsetSum Finset.univ fun k _ => (hcoord_int2r k).1).const_mul C_tot
    refine hdom.mono'
      ((hQ_cont.abs.rpow_const fun _ => Or.inr hr0.le).aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]
    have h1 := Real.rpow_le_rpow (abs_nonneg _) (hQ_pt x) hr0.le
    rw [Real.mul_rpow hCA_nn (Finset.sum_nonneg fun k _ => sq_nonneg (x k))] at h1
    have h2 := rpow_finset_sum_le_const_mul_sum_rpow Finset.univ
      (f := fun k : Fin n => (x k) ^ 2) (fun k _ => sq_nonneg _) hr0
    simp only [Finset.card_univ, Fintype.card_fin] at h2
    have hsq_r : ∀ k : Fin n, ((x k) ^ 2) ^ r = |x k| ^ (2 * r) := fun k => by
      rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _)]
    simp_rw [hsq_r] at h2
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hCA_nn r)).trans_eq
      (by dsimp [C_tot]; ring))
  -- Convexity inequality `|a + b|^q ≤ 2^{q - 1} (|a|^q + |b|^q)` for `q ≥ 1`
  have habs_add_rpow : ∀ {q : ℝ}, 1 ≤ q → ∀ a b : ℝ,
      |a + b| ^ q ≤ (2 : ℝ) ^ (q - 1) * (|a| ^ q + |b| ^ q) := by
    intro q hq a b
    have hj : |((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b)| ^ q ≤
        (1 / 2 : ℝ) • |a| ^ q + (1 / 2 : ℝ) • |b| ^ q :=
      (convexOn_abs_rpow_b hq).2 (Set.mem_univ a) (Set.mem_univ b)
        (by norm_num) (by norm_num) (by norm_num)
    simp only [smul_eq_mul, ← mul_add] at hj
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      Real.mul_rpow (by norm_num) (abs_nonneg _), one_div, Real.inv_rpow zero_le_two] at hj
    have hmul := mul_le_mul_of_nonneg_left hj (Real.rpow_nonneg zero_le_two q)
    rw [← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos two_pos q).ne', one_mul,
      ← mul_assoc] at hmul
    have h2q : (2 : ℝ) ^ q * (2 : ℝ)⁻¹ = (2 : ℝ) ^ (q - 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add two_pos, sub_eq_add_neg]
    rwa [h2q] at hmul
  -- Rewrite LHS integral on `μ` as centered integral of `Q` on `ν_vec`
  have hQ_ae_X : (fun ω => (fun i => X i ω) ⬝ᵥ A *ᵥ (fun i => X i ω)) =ᵐ[μ]
      (fun ω => Q (fun i => Y i ω)) := by
    have hall : ∀ᵐ ω ∂μ, ∀ i : Fin n, X i ω = Y i ω := ae_all_iff.mpr hXY
    filter_upwards [hall] with ω hω
    have hfun : (fun i => X i ω) = (fun i => Y i ω) := funext hω
    rw [hfun, hquad_sym]
  let μQ : ℝ := ∫ y, Q y ∂ν_vec
  have hmean_Q_eq : (∫ ω', ((fun i => X i ω') ⬝ᵥ A *ᵥ (fun i => X i ω')) ∂μ) = μQ := by
    rw [integral_congr_ae hQ_ae_X]
    dsimp [μQ]
    conv_rhs => rw [← hmap_Y]
    exact (integral_map (Measurable.of_eval hY_meas).aemeasurable
      (by rw [hmap_Y]; exact hQ_cont.aestronglyMeasurable)).symm
  have hlhs_eq : (∫ ω, |((fun i => X i ω) ⬝ᵥ A *ᵥ (fun i => X i ω)) -
        ∫ ω', ((fun i => X i ω') ⬝ᵥ A *ᵥ (fun i => X i ω')) ∂μ| ^ r ∂μ) =
      ∫ x, |Q x - μQ| ^ r ∂ν_vec := by
    rw [hmean_Q_eq]
    have hae_r : (fun ω => |((fun i => X i ω) ⬝ᵥ A *ᵥ (fun i => X i ω)) - μQ| ^ r) =ᵐ[μ]
        (fun ω => |Q (fun i => Y i ω) - μQ| ^ r) := by
      filter_upwards [hQ_ae_X] with ω hω; rw [hω]
    rw [integral_congr_ae hae_r]
    conv_rhs => rw [← hmap_Y]
    have hg_cont : Continuous (fun x : Fin n → ℝ => |Q x - μQ| ^ r) :=
      ((hQ_cont.sub continuous_const).abs).rpow_const fun _ => Or.inr hr0.le
    exact (integral_map (Measurable.of_eval hY_meas).aemeasurable
      (f := fun x : Fin n → ℝ => |Q x - μQ| ^ r)
      (by rw [hmap_Y]; exact hg_cont.aestronglyMeasurable)).symm
  rw [hlhs_eq]
  -- Step 1: Jensen symmetrization `∫ |Q x - μQ|^r ∂ν_vec ≤ ∫ |Q w.1 - Q w.2|^r ∂(ν_vec.prod ν_vec)`
  let P2 : Measure ((Fin n → ℝ) × (Fin n → ℝ)) := ν_vec.prod ν_vec
  have hQdiff_int_P2 : Integrable (fun w : (Fin n → ℝ) × (Fin n → ℝ) => |Q w.1 - Q w.2| ^ r) P2 := by
    have h1 : Integrable (fun w : (Fin n → ℝ) × (Fin n → ℝ) => |Q w.1| ^ r) P2 :=
      ((measurePreserving_fst (μ := ν_vec) (ν := ν_vec)).integrable_comp
        hQ_int_r.aestronglyMeasurable).mpr hQ_int_r
    have h2 : Integrable (fun w : (Fin n → ℝ) × (Fin n → ℝ) => |Q w.2| ^ r) P2 :=
      ((measurePreserving_snd (μ := ν_vec) (ν := ν_vec)).integrable_comp
        hQ_int_r.aestronglyMeasurable).mpr hQ_int_r
    have hdom := (h1.add h2).const_mul ((2 : ℝ) ^ (r - 1))
    refine hdom.mono'
      (((hQ_cont.comp continuous_fst).sub (hQ_cont.comp continuous_snd)).abs.rpow_const
        fun _ => Or.inr hr0.le).aestronglyMeasurable
      (Eventually.of_forall fun w => ?_)
    change |(|Q w.1 - Q w.2| ^ r)| ≤ (2 : ℝ) ^ (r - 1) * (|Q w.1| ^ r + |Q w.2| ^ r)
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r), sub_eq_add_neg]
    have h := habs_add_rpow hr1 (Q w.1) (-Q w.2)
    rwa [abs_neg] at h
  have hjensen_sym : ∫ x, |Q x - μQ| ^ r ∂ν_vec ≤ ∫ w, |Q w.1 - Q w.2| ^ r ∂P2 := by
    have hpt_x : ∀ x : Fin n → ℝ, |Q x - μQ| ^ r ≤ ∫ y, |Q x - Q y| ^ r ∂ν_vec := by
      intro x
      have hint_sub : Integrable (fun y => Q x - Q y) ν_vec :=
        (integrable_const (Q x)).sub hQ_int1
      have hint_sub_r : Integrable (fun y => |Q x - Q y| ^ r) ν_vec := by
        refine (((integrable_const (|Q x| ^ r)).add hQ_int_r).const_mul ((2 : ℝ) ^ (r - 1))).mono'
          (((continuous_const.sub hQ_cont).abs.rpow_const
            fun _ => Or.inr hr0.le).aestronglyMeasurable)
          (Eventually.of_forall fun y => ?_)
        change |(|Q x - Q y| ^ r)| ≤ (2 : ℝ) ^ (r - 1) * (|Q x| ^ r + |Q y| ^ r)
        rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r), sub_eq_add_neg]
        have h := habs_add_rpow hr1 (Q x) (-Q y)
        rwa [abs_neg] at h
      have hmean_sub : ∫ y, (Q x - Q y) ∂ν_vec = Q x - μQ := by
        rw [integral_sub (integrable_const _) hQ_int1, integral_const, probReal_univ,
          smul_eq_mul, one_mul]
      rw [← hmean_sub]
      exact ConvexOn.map_integral_le (convexOn_abs_rpow_b hr1)
        ((continuous_abs.rpow_const fun _ => Or.inr hr0.le).continuousOn) isClosed_univ
        (Eventually.of_forall fun _ => Set.mem_univ _) hint_sub hint_sub_r
    have hlhs_int : Integrable (fun x => |Q x - μQ| ^ r) ν_vec := by
      refine (((hQ_int_r).add (integrable_const (|μQ| ^ r))).const_mul ((2 : ℝ) ^ (r - 1))).mono'
        (((hQ_cont.sub continuous_const).abs.rpow_const
          fun _ => Or.inr hr0.le).aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      change |(|Q x - μQ| ^ r)| ≤ (2 : ℝ) ^ (r - 1) * (|Q x| ^ r + |μQ| ^ r)
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r), sub_eq_add_neg]
      have h := habs_add_rpow hr1 (Q x) (-μQ)
      rwa [abs_neg] at h
    calc (∫ x, |Q x - μQ| ^ r ∂ν_vec)
        ≤ ∫ x, (∫ y, |Q x - Q y| ^ r ∂ν_vec) ∂ν_vec :=
          integral_mono hlhs_int hQdiff_int_P2.integral_prod_left hpt_x
      _ = ∫ w, |Q w.1 - Q w.2| ^ r ∂P2 := (integral_prod _ hQdiff_int_P2).symm
  -- Step 2: Algebraic factorization `Q x - Q y = ∑ i, ξ_i(x, y) * (x_i - y_i)` via `Asym` symmetry
  let ξ : Fin n → ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ :=
    fun i w => ∑ j : Fin n, Asym j i * (w.1 j + w.2 j)
  have hξ_cont : ∀ i, Continuous (ξ i) := fun i =>
    continuous_finsetSum Finset.univ fun j _ =>
      continuous_const.mul
        (((continuous_apply j).comp continuous_fst).add ((continuous_apply j).comp continuous_snd))
  have hQ_diff_eq : ∀ x y : Fin n → ℝ,
      Q x - Q y = ∑ i : Fin n, ξ i (x, y) * (x i - y i) := by
    intro x y
    dsimp [Q, ξ, dotProduct, Matrix.mulVec]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    have hsplit : ∀ i j : Fin n,
        Asym j i * (x j + y j) * (x i - y i) =
          (Asym j i * x j * x i - Asym j i * y j * y i) +
            (Asym j i * y j * x i - Asym j i * x j * y i) := fun _ _ => by ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hcross : (∑ i : Fin n, ∑ j : Fin n, Asym j i * y j * x i) =
        ∑ i : Fin n, ∑ j : Fin n, Asym j i * x j * y i := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [hAsym_sym i j]; ring
    have hxx : (∑ i : Fin n, ∑ j : Fin n, Asym j i * x j * x i) =
        ∑ i : Fin n, ∑ j : Fin n, x i * (Asym i j * x j) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hyy : (∑ i : Fin n, ∑ j : Fin n, Asym j i * y j * y i) =
        ∑ i : Fin n, ∑ j : Fin n, y i * (Asym i j * y j) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hcross, sub_self, add_zero, hxx, hyy]
  -- Step 3: `2r`-moment bounds on `w.1 i - w.2 i` and `ξ i w` under `P2`
  have hdiff_2r : ∀ i : Fin n,
      Integrable (fun w : (Fin n → ℝ) × (Fin n → ℝ) => |w.1 i - w.2 i| ^ (2 * r)) P2 ∧
        ∫ w, |w.1 i - w.2 i| ^ (2 * r) ∂P2 ≤ (2 : ℝ) ^ (2 * r) * B₂ := by
    intro i
    have h1_int : Integrable (fun w : (Fin n → ℝ) × (Fin n → ℝ) => |w.1 i| ^ (2 * r)) P2 :=
      ((measurePreserving_fst (μ := ν_vec) (ν := ν_vec)).integrable_comp
        (hcoord_int2r i).1.aestronglyMeasurable).mpr (hcoord_int2r i).1
    have h2_int : Integrable (fun w : (Fin n → ℝ) × (Fin n → ℝ) => |w.2 i| ^ (2 * r)) P2 :=
      ((measurePreserving_snd (μ := ν_vec) (ν := ν_vec)).integrable_comp
        (hcoord_int2r i).1.aestronglyMeasurable).mpr (hcoord_int2r i).1
    have h1_val : ∫ w : (Fin n → ℝ) × (Fin n → ℝ), |w.1 i| ^ (2 * r) ∂P2 =
        ∫ x : Fin n → ℝ, |x i| ^ (2 * r) ∂ν_vec := by
      have hmp := (measurePreserving_fst (μ := ν_vec) (ν := ν_vec)).map_eq
      conv_rhs => rw [← hmp]
      exact (integral_map measurable_fst.aemeasurable
        (by rw [hmp]; exact (hcoord_int2r i).1.aestronglyMeasurable)).symm
    have h2_val : ∫ w : (Fin n → ℝ) × (Fin n → ℝ), |w.2 i| ^ (2 * r) ∂P2 =
        ∫ y : Fin n → ℝ, |y i| ^ (2 * r) ∂ν_vec := by
      have hmp := (measurePreserving_snd (μ := ν_vec) (ν := ν_vec)).map_eq
      conv_rhs => rw [← hmp]
      exact (integral_map measurable_snd.aemeasurable
        (by rw [hmp]; exact (hcoord_int2r i).1.aestronglyMeasurable)).symm
    have hpt : ∀ w : (Fin n → ℝ) × (Fin n → ℝ),
        |w.1 i - w.2 i| ^ (2 * r) ≤
          (2 : ℝ) ^ (2 * r - 1) * (|w.1 i| ^ (2 * r) + |w.2 i| ^ (2 * r)) := by
      intro w
      rw [sub_eq_add_neg]
      have h := habs_add_rpow (by linarith : 1 ≤ 2 * r) (w.1 i) (-w.2 i)
      rwa [abs_neg] at h
    have hdom : Integrable (fun w : (Fin n → ℝ) × (Fin n → ℝ) =>
        (2 : ℝ) ^ (2 * r - 1) * (|w.1 i| ^ (2 * r) + |w.2 i| ^ (2 * r))) P2 :=
      (h1_int.add h2_int).const_mul ((2 : ℝ) ^ (2 * r - 1))
    have hint : Integrable (fun w : (Fin n → ℝ) × (Fin n → ℝ) => |w.1 i - w.2 i| ^ (2 * r)) P2 := by
      refine hdom.mono'
        ((((continuous_apply i).comp continuous_fst).sub
          ((continuous_apply i).comp continuous_snd)).abs.rpow_const
          fun _ => Or.inr h2r_pos.le).aestronglyMeasurable
        (Eventually.of_forall fun w => ?_)
      change |(|w.1 i - w.2 i| ^ (2 * r))| ≤ _
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact hpt w
    refine ⟨hint, ?_⟩
    have hle := integral_mono hint hdom hpt
    rw [integral_const_mul, integral_add h1_int h2_int, h1_val, h2_val] at hle
    have hsum_le : (∫ x, |x i| ^ (2 * r) ∂ν_vec) + (∫ y, |y i| ^ (2 * r) ∂ν_vec) ≤ 2 * B₂ := by
      linarith [(hcoord_int2r i).2]
    calc ∫ w, |w.1 i - w.2 i| ^ (2 * r) ∂P2
        ≤ (2 : ℝ) ^ (2 * r - 1) * (2 * B₂) :=
          hle.trans (mul_le_mul_of_nonneg_left hsum_le (Real.rpow_nonneg zero_le_two _))
      _ = ((2 : ℝ) ^ (2 * r - 1) * (2 : ℝ) ^ (1 : ℝ)) * B₂ := by rw [Real.rpow_one]; ring
      _ = (2 : ℝ) ^ (2 * r) * B₂ := by
          rw [← Real.rpow_add two_pos, show 2 * r - 1 + 1 = 2 * r from by ring]
  -- Linear Whittle `B.48` at exponent `2 * r` on `Measure.pi (fun j => (ν j).prod (ν j))`
  have hξ_2r : ∀ i : Fin n,
      Integrable (fun w => |ξ i w| ^ (2 * r)) P2 ∧
        ∫ w, |ξ i w| ^ (2 * r) ∂P2 ≤
          mzConst (2 * r) * ((2 : ℝ) ^ (2 * r) * B₂) * (∑ j : Fin n, (Asym j i) ^ 2) ^ r := by
    let μ_pair : Fin n → Measure (ℝ × ℝ) := fun j => (ν j).prod (ν j)
    let P_pi : Measure (Fin n → ℝ × ℝ) := Measure.pi μ_pair
    let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)
    have he : MeasurePreserving e P_pi P2 :=
      measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) ν ν
    let Z_pi : Fin n → (Fin n → ℝ × ℝ) → ℝ := fun j u => (u j).1 + (u j).2
    have hZ_indep : iIndepFun Z_pi P_pi :=
      iIndepFun_pi (μ := μ_pair) (X := fun _ (p : ℝ × ℝ) => p.1 + p.2)
        (fun _ => (measurable_fst.add measurable_snd).aemeasurable)
    have hν_id_Lp : ∀ j : Fin n, MemLp (id : ℝ → ℝ) (ENNReal.ofReal (2 * r)) (ν j) := fun j => by
      have hid : IdentDistrib (id : ℝ → ℝ) (Y j) (ν j) μ :=
        ⟨aemeasurable_id, (hY_meas j).aemeasurable, Measure.map_id⟩
      exact hid.symm.memLp_snd (hY_Lp2r j)
    have hν_id_mean : ∀ j : Fin n, ∫ z : ℝ, z ∂(ν j) = 0 := fun j => by
      have hid : IdentDistrib (id : ℝ → ℝ) (Function.eval j) (ν j) ν_vec :=
        ⟨aemeasurable_id, (measurable_pi_apply j).aemeasurable,
          Measure.map_id.trans (measurePreserving_eval ν j).map_eq.symm⟩
      exact hid.integral_eq.trans (hcoord_mean j)
    have hZ_Lp : ∀ j : Fin n, MemLp (Z_pi j) (ENNReal.ofReal (2 * r)) P_pi := fun j => by
      have hfst : MemLp (Prod.fst : ℝ × ℝ → ℝ) (ENNReal.ofReal (2 * r)) (μ_pair j) :=
        (hν_id_Lp j).comp_measurePreserving (measurePreserving_fst (μ := ν j) (ν := ν j))
      have hsnd : MemLp (Prod.snd : ℝ × ℝ → ℝ) (ENNReal.ofReal (2 * r)) (μ_pair j) :=
        (hν_id_Lp j).comp_measurePreserving (measurePreserving_snd (μ := ν j) (ν := ν j))
      exact (hfst.add hsnd).comp_measurePreserving (measurePreserving_eval μ_pair j)
    have hZ_mean : ∀ j : Fin n, P_pi[Z_pi j] = 0 := fun j => by
      have hmp := (measurePreserving_eval μ_pair j).map_eq
      have hev : ∫ u : Fin n → ℝ × ℝ, Z_pi j u ∂P_pi = ∫ p : ℝ × ℝ, (p.1 + p.2) ∂(μ_pair j) := by
        conv_rhs => rw [← hmp]
        exact (integral_map (measurable_pi_apply j).aemeasurable
          (by rw [hmp]; exact (measurable_fst.add measurable_snd).aestronglyMeasurable)).symm
      rw [hev]
      have h1_int : Integrable (Prod.fst : ℝ × ℝ → ℝ) (μ_pair j) :=
        ((hν_id_Lp j).comp_measurePreserving
          (measurePreserving_fst (μ := ν j) (ν := ν j))).integrable
          (by rw [ENNReal.one_le_ofReal]; linarith)
      have h2_int : Integrable (Prod.snd : ℝ × ℝ → ℝ) (μ_pair j) :=
        ((hν_id_Lp j).comp_measurePreserving
          (measurePreserving_snd (μ := ν j) (ν := ν j))).integrable
          (by rw [ENNReal.one_le_ofReal]; linarith)
      rw [integral_add h1_int h2_int]
      have hm1 : ∫ p : ℝ × ℝ, p.1 ∂(μ_pair j) = ∫ z : ℝ, z ∂(ν j) := by
        have hmp1 := (measurePreserving_fst (μ := ν j) (ν := ν j)).map_eq
        conv_rhs => rw [← hmp1]
        exact (integral_map measurable_fst.aemeasurable
          (by rw [hmp1]; exact aestronglyMeasurable_id)).symm
      have hm2 : ∫ p : ℝ × ℝ, p.2 ∂(μ_pair j) = ∫ z : ℝ, z ∂(ν j) := by
        have hmp2 := (measurePreserving_snd (μ := ν j) (ν := ν j)).map_eq
        conv_rhs => rw [← hmp2]
        exact (integral_map measurable_snd.aemeasurable
          (by rw [hmp2]; exact aestronglyMeasurable_id)).symm
      rw [hm1, hm2, hν_id_mean j, add_zero]
    have hZ_B : ∀ j : Fin n, ∫ u, |Z_pi j u| ^ (2 * r) ∂P_pi ≤ (2 : ℝ) ^ (2 * r) * B₂ := by
      intro j
      have hcomp_eq : (fun u : Fin n → ℝ × ℝ => |Z_pi j u| ^ (2 * r)) =
          (fun w : (Fin n → ℝ) × (Fin n → ℝ) => |w.1 j + w.2 j| ^ (2 * r)) ∘ e := rfl
      have h1_int : Integrable (fun w : (Fin n → ℝ) × (Fin n → ℝ) => |w.1 j| ^ (2 * r)) P2 :=
        ((measurePreserving_fst (μ := ν_vec) (ν := ν_vec)).integrable_comp
          (hcoord_int2r j).1.aestronglyMeasurable).mpr (hcoord_int2r j).1
      have h2_int : Integrable (fun w : (Fin n → ℝ) × (Fin n → ℝ) => |w.2 j| ^ (2 * r)) P2 :=
        ((measurePreserving_snd (μ := ν_vec) (ν := ν_vec)).integrable_comp
          (hcoord_int2r j).1.aestronglyMeasurable).mpr (hcoord_int2r j).1
      have hdom : Integrable (fun w : (Fin n → ℝ) × (Fin n → ℝ) =>
          (2 : ℝ) ^ (2 * r - 1) * (|w.1 j| ^ (2 * r) + |w.2 j| ^ (2 * r))) P2 :=
        (h1_int.add h2_int).const_mul ((2 : ℝ) ^ (2 * r - 1))
      have hpt : ∀ w : (Fin n → ℝ) × (Fin n → ℝ),
          |w.1 j + w.2 j| ^ (2 * r) ≤
            (2 : ℝ) ^ (2 * r - 1) * (|w.1 j| ^ (2 * r) + |w.2 j| ^ (2 * r)) :=
        fun w => habs_add_rpow (by linarith : 1 ≤ 2 * r) (w.1 j) (w.2 j)
      have hint_P2 : Integrable (fun w : (Fin n → ℝ) × (Fin n → ℝ) => |w.1 j + w.2 j| ^ (2 * r)) P2 := by
        refine hdom.mono'
          ((((continuous_apply j).comp continuous_fst).add
            ((continuous_apply j).comp continuous_snd)).abs.rpow_const
            fun _ => Or.inr h2r_pos.le).aestronglyMeasurable
          (Eventually.of_forall fun w => ?_)
        change |(|w.1 j + w.2 j| ^ (2 * r))| ≤ _
        rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact hpt w
      have heq_int : ∫ u, |Z_pi j u| ^ (2 * r) ∂P_pi =
          ∫ w : (Fin n → ℝ) × (Fin n → ℝ), |w.1 j + w.2 j| ^ (2 * r) ∂P2 := by
        rw [hcomp_eq]
        conv_rhs => rw [← he.map_eq]
        exact (integral_map he.measurable.aemeasurable
          (by rw [he.map_eq]; exact hint_P2.aestronglyMeasurable)).symm
      rw [heq_int]
      have hle := integral_mono hint_P2 hdom hpt
      have h1_val : ∫ w : (Fin n → ℝ) × (Fin n → ℝ), |w.1 j| ^ (2 * r) ∂P2 =
          ∫ x : Fin n → ℝ, |x j| ^ (2 * r) ∂ν_vec := by
        have hmp := (measurePreserving_fst (μ := ν_vec) (ν := ν_vec)).map_eq
        conv_rhs => rw [← hmp]
        exact (integral_map measurable_fst.aemeasurable
          (by rw [hmp]; exact (hcoord_int2r j).1.aestronglyMeasurable)).symm
      have h2_val : ∫ w : (Fin n → ℝ) × (Fin n → ℝ), |w.2 j| ^ (2 * r) ∂P2 =
          ∫ y : Fin n → ℝ, |y j| ^ (2 * r) ∂ν_vec := by
        have hmp := (measurePreserving_snd (μ := ν_vec) (ν := ν_vec)).map_eq
        conv_rhs => rw [← hmp]
        exact (integral_map measurable_snd.aemeasurable
          (by rw [hmp]; exact (hcoord_int2r j).1.aestronglyMeasurable)).symm
      rw [integral_const_mul, integral_add h1_int h2_int, h1_val, h2_val] at hle
      have hsum_le : (∫ x, |x j| ^ (2 * r) ∂ν_vec) + (∫ y, |y j| ^ (2 * r) ∂ν_vec) ≤ 2 * B₂ := by
        linarith [(hcoord_int2r j).2]
      calc ∫ w : (Fin n → ℝ) × (Fin n → ℝ), |w.1 j + w.2 j| ^ (2 * r) ∂P2
          ≤ (2 : ℝ) ^ (2 * r - 1) * (2 * B₂) :=
            hle.trans (mul_le_mul_of_nonneg_left hsum_le (Real.rpow_nonneg zero_le_two _))
        _ = ((2 : ℝ) ^ (2 * r - 1) * (2 : ℝ) ^ (1 : ℝ)) * B₂ := by rw [Real.rpow_one]; ring
        _ = (2 : ℝ) ^ (2 * r) * B₂ := by
            rw [← Real.rpow_add two_pos, show 2 * r - 1 + 1 = 2 * r from by ring]
    intro i
    have hsum_Z_Lp : MemLp (fun u => ∑ j : Fin n, Asym j i * Z_pi j u)
        (ENNReal.ofReal (2 * r)) P_pi :=
      memLp_finsetSum Finset.univ fun j _ => (hZ_Lp j).const_mul (Asym j i)
    have hsum_Z_int : Integrable (fun u => |∑ j : Fin n, Asym j i * Z_pi j u| ^ (2 * r)) P_pi := by
      have h := hsum_Z_Lp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr h2r_pos).ne'
        ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal h2r_pos.le] at h
      simpa only [Real.norm_eq_abs] using h
    have hξ_int : Integrable (fun w => |ξ i w| ^ (2 * r)) P2 := by
      have h := (he.integrable_comp
        (((hξ_cont i).abs.rpow_const fun _ => Or.inr h2r_pos.le).aestronglyMeasurable)).mp
        hsum_Z_int
      exact h
    have hξ_eq : ∫ w, |ξ i w| ^ (2 * r) ∂P2 =
        ∫ u, |∑ j : Fin n, Asym j i * Z_pi j u| ^ (2 * r) ∂P_pi := by
      conv_lhs => rw [← he.map_eq]
      exact integral_map he.measurable.aemeasurable
        (by rw [he.map_eq]; exact hξ_int.aestronglyMeasurable)
    have hlin := result_whittle_linear_b_48 h2r_ge2 hZ_indep hZ_Lp hZ_mean hZ_B
      (fun j => Asym j i)
    have hexp_r : 2 * r / 2 = r := by ring
    rw [hexp_r] at hlin
    exact ⟨hξ_int, hξ_eq.trans_le hlin⟩
  -- Step 4: Cauchy-Schwarz on `|ξ i w|^r * |w.1 i - w.2 i|^r` for each `i`
  let W_term : Fin n → ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ :=
    fun i w => (ξ i w * (w.1 i - w.2 i)) ^ 2
  have hW_pow : ∀ i w, (W_term i w) ^ (r / 2) = |ξ i w| ^ r * |w.1 i - w.2 i| ^ r := by
    intro i w
    dsimp [W_term]
    rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _),
      mul_div_cancel₀ r two_ne_zero, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  have hW_int_and_le : ∀ i : Fin n,
      Integrable (fun w => (W_term i w) ^ (r / 2)) P2 ∧
        ∫ w, (W_term i w) ^ (r / 2) ∂P2 ≤
          ((mzConst (2 * r)) ^ ((1 : ℝ) / 2) * ((4 : ℝ) ^ r * B₂)) *
            (∑ j : Fin n, (Asym j i) ^ 2) ^ (r / 2) := by
    intro i
    let U : ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ := fun w => |ξ i w| ^ r
    let V : ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ := fun w => |w.1 i - w.2 i| ^ r
    have hU_meas : AEStronglyMeasurable U P2 :=
      ((hξ_cont i).abs.rpow_const fun _ => Or.inr hr0.le).aestronglyMeasurable
    have hV_meas : AEStronglyMeasurable V P2 :=
      ((((continuous_apply i).comp continuous_fst).sub
        ((continuous_apply i).comp continuous_snd)).abs.rpow_const
        fun _ => Or.inr hr0.le).aestronglyMeasurable
    have hU2_eq : (fun w => (U w) ^ 2) = fun w => |ξ i w| ^ (2 * r) := by
      ext w; dsimp [U]
      rw [← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _), show r * 2 = 2 * r from by ring]
    have hV2_eq : (fun w => (V w) ^ 2) = fun w => |w.1 i - w.2 i| ^ (2 * r) := by
      ext w; dsimp [V]
      rw [← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _), show r * 2 = 2 * r from by ring]
    have hU2_int : Integrable (fun w => (U w) ^ 2) P2 := by rw [hU2_eq]; exact (hξ_2r i).1
    have hV2_int : Integrable (fun w => (V w) ^ 2) P2 := by rw [hV2_eq]; exact (hdiff_2r i).1
    have hU_L2 : MemLp U 2 P2 := (memLp_two_iff_integrable_sq hU_meas).mpr hU2_int
    have hV_L2 : MemLp V 2 P2 := (memLp_two_iff_integrable_sq hV_meas).mpr hV2_int
    have hUV_int : Integrable (fun w => U w * V w) P2 := hU_L2.integrable_mul hV_L2
    have hW_int_i : Integrable (fun w => (W_term i w) ^ (r / 2)) P2 :=
      hUV_int.congr (Eventually.of_forall fun w => (hW_pow i w).symm)
    refine ⟨hW_int_i, ?_⟩
    have hcs := (integral_mul_nonneg_le_sqrt_mul_sqrt hU_meas hV_meas
      (fun _ => Real.rpow_nonneg (abs_nonneg _) r)
      (fun _ => Real.rpow_nonneg (abs_nonneg _) r)
      hU2_int hV2_int).2
    have hcs_eq : ∫ w, (W_term i w) ^ (r / 2) ∂P2 = ∫ w, U w * V w ∂P2 :=
      integral_congr_ae (Eventually.of_forall fun w => hW_pow i w)
    rw [← hcs_eq, hU2_eq, hV2_eq] at hcs
    have hsqrt1 : Real.sqrt (∫ w, |ξ i w| ^ (2 * r) ∂P2) ≤
        (mzConst (2 * r)) ^ ((1 : ℝ) / 2) * ((2 : ℝ) ^ r * Real.sqrt B₂) *
          (∑ j : Fin n, (Asym j i) ^ 2) ^ (r / 2) := by
      have hle := Real.sqrt_le_sqrt (hξ_2r i).2
      have hm_nn : 0 ≤ mzConst (2 * r) := (mzConst_pos h2r_pos).le
      have h2B_nn : 0 ≤ (2 : ℝ) ^ (2 * r) * B₂ :=
        mul_nonneg (Real.rpow_nonneg zero_le_two _) hB₂_nn
      have hsum_nn : 0 ≤ ∑ j : Fin n, (Asym j i) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [Real.sqrt_mul (mul_nonneg hm_nn h2B_nn), Real.sqrt_mul hm_nn,
        Real.sqrt_mul (Real.rpow_nonneg zero_le_two _)] at hle
      have h1 : Real.sqrt (mzConst (2 * r)) = (mzConst (2 * r)) ^ ((1 : ℝ) / 2) :=
        Real.sqrt_eq_rpow _
      have h2 : Real.sqrt ((2 : ℝ) ^ (2 * r)) = (2 : ℝ) ^ r := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two]
        congr 1; ring
      have h3 : Real.sqrt ((∑ j : Fin n, (Asym j i) ^ 2) ^ r) =
          (∑ j : Fin n, (Asym j i) ^ 2) ^ (r / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hsum_nn]
        congr 1; ring
      rwa [h1, h2, h3] at hle
    have hsqrt2 : Real.sqrt (∫ w, |w.1 i - w.2 i| ^ (2 * r) ∂P2) ≤
        (2 : ℝ) ^ r * Real.sqrt B₂ := by
      have hle := Real.sqrt_le_sqrt (hdiff_2r i).2
      rw [Real.sqrt_mul (Real.rpow_nonneg zero_le_two _)] at hle
      have h2 : Real.sqrt ((2 : ℝ) ^ (2 * r)) = (2 : ℝ) ^ r := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two]
        congr 1; ring
      rwa [h2] at hle
    have hprod := mul_le_mul hsqrt1 hsqrt2 (Real.sqrt_nonneg _)
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg (mzConst_pos h2r_pos).le _)
        (mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.sqrt_nonneg _)))
        (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _))
    have h22_4 : (2 : ℝ) ^ r * (2 : ℝ) ^ r = (4 : ℝ) ^ r := by
      rw [← Real.mul_rpow zero_le_two zero_le_two]
      norm_num
    have hsimp : ((mzConst (2 * r)) ^ ((1 : ℝ) / 2) * ((2 : ℝ) ^ r * Real.sqrt B₂) *
          (∑ j : Fin n, (Asym j i) ^ 2) ^ (r / 2)) * ((2 : ℝ) ^ r * Real.sqrt B₂) =
        ((mzConst (2 * r)) ^ ((1 : ℝ) / 2) * ((4 : ℝ) ^ r * B₂)) *
          (∑ j : Fin n, (Asym j i) ^ 2) ^ (r / 2) := by
      have hsqB : Real.sqrt B₂ * Real.sqrt B₂ = B₂ := Real.mul_self_sqrt hB₂_nn
      calc ((mzConst (2 * r)) ^ ((1 : ℝ) / 2) * ((2 : ℝ) ^ r * Real.sqrt B₂) *
              (∑ j : Fin n, (Asym j i) ^ 2) ^ (r / 2)) * ((2 : ℝ) ^ r * Real.sqrt B₂)
          = (mzConst (2 * r)) ^ ((1 : ℝ) / 2) * (((2 : ℝ) ^ r * (2 : ℝ) ^ r) *
              (Real.sqrt B₂ * Real.sqrt B₂)) * (∑ j : Fin n, (Asym j i) ^ 2) ^ (r / 2) := by ring
        _ = ((mzConst (2 * r)) ^ ((1 : ℝ) / 2) * ((4 : ℝ) ^ r * B₂)) *
              (∑ j : Fin n, (Asym j i) ^ 2) ^ (r / 2) := by rw [h22_4, hsqB]
    exact hcs.trans (hprod.trans_eq hsimp)
  -- Step 5: Conditional swap randomization + Khintchine `B.45`
  let P_rad : Measure (((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ)) := P2.prod (signVec n)
  let G_rad : (((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ)) → ℝ :=
    fun q => |∑ i : Fin n, (ξ i q.1 * (q.1.1 i - q.1.2 i)) * q.2 i| ^ r
  have hGrad_cont : Continuous G_rad := by
    refine ((continuous_finsetSum Finset.univ fun i _ => ?_).abs).rpow_const
      fun _ => Or.inr hr0.le
    exact (((hξ_cont i).comp continuous_fst).mul
      ((((continuous_apply i).comp (continuous_fst.comp continuous_fst)).sub
        ((continuous_apply i).comp (continuous_snd.comp continuous_fst))))).mul
      ((continuous_apply i).comp continuous_snd)
  have hGrad_int : Integrable G_rad P_rad := by
    let D_P2 : ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ :=
      fun w => (max (n : ℝ) 1) ^ (max (r - 1) 0) *
        ∑ i : Fin n, (W_term i w) ^ (r / 2)
    have hD_int_P2 : Integrable D_P2 P2 :=
      (integrable_finsetSum Finset.univ fun i _ => (hW_int_and_le i).1).const_mul _
    have hD_int_Prad : Integrable (fun q : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) => D_P2 q.1) P_rad :=
      ((measurePreserving_fst (μ := P2) (ν := signVec n)).integrable_comp
        hD_int_P2.aestronglyMeasurable).mpr hD_int_P2
    have hpm : ∀ᵐ q ∂P_rad, ∀ i : Fin n, q.2 i = 1 ∨ q.2 i = -1 :=
      (measurePreserving_snd (μ := P2) (ν := signVec n)).quasiMeasurePreserving.tendsto_ae.eventually
        (signVec_ae_pm n)
    refine hD_int_Prad.mono' hGrad_cont.aestronglyMeasurable ?_
    filter_upwards [hpm] with q hq
    change |G_rad q| ≤ D_P2 q.1
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]
    have hsum_le : |∑ i : Fin n, (ξ i q.1 * (q.1.1 i - q.1.2 i)) * q.2 i| ≤
        ∑ i : Fin n, |ξ i q.1 * (q.1.1 i - q.1.2 i)| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rcases hq i with h1 | h1 <;> simp [h1]
    have hr_le := Real.rpow_le_rpow (abs_nonneg _) hsum_le hr0.le
    have hcsum := rpow_finset_sum_le_const_mul_sum_rpow Finset.univ
      (f := fun i : Fin n => |ξ i q.1 * (q.1.1 i - q.1.2 i)|) (fun _ _ => abs_nonneg _) hr0
    simp only [Finset.card_univ, Fintype.card_fin] at hcsum
    have hterm_eq : ∀ i : Fin n,
        |ξ i q.1 * (q.1.1 i - q.1.2 i)| ^ r = (W_term i q.1) ^ (r / 2) := fun i => by
      rw [hW_pow i, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    simp_rw [hterm_eq] at hcsum
    exact hr_le.trans hcsum
  have hflip_eq : ∫ w, |Q w.1 - Q w.2| ^ r ∂P2 = ∫ q, G_rad q ∂P_rad := by
    have hper_c : ∀ {c : Fin n → ℝ}, (∀ i, c i = 1 ∨ c i = -1) →
        ∫ w, G_rad (w, c) ∂P2 = ∫ w, |Q w.1 - Q w.2| ^ r ∂P2 := by
      intro c hc
      let σ : Fin n → Bool := fun i => decide (c i = 1)
      let F : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ) :=
        fun w => (fun k => if σ k then w.1 k else w.2 k,
                  fun k => if σ k then w.2 k else w.1 k)
      have hmpF : MeasurePreserving F P2 P2 := measurePreserving_condSwap ν σ
      have hξ_inv : ∀ i w, ξ i (F w) = ξ i w := by
        intro i w
        dsimp [ξ, F]
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        split_ifs <;> ring
      have hdiff_flip : ∀ i w, (F w).1 i - (F w).2 i = (w.1 i - w.2 i) * c i := by
        intro i w
        rcases hc i with hi | hi
        · have hσt : σ i = true := by simp [σ, hi]
          dsimp only [F]
          rw [hσt, hi]
          simp
        · have hσf : σ i = false := by simp [σ, hi]; norm_num
          dsimp only [F]
          rw [hσf, hi]
          simp
      have hpt_F : ∀ w, |Q (F w).1 - Q (F w).2| ^ r = G_rad (w, c) := by
        intro w
        rw [hQ_diff_eq (F w).1 (F w).2]
        dsimp [G_rad]
        have hsum_F : (∑ i : Fin n, ξ i (F w) * ((F w).1 i - (F w).2 i)) =
            ∑ i : Fin n, ξ i w * (w.1 i - w.2 i) * c i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hξ_inv i w, hdiff_flip i w, mul_assoc]
        rw [hsum_F]
      have hmap : ∫ w, |Q w.1 - Q w.2| ^ r ∂P2 = ∫ w, |Q (F w).1 - Q (F w).2| ^ r ∂P2 := by
        conv_lhs => rw [← hmpF.map_eq]
        exact integral_map hmpF.measurable.aemeasurable
          (by rw [hmpF.map_eq]; exact hQdiff_int_P2.aestronglyMeasurable)
      rw [hmap]
      exact integral_congr_ae (Eventually.of_forall fun w => (hpt_F w).symm)
    have hae_c : (fun c : Fin n → ℝ => ∫ w, G_rad (w, c) ∂P2) =ᵐ[signVec n]
        (fun _ => ∫ w, |Q w.1 - Q w.2| ^ r ∂P2) := by
      filter_upwards [signVec_ae_pm n] with c hc
      exact hper_c hc
    rw [integral_prod_symm _ hGrad_int, integral_congr_ae hae_c, integral_const,
      probReal_univ, smul_eq_mul, one_mul]
  -- Apply `B.45` fiberwise for fixed `w` and Minkowski `integral_sum_nonneg_rpow_le` (`p = r / 2 ≥ 1`)
  have hmink := integral_sum_nonneg_rpow_le hp1
    (fun i => (((hξ_cont i).mul
      (((continuous_apply i).comp continuous_fst).sub
        ((continuous_apply i).comp continuous_snd))).pow 2).aestronglyMeasurable)
    (fun i w => sq_nonneg _)
    (fun i => (hW_int_and_le i).1)
  have hkhin_P2 : ∫ q, G_rad q ∂P_rad ≤
      khintchineConst r * ∫ w, (∑ i : Fin n, W_term i w) ^ (r / 2) ∂P2 := by
    rw [integral_prod _ hGrad_int, ← integral_const_mul]
    refine integral_mono hGrad_int.integral_prod_left
      (hmink.1.const_mul (khintchineConst r)) fun w => ?_
    exact (result_khintchine_s_inequality_b hr0 (iIndepFun_eval_signVec n)
      (fun i => ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval_signVec n i).map_eq⟩)
      (fun i => ξ i w * (w.1 i - w.2 i))).1
  -- Step 6: Assemble constants via Minkowski + trace inequality
  let C_fac : ℝ := (mzConst (2 * r)) ^ ((1 : ℝ) / 2) * ((4 : ℝ) ^ r * B₂)
  have hCfac_nn : 0 ≤ C_fac := by
    dsimp [C_fac]
    exact mul_nonneg (Real.rpow_nonneg (mzConst_pos h2r_pos).le _)
      (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hB₂_nn)
  have hterm_pow : ∀ i : Fin n,
      (∫ w, (W_term i w) ^ (r / 2) ∂P2) ^ (1 / (r / 2)) ≤
        C_fac ^ (2 / r) * ∑ j : Fin n, (Asym j i) ^ 2 := by
    intro i
    have h1r2 : 1 / (r / 2) = 2 / r := by field_simp [hr0.ne']
    rw [h1r2]
    have hle := Real.rpow_le_rpow
      (integral_nonneg fun w => Real.rpow_nonneg (sq_nonneg _) _)
      (hW_int_and_le i).2 (by positivity : 0 ≤ 2 / r)
    have hsum_nn : 0 ≤ ∑ j : Fin n, (Asym j i) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Real.mul_rpow hCfac_nn (Real.rpow_nonneg hsum_nn _),
      ← Real.rpow_mul hsum_nn, show r / 2 * (2 / r) = 1 from by field_simp [hr0.ne'],
      Real.rpow_one] at hle
    exact hle
  have htr_Asym_eq : Matrix.trace (Asymᵀ * Asym) = ∑ i : Fin n, ∑ j : Fin n, (Asym j i) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (sq (Asym j i)).symm
  have hW_sum_bound : ∫ w, (∑ i : Fin n, W_term i w) ^ (r / 2) ∂P2 ≤
      C_fac * (Matrix.trace (Asymᵀ * Asym)) ^ (r / 2) := by
    have hsum1 : (∑ i : Fin n, (∫ w, (W_term i w) ^ (r / 2) ∂P2) ^ (1 / (r / 2))) ≤
        C_fac ^ (2 / r) * Matrix.trace (Asymᵀ * Asym) := by
      rw [htr_Asym_eq, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => hterm_pow i
    have hsum_nn : 0 ≤ ∑ i : Fin n, (∫ w, (W_term i w) ^ (r / 2) ∂P2) ^ (1 / (r / 2)) :=
      Finset.sum_nonneg fun i _ =>
        Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (sq_nonneg _) _) _
    have hp_le := Real.rpow_le_rpow hsum_nn hsum1 (by positivity : 0 ≤ r / 2)
    rw [Real.mul_rpow (Real.rpow_nonneg hCfac_nn _) htr_Asym_nn,
      ← Real.rpow_mul hCfac_nn, show 2 / r * (r / 2) = 1 from by field_simp [hr0.ne'],
      Real.rpow_one] at hp_le
    exact hmink.2.trans hp_le
  have htr_rpow_le : (Matrix.trace (Asymᵀ * Asym)) ^ (r / 2) ≤
      (Matrix.trace (Aᵀ * A)) ^ (r / 2) :=
    Real.rpow_le_rpow htr_Asym_nn htr_Asym_le (by positivity)
  calc ∫ x, |Q x - μQ| ^ r ∂ν_vec
      ≤ ∫ w, |Q w.1 - Q w.2| ^ r ∂P2 := hjensen_sym
    _ = ∫ q, G_rad q ∂P_rad := hflip_eq
    _ ≤ khintchineConst r * ∫ w, (∑ i : Fin n, W_term i w) ^ (r / 2) ∂P2 := hkhin_P2
    _ ≤ khintchineConst r * (C_fac * (Matrix.trace (Asymᵀ * Asym)) ^ (r / 2)) :=
        mul_le_mul_of_nonneg_left hW_sum_bound (khintchineConst_pos hr0).le
    _ ≤ khintchineConst r * (C_fac * (Matrix.trace (Aᵀ * A)) ^ (r / 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htr_rpow_le hCfac_nn)
          (khintchineConst_pos hr0).le
    _ = (4 : ℝ) ^ r * khintchineConst r * (mzConst (2 * r)) ^ ((1 : ℝ) / 2) * B₂ *
          (Matrix.trace (Aᵀ * A)) ^ (r / 2) := by
        dsimp [C_fac]; ring

/-- ECON Result (Whittle's Inequalities B.48).
Whittle's linear `(B.48)` and quadratic `(B.49)` inequalities for mutually independent mean-zero
real random variables and `r ≥ 2`. -/
theorem result_whittle_s_inequalities_b
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {X : Fin n → Ω → ℝ} {r : ℝ} (hr : 2 ≤ r)
    (hindep : iIndepFun X μ)
    (hmean : ∀ i, μ[X i] = 0) :
    (∀ {B₁ : ℝ}, (∀ i, MemLp (X i) (ENNReal.ofReal r) μ) →
      (∀ i, ∫ ω, |X i ω| ^ r ∂μ ≤ B₁) →
      ∀ a : Fin n → ℝ,
        ∫ ω, |∑ i : Fin n, a i * X i ω| ^ r ∂μ ≤
          mzConst r * B₁ * (∑ i : Fin n, (a i) ^ 2) ^ (r / 2)) ∧
    (∀ {B₂ : ℝ}, (∀ i, MemLp (X i) (ENNReal.ofReal (2 * r)) μ) →
      (∀ i, ∫ ω, |X i ω| ^ (2 * r) ∂μ ≤ B₂) →
      ∀ A : Matrix (Fin n) (Fin n) ℝ,
        ∫ ω, |((fun i => X i ω) ⬝ᵥ A *ᵥ (fun i => X i ω)) -
            ∫ ω', ((fun i => X i ω') ⬝ᵥ A *ᵥ (fun i => X i ω')) ∂μ| ^ r ∂μ ≤
          (4 : ℝ) ^ r * khintchineConst r * (mzConst (2 * r)) ^ ((1 : ℝ) / 2) * B₂ *
            (Matrix.trace (Aᵀ * A)) ^ (r / 2)) :=
  ⟨fun hLp1 hB1 a => result_whittle_linear_b_48 hr hindep hLp1 hmean hB1 a,
   fun hLp2 hB2 A => result_whittle_quadratic_b_49 hr hindep hLp2 hmean hB2 A⟩

/-! ### B.50: Rosenthal's Inequality -/

/-- ECON Result (Rosenthal's Inequality B.50).
Rosenthal's inequality `(B.50)` with explicit constant `rosenthalConst r` (`1` for `0 < r ≤ 2`
and `2^{r(r-2)/8} * mzConst r` for `r > 2`). -/
theorem result_rosenthal_s_inequality_b
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {X : Fin n → Ω → ℝ} {r : ℝ} (hr : 0 < r)
    (hindep : iIndepFun X μ)
    (hLp : ∀ i, MemLp (X i) (ENNReal.ofReal (max r 2)) μ)
    (hmean : ∀ i, μ[X i] = 0) :
    ∫ ω, |∑ i : Fin n, X i ω| ^ r ∂μ ≤
      rosenthalConst r *
        ((∑ i : Fin n, ∫ ω, (X i ω) ^ 2 ∂μ) ^ (r / 2) +
          ∑ i : Fin n, ∫ ω, |X i ω| ^ r ∂μ) := by
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  have hLp2 : ∀ i, MemLp (X i) 2 μ := fun i =>
    (hLp i).mono_exponent (by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 from by norm_num]
      exact ENNReal.ofReal_le_ofReal (le_max_right r 2))
  have hLpr : ∀ i, MemLp (X i) (ENNReal.ofReal r) μ := fun i =>
    (hLp i).mono_exponent (ENNReal.ofReal_le_ofReal (le_max_left r 2))
  set μ₂ : ℝ := ∑ i : Fin n, ∫ ω, (X i ω) ^ 2 ∂μ
  have hμ₂_nn : 0 ≤ μ₂ := Finset.sum_nonneg fun i _ => integral_nonneg fun ω => sq_nonneg _
  have hμr_nn : 0 ≤ ∑ i : Fin n, ∫ ω, |X i ω| ^ r ∂μ :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) r
  by_cases hr2 : r ≤ 2
  · -- Regime `0 < r ≤ 2`: `rosenthalConst r = 1` via Lyapunov + Bienaymé variance additivity
    have hrc : rosenthalConst r = 1 := by
      dsimp [rosenthalConst]
      exact ite_eq_left_iff.mpr fun h => absurd hr2 h
    rw [hrc, one_mul]
    let S : Ω → ℝ := fun ω => ∑ i : Fin n, X i ω
    have hS_L2 : MemLp S 2 μ := memLp_finsetSum Finset.univ fun i _ => hLp2 i
    have hS_Lr : MemLp S (ENNReal.ofReal r) μ :=
      hS_L2.mono_exponent (by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 from by norm_num]
        exact ENNReal.ofReal_le_ofReal hr2)
    have hSr_int : Integrable (fun ω => |S ω| ^ r) μ := by
      have h := hS_Lr.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal hr.le] at h
      simpa only [Real.norm_eq_abs] using h
    have hS_mean : ∫ ω, S ω ∂μ = 0 := by
      dsimp [S]
      rw [integral_finsetSum Finset.univ fun i _ => (hLp2 i).integrable one_le_two]
      exact Finset.sum_eq_zero fun i _ => hmean i
    have hS2_eq : ∫ ω, (S ω) ^ 2 ∂μ = μ₂ := by
      have hvar_S : Var[S; μ] = ∫ ω, (S ω) ^ 2 ∂μ := by
        rw [variance_eq_integral hS_L2.aestronglyMeasurable.aemeasurable, hS_mean]
        simp
      have hcongr_var : Var[S; μ] = Var[∑ i : Fin n, X i; μ] :=
        variance_congr (Eventually.of_forall fun ω => (Finset.sum_apply ω Finset.univ X).symm)
      rw [← hvar_S, hcongr_var,
        IndepFun.variance_sum (fun i _ => hLp2 i) (fun i _ j _ hij => hindep.indepFun hij)]
      dsimp [μ₂]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [variance_eq_integral (hLp2 i).aestronglyMeasurable.aemeasurable, hmean i]
      simp
    have hp_ge1 : 1 ≤ 2 / r := (one_le_div hr).mpr hr2
    have hj := ConvexOn.map_integral_le (convexOn_rpow hp_ge1)
      (continuousOn_id.rpow_const fun _ _ => Or.inr (by positivity)) isClosed_Ici
      (Eventually.of_forall fun ω => Real.rpow_nonneg (abs_nonneg (S ω)) r) hSr_int
      (by
        refine hS_L2.integrable_sq.congr (Eventually.of_forall fun ω => ?_)
        dsimp
        rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hr.ne', Real.rpow_two, sq_abs])
    have hrhs_eq : (∫ ω, (|S ω| ^ r) ^ (2 / r) ∂μ) = μ₂ := by
      rw [← hS2_eq]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      dsimp
      rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hr.ne', Real.rpow_two, sq_abs]
    rw [hrhs_eq] at hj
    have hInt_nn : 0 ≤ ∫ ω, |S ω| ^ r ∂μ :=
      integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) r
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hInt_nn _) hj (by positivity : 0 ≤ r / 2)
    have hexp1 : 2 / r * (r / 2) = 1 := by field_simp [hr.ne']
    rw [← Real.rpow_mul hInt_nn, hexp1, Real.rpow_one] at hpow
    dsimp [S] at hpow
    linarith
  · -- Regime `r > 2`: Marcinkiewicz-Zygmund `(B.79)` + recursive quadratic moment bound `(B.82)`
    have hr_gt2 : 2 < r := not_le.mp hr2
    have hrc : rosenthalConst r = (2 : ℝ) ^ (r * (r - 2) / 8) * mzConst r := by
      dsimp [rosenthalConst]
      exact ite_eq_right_iff.mpr fun h => absurd h hr2
    rw [hrc]
    have hmz := result_marcinkiewicz_zygmund_inequality_b (by linarith) hindep hLpr hmean
    -- Pass to measurable versions `Y_i`
    let Y : Fin n → Ω → ℝ := fun i => (hLpr i).aestronglyMeasurable.mk (X i)
    have hXY : ∀ i, X i =ᵐ[μ] Y i := fun i => (hLpr i).aestronglyMeasurable.ae_eq_mk
    have hY_meas : ∀ i, Measurable (Y i) :=
      fun i => (hLpr i).aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hY_indep : iIndepFun Y μ := hindep.congr hXY
    have hY_sq_indep : iIndepFun (fun i ω => (Y i ω) ^ 2) μ :=
      hY_indep.comp (fun _ x => x ^ 2) (fun _ => measurable_id.pow_const 2)
    have hY_Lpr : ∀ i, MemLp (Y i) (ENNReal.ofReal r) μ := fun i => by
      rw [MemLp, ← eLpNorm_congr_ae (hXY i)]
      exact hLpr i
    have hY_int_pow : ∀ i : Fin n, ∀ {q : ℝ}, 0 < q → q ≤ r →
        Integrable (fun ω => |Y i ω| ^ q) μ := by
      intro i q hq0 hqr
      have hLq : MemLp (Y i) (ENNReal.ofReal q) μ :=
        (hY_Lpr i).mono_exponent (ENNReal.ofReal_le_ofReal hqr)
      have h := hLq.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal hq0.le] at h
      simpa only [Real.norm_eq_abs] using h
    have hsum_sq_int : ∀ (T : Finset (Fin n)) {p : ℝ}, 0 < p → p ≤ r / 2 →
        Integrable (fun ω => (∑ j ∈ T, (Y j ω) ^ 2) ^ p) μ := by
      intro T p hp0 hpr
      let C_T : ℝ := (max (T.card : ℝ) 1) ^ (max (p - 1) 0)
      have hdom : Integrable (fun ω => C_T * ∑ j ∈ T, |Y j ω| ^ (2 * p)) μ :=
        (integrable_finsetSum T fun j _ =>
          hY_int_pow j (by linarith) (by linarith)).const_mul C_T
      have hmeas_T : Measurable (fun ω => (∑ j ∈ T, (Y j ω) ^ 2) ^ p) :=
        (Finset.measurable_sum T fun j _ => (hY_meas j).pow_const 2).pow_const p
      refine hdom.mono' hmeas_T.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) p)]
      have hc := rpow_finset_sum_le_const_mul_sum_rpow T
        (f := fun j : Fin n => (Y j ω) ^ 2) (fun _ _ => sq_nonneg _) hp0
      have hsq_p : ∀ j : Fin n, ((Y j ω) ^ 2) ^ p = |Y j ω| ^ (2 * p) := fun j => by
        rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _)]
      simp_rw [hsq_p] at hc
      exact hc
    let W_tot : Ω → ℝ := fun ω => ∑ i : Fin n, (Y i ω) ^ 2
    let μY₂ : ℝ := ∑ i : Fin n, ∫ ω, (Y i ω) ^ 2 ∂μ
    have hμY₂_eq : μY₂ = μ₂ := by
      dsimp [μY₂, μ₂]
      refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
      filter_upwards [hXY i] with ω hω; rw [hω]
    have hμY₂_nn : 0 ≤ μY₂ := hμY₂_eq.symm ▸ hμ₂_nn
    have hW_int1 : Integrable W_tot μ := by
      simpa only [Real.rpow_one] using hsum_sq_int Finset.univ one_pos (by linarith)
    have hW_mean : ∫ ω, W_tot ω ∂μ = μY₂ := by
      dsimp [W_tot, μY₂]
      exact integral_finsetSum Finset.univ fun i _ => by
        simpa only [Real.rpow_two, sq_abs] using hY_int_pow i two_pos hr_gt2.le
    -- One-step `(B.80)` inequality for any `2 < s ≤ r`
    have hstep_B80 : ∀ {s : ℝ}, 2 < s → s ≤ r →
        ∫ ω, (W_tot ω) ^ (s / 2) ∂μ ≤
          (2 : ℝ) ^ (max (s / 2 - 2) 0) *
            ((∑ i : Fin n, ∫ ω, |Y i ω| ^ s ∂μ) +
              μY₂ * ∫ ω, (W_tot ω) ^ (s / 2 - 1) ∂μ) := by
      intro s hs_gt2 hsr
      set p : ℝ := s / 2 - 1
      have hp0 : 0 < p := by dsimp [p]; linarith
      have hp_le : p ≤ r / 2 := by dsimp [p]; linarith
      have hs0 : 0 < s := by linarith
      set Cp : ℝ := (2 : ℝ) ^ (max (p - 1) 0)
      have hCp_nn : 0 ≤ Cp := Real.rpow_nonneg zero_le_two _
      have hadd_p : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (a + b) ^ p ≤ Cp * (a ^ p + b ^ p) := by
        intro a b ha hb
        rcases le_or_gt p 1 with hp1 | hp1
        · have hexp0 : max (p - 1) 0 = 0 := max_eq_right (by linarith)
          dsimp [Cp]; rw [hexp0, Real.rpow_zero, one_mul]
          exact Real.rpow_add_le_add_rpow ha hb hp0.le hp1
        · have hexp1 : max (p - 1) 0 = p - 1 := max_eq_left (by linarith)
          dsimp [Cp]; rw [hexp1]
          have hj : ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) ^ p ≤
              (1 / 2 : ℝ) • a ^ p + (1 / 2 : ℝ) • b ^ p :=
            (convexOn_rpow hp1.le).2 (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb)
              (by norm_num) (by norm_num) (by norm_num)
          simp only [smul_eq_mul, ← mul_add] at hj
          rw [Real.mul_rpow (by norm_num) (add_nonneg ha hb), one_div,
            Real.inv_rpow zero_le_two] at hj
          have hmul := mul_le_mul_of_nonneg_left hj (Real.rpow_nonneg zero_le_two p)
          rw [← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos two_pos p).ne', one_mul,
            ← mul_assoc] at hmul
          have h2p : (2 : ℝ) ^ p * (2 : ℝ)⁻¹ = (2 : ℝ) ^ (p - 1) := by
            rw [← Real.rpow_neg_one, ← Real.rpow_add two_pos, sub_eq_add_neg]
          rwa [h2p] at hmul
      -- Decompose `(W_tot ω)^(s / 2) = ∑_i (Y i ω)^2 * (W_tot ω)^p`
      have hdecomp : ∀ ω, (W_tot ω) ^ (s / 2) = ∑ i : Fin n, (Y i ω) ^ 2 * (W_tot ω) ^ p := by
        intro ω
        rw [← Finset.sum_mul]
        change (W_tot ω) ^ (s / 2) = W_tot ω * (W_tot ω) ^ p
        have hW_nn : 0 ≤ W_tot ω := Finset.sum_nonneg fun _ _ => sq_nonneg _
        rcases eq_or_lt_of_le hW_nn with hw0 | hw_pos
        · rw [← hw0, Real.zero_rpow (by positivity : s / 2 ≠ 0), zero_mul]
        · calc (W_tot ω) ^ (s / 2)
              = (W_tot ω) ^ ((1 : ℝ) + p) := by congr 1; dsimp [p]; ring
            _ = (W_tot ω) ^ (1 : ℝ) * (W_tot ω) ^ p := Real.rpow_add hw_pos 1 p
            _ = W_tot ω * (W_tot ω) ^ p := by rw [Real.rpow_one]
      let R_i : Fin n → Finset (Fin n) := fun i => Finset.univ.erase i
      have hpt_W : ∀ ω, (W_tot ω) ^ (s / 2) ≤
          Cp * (∑ i : Fin n, (|Y i ω| ^ s + (Y i ω) ^ 2 * (∑ j ∈ R_i i, (Y j ω) ^ 2) ^ p)) := by
        intro ω
        rw [hdecomp ω, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have hsplit_W : W_tot ω = (Y i ω) ^ 2 + ∑ j ∈ R_i i, (Y j ω) ^ 2 :=
          (Finset.add_sum_erase Finset.univ (fun j => (Y j ω) ^ 2) (Finset.mem_univ i)).symm
        rw [hsplit_W]
        have h1 := hadd_p ((Y i ω) ^ 2) (∑ j ∈ R_i i, (Y j ω) ^ 2)
          (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        have hmul := mul_le_mul_of_nonneg_left h1 (sq_nonneg (Y i ω))
        have hy_s : (Y i ω) ^ 2 * ((Y i ω) ^ 2) ^ p = |Y i ω| ^ s := by
          rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _)]
          rcases eq_or_lt_of_le (abs_nonneg (Y i ω)) with hy0 | hy_pos
          · rw [← hy0, Real.zero_rpow two_ne_zero, zero_mul, Real.zero_rpow hs0.ne']
          · rw [← Real.rpow_add hy_pos]
            congr 1; dsimp [p]; ring
        calc (Y i ω) ^ 2 * ((Y i ω) ^ 2 + ∑ j ∈ R_i i, (Y j ω) ^ 2) ^ p
            ≤ (Y i ω) ^ 2 * (Cp * (((Y i ω) ^ 2) ^ p + (∑ j ∈ R_i i, (Y j ω) ^ 2) ^ p)) := hmul
          _ = Cp * ((Y i ω) ^ 2 * ((Y i ω) ^ 2) ^ p +
                (Y i ω) ^ 2 * (∑ j ∈ R_i i, (Y j ω) ^ 2) ^ p) := by ring
          _ = Cp * (|Y i ω| ^ s + (Y i ω) ^ 2 * (∑ j ∈ R_i i, (Y j ω) ^ 2) ^ p) := by rw [hy_s]
      -- Independence of `(Y i ω)^2` and `(∑_{j ∈ R_i i} (Y j ω)^2)^p`
      have hcross_i : ∀ i : Fin n,
          Integrable (fun ω => (Y i ω) ^ 2 * (∑ j ∈ R_i i, (Y j ω) ^ 2) ^ p) μ ∧
            ∫ ω, (Y i ω) ^ 2 * (∑ j ∈ R_i i, (Y j ω) ^ 2) ^ p ∂μ ≤
              (∫ ω, (Y i ω) ^ 2 ∂μ) * ∫ ω, (W_tot ω) ^ p ∂μ := by
        intro i
        have hind0 := hY_sq_indep.indepFun_finsetSum_of_notMem
          (fun j => (hY_meas j).pow_const 2) (Finset.notMem_erase i Finset.univ)
        have hind_p : IndepFun (fun ω => (Y i ω) ^ 2)
            (fun ω => (∑ j ∈ R_i i, (Y j ω) ^ 2) ^ p) μ := by
          have h := hind0.symm.comp measurable_id (measurable_id.pow_const p)
          have hfn : ((fun x : ℝ => id x ^ p) ∘ ∑ j ∈ Finset.univ.erase i, fun ω => (Y j ω) ^ 2) =
              fun ω => (∑ j ∈ R_i i, (Y j ω) ^ 2) ^ p := by
            ext ω; simp [Finset.sum_apply, R_i]
          rwa [Function.id_comp, hfn] at h
        have hint_Yi2 : Integrable (fun ω => (Y i ω) ^ 2) μ := by
          simpa only [Real.rpow_two, sq_abs] using hY_int_pow i two_pos hr_gt2.le
        have hint_Ri : Integrable (fun ω => (∑ j ∈ R_i i, (Y j ω) ^ 2) ^ p) μ :=
          hsum_sq_int (R_i i) hp0 hp_le
        have hint_prod : Integrable (fun ω => (Y i ω) ^ 2 * (∑ j ∈ R_i i, (Y j ω) ^ 2) ^ p) μ :=
          hind_p.integrable_mul hint_Yi2 hint_Ri
        refine ⟨hint_prod, ?_⟩
        rw [hind_p.integral_fun_mul_eq_mul_integral hint_Yi2.aestronglyMeasurable
          hint_Ri.aestronglyMeasurable]
        refine mul_le_mul_of_nonneg_left ?_ (integral_nonneg fun _ => sq_nonneg _)
        refine integral_mono hint_Ri (hsum_sq_int Finset.univ hp0 hp_le) fun ω => ?_
        refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_ hp0.le
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ => sq_nonneg _
      have hint_term : ∀ i : Fin n,
          Integrable (fun ω => |Y i ω| ^ s + (Y i ω) ^ 2 * (∑ j ∈ R_i i, (Y j ω) ^ 2) ^ p) μ :=
        fun i => (hY_int_pow i hs0 hsr).add (hcross_i i).1
      have hrhs_int : Integrable
          (fun ω => Cp * ∑ i : Fin n,
            (|Y i ω| ^ s + (Y i ω) ^ 2 * (∑ j ∈ R_i i, (Y j ω) ^ 2) ^ p)) μ :=
        (integrable_finsetSum Finset.univ fun i _ => hint_term i).const_mul Cp
      have hle := integral_mono (hsum_sq_int Finset.univ (by linarith) (by linarith)) hrhs_int hpt_W
      rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ => hint_term i] at hle
      have hsum_split :
          (∑ i : Fin n, ∫ ω, (|Y i ω| ^ s + (Y i ω) ^ 2 * (∑ j ∈ R_i i, (Y j ω) ^ 2) ^ p) ∂μ) ≤
            (∑ i : Fin n, ∫ ω, |Y i ω| ^ s ∂μ) + μY₂ * ∫ ω, (W_tot ω) ^ p ∂μ := by
        calc (∑ i : Fin n, ∫ ω, (|Y i ω| ^ s + (Y i ω) ^ 2 * (∑ j ∈ R_i i, (Y j ω) ^ 2) ^ p) ∂μ)
            = (∑ i : Fin n, ∫ ω, |Y i ω| ^ s ∂μ) +
                ∑ i : Fin n, ∫ ω, (Y i ω) ^ 2 * (∑ j ∈ R_i i, (Y j ω) ^ 2) ^ p ∂μ := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun i _ => integral_add (hY_int_pow i hs0 hsr) (hcross_i i).1
          _ ≤ (∑ i : Fin n, ∫ ω, |Y i ω| ^ s ∂μ) +
                ∑ i : Fin n, (∫ ω, (Y i ω) ^ 2 ∂μ) * ∫ ω, (W_tot ω) ^ p ∂μ :=
              add_le_add_right (Finset.sum_le_sum fun i _ => (hcross_i i).2) _
          _ = (∑ i : Fin n, ∫ ω, |Y i ω| ^ s ∂μ) + μY₂ * ∫ ω, (W_tot ω) ^ p ∂μ := by
              rw [← Finset.sum_mul]
      have hexp_Cp : max (p - 1) 0 = max (s / 2 - 2) 0 := by dsimp [p]; ring_nf
      calc ∫ ω, (W_tot ω) ^ (s / 2) ∂μ
          ≤ Cp * ((∑ i : Fin n, ∫ ω, |Y i ω| ^ s ∂μ) + μY₂ * ∫ ω, (W_tot ω) ^ p ∂μ) :=
            hle.trans (mul_le_mul_of_nonneg_left hsum_split hCp_nn)
        _ = (2 : ℝ) ^ (max (s / 2 - 2) 0) *
              ((∑ i : Fin n, ∫ ω, |Y i ω| ^ s ∂μ) + μY₂ * ∫ ω, (W_tot ω) ^ (s / 2 - 1) ∂μ) := by
            dsimp [Cp]; rw [hexp_Cp]
    -- Base case `2 ≤ s ≤ 4`: `(B.81)` holds with constant `1 ≤ 2^{s(s-2)/8}`
    have hbase_le4 : ∀ {s : ℝ}, 2 ≤ s → s ≤ 4 → s ≤ r →
        ∫ ω, (W_tot ω) ^ (s / 2) ∂μ ≤
          (2 : ℝ) ^ (s * (s - 2) / 8) *
            (μY₂ ^ (s / 2) + ∑ i : Fin n, ∫ ω, |Y i ω| ^ s ∂μ) := by
      intro s hs2 hs4 hsr
      have hc_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (s * (s - 2) / 8) :=
        Real.one_le_rpow one_le_two (by nlinarith)
      rcases eq_or_lt_of_le hs2 with rfl | hs_gt2
      · simp only [show (2 : ℝ) / 2 = 1 from by norm_num, Real.rpow_one, hW_mean]
        have hnn2 : 0 ≤ ∑ i : Fin n, ∫ ω, |Y i ω| ^ (2 : ℝ) ∂μ :=
          Finset.sum_nonneg fun i _ => integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
        nlinarith
      · have h80 := hstep_B80 hs_gt2 hsr
        have hmax0 : max (s / 2 - 2) 0 = 0 := max_eq_right (by linarith)
        rw [hmax0, Real.rpow_zero, one_mul] at h80
        set p : ℝ := s / 2 - 1
        have hp0 : 0 < p := by dsimp [p]; linarith
        have hp1 : p ≤ 1 := by dsimp [p]; linarith
        -- Concave power bound `∫ (W_tot)^p ≤ (∫ W_tot)^p = μY₂^p` via convex Jensen on `u ↦ u^(1/p)`
        have hWp_le : ∫ ω, (W_tot ω) ^ p ∂μ ≤ μY₂ ^ p := by
          have h1p_ge1 : 1 ≤ 1 / p := (one_le_div hp0).mpr hp1
          have hWp_int := hsum_sq_int Finset.univ hp0 (by dsimp [p]; linarith)
          have hj := ConvexOn.map_integral_le (convexOn_rpow h1p_ge1)
            (continuousOn_id.rpow_const fun _ _ => Or.inr (by positivity)) isClosed_Ici
            (Eventually.of_forall fun ω =>
              Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) p)
            hWp_int
            (by
              refine hW_int1.congr (Eventually.of_forall fun ω => ?_)
              dsimp
              rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _),
                mul_one_div_cancel hp0.ne', Real.rpow_one])
          have hrhs_eq : (∫ ω, ((W_tot ω) ^ p) ^ (1 / p) ∂μ) = μY₂ := by
            rw [← hW_mean]
            refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
            dsimp
            rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _),
              mul_one_div_cancel hp0.ne', Real.rpow_one]
          rw [hrhs_eq] at hj
          have hInt_nn : 0 ≤ ∫ ω, (W_tot ω) ^ p ∂μ :=
            integral_nonneg fun ω =>
              Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) p
          have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hInt_nn _) hj hp0.le
          rwa [← Real.rpow_mul hInt_nn, one_div_mul_cancel hp0.ne', Real.rpow_one] at hpow
        have hμ_prod : μY₂ * ∫ ω, (W_tot ω) ^ p ∂μ ≤ μY₂ ^ (s / 2) := by
          rcases eq_or_lt_of_le hμY₂_nn with h0 | hpos
          · rw [← h0, zero_mul, Real.zero_rpow (by positivity : s / 2 ≠ 0)]
          · calc μY₂ * ∫ ω, (W_tot ω) ^ p ∂μ
                ≤ μY₂ * μY₂ ^ p := mul_le_mul_of_nonneg_left hWp_le hpos.le
              _ = μY₂ ^ (s / 2) := by
                  nth_rw 1 [← Real.rpow_one μY₂]
                  rw [← Real.rpow_add hpos]
                  congr 1; dsimp [p]; ring
        have hsum_1 : ∫ ω, (W_tot ω) ^ (s / 2) ∂μ ≤
            μY₂ ^ (s / 2) + ∑ i : Fin n, ∫ ω, |Y i ω| ^ s ∂μ := by linarith
        have hsum_nn : 0 ≤ μY₂ ^ (s / 2) + ∑ i : Fin n, ∫ ω, |Y i ω| ^ s ∂μ :=
          add_nonneg (Real.rpow_nonneg hμY₂_nn _)
            (Finset.sum_nonneg fun i _ => integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)
        calc ∫ ω, (W_tot ω) ^ (s / 2) ∂μ
            ≤ 1 * (μY₂ ^ (s / 2) + ∑ i : Fin n, ∫ ω, |Y i ω| ^ s ∂μ) := by linarith
          _ ≤ (2 : ℝ) ^ (s * (s - 2) / 8) *
                (μY₂ ^ (s / 2) + ∑ i : Fin n, ∫ ω, |Y i ω| ^ s ∂μ) :=
              mul_le_mul_of_nonneg_right hc_ge1 hsum_nn
    -- Recursive `(B.82)` by induction on `k ≥ ⌈(s - 2) / 2⌉₊`
    have hrec : ∀ k : ℕ, ∀ s : ℝ, 2 ≤ s → s ≤ r → ⌈(s - 2) / 2⌉₊ ≤ k →
        ∫ ω, (W_tot ω) ^ (s / 2) ∂μ ≤
          (2 : ℝ) ^ (s * (s - 2) / 8) *
            (μY₂ ^ (s / 2) + ∑ i : Fin n, ∫ ω, |Y i ω| ^ s ∂μ) := by
      intro k
      induction k with
      | zero =>
        intro s hs2 hsr hceil
        have hs4 : s ≤ 4 := by
          have h0 : ⌈(s - 2) / 2⌉₊ = 0 := Nat.le_zero.mp hceil
          have hle0 : (s - 2) / 2 ≤ 0 := Nat.ceil_eq_zero.mp h0
          linarith
        exact hbase_le4 hs2 hs4 hsr
      | succ k ih =>
        intro s hs2 hsr hceil
        rcases le_or_gt s 4 with hs4 | hs_gt4
        · exact hbase_le4 hs2 hs4 hsr
        · -- Step `s > 4`: reduce to `s' = s - 2` via `(B.80)` + pointwise Young inequality
          have h80 := hstep_B80 (by linarith) hsr
          have hmax_pos : max (s / 2 - 2) 0 = s / 2 - 2 := max_eq_left (by linarith)
          rw [hmax_pos] at h80
          set s' : ℝ := s - 2
          have hs'2 : 2 ≤ s' := by dsimp [s']; linarith
          have hs'r : s' ≤ r := by dsimp [s']; linarith
          have hceil' : ⌈(s' - 2) / 2⌉₊ ≤ k := by
            have hle_k1 : (s - 2) / 2 ≤ ((k + 1 : ℕ) : ℝ) := Nat.ceil_le.mp hceil
            push_cast at hle_k1
            exact Nat.ceil_le.mpr (by dsimp [s']; linarith)
          have hih := ih s' hs'2 hs'r hceil'
          have hexp_s' : s / 2 - 1 = s' / 2 := by dsimp [s']; ring
          rw [hexp_s'] at h80
          -- Pointwise Young inequality: `μY₂ * μ_{s - 2} ≤ μY₂ ^ (s / 2) + μ_s`
          have hyoung : μY₂ * (∑ i : Fin n, ∫ ω, |Y i ω| ^ s' ∂μ) ≤
              μY₂ ^ (s / 2) + ∑ i : Fin n, ∫ ω, |Y i ω| ^ s ∂μ := by
            rcases eq_or_lt_of_le hμY₂_nn with h0 | hμ_pos
            · rw [← h0, zero_mul]
              exact add_nonneg (Real.rpow_nonneg le_rfl _)
                (Finset.sum_nonneg fun i _ =>
                  integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)
            · set α : ℝ := 2 / (s - 2)
              set β : ℝ := (s - 4) / (s - 2)
              have hs2_pos : 0 < s - 2 := by linarith
              have hα_pos : 0 < α := div_pos two_pos hs2_pos
              have hβ_pos : 0 < β := div_pos (by linarith) hs2_pos
              have hαβ : α + β = 1 := by dsimp [α, β]; field_simp [hs2_pos.ne']; ring
              have hα_le1 : α ≤ 1 := by linarith
              have hβ_le1 : β ≤ 1 := by linarith
              have hpt_young : ∀ (i : Fin n) (ω : Ω),
                  |Y i ω| ^ s' ≤
                    (α * μY₂ ^ ((s - 4) / 2)) * (Y i ω) ^ 2 +
                      (β * μY₂⁻¹) * |Y i ω| ^ s := by
                intro i ω
                set x : ℝ := |Y i ω|
                have hx_nn : 0 ≤ x := abs_nonneg _
                rcases eq_or_lt_of_le hx_nn with hx0 | hx_pos
                · have hs'_pos : 0 < s' := by linarith
                  have hs_pos : 0 < s := by linarith
                  have hy0 : Y i ω = 0 := abs_eq_zero.mp hx0.symm
                  simp [x, hy0, Real.zero_rpow hs'_pos.ne', Real.zero_rpow hs_pos.ne']
                · set a_y : ℝ := μY₂ ^ ((s - 4) / 2) * x ^ 2
                  set b_y : ℝ := μY₂⁻¹ * x ^ s
                  have ha_pos : 0 < a_y :=
                    mul_pos (Real.rpow_pos_of_pos hμ_pos _) (pow_pos hx_pos 2)
                  have hb_pos : 0 < b_y :=
                    mul_pos (inv_pos.mpr hμ_pos) (Real.rpow_pos_of_pos hx_pos s)
                  have hgm := Real.geom_mean_le_arith_mean2_weighted
                    hα_pos.le hβ_pos.le ha_pos.le hb_pos.le hαβ
                  have hlhs_gm : a_y ^ α * b_y ^ β = x ^ s' := by
                    dsimp [a_y, b_y]
                    rw [Real.mul_rpow (Real.rpow_nonneg hμ_pos.le _) (sq_nonneg x),
                      Real.mul_rpow (inv_nonneg.mpr hμ_pos.le) (Real.rpow_nonneg hx_pos.le s),
                      ← Real.rpow_mul hμ_pos.le, Real.inv_rpow hμ_pos.le,
                      ← Real.rpow_neg hμ_pos.le, ← Real.rpow_two x,
                      ← Real.rpow_mul hx_pos.le, ← Real.rpow_mul hx_pos.le]
                    calc (μY₂ ^ ((s - 4) / 2 * α) * x ^ (2 * α)) *
                          (μY₂ ^ (-β) * x ^ (s * β))
                        = (μY₂ ^ ((s - 4) / 2 * α) * μY₂ ^ (-β)) *
                            (x ^ (2 * α) * x ^ (s * β)) := by ring
                      _ = μY₂ ^ ((s - 4) / 2 * α + (-β)) * x ^ (2 * α + s * β) := by
                            rw [← Real.rpow_add hμ_pos, ← Real.rpow_add hx_pos]
                      _ = x ^ s' := by
                            have he1 : (s - 4) / 2 * α + (-β) = 0 := by
                              dsimp [α, β]; field_simp [hs2_pos.ne']; ring
                            have he2 : 2 * α + s * β = s' := by
                              dsimp [α, β, s']; field_simp [hs2_pos.ne']; ring
                            rw [he1, he2, Real.rpow_zero, one_mul]
                  have hrhs_gm : α * a_y + β * b_y =
                      (α * μY₂ ^ ((s - 4) / 2)) * (Y i ω) ^ 2 + (β * μY₂⁻¹) * x ^ s := by
                    dsimp [a_y, b_y, x]; rw [sq_abs]; ring
                  rwa [hlhs_gm, hrhs_gm] at hgm
              have hint_Yi2 : ∀ i : Fin n, Integrable (fun ω => (Y i ω) ^ 2) μ := fun i => by
                simpa only [Real.rpow_two, sq_abs] using hY_int_pow i two_pos hr_gt2.le
              have hint_Yis : ∀ i : Fin n, Integrable (fun ω => |Y i ω| ^ s) μ :=
                fun i => hY_int_pow i (by linarith) hsr
              have hint_Yis' : ∀ i : Fin n, Integrable (fun ω => |Y i ω| ^ s') μ :=
                fun i => hY_int_pow i (by linarith) hs'r
              have hsum_int_le : (∑ i : Fin n, ∫ ω, |Y i ω| ^ s' ∂μ) ≤
                  (α * μY₂ ^ ((s - 4) / 2)) * μY₂ + (β * μY₂⁻¹) * ∑ i : Fin n, ∫ ω, |Y i ω| ^ s ∂μ := by
                calc (∑ i : Fin n, ∫ ω, |Y i ω| ^ s' ∂μ)
                    ≤ ∑ i : Fin n, ((α * μY₂ ^ ((s - 4) / 2)) * ∫ ω, (Y i ω) ^ 2 ∂μ +
                        (β * μY₂⁻¹) * ∫ ω, |Y i ω| ^ s ∂μ) := by
                      refine Finset.sum_le_sum fun i _ => ?_
                      have hdom_i : Integrable
                          (fun ω => (α * μY₂ ^ ((s - 4) / 2)) * (Y i ω) ^ 2 +
                            (β * μY₂⁻¹) * |Y i ω| ^ s) μ :=
                        ((hint_Yi2 i).const_mul (α * μY₂ ^ ((s - 4) / 2))).add
                          ((hint_Yis i).const_mul (β * μY₂⁻¹))
                      have hle_i := integral_mono (hint_Yis' i) hdom_i (hpt_young i)
                      rwa [integral_add ((hint_Yi2 i).const_mul _) ((hint_Yis i).const_mul _),
                        integral_const_mul, integral_const_mul] at hle_i
                  _ = (α * μY₂ ^ ((s - 4) / 2)) * μY₂ +
                        (β * μY₂⁻¹) * ∑ i : Fin n, ∫ ω, |Y i ω| ^ s ∂μ := by
                      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
              have hmul_μ := mul_le_mul_of_nonneg_left hsum_int_le hμ_pos.le
              have hμ_s2 : μY₂ * ((α * μY₂ ^ ((s - 4) / 2)) * μY₂ +
                    (β * μY₂⁻¹) * ∑ i : Fin n, ∫ ω, |Y i ω| ^ s ∂μ) =
                  α * μY₂ ^ (s / 2) + β * ∑ i : Fin n, ∫ ω, |Y i ω| ^ s ∂μ := by
                have hp_μ : μY₂ * (μY₂ ^ ((s - 4) / 2) * μY₂) = μY₂ ^ (s / 2) := by
                  have h1 : μY₂ * (μY₂ ^ ((s - 4) / 2) * μY₂) =
                      μY₂ ^ ((s - 4) / 2) * μY₂ ^ (2 : ℝ) := by
                    rw [Real.rpow_two]; ring
                  rw [h1, ← Real.rpow_add hμ_pos]
                  congr 1; ring
                have hinv_μ : μY₂ * (β * μY₂⁻¹ * ∑ i : Fin n, ∫ ω, |Y i ω| ^ s ∂μ) =
                    β * ∑ i : Fin n, ∫ ω, |Y i ω| ^ s ∂μ := by
                  calc μY₂ * (β * μY₂⁻¹ * ∑ i : Fin n, ∫ ω, |Y i ω| ^ s ∂μ)
                      = β * (μY₂ * μY₂⁻¹) * ∑ i : Fin n, ∫ ω, |Y i ω| ^ s ∂μ := by ring
                    _ = β * ∑ i : Fin n, ∫ ω, |Y i ω| ^ s ∂μ := by
                        rw [mul_inv_cancel₀ hμ_pos.ne', mul_one]
                calc μY₂ * ((α * μY₂ ^ ((s - 4) / 2)) * μY₂ +
                        (β * μY₂⁻¹) * ∑ i : Fin n, ∫ ω, |Y i ω| ^ s ∂μ)
                    = α * (μY₂ * (μY₂ ^ ((s - 4) / 2) * μY₂)) +
                        μY₂ * (β * μY₂⁻¹ * ∑ i : Fin n, ∫ ω, |Y i ω| ^ s ∂μ) := by ring
                  _ = α * μY₂ ^ (s / 2) + β * ∑ i : Fin n, ∫ ω, |Y i ω| ^ s ∂μ := by
                        rw [hp_μ, hinv_μ]
              rw [hμ_s2] at hmul_μ
              have h1_nn : 0 ≤ μY₂ ^ (s / 2) := Real.rpow_nonneg hμ_pos.le _
              have h2_nn : 0 ≤ ∑ i : Fin n, ∫ ω, |Y i ω| ^ s ∂μ :=
                Finset.sum_nonneg fun i _ =>
                  integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
              nlinarith
          -- Combine `h80`, `hih`, and `hyoung`
          have hc_ih_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (s' * (s' - 2) / 8) :=
            Real.one_le_rpow one_le_two (by dsimp [s']; nlinarith)
          have hμ_pow_eq : μY₂ * μY₂ ^ (s' / 2) = μY₂ ^ (s / 2) := by
            rcases eq_or_lt_of_le hμY₂_nn with h0 | hpos
            · rw [← h0, zero_mul, Real.zero_rpow (by positivity : s / 2 ≠ 0)]
            · nth_rw 1 [← Real.rpow_one μY₂]
              rw [← Real.rpow_add hpos]
              congr 1; dsimp [s']; ring
          have hμs_nn : 0 ≤ ∑ i : Fin n, ∫ ω, |Y i ω| ^ s ∂μ :=
            Finset.sum_nonneg fun i _ =>
              integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
          have hinner_le : (∑ i : Fin n, ∫ ω, |Y i ω| ^ s ∂μ) +
                μY₂ * ∫ ω, (W_tot ω) ^ (s' / 2) ∂μ ≤
              (2 : ℝ) ^ (s' * (s' - 2) / 8) *
                (2 * (μY₂ ^ (s / 2) + ∑ i : Fin n, ∫ ω, |Y i ω| ^ s ∂μ)) := by
            have h1 := mul_le_mul_of_nonneg_left hih hμY₂_nn
            have h2 : μY₂ * ((2 : ℝ) ^ (s' * (s' - 2) / 8) *
                  (μY₂ ^ (s' / 2) + ∑ i : Fin n, ∫ ω, |Y i ω| ^ s' ∂μ)) =
                (2 : ℝ) ^ (s' * (s' - 2) / 8) *
                  (μY₂ ^ (s / 2) + μY₂ * ∑ i : Fin n, ∫ ω, |Y i ω| ^ s' ∂μ) := by
              calc μY₂ * ((2 : ℝ) ^ (s' * (s' - 2) / 8) *
                      (μY₂ ^ (s' / 2) + ∑ i : Fin n, ∫ ω, |Y i ω| ^ s' ∂μ))
                  = (2 : ℝ) ^ (s' * (s' - 2) / 8) *
                      (μY₂ * μY₂ ^ (s' / 2) + μY₂ * ∑ i : Fin n, ∫ ω, |Y i ω| ^ s' ∂μ) := by ring
                _ = (2 : ℝ) ^ (s' * (s' - 2) / 8) *
                      (μY₂ ^ (s / 2) + μY₂ * ∑ i : Fin n, ∫ ω, |Y i ω| ^ s' ∂μ) := by
                    rw [hμ_pow_eq]
            rw [h2] at h1
            have h3 : (∑ i : Fin n, ∫ ω, |Y i ω| ^ s ∂μ) ≤
                (2 : ℝ) ^ (s' * (s' - 2) / 8) * ∑ i : Fin n, ∫ ω, |Y i ω| ^ s ∂μ := by
              nlinarith
            have h4 := mul_le_mul_of_nonneg_left hyoung (by positivity : 0 ≤ (2 : ℝ) ^ (s' * (s' - 2) / 8))
            linarith
          have hexp_comb : (2 : ℝ) ^ (s / 2 - 2) *
              ((2 : ℝ) ^ (s' * (s' - 2) / 8) * 2) = (2 : ℝ) ^ (s * (s - 2) / 8) := by
            have h21 : (2 : ℝ) ^ (s' * (s' - 2) / 8) * 2 =
                (2 : ℝ) ^ (s' * (s' - 2) / 8 + 1) := by
              conv_lhs => rw [show (2 : ℝ) ^ (s' * (s' - 2) / 8) * 2 =
                (2 : ℝ) ^ (s' * (s' - 2) / 8) * (2 : ℝ) ^ (1 : ℝ) from by rw [Real.rpow_one]]
              exact (Real.rpow_add two_pos _ _).symm
            rw [h21, ← Real.rpow_add two_pos]
            congr 1; dsimp [s']; ring
          calc ∫ ω, (W_tot ω) ^ (s / 2) ∂μ
              ≤ (2 : ℝ) ^ (s / 2 - 2) *
                  ((∑ i : Fin n, ∫ ω, |Y i ω| ^ s ∂μ) + μY₂ * ∫ ω, (W_tot ω) ^ (s' / 2) ∂μ) := h80
            _ ≤ (2 : ℝ) ^ (s / 2 - 2) *
                  ((2 : ℝ) ^ (s' * (s' - 2) / 8) *
                    (2 * (μY₂ ^ (s / 2) + ∑ i : Fin n, ∫ ω, |Y i ω| ^ s ∂μ))) :=
                mul_le_mul_of_nonneg_left hinner_le (Real.rpow_nonneg zero_le_two _)
            _ = ((2 : ℝ) ^ (s / 2 - 2) * ((2 : ℝ) ^ (s' * (s' - 2) / 8) * 2)) *
                  (μY₂ ^ (s / 2) + ∑ i : Fin n, ∫ ω, |Y i ω| ^ s ∂μ) := by ring
            _ = (2 : ℝ) ^ (s * (s - 2) / 8) *
                  (μY₂ ^ (s / 2) + ∑ i : Fin n, ∫ ω, |Y i ω| ^ s ∂μ) := by rw [hexp_comb]
    -- Instantiate `hrec` at `s = r` and `k = ⌈(r - 2) / 2⌉₊`
    have hW_X_eq : ∫ ω, (∑ i : Fin n, (X i ω) ^ 2) ^ (r / 2) ∂μ = ∫ ω, (W_tot ω) ^ (r / 2) ∂μ := by
      have hall : ∀ᵐ ω ∂μ, ∀ i : Fin n, X i ω = Y i ω := ae_all_iff.mpr hXY
      refine integral_congr_ae ?_
      filter_upwards [hall] with ω hω
      dsimp [W_tot]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [hω i]
    have hμr_Y_eq : (∑ i : Fin n, ∫ ω, |Y i ω| ^ r ∂μ) = ∑ i : Fin n, ∫ ω, |X i ω| ^ r ∂μ := by
      refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
      filter_upwards [hXY i] with ω hω; rw [hω]
    have hbound_r := hrec ⌈(r - 2) / 2⌉₊ r hr_gt2.le le_rfl le_rfl
    rw [← hW_X_eq, hμY₂_eq, hμr_Y_eq] at hbound_r
    calc ∫ ω, |∑ i : Fin n, X i ω| ^ r ∂μ
        ≤ mzConst r * ∫ ω, (∑ i : Fin n, (X i ω) ^ 2) ^ (r / 2) ∂μ := hmz
      _ ≤ mzConst r * ((2 : ℝ) ^ (r * (r - 2) / 8) *
            (μ₂ ^ (r / 2) + ∑ i : Fin n, ∫ ω, |X i ω| ^ r ∂μ)) :=
          mul_le_mul_of_nonneg_left hbound_r (mzConst_pos hr).le
      _ = ((2 : ℝ) ^ (r * (r - 2) / 8) * mzConst r) *
            (μ₂ ^ (r / 2) + ∑ i : Fin n, ∫ ω, |X i ω| ^ r ∂μ) := by ring

/-! ### B.51: Kolmogorov's Inequality -/

/-- ECON Result (Kolmogorov's Inequality B.51).
Kolmogorov's maximal inequality `(B.51)`: if `X : ℕ → Ω → ℝ` are mutually independent `L^2`
random variables with `𝔼[X_i] = 0`, `1 ≤ n`, and `ε > 0`, then
`μ {ω | ε < max_{1 ≤ j ≤ n} |∑_{i < j} X_i(ω)|} ≤ ofReal (ε⁻² * ∑_{i < n} 𝔼[X_i^2])`. -/
theorem result_kolmogorov_s_inequality_b
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hindep : iIndepFun X μ)
    (hL2 : ∀ i, MemLp (X i) 2 μ)
    (hmean : ∀ i, μ[X i] = 0)
    {ε : ℝ} (hε : 0 < ε) :
    μ {ω | ε < (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn)
        (fun j => |∑ i ∈ Finset.range j, X i ω|)} ≤
      ENNReal.ofReal (ε⁻¹ ^ 2 * ∑ i ∈ Finset.range n, ∫ ω, (X i ω) ^ 2 ∂μ) :=
  Hansen_PSE.Common.kolmogorov_maximal_ineq_Icc hn hindep hL2 hmean hε

/-- ECON Result (Kolmogorov's Inequality B.51).
Extension of a finite independent family `X : Fin n → Ω → ℝ` to an `ℕ`-indexed family `Y` that
agrees with `X` below `n` and is identically `0` from `n` on: `Y` is again independent. This lets
the `ℕ`-indexed statements of `(B.51)` and `(B.52)` be used for the book's finite `X_1, …, X_n`. -/
theorem result_kolmogorov_s_inequality_b_indep_extend
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X μ) {Y : ℕ → Ω → ℝ}
    (hY_lt : ∀ i (h : i < n), Y i = X ⟨i, h⟩)
    (hY_ge : ∀ i, n ≤ i → Y i = fun _ => (0 : ℝ)) :
    iIndepFun Y μ := by
  classical
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hindep ⊢
  intro S sets hsets
  have hpre_ge : ∀ i, n ≤ i →
      Y i ⁻¹' sets i = if (0 : ℝ) ∈ sets i then Set.univ else ∅ := by
    intro i hi
    rw [hY_ge i hi, Set.preimage_const]
  have hpre_lt : ∀ i (h : i < n), Y i ⁻¹' sets i = X ⟨i, h⟩ ⁻¹' sets i := by
    intro i h
    rw [hY_lt i h]
  by_cases hbad : ∃ i ∈ S, n ≤ i ∧ (0 : ℝ) ∉ sets i
  · obtain ⟨i, hiS, hin, h0⟩ := hbad
    have hemp : Y i ⁻¹' sets i = ∅ := by rw [hpre_ge i hin, ite_eq_right_iff.mpr fun h => absurd h h0]
    have hL : (⋂ j ∈ S, Y j ⁻¹' sets j) = ∅ :=
      Set.eq_empty_of_subset_empty (hemp ▸ Set.biInter_subset_of_mem hiS)
    rw [hL, measure_empty, eq_comm]
    exact Finset.prod_eq_zero hiS (by rw [hemp, measure_empty])
  · simp only [not_exists, not_and, not_not] at hbad
    let T : Finset (Fin n) := Finset.univ.filter (fun j => (j : ℕ) ∈ S)
    have key := hindep T (sets := fun j => sets j)
      (fun j hj => hsets j (Finset.mem_filter.mp hj).2)
    have hInter : (⋂ i ∈ S, Y i ⁻¹' sets i) = ⋂ j ∈ T, X j ⁻¹' sets j := by
      ext ω
      simp only [Set.mem_iInter]
      constructor
      · intro h j hj
        have h' := h j (Finset.mem_filter.mp hj).2
        rw [hpre_lt j j.isLt] at h'
        exact h'
      · intro h i hiS
        by_cases hin : i < n
        · rw [hpre_lt i hin]
          exact h ⟨i, hin⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiS⟩)
        · rw [hpre_ge i (not_lt.mp hin), ite_eq_left_iff.mpr fun h => absurd (hbad i hiS (not_lt.mp hin)) h]
          exact Set.mem_univ ω
    have hmap : T.map Fin.valEmbedding = S.filter (· < n) := by
      ext i
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply, T]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨hj, j.isLt⟩
      · rintro ⟨hiS, hin⟩
        exact ⟨⟨i, hin⟩, hiS, rfl⟩
    have hone : ∏ i ∈ S.filter (fun i => ¬ i < n), μ (Y i ⁻¹' sets i) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      rw [Finset.mem_filter] at hi
      rw [hpre_ge i (not_lt.mp hi.2), ite_eq_left_iff.mpr fun h => absurd (hbad i hi.1 (not_lt.mp hi.2)) h, measure_univ]
    have hProd : (∏ i ∈ S, μ (Y i ⁻¹' sets i)) = ∏ j ∈ T, μ (X j ⁻¹' sets j) := by
      rw [← Finset.prod_filter_mul_prod_filter_not S (· < n), hone, mul_one, ← hmap,
        Finset.prod_map]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [Fin.valEmbedding_apply]
      rw [hpre_lt j j.isLt]
    rw [hInter, hProd]
    exact key

/-- ECON Result (Kolmogorov's Inequality B.51).
Finite-family form of `(B.51)`, matching the book's `X_1, …, X_n`: for mutually independent
`X : Fin n → Ω → ℝ` in `L^2` with `𝔼[X_i] = 0`, `1 ≤ n` and `ε > 0`,
`μ {max_{1 ≤ j ≤ n} |∑_{i < j} X_i| > ε} ≤ ε⁻² ∑_i 𝔼[X_i^2]`. No hypothesis is placed on indices
beyond `n`. -/
theorem result_kolmogorov_s_inequality_b_fin
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} (hn : 1 ≤ n) {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X μ)
    (hL2 : ∀ i, MemLp (X i) 2 μ)
    (hmean : ∀ i, μ[X i] = 0)
    {ε : ℝ} (hε : 0 < ε) :
    μ {ω | ε < (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn)
        (fun j => |∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < j), X i ω|)} ≤
      ENNReal.ofReal (ε⁻¹ ^ 2 * ∑ i : Fin n, ∫ ω, (X i ω) ^ 2 ∂μ) := by
  classical
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  obtain ⟨Y, hY_lt, hY_ge⟩ : ∃ Y : ℕ → Ω → ℝ, (∀ i (h : i < n), Y i = X ⟨i, h⟩) ∧
      (∀ i, n ≤ i → Y i = fun _ => (0 : ℝ)) :=
    ⟨fun i ω => if h : i < n then X ⟨i, h⟩ ω else 0,
      fun i h => by funext ω; simp [h], fun i h => by funext ω; simp [not_lt.mpr h]⟩
  have hYind : iIndepFun Y μ := result_kolmogorov_s_inequality_b_indep_extend hindep hY_lt hY_ge
  have hYL2 : ∀ i, MemLp (Y i) 2 μ := fun i => by
    by_cases h : i < n
    · rw [hY_lt i h]; exact hL2 _
    · rw [hY_ge i (not_lt.mp h)]; exact memLp_const 0
  have hYmean : ∀ i, μ[Y i] = 0 := fun i => by
    by_cases h : i < n
    · rw [hY_lt i h]; exact hmean _
    · rw [hY_ge i (not_lt.mp h)]; simp
  have hsum : ∀ j, j ≤ n → ∀ ω, ∑ i ∈ Finset.range j, Y i ω =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < j), X i ω := by
    intro j hjn ω
    have hmap : (Finset.univ.filter (fun i : Fin n => (i : ℕ) < j)).map Fin.valEmbedding =
        Finset.range j := by
      ext i
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply, Finset.mem_range]
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact hk
      · intro hi
        exact ⟨⟨i, lt_of_lt_of_le hi hjn⟩, hi, rfl⟩
    rw [← hmap, Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.valEmbedding_apply]
    rw [hY_lt i i.isLt]
  have hsq : ∑ i ∈ Finset.range n, ∫ ω, (Y i ω) ^ 2 ∂μ = ∑ i : Fin n, ∫ ω, (X i ω) ^ 2 ∂μ := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => ∫ ω, (Y i ω) ^ 2 ∂μ) n]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hY_lt i i.isLt]
  have hset : {ω | ε < (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn)
        (fun j => |∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < j), X i ω|)} =
      {ω | ε < (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn)
        (fun j => |∑ i ∈ Finset.range j, Y i ω|)} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [Finset.sup'_congr (Finset.nonempty_Icc.mpr hn) rfl
      (g := fun j => |∑ i ∈ Finset.range j, Y i ω|)
      (fun j hj => by rw [hsum j (Finset.mem_Icc.mp hj).2 ω])]
  rw [hset, ← hsq]
  exact result_kolmogorov_s_inequality_b hn hYind hYL2 hYmean hε

/-! ### B.52: Billingsley's Inequality -/

private theorem billingsley_maximal_of_measurable
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hindep : iIndepFun X μ)
    (hmeas : ∀ i, Measurable (X i))
    (hL2 : ∀ i, MemLp (X i) 2 μ)
    (hmean : ∀ i, μ[X i] = 0)
    {lam : ℝ} (hlam : 2 * Real.sqrt 2 ≤ lam) :
    μ {ω | Real.sqrt (Var[∑ i ∈ Finset.range n, X i; μ]) * lam <
        (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn)
          (fun j => |∑ i ∈ Finset.range j, X i ω|)} ≤
      2 * μ {ω | Real.sqrt (Var[∑ i ∈ Finset.range n, X i; μ]) * lam / 2 <
        |∑ i ∈ Finset.range n, X i ω|} := by
  classical
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  let S : ℕ → Ω → ℝ := fun j ω => ∑ i ∈ Finset.range j, X i ω
  have hS_meas : ∀ j, Measurable (S j) := fun j =>
    Finset.measurable_sum (Finset.range j) fun i _ => hmeas i
  have hS_L2 : ∀ j, MemLp (S j) 2 μ := fun j =>
    memLp_finsetSum (Finset.range j) fun i _ => hL2 i
  have hS_int : ∀ j, Integrable (S j) μ := fun j => (hS_L2 j).integrable one_le_two
  have hS_mean : ∀ j, ∫ ω, S j ω ∂μ = 0 := fun j => by
    simp only [S]
    rw [integral_finsetSum (Finset.range j) fun i _ => (hL2 i).integrable one_le_two]
    exact Finset.sum_eq_zero fun i _ => hmean i
  set v_n : ℝ := Var[∑ i ∈ Finset.range n, X i; μ]
  have hv_nn : 0 ≤ v_n := variance_nonneg _ μ
  have hv_sum : v_n = ∑ i ∈ Finset.range n, Var[X i; μ] :=
    IndepFun.variance_sum (fun i _ => hL2 i) (fun i _ j _ hij => hindep.indepFun hij)
  set σ_n : ℝ := Real.sqrt v_n
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam
  rcases eq_or_lt_of_le hv_nn with hv0 | hv_pos
  · -- Degenerate case `σ_n = 0`: `X_i = 0` a.e. for all `i < n`
    have hσ0 : σ_n = 0 := by simp [σ_n, ← hv0]
    have hXi0 : ∀ i ∈ Finset.range n, X i =ᵐ[μ] 0 := by
      intro i hi
      have hvi_le : Var[X i; μ] ≤ 0 := by
        have := Finset.single_le_sum (f := fun k => Var[X k; μ])
          (fun k _ => variance_nonneg (X k) μ) hi
        linarith [hv_sum]
      have hvi_eq : Var[X i; μ] = 0 := le_antisymm hvi_le (variance_nonneg _ μ)
      rw [variance_eq_integral (hmeas i).aemeasurable, hmean i] at hvi_eq
      simp only [sub_zero] at hvi_eq
      have hae_sq := (integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun ω => sq_nonneg (X i ω)) (hL2 i).integrable_sq).mp hvi_eq
      exact hae_sq.mono fun ω hω => sq_eq_zero_iff.mp hω
    have hall0 : ∀ᵐ ω ∂μ, ∀ i, i < n → X i ω = 0 := by
      rw [ae_all_iff]
      intro i
      by_cases hi : i < n
      · exact (hXi0 i (Finset.mem_range.mpr hi)).mono fun _ h => fun _ => h
      · exact Eventually.of_forall fun _ h => absurd h hi
    have hnull : μ {ω | σ_n * lam <
        (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn) (fun j => |S j ω|)} = 0 := by
      rw [hσ0, zero_mul]
      have hset : {ω | 0 < (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn) (fun j => |S j ω|)} =
          {ω | ¬ ¬ (0 < (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn) (fun j => |S j ω|))} := by
        ext ω
        exact not_not.symm
      rw [hset]
      refine ae_iff.mp ?_
      filter_upwards [hall0] with ω hω
      simp only [Finset.lt_sup'_iff, Finset.mem_Icc]
      push Not
      intro j hj
      have hSj0 : S j ω = 0 :=
        Finset.sum_eq_zero fun i hi => hω i ((Finset.mem_range.mp hi).trans_le hj.2)
      simp [hSj0]
    rw [hnull]
    exact zero_le
  · -- Nondegenerate case `0 < σ_n`
    have hσ_pos : 0 < σ_n := Real.sqrt_pos.mpr hv_pos
    set ε : ℝ := σ_n * lam
    have hε_pos : 0 < ε := mul_pos hσ_pos hlam_pos
    let A : ℕ → Set Ω := fun k =>
      {ω | ε < |S k ω|} ∩ ⋂ j ∈ Finset.range k, {ω | |S j ω| ≤ ε}
    have hA_meas : ∀ k, MeasurableSet (A k) := fun k =>
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp (hS_meas k))).inter
        (Finset.measurableSet_biInter (Finset.range k) fun j _ =>
          measurableSet_le (continuous_abs.measurable.comp (hS_meas j)) measurable_const)
    have hA_mem : ∀ {k ω}, ω ∈ A k ↔ ε < |S k ω| ∧ ∀ j ∈ Finset.range k, |S j ω| ≤ ε := by
      intro k ω; simp [A]
    have hA_disj : Set.PairwiseDisjoint (↑(Finset.Icc 1 n) : Set ℕ) A := by
      intro k₁ _ k₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro ω h₁ h₂
      rw [hA_mem] at h₁ h₂
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · exact not_lt_of_ge (h₂.2 k₁ (Finset.mem_range.mpr hlt)) h₁.1
      · exact hne rfl
      · exact not_lt_of_ge (h₁.2 k₂ (Finset.mem_range.mpr hgt)) h₂.1
    let E_sup : Set Ω := {ω | ε < (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn)
      (fun j => |S j ω|)}
    have hUnion_eq : (⋃ k ∈ Finset.Icc 1 n, A k) = E_sup := by
      ext ω
      simp only [Set.mem_iUnion, E_sup, Set.mem_ofPred_eq, Finset.lt_sup'_iff]
      constructor
      · rintro ⟨k, hk, hω⟩
        exact ⟨k, hk, (hA_mem.mp hω).1⟩
      · rintro ⟨j₀, hj₀, hj₀_lt⟩
        have hex : ∃ j, ε < |S j ω| := ⟨j₀, hj₀_lt⟩
        let k := Nat.find hex
        have hk_spec : ε < |S k ω| := Nat.find_spec hex
        have hk_le_n : k ≤ n := (Nat.find_le hj₀_lt).trans (Finset.mem_Icc.mp hj₀).2
        have hk_ge_1 : 1 ≤ k := by
          by_contra hk0
          have hk_eq : k = 0 := by omega
          simp only [hk_eq, S, Finset.range_zero, Finset.sum_empty, abs_zero] at hk_spec
          linarith
        refine ⟨k, Finset.mem_Icc.mpr ⟨hk_ge_1, hk_le_n⟩, hA_mem.mpr ⟨hk_spec, fun j hj => ?_⟩⟩
        exact not_lt.mp (Nat.find_min hex (Finset.mem_range.mp hj))
    -- Bound each `μ.real (A k ∩ {|S n| ≤ ε / 2}) ≤ (1 / 2) * μ.real (A k)`
    have hAk_inter : ∀ k ∈ Finset.Icc 1 n,
        μ.real (A k ∩ {ω | |S n ω| ≤ ε / 2}) ≤ (1 / 2 : ℝ) * μ.real (A k) := by
      intro k hk
      have hk_le_n : k ≤ n := (Finset.mem_Icc.mp hk).2
      have hsub_rem : A k ∩ {ω | |S n ω| ≤ ε / 2} ⊆
          A k ∩ {ω | ε / 2 < |S n ω - S k ω|} := by
        intro ω ⟨hAk, hSn⟩
        refine ⟨hAk, ?_⟩
        have hSk : ε < |S k ω| := (hA_mem.mp hAk).1
        have htri : |S k ω| ≤ |S n ω| + |S n ω - S k ω| := by
          have := abs_sub_le (S k ω) (S n ω) 0
          have hsym := abs_sub_comm (S k ω) (S n ω)
          simp only [sub_zero] at this
          linarith
        simp only [Set.mem_ofPred_eq] at hSn ⊢
        linarith
      -- Block independence between `A k` (measurable in `X_{<k}`) and `{ε/2 < |S_n - S_k|}` (in `X_{[k,n)}`)
      let S_set := Finset.range k
      let T_set := Finset.Ico k n
      have hST_disj : Disjoint S_set T_set := by
        rw [Finset.disjoint_left]
        intro i hiS hiT
        have h1 := Finset.mem_range.mp hiS
        have h2 := (Finset.mem_Ico.mp hiT).1
        omega
      have hind_tuple : IndepFun (fun ω (i : S_set) => X i ω) (fun ω (i : T_set) => X i ω) μ :=
        hindep.indepFun_finset S_set T_set hST_disj hmeas
      let sTuple : (S_set → ℝ) → ℕ → ℝ := fun u j =>
        ∑ i : S_set, if (i : ℕ) < j then u i else 0
      have hsTuple_meas : ∀ j, Measurable (fun u : S_set → ℝ => sTuple u j) := fun j =>
        Finset.measurable_sum Finset.univ fun i _ => by
          by_cases hij : (i : ℕ) < j
          · simp only [hij, ↓reduceIte]; exact measurable_pi_apply i
          · simp only [hij, ↓reduceIte]; exact measurable_const
      have hsTuple_eq : ∀ {j : ℕ} (_hj : j ≤ k) (ω : Ω),
          sTuple (fun i : S_set => X i ω) j = S j ω := by
        intro j hj ω
        simp only [sTuple, S, Finset.univ_eq_attach]
        rw [Finset.sum_attach S_set (fun i => if i < j then X i ω else 0), ← Finset.sum_filter]
        congr 1; ext i
        simp only [S_set, Finset.mem_filter, Finset.mem_range]
        omega
      let B_tuple : Set (S_set → ℝ) :=
        {u | ε < |sTuple u k|} ∩ ⋂ j ∈ Finset.range k, {u | |sTuple u j| ≤ ε}
      have hB_meas : MeasurableSet B_tuple :=
        (measurableSet_lt measurable_const (continuous_abs.measurable.comp (hsTuple_meas k))).inter
          (Finset.measurableSet_biInter (Finset.range k) fun j _ =>
            measurableSet_le (continuous_abs.measurable.comp (hsTuple_meas j)) measurable_const)
      let φ : (S_set → ℝ) → ℝ := B_tuple.indicator fun _ => (1 : ℝ)
      have hφ_meas : Measurable φ := measurable_const.indicator hB_meas
      have hφ_comp : (φ ∘ fun ω (i : S_set) => X i ω) = (A k).indicator (fun _ => (1 : ℝ)) := by
        ext ω
        have hmem : (fun i : S_set => X i ω) ∈ B_tuple ↔ ω ∈ A k := by
          simp only [B_tuple, A, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter,
            hsTuple_eq le_rfl ω]
          refine and_congr_right fun _ => forall_congr' fun j => forall_congr' fun hj => ?_
          rw [hsTuple_eq (Nat.le_of_lt (Finset.mem_range.mp hj)) ω]
        by_cases hω : ω ∈ A k
        · simp [φ, Function.comp_apply, Set.indicator_of_mem (hmem.mpr hω), Set.indicator_of_mem hω]
        · have hu : (fun i : S_set => X i ω) ∉ B_tuple := fun h => hω (hmem.mp h)
          simp [φ, Function.comp_apply, Set.indicator_of_notMem hu, Set.indicator_of_notMem hω]
      let R_event : Set Ω := {ω | ε / 2 < |S n ω - S k ω|}
      have hR_meas : MeasurableSet R_event :=
        measurableSet_lt measurable_const (continuous_abs.measurable.comp ((hS_meas n).sub (hS_meas k)))
      let ψ : (T_set → ℝ) → ℝ :=
        {v : T_set → ℝ | ε / 2 < |∑ i : T_set, v i|}.indicator fun _ => (1 : ℝ)
      have hψ_meas : Measurable ψ :=
        measurable_const.indicator
          (measurableSet_lt measurable_const
            (continuous_abs.measurable.comp
              (Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i)))
      have hψ_comp : (ψ ∘ fun ω (i : T_set) => X i ω) = R_event.indicator (fun _ => (1 : ℝ)) := by
        ext ω
        have hsum_T : (∑ i : T_set, X i ω) = S n ω - S k ω := by
          simp only [Finset.univ_eq_attach, S]
          rw [Finset.sum_attach T_set (fun i => X i ω)]
          exact Finset.sum_Ico_eq_sub (fun i => X i ω) hk_le_n
        by_cases hω : ω ∈ R_event
        · have hv : (fun i : T_set => X i ω) ∈ {v : T_set → ℝ | ε / 2 < |∑ i : T_set, v i|} := by
            change ε / 2 < |∑ i : T_set, X i ω|
            rw [hsum_T]
            exact hω
          simp only [ψ, Function.comp_apply, Set.indicator_of_mem hv, Set.indicator_of_mem hω]
        · have hv : (fun i : T_set => X i ω) ∉ {v : T_set → ℝ | ε / 2 < |∑ i : T_set, v i|} := by
            intro hc
            change ε / 2 < |∑ i : T_set, X i ω| at hc
            rw [hsum_T] at hc
            exact hω hc
          simp only [ψ, Function.comp_apply, Set.indicator_of_notMem hv, Set.indicator_of_notMem hω]
      have hind_ind : IndepFun ((A k).indicator fun _ => (1 : ℝ))
          (R_event.indicator fun _ => (1 : ℝ)) μ := by
        rw [← hφ_comp, ← hψ_comp]
        exact hind_tuple.comp hφ_meas hψ_meas
      have hprod_meas : μ.real (A k ∩ R_event) = μ.real (A k) * μ.real R_event := by
        have hmul_ind : ∀ ω, ((A k ∩ R_event).indicator (fun _ => (1 : ℝ)) ω) =
            (A k).indicator (fun _ => (1 : ℝ)) ω * R_event.indicator (fun _ => (1 : ℝ)) ω := by
          intro ω
          by_cases h1 : ω ∈ A k <;> by_cases h2 : ω ∈ R_event <;>
            simp [h1, h2]
        have hint1 : Integrable ((A k).indicator fun _ => (1 : ℝ)) μ :=
          (integrable_const 1).indicator (hA_meas k)
        have hint2 : Integrable (R_event.indicator fun _ => (1 : ℝ)) μ :=
          (integrable_const 1).indicator hR_meas
        have heq_int := hind_ind.integral_fun_mul_eq_mul_integral
          hint1.aestronglyMeasurable hint2.aestronglyMeasurable
        simp_rw [← hmul_ind] at heq_int
        rw [integral_indicator_const _ ((hA_meas k).inter hR_meas),
          integral_indicator_const _ (hA_meas k), integral_indicator_const _ hR_meas] at heq_int
        simpa [smul_eq_mul] using heq_int
      -- Bound `μ.real R_event ≤ 1 / 2` via Chebyshev
      let Rem : Ω → ℝ := fun ω => S n ω - S k ω
      have hRem_L2 : MemLp Rem 2 μ := (hS_L2 n).sub (hS_L2 k)
      have hRem_mean : μ[Rem] = 0 := by
        dsimp [Rem]
        rw [integral_sub (hS_int n) (hS_int k), hS_mean n, hS_mean k, sub_self]
      have hRem_var_le : Var[Rem; μ] ≤ v_n := by
        have hRem_eq : Rem =ᵐ[μ] ∑ i ∈ Finset.Ico k n, X i := by
          refine Eventually.of_forall fun ω => ?_
          dsimp [Rem, S]
          rw [Finset.sum_apply, Finset.sum_Ico_eq_sub (fun i => X i ω) hk_le_n]
        rw [variance_congr hRem_eq,
          IndepFun.variance_sum (fun i _ => hL2 i) (fun i _ j _ hij => hindep.indepFun hij),
          hv_sum]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_)
          (fun i _ _ => variance_nonneg (X i) μ)
        exact Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
      have hcheb := meas_ge_le_variance_div_sq hRem_L2 (half_pos hε_pos)
      rw [hRem_mean] at hcheb
      simp_rw [sub_zero] at hcheb
      have hR_le_cheb : μ.real R_event ≤ Var[Rem; μ] / (ε / 2) ^ 2 := by
        have hm1 : μ R_event ≤ ENNReal.ofReal (Var[Rem; μ] / (ε / 2) ^ 2) :=
          (measure_mono fun _ (h : ε / 2 < |Rem _|) => le_of_lt h).trans hcheb
        have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm1
        rwa [← measureReal_def,
          ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ μ) (sq_nonneg _))] at hto
      have hR_le_half : μ.real R_event ≤ 1 / 2 := by
        have hlam_sq : 8 ≤ lam ^ 2 := by
          have hsq := pow_le_pow_left₀ (by positivity) hlam 2
          have h8 : (2 * Real.sqrt 2) ^ 2 = 8 := by
            rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
          linarith
        have hσ_sq : σ_n ^ 2 = v_n := Real.sq_sqrt hv_nn
        calc μ.real R_event
            ≤ Var[Rem; μ] / (ε / 2) ^ 2 := hR_le_cheb
          _ ≤ v_n / (ε / 2) ^ 2 :=
              div_le_div_of_nonneg_right hRem_var_le (sq_nonneg _)
          _ = 4 / lam ^ 2 := by
              dsimp [ε]
              rw [← hσ_sq]
              field_simp [hσ_pos.ne', hlam_pos.ne']
              norm_num
          _ ≤ 1 / 2 := by
              rw [div_le_div_iff₀ (sq_pos_of_pos hlam_pos) zero_lt_two]
              linarith
      calc μ.real (A k ∩ {ω | |S n ω| ≤ ε / 2})
          ≤ μ.real (A k ∩ R_event) :=
            measureReal_mono hsub_rem (measure_ne_top μ _)
        _ = μ.real (A k) * μ.real R_event := hprod_meas
        _ ≤ μ.real (A k) * (1 / 2) :=
            mul_le_mul_of_nonneg_left hR_le_half measureReal_nonneg
        _ = (1 / 2 : ℝ) * μ.real (A k) := mul_comm _ _
    -- Combine over `k ∈ Finset.Icc 1 n`
    have hsum_A : μ.real E_sup = ∑ k ∈ Finset.Icc 1 n, μ.real (A k) := by
      rw [← hUnion_eq, measureReal_def, measure_biUnion_finset hA_disj fun k _ => hA_meas k,
        ENNReal.toReal_sum fun k _ => (measure_ne_top μ _)]
      rfl
    have hdisj_inter : Set.PairwiseDisjoint (↑(Finset.Icc 1 n) : Set ℕ)
        (fun k => A k ∩ {ω | |S n ω| ≤ ε / 2}) := by
      intro k₁ hk₁ k₂ hk₂ hne
      exact (hA_disj hk₁ hk₂ hne).mono Set.inter_subset_left Set.inter_subset_left
    have hunion_inter : E_sup ∩ {ω | |S n ω| ≤ ε / 2} =
        ⋃ k ∈ Finset.Icc 1 n, (A k ∩ {ω | |S n ω| ≤ ε / 2}) := by
      rw [← hUnion_eq]
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_iUnion]
      exact ⟨fun ⟨⟨k, hk, hA⟩, hS⟩ => ⟨k, hk, hA, hS⟩, fun ⟨k, hk, hA, hS⟩ => ⟨⟨k, hk, hA⟩, hS⟩⟩
    have hSn_le_meas : MeasurableSet {ω : Ω | |S n ω| ≤ ε / 2} :=
      measurableSet_le (continuous_abs.measurable.comp (hS_meas n)) measurable_const
    have hsum_inter : μ.real (E_sup ∩ {ω | |S n ω| ≤ ε / 2}) =
        ∑ k ∈ Finset.Icc 1 n, μ.real (A k ∩ {ω | |S n ω| ≤ ε / 2}) := by
      rw [hunion_inter, measureReal_def,
        measure_biUnion_finset hdisj_inter fun k _ => (hA_meas k).inter hSn_le_meas,
        ENNReal.toReal_sum fun k _ => (measure_ne_top μ _)]
      rfl
    have hcov : E_sup ⊆ {ω | ε / 2 < |S n ω|} ∪ (E_sup ∩ {ω | |S n ω| ≤ ε / 2}) := by
      intro ω hω
      rcases lt_or_ge (ε / 2) |S n ω| with hgt | hle
      · exact Or.inl hgt
      · exact Or.inr ⟨hω, hle⟩
    have hcov_real : μ.real E_sup ≤
        μ.real {ω | ε / 2 < |S n ω|} + μ.real (E_sup ∩ {ω | |S n ω| ≤ ε / 2}) :=
      (measureReal_mono hcov (measure_ne_top μ _)).trans (measureReal_union_le _ _)
    have hinter_bound : μ.real (E_sup ∩ {ω | |S n ω| ≤ ε / 2}) ≤ (1 / 2 : ℝ) * μ.real E_sup := by
      calc μ.real (E_sup ∩ {ω | |S n ω| ≤ ε / 2})
          = ∑ k ∈ Finset.Icc 1 n, μ.real (A k ∩ {ω | |S n ω| ≤ ε / 2}) := hsum_inter
        _ ≤ ∑ k ∈ Finset.Icc 1 n, (1 / 2 : ℝ) * μ.real (A k) := Finset.sum_le_sum hAk_inter
        _ = (1 / 2 : ℝ) * μ.real E_sup := by rw [← Finset.mul_sum, ← hsum_A]
    have hreal_main : μ.real E_sup ≤ 2 * μ.real {ω | ε / 2 < |S n ω|} := by linarith
    calc μ E_sup
        = ENNReal.ofReal (μ.real E_sup) :=
          (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
      _ ≤ ENNReal.ofReal (2 * μ.real {ω | ε / 2 < |S n ω|}) :=
          ENNReal.ofReal_le_ofReal hreal_main
      _ = 2 * μ {ω | ε / 2 < |S n ω|} := by
          rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
            measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]

/-- ECON Result (Billingsley's Inequality B.52).
Billingsley's (Lévy-Ottaviani) maximal inequality `(B.52)`: if `X : ℕ → Ω → ℝ` are mutually
independent `L^2` random variables with `𝔼[X_i] = 0`, `1 ≤ n`, `σ_n^2 = Var[S_n]`, and
`λ ≥ 2 * √2` (subsuming the book's `λ > 2 * √2`), then
`μ {ω | σ_n * λ < max_{1 ≤ i ≤ n} |S_i(ω)|} ≤ 2 * μ {ω | σ_n * λ / 2 < |S_n(ω)|}`. -/
theorem result_billingsley_s_inequality_b
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hindep : iIndepFun X μ)
    (hL2 : ∀ i, MemLp (X i) 2 μ)
    (hmean : ∀ i, μ[X i] = 0)
    {lam : ℝ} (hlam : 2 * Real.sqrt 2 ≤ lam) :
    μ {ω | Real.sqrt (Var[∑ i ∈ Finset.range n, X i; μ]) * lam <
        (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn)
          (fun j => |∑ i ∈ Finset.range j, X i ω|)} ≤
      2 * μ {ω | Real.sqrt (Var[∑ i ∈ Finset.range n, X i; μ]) * lam / 2 <
        |∑ i ∈ Finset.range n, X i ω|} := by
  let Y : ℕ → Ω → ℝ := fun i => (hL2 i).aestronglyMeasurable.mk (X i)
  have hXY : ∀ i, X i =ᵐ[μ] Y i := fun i => (hL2 i).aestronglyMeasurable.ae_eq_mk
  have hY_meas : ∀ i, Measurable (Y i) :=
    fun i => (hL2 i).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hY_indep : iIndepFun Y μ := hindep.congr hXY
  have hY_L2 : ∀ i, MemLp (Y i) 2 μ := fun i => by
    rw [MemLp, ← eLpNorm_congr_ae (hXY i)]
    exact hL2 i
  have hY_mean : ∀ i, μ[Y i] = 0 := fun i => (integral_congr_ae (hXY i).symm).trans (hmean i)
  have hall : ∀ᵐ ω ∂μ, ∀ i, X i ω = Y i ω := ae_all_iff.mpr hXY
  have hvar_eq : Var[∑ i ∈ Finset.range n, X i; μ] = Var[∑ i ∈ Finset.range n, Y i; μ] := by
    refine variance_congr ?_
    filter_upwards [hall] with ω hω
    simp [hω]
  have hset1 : ({ω | Real.sqrt (Var[∑ i ∈ Finset.range n, X i; μ]) * lam <
      (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn)
        (fun j => |∑ i ∈ Finset.range j, X i ω|)} : Set Ω) =ᵐ[μ]
      {ω | Real.sqrt (Var[∑ i ∈ Finset.range n, Y i; μ]) * lam <
      (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn)
        (fun j => |∑ i ∈ Finset.range j, Y i ω|)} := by
    filter_upwards [hall] with ω hω
    exact propext (by simp [hvar_eq, hω])
  have hset2 : ({ω | Real.sqrt (Var[∑ i ∈ Finset.range n, X i; μ]) * lam / 2 <
      |∑ i ∈ Finset.range n, X i ω|} : Set Ω) =ᵐ[μ]
      {ω | Real.sqrt (Var[∑ i ∈ Finset.range n, Y i; μ]) * lam / 2 <
      |∑ i ∈ Finset.range n, Y i ω|} := by
    filter_upwards [hall] with ω hω
    exact propext (by simp [hvar_eq, hω])
  rw [measure_congr hset1, measure_congr hset2]
  exact billingsley_maximal_of_measurable hn hY_indep hY_meas hY_L2 hY_mean hlam

/-- ECON Result (Billingsley's Inequality B.52).
Finite-family form of `(B.52)`, matching the book's `X_1, …, X_n`: for mutually independent
`X : Fin n → Ω → ℝ` in `L^2` with `𝔼[X_i] = 0`, `1 ≤ n`, `σ_n^2 = Var[∑_i X_i]` and
`λ ≥ 2√2`, `μ {max_{1 ≤ j ≤ n} |∑_{i < j} X_i| > σ_n λ} ≤ 2 μ {|∑_i X_i| > σ_n λ / 2}`. -/
theorem result_billingsley_s_inequality_b_fin
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} (hn : 1 ≤ n) {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X μ)
    (hL2 : ∀ i, MemLp (X i) 2 μ)
    (hmean : ∀ i, μ[X i] = 0)
    {lam : ℝ} (hlam : 2 * Real.sqrt 2 ≤ lam) :
    μ {ω | Real.sqrt (Var[∑ i : Fin n, X i; μ]) * lam <
        (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn)
          (fun j => |∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < j), X i ω|)} ≤
      2 * μ {ω | Real.sqrt (Var[∑ i : Fin n, X i; μ]) * lam / 2 < |∑ i : Fin n, X i ω|} := by
  classical
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  obtain ⟨Y, hY_lt, hY_ge⟩ : ∃ Y : ℕ → Ω → ℝ, (∀ i (h : i < n), Y i = X ⟨i, h⟩) ∧
      (∀ i, n ≤ i → Y i = fun _ => (0 : ℝ)) :=
    ⟨fun i ω => if h : i < n then X ⟨i, h⟩ ω else 0,
      fun i h => by funext ω; simp [h], fun i h => by funext ω; simp [not_lt.mpr h]⟩
  have hYind : iIndepFun Y μ := result_kolmogorov_s_inequality_b_indep_extend hindep hY_lt hY_ge
  have hYL2 : ∀ i, MemLp (Y i) 2 μ := fun i => by
    by_cases h : i < n
    · rw [hY_lt i h]; exact hL2 _
    · rw [hY_ge i (not_lt.mp h)]; exact memLp_const 0
  have hYmean : ∀ i, μ[Y i] = 0 := fun i => by
    by_cases h : i < n
    · rw [hY_lt i h]; exact hmean _
    · rw [hY_ge i (not_lt.mp h)]; simp
  have hsum : ∀ j, j ≤ n → ∀ ω, ∑ i ∈ Finset.range j, Y i ω =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < j), X i ω := by
    intro j hjn ω
    have hmap : (Finset.univ.filter (fun i : Fin n => (i : ℕ) < j)).map Fin.valEmbedding =
        Finset.range j := by
      ext i
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply, Finset.mem_range]
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact hk
      · intro hi
        exact ⟨⟨i, lt_of_lt_of_le hi hjn⟩, hi, rfl⟩
    rw [← hmap, Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.valEmbedding_apply]
    rw [hY_lt i i.isLt]
  have hfun : (∑ i ∈ Finset.range n, Y i) = ∑ i : Fin n, X i := by
    rw [← Fin.sum_univ_eq_sum_range Y n]
    exact Finset.sum_congr rfl fun i _ => hY_lt i i.isLt
  have hpt : ∀ ω, ∑ i ∈ Finset.range n, Y i ω = ∑ i : Fin n, X i ω := by
    intro ω
    rw [hsum n le_rfl ω, Finset.filter_true_of_mem (fun i _ => i.isLt)]
  have key := result_billingsley_s_inequality_b hn hYind hYL2 hYmean hlam
  rw [hfun] at key
  have hset1 : {ω | Real.sqrt (Var[∑ i : Fin n, X i; μ]) * lam <
        (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn)
          (fun j => |∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < j), X i ω|)} =
      {ω | Real.sqrt (Var[∑ i : Fin n, X i; μ]) * lam <
        (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn)
          (fun j => |∑ i ∈ Finset.range j, Y i ω|)} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [Finset.sup'_congr (Finset.nonempty_Icc.mpr hn) rfl
      (g := fun j => |∑ i ∈ Finset.range j, Y i ω|)
      (fun j hj => by rw [hsum j (Finset.mem_Icc.mp hj).2 ω])]
  have hset2 : {ω | Real.sqrt (Var[∑ i : Fin n, X i; μ]) * lam / 2 < |∑ i : Fin n, X i ω|} =
      {ω | Real.sqrt (Var[∑ i : Fin n, X i; μ]) * lam / 2 <
        |∑ i ∈ Finset.range n, Y i ω|} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [hpt ω]
  rw [hset1, hset2]
  exact key

end Hansen_METRICS.AppB

end
