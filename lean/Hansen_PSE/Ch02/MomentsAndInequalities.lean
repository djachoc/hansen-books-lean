import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow

/-!
PSE Chapter 2, Part 2: Moments, Convexity Inequalities, Symmetry, Truncation, and Censoring
(Sections 2.13-2.22).
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal Topology

namespace Hansen_PSE.Ch02

/-! ### Section 2.13: Expectation of Continuous Random Variables -/

/-- PSE Theorem 2.5.
Linearity of expectation for an affine transformation `a + b * X` of an integrable random variable
`X` on a probability space. -/
theorem theorem_2_5 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : Integrable X μ) (a b : ℝ) :
    μ[fun ω => a + b * X ω] = a + b * μ[X] := by
  rw [integral_add (integrable_const a) (hX.const_mul b), integral_const, probReal_univ, one_smul,
    integral_const_mul]

/-! ### Section 2.16: Mean and Variance -/

/-- PSE Result (2.16 variance and degeneracy).
Part 1: the variance of any real random variable is nonnegative. -/
theorem result_2_16_variance_degeneracy_part1 {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℝ) (μ : Measure Ω) :
    0 ≤ Var[X; μ] :=
  variance_nonneg X μ

/-- PSE Result (2.16 variance and degeneracy).
Part 2: for an a.e.-measurable real random variable `X`, the extended variance `evariance X μ`
equals `0` if and only if `X` is a.e. equal to `μ[X]` (degenerate). -/
theorem result_2_16_variance_degeneracy_part2 {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {μ : Measure Ω} (hX : AEMeasurable X μ) :
    evariance X μ = 0 ↔ X =ᵐ[μ] fun _ => μ[X] :=
  evariance_eq_zero_iff hX

/-- PSE Result (2.16 variance and degeneracy).
Combined variance nonnegativity and characterization of degeneracy via `evariance X μ = 0`. -/
theorem result_2_16_variance_degeneracy {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℝ) (μ : Measure Ω) :
    0 ≤ Var[X; μ] ∧ (AEMeasurable X μ → (evariance X μ = 0 ↔ X =ᵐ[μ] fun _ => μ[X])) :=
  ⟨result_2_16_variance_degeneracy_part1 X μ, result_2_16_variance_degeneracy_part2⟩

/-- PSE Result (2.16 variance and degeneracy).
Finite-second-moment (`MemLp X 2 μ`) specialization: on a finite measure space,
`Var[X; μ] = 0 ↔ X =ᵐ[μ] fun _ => μ[X]`. -/
theorem result_2_16_variance_degeneracy_memLp {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {μ : Measure Ω} [IsFiniteMeasure μ] (hX : MemLp X 2 μ) :
    Var[X; μ] = 0 ↔ X =ᵐ[μ] fun _ => μ[X] := by
  constructor
  · exact ae_eq_integral_of_variance_eq_zero hX
  · intro hae
    have hev : evariance X μ = 0 := (evariance_eq_zero_iff hX.aemeasurable).mpr hae
    simp [variance, hev]

/-- PSE Theorem 2.6.
Variance decomposition in terms of raw moments for `X ∈ L²(μ)`:
`variance X μ = μ[X ^ 2] - μ[X] ^ 2`. -/
theorem theorem_2_6 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    variance X μ = μ[X ^ 2] - μ[X] ^ 2 :=
  variance_eq_sub hX

/-- PSE Theorem 2.7.
Variance under an affine transformation: `Var[a + b * X; μ] = b ^ 2 * Var[X; μ]`. -/
theorem theorem_2_7 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ) (a b : ℝ) :
    Var[fun ω => a + b * X ω; μ] = b ^ 2 * Var[X; μ] := by
  rw [variance_const_add (hX.const_mul b) a, variance_const_mul b X μ]

/-! ### Section 2.17: Moments -/

/-- PSE Theorem 2.8.
Shift invariance of central moments: for an integrable random variable `X` on a probability space,
`centralMoment (fun ω => a + X ω) m μ = centralMoment X m μ` for every `m : ℕ`. -/
theorem theorem_2_8 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : Integrable X μ) (a : ℝ) (m : ℕ) :
    centralMoment (fun ω => a + X ω) m μ = centralMoment X m μ := by
  have hmean : μ[fun ω => a + X ω] = a + μ[X] := by
    rw [integral_add (integrable_const a) hX, integral_const, probReal_univ, one_smul]
  simp only [centralMoment, hmean]
  congr with ω
  simp [add_sub_add_left_eq_sub]

/-! ### Section 2.18-2.19: Jensen's Inequality and Applications -/

/-- PSE Theorem 2.9.
Jensen's inequality (convex case): if `g : ℝ → ℝ` is convex on `univ` and both `X` and `g ∘ X`
are integrable on a probability space, then `g μ[X] ≤ μ[g ∘ X]`. -/
theorem theorem_2_9_convex {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : ℝ → ℝ} {X : Ω → ℝ}
    (hg : ConvexOn ℝ univ g) (hX : Integrable X μ) (hgX : Integrable (g ∘ X) μ) :
    g μ[X] ≤ μ[g ∘ X] :=
  hg.map_integral_le (hg.continuousOn isOpen_univ) isClosed_univ
    (Filter.Eventually.of_forall fun _ => mem_univ _) hX hgX

/-- PSE Theorem 2.9.
Jensen's inequality (concave case): if `g : ℝ → ℝ` is concave on `univ` and both `X` and `g ∘ X`
are integrable on a probability space, then `μ[g ∘ X] ≤ g μ[X]`. -/
theorem theorem_2_9_concave {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : ℝ → ℝ} {X : Ω → ℝ}
    (hg : ConcaveOn ℝ univ g) (hX : Integrable X μ) (hgX : Integrable (g ∘ X) μ) :
    μ[g ∘ X] ≤ g μ[X] := by
  have hcont : ContinuousOn g univ := by
    have hneg : ContinuousOn (-g) univ := hg.neg.continuousOn isOpen_univ
    simpa using hneg.neg
  exact hg.le_map_integral hcont isClosed_univ
    (Filter.Eventually.of_forall fun _ => mem_univ _) hX hgX

/-- PSE Theorem 2.9.
Jensen's inequality in both convex (`g μ[X] ≤ μ[g ∘ X]`) and concave (`μ[g ∘ X] ≤ g μ[X]`)
directions. -/
theorem theorem_2_9 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {g : ℝ → ℝ} {X : Ω → ℝ} (hX : Integrable X μ) (hgX : Integrable (g ∘ X) μ) :
    (ConvexOn ℝ univ g → g μ[X] ≤ μ[g ∘ X]) ∧
    (ConcaveOn ℝ univ g → μ[g ∘ X] ≤ g μ[X]) :=
  ⟨fun hg => theorem_2_9_convex hg hX hgX, fun hg => theorem_2_9_concave hg hX hgX⟩

/-- PSE Theorem 2.10.
Expectation inequality: `|μ[X]| ≤ μ[fun ω => |X ω|]`. -/
theorem theorem_2_10 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ) :
    |μ[X]| ≤ μ[fun ω => |X ω|] :=
  abs_integral_le_integral_abs

/-- PSE Theorem 2.11.
Lyapunov's inequality (`eLpNorm` form): on a probability space, `r ≤ p` implies
`eLpNorm X r μ ≤ eLpNorm X p μ`. -/
theorem theorem_2_11 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : Ω → ℝ) {r p : ℝ≥0∞} (hrp : r ≤ p) :
    eLpNorm X r μ ≤ eLpNorm X p μ :=
  eLpNorm_le_eLpNorm_of_exponent_le hrp

/-- PSE Theorem 2.11.
Lyapunov's inequality unfolded to real positive moment orders `0 < r ≤ p`:
`(∫⁻ ω, ‖X ω‖ₑ ^ r ∂μ) ^ (1 / r) ≤ (∫⁻ ω, ‖X ω‖ₑ ^ p ∂μ) ^ (1 / p)`. -/
theorem theorem_2_11_lintegral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ)
    {r p : ℝ} (hr : 0 < r) (hrp : r ≤ p) :
    (∫⁻ ω, ‖X ω‖ₑ ^ r ∂μ) ^ (1 / r) ≤ (∫⁻ ω, ‖X ω‖ₑ ^ p ∂μ) ^ (1 / p) :=
  eLpNorm'_le_eLpNorm'_of_exponent_le hr hrp μ hX

/-- PSE Theorem 2.12.
Discrete Jensen's inequality for finite weighted sums with nonnegative weights summing to `1`. -/
theorem theorem_2_12 {ι : Type*} (s : Finset ι) {g : ℝ → ℝ} {a x : ι → ℝ}
    (hg : ConvexOn ℝ univ g) (ha0 : ∀ j ∈ s, 0 ≤ a j) (ha1 : ∑ j ∈ s, a j = 1) :
    g (∑ j ∈ s, a j * x j) ≤ ∑ j ∈ s, a j * g (x j) := by
  simpa only [smul_eq_mul] using hg.map_sum_le ha0 ha1 (fun j _ => mem_univ (x j))

/-- PSE Theorem 2.13.
Weighted geometric-arithmetic mean inequality (`∏ x_j ^ a_j ≤ ∑ a_j * x_j` with `0 ^ 0 = 1`). -/
theorem theorem_2_13 {ι : Type*} (s : Finset ι) {a x : ι → ℝ}
    (ha0 : ∀ j ∈ s, 0 ≤ a j) (ha1 : ∑ j ∈ s, a j = 1) (hx0 : ∀ j ∈ s, 0 ≤ x j) :
    ∏ j ∈ s, x j ^ a j ≤ ∑ j ∈ s, a j * x j :=
  Real.geom_mean_le_arith_mean_weighted s a x ha0 ha1 hx0

/-- PSE Theorem 2.14.
Loève's `c_r` inequality for `0 < r ≤ 1`: `|∑ j ∈ s, x j| ^ r ≤ ∑ j ∈ s, |x j| ^ r`. -/
theorem theorem_2_14_le_one {ι : Type*} (s : Finset ι) (x : ι → ℝ) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) :
    |∑ j ∈ s, x j| ^ r ≤ ∑ j ∈ s, |x j| ^ r := by
  have hsum : (∑ j ∈ s, |x j|) ^ r ≤ ∑ j ∈ s, |x j| ^ r := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [Real.zero_rpow hr0.ne']
    | insert j t hjt ih =>
      rw [Finset.sum_insert hjt, Finset.sum_insert hjt]
      have h1 : (|x j| + ∑ k ∈ t, |x k|) ^ r ≤ |x j| ^ r + (∑ k ∈ t, |x k|) ^ r :=
        Real.rpow_add_le_add_rpow (abs_nonneg (x j))
          (Finset.sum_nonneg fun k _ => abs_nonneg (x k)) hr0.le hr1
      linarith
  exact (Real.rpow_le_rpow (abs_nonneg _) (Finset.abs_sum_le_sum_abs x s) hr0.le).trans hsum

/-- PSE Theorem 2.14.
Loève's `c_r` inequality for `1 ≤ r`: `|∑ j ∈ s, x j| ^ r ≤ (#s) ^ (r - 1) * ∑ j ∈ s, |x j| ^ r`. -/
theorem theorem_2_14_one_le {ι : Type*} (s : Finset ι) (x : ι → ℝ) {r : ℝ} (hr1 : 1 ≤ r) :
    |∑ j ∈ s, x j| ^ r ≤ (#s : ℝ) ^ (r - 1) * ∑ j ∈ s, |x j| ^ r := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr1
  calc
    |∑ j ∈ s, x j| ^ r ≤ (∑ j ∈ s, |x j|) ^ r :=
      Real.rpow_le_rpow (abs_nonneg _) (Finset.abs_sum_le_sum_abs x s) hr0
    _ ≤ (#s : ℝ) ^ (r - 1) * ∑ j ∈ s, |x j| ^ r :=
      Real.rpow_sum_le_const_mul_sum_rpow s x hr1

/-- PSE Theorem 2.14.
Combined Loève's `c_r` inequality for both regimes `0 < r ≤ 1` and `1 ≤ r`. -/
theorem theorem_2_14 {ι : Type*} (s : Finset ι) (x : ι → ℝ) {r : ℝ} (hr0 : 0 < r) :
    (r ≤ 1 → |∑ j ∈ s, x j| ^ r ≤ ∑ j ∈ s, |x j| ^ r) ∧
    (1 ≤ r → |∑ j ∈ s, x j| ^ r ≤ (#s : ℝ) ^ (r - 1) * ∑ j ∈ s, |x j| ^ r) :=
  ⟨theorem_2_14_le_one s x hr0, theorem_2_14_one_le s x⟩

/-- PSE Theorem 2.14.
Two-summand Loève `C_r = max 1 (2 ^ (r - 1))` bound (equation 2.6):
`|a + b| ^ r ≤ max 1 (2 ^ (r - 1)) * (|a| ^ r + |b| ^ r)` for `0 < r`. -/
theorem theorem_2_14_two (a b : ℝ) {r : ℝ} (hr0 : 0 < r) :
    |a + b| ^ r ≤ max (1 : ℝ) ((2 : ℝ) ^ (r - 1)) * (|a| ^ r + |b| ^ r) := by
  have hnonneg : 0 ≤ |a| ^ r + |b| ^ r := by positivity
  rcases le_total r 1 with hr1 | hr1
  · have h2 := theorem_2_14_le_one (Finset.univ : Finset (Fin 2)) ![a, b] hr0 hr1
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h2
    calc
      |a + b| ^ r ≤ 1 * (|a| ^ r + |b| ^ r) := by linarith
      _ ≤ max (1 : ℝ) ((2 : ℝ) ^ (r - 1)) * (|a| ^ r + |b| ^ r) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hnonneg
  · have h2 := theorem_2_14_one_le (Finset.univ : Finset (Fin 2)) ![a, b] hr1
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hnonneg)

/-- PSE Theorem 2.15.
Finite `ℓ_p` norm (and quasi-norm) monotonicity: for `0 < t ≤ s`,
`(∑ j ∈ u, |x j| ^ s) ^ (1 / s) ≤ (∑ j ∈ u, |x j| ^ t) ^ (1 / t)`. -/
theorem theorem_2_15 {ι : Type*} (u : Finset ι) (x : ι → ℝ) {t s : ℝ}
    (ht : 0 < t) (hts : t ≤ s) :
    (∑ j ∈ u, |x j| ^ s) ^ (1 / s) ≤ (∑ j ∈ u, |x j| ^ t) ^ (1 / t) := by
  have hs : 0 < s := ht.trans_le hts
  have hr0 : 0 < t / s := div_pos ht hs
  have hr1 : t / s ≤ 1 := div_le_one_of_le₀ hts hs.le
  have hsum_s_nonneg : 0 ≤ ∑ j ∈ u, |x j| ^ s :=
    Finset.sum_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg (x j)) s
  have hcr := theorem_2_14_le_one u (fun j => |x j| ^ s) hr0 hr1
  rw [abs_of_nonneg hsum_s_nonneg] at hcr
  have hrhs : (∑ j ∈ u, |(|x j| ^ s)| ^ (t / s)) = ∑ j ∈ u, |x j| ^ t := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (x j)) s),
      ← Real.rpow_mul (abs_nonneg (x j)), mul_div_cancel₀ t hs.ne']
  rw [hrhs] at hcr
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hsum_s_nonneg (t / s)) hcr
    (one_div_nonneg.mpr ht.le)
  have hexp : t / s * (1 / t) = 1 / s := by field_simp
  rwa [← Real.rpow_mul hsum_s_nonneg, hexp] at hpow

/-! ### Section 2.20: Symmetric Distributions -/

/-- PSE Result (2.20 odd moments under symmetry).
A real random variable `X` is symmetric about zero under `μ` if `X` and `-X` have the same
distribution (`IdentDistrib X (-X) μ μ`). -/
def IsSymmetricAboutZero {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (μ : Measure Ω) : Prop :=
  IdentDistrib X (-X) μ μ

/-- PSE Result (2.20 odd moments under symmetry).
Sanity lemma: symmetry about zero is invariant under negation (`IsSymmetricAboutZero (-X) μ ↔ IsSymmetricAboutZero X μ`). -/
theorem isSymmetricAboutZero_neg_iff {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (μ : Measure Ω) :
    IsSymmetricAboutZero (-X) μ ↔ IsSymmetricAboutZero X μ := by
  simp only [IsSymmetricAboutZero, neg_neg]
  exact ⟨IdentDistrib.symm, IdentDistrib.symm⟩

/-- PSE Result (2.20 odd moments under symmetry).
If `X` is symmetrically distributed about zero (`IdentDistrib X (-X) μ μ`) and `k` is odd,
then `μ[X ^ k] = 0`. -/
theorem result_2_20_odd_moments_symmetry {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hsym : IdentDistrib X (-X) μ μ) {k : ℕ} (hk : Odd k) :
    μ[X ^ k] = 0 := by
  have hcomp : IdentDistrib ((fun x : ℝ => x ^ k) ∘ X) ((fun x : ℝ => x ^ k) ∘ (-X)) μ μ :=
    hsym.comp (measurable_id.pow_const k)
  have heq : ∫ ω, X ω ^ k ∂μ = ∫ ω, (-X ω) ^ k ∂μ := hcomp.integral_eq
  have hodd : (fun ω => (-X ω) ^ k) = fun ω => -(X ω ^ k) := by
    ext ω
    exact hk.neg_pow (X ω)
  rw [hodd, integral_neg] at heq
  change ∫ ω, X ω ^ k ∂μ = 0
  linarith

/-- PSE Theorem 2.16.
If `X` is symmetrically distributed about zero, `g : ℝ → ℝ` is Borel measurable and odd
(`∀ x, g (-x) = -g x`), and `g ∘ X` is integrable, then `μ[g ∘ X] = 0`. -/
theorem theorem_2_16 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {g : ℝ → ℝ}
    (hsym : IdentDistrib X (-X) μ μ) (hg : Measurable g) (hodd : ∀ x, g (-x) = -g x)
    (hint : Integrable (g ∘ X) μ) :
    μ[g ∘ X] = 0 := by
  let _ := hint
  have hcomp : IdentDistrib (g ∘ X) (g ∘ (-X)) μ μ := hsym.comp hg
  have heq : ∫ ω, g (X ω) ∂μ = ∫ ω, g (-X ω) ∂μ := hcomp.integral_eq
  simp_rw [hodd, integral_neg] at heq
  change ∫ ω, g (X ω) ∂μ = 0
  linarith

/-! ### Section 2.21: Truncated Distributions -/

/-- PSE Result (2.21 means of truncated distributions).
Upper-truncated conditional mean: for `X` integrable on `{X ≤ c}` (one-sided integrability only,
so `E X` itself may be infinite) and `0 < μ (X ⁻¹' Iic c)`,
`∫ X ∂(μ[|X ⁻¹' Iic c]) = (μ.real (X ⁻¹' Iic c))⁻¹ * ∫ ω in X ⁻¹' Iic c, X ω ∂μ`. -/
theorem result_2_21_means_truncated_distributions_upper {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ}
    (hX : IntegrableOn X (X ⁻¹' Iic c) μ) (h : 0 < μ (X ⁻¹' Iic c)) :
    (∫ ω, X ω ∂(μ[|X ⁻¹' Iic c])) =
      (μ.real (X ⁻¹' Iic c))⁻¹ * ∫ ω in X ⁻¹' Iic c, X ω ∂μ := by
  let _ := hX
  let _ := h
  rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
    measureReal_def]

/-- PSE Result (2.21 means of truncated distributions).
Lower-truncated conditional mean: for `X` integrable on `{X ≥ c}` (one-sided integrability) and
`0 < μ (X ⁻¹' Ici c)`,
`∫ X ∂(μ[|X ⁻¹' Ici c]) = (μ.real (X ⁻¹' Ici c))⁻¹ * ∫ ω in X ⁻¹' Ici c, X ω ∂μ`. -/
theorem result_2_21_means_truncated_distributions_lower {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ}
    (hX : IntegrableOn X (X ⁻¹' Ici c) μ) (h : 0 < μ (X ⁻¹' Ici c)) :
    (∫ ω, X ω ∂(μ[|X ⁻¹' Ici c])) =
      (μ.real (X ⁻¹' Ici c))⁻¹ * ∫ ω in X ⁻¹' Ici c, X ω ∂μ := by
  let _ := hX
  let _ := h
  rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
    measureReal_def]

/-- PSE Result (2.21 means of truncated distributions).
Combined upper (`X ≤ c`) and lower (`X ≥ c`) truncated mean formulas. -/
theorem result_2_21_means_truncated_distributions {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Integrable X μ) (c : ℝ) :
    (0 < μ (X ⁻¹' Iic c) →
      (∫ ω, X ω ∂(μ[|X ⁻¹' Iic c])) =
        (μ.real (X ⁻¹' Iic c))⁻¹ * ∫ ω in X ⁻¹' Iic c, X ω ∂μ) ∧
    (0 < μ (X ⁻¹' Ici c) →
      (∫ ω, X ω ∂(μ[|X ⁻¹' Ici c])) =
        (μ.real (X ⁻¹' Ici c))⁻¹ * ∫ ω in X ⁻¹' Ici c, X ω ∂μ) :=
  ⟨result_2_21_means_truncated_distributions_upper hX.integrableOn,
   result_2_21_means_truncated_distributions_lower hX.integrableOn⟩

/-! ### Section 2.22: Censored Distributions -/

/-- PSE Result (2.22 distribution and mean under censoring).
Upper-censored law: for `X* = min(X, c)`, the law decomposes into the unconstrained restriction
`(μ.map X).restrict (Iio c)` plus an atom of mass `μ {ω | c ≤ X ω}` at `c`. -/
theorem result_2_22_distribution_mean_censoring_upper_law {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} (hX : AEMeasurable X μ) (c : ℝ) :
    μ.map (fun ω => min (X ω) c) =
      (μ.map X).restrict (Iio c) + μ {ω | c ≤ X ω} • Measure.dirac c := by
  have hmin_meas : Measurable (fun x : ℝ => min x c) := measurable_id.min measurable_const
  have hcomp : (fun ω => min (X ω) c) = (fun x : ℝ => min x c) ∘ X := rfl
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hmin_meas.aemeasurable hX]
  ext B hBm
  rw [Measure.map_apply hmin_meas hBm, Measure.add_apply, Measure.restrict_apply hBm,
    Measure.smul_apply, Measure.dirac_apply' _ hBm, smul_eq_mul,
    show {ω : Ω | c ≤ X ω} = X ⁻¹' Ici c from rfl,
    ← Measure.map_apply_of_aemeasurable hX measurableSet_Ici]
  have hpre : (fun x : ℝ => min x c) ⁻¹' B = (B ∩ Set.Iio c) ∪ {x : ℝ | c ≤ x ∧ c ∈ B} := by
    ext x
    rcases lt_or_ge x c with hxc | hcx
    · simp [min_eq_left hxc.le, hxc, not_le_of_gt hxc]
    · simp [hcx, not_lt_of_ge hcx]
  by_cases hcB : c ∈ B
  · have hset : {x : ℝ | c ≤ x ∧ c ∈ B} = Set.Ici c := by ext x; simp [hcB]
    have hdisj : Disjoint (B ∩ Set.Iio c) (Set.Ici c) :=
      disjoint_left.mpr fun x hx1 hx2 =>
        not_le_of_gt (Set.mem_Iio.mp hx1.2) (Set.mem_Ici.mp hx2)
    rw [hpre, hset, measure_union hdisj measurableSet_Ici,
      Set.indicator_of_mem hcB, Pi.one_apply, mul_one]
  · have hset : {x : ℝ | c ≤ x ∧ c ∈ B} = ∅ := by ext x; simp [hcB]
    rw [hpre, hset, Set.union_empty, Set.indicator_of_notMem hcB, mul_zero, add_zero]

/-- PSE Result (2.22 distribution and mean under censoring).
Upper-censored expectation: `μ[min(X, c)] = ∫ ω in {X < c}, X ω ∂μ + c * μ.real {X ≥ c}`, for
`X` integrable on `{X < c}` only (one-sided integrability). -/
theorem result_2_22_distribution_mean_censoring_upper_mean {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hXm : AEMeasurable X μ) (c : ℝ)
    (hXi : IntegrableOn X {ω | X ω < c} μ) :
    μ[fun ω => min (X ω) c] = (∫ ω in {ω | X ω < c}, X ω ∂μ) + c * μ.real {ω | c ≤ X ω} := by
  set s : Set Ω := X ⁻¹' Iio c
  have hs : NullMeasurableSet s μ := hXm.nullMeasurableSet_preimage measurableSet_Iio
  have h1 : IntegrableOn (fun ω => min (X ω) c) s μ := by
    refine hXi.congr_fun_ae ?_
    filter_upwards [ae_restrict_mem₀ hs] with ω hω
    exact (min_eq_left (le_of_lt hω)).symm
  have h2 : IntegrableOn (fun ω => min (X ω) c) sᶜ μ := by
    refine ((integrable_const c).integrableOn).congr_fun_ae ?_
    filter_upwards [ae_restrict_mem₀ hs.compl] with ω hω
    exact (min_eq_right (not_lt.mp (show ¬ X ω < c from hω))).symm
  have hmin_int : Integrable (fun ω => min (X ω) c) μ := by
    have := h1.union h2
    rwa [union_compl_self, integrableOn_univ] at this
  rw [← integral_add_compl₀ hs hmin_int]
  have e1 : (∫ ω in s, min (X ω) c ∂μ) = ∫ ω in {ω | X ω < c}, X ω ∂μ :=
    setIntegral_congr_fun₀ hs fun ω hω => min_eq_left (le_of_lt hω)
  have e2 : (∫ ω in sᶜ, min (X ω) c ∂μ) = c * μ.real {ω | c ≤ X ω} := by
    have hcongr : (∫ ω in sᶜ, min (X ω) c ∂μ) = ∫ _ in sᶜ, c ∂μ :=
      setIntegral_congr_fun₀ hs.compl fun ω hω => min_eq_right (not_lt.mp hω)
    have hcompl : sᶜ = {ω | c ≤ X ω} := by ext ω; simp [s]
    rw [hcongr, setIntegral_const, smul_eq_mul, mul_comm, hcompl]
  rw [e1, e2]

/-- PSE Result (2.22 distribution and mean under censoring).
Lower-censored law: for `X* = max(X, c)`, the law decomposes into `(μ.map X).restrict (Ioi c)`
plus an atom of mass `μ {ω | X ω ≤ c}` at `c`. -/
theorem result_2_22_distribution_mean_censoring_lower_law {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} (hX : AEMeasurable X μ) (c : ℝ) :
    μ.map (fun ω => max (X ω) c) =
      (μ.map X).restrict (Ioi c) + μ {ω | X ω ≤ c} • Measure.dirac c := by
  have hmax_meas : Measurable (fun x : ℝ => max x c) := measurable_id.max measurable_const
  have hcomp : (fun ω => max (X ω) c) = (fun x : ℝ => max x c) ∘ X := rfl
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hmax_meas.aemeasurable hX]
  ext B hBm
  rw [Measure.map_apply hmax_meas hBm, Measure.add_apply, Measure.restrict_apply hBm,
    Measure.smul_apply, Measure.dirac_apply' _ hBm, smul_eq_mul,
    show {ω : Ω | X ω ≤ c} = X ⁻¹' Iic c from rfl,
    ← Measure.map_apply_of_aemeasurable hX measurableSet_Iic]
  have hpre : (fun x : ℝ => max x c) ⁻¹' B = (B ∩ Set.Ioi c) ∪ {x : ℝ | x ≤ c ∧ c ∈ B} := by
    ext x
    rcases lt_or_ge c x with hcx | hxc
    · simp [max_eq_left hcx.le, hcx, not_le_of_gt hcx]
    · simp [hxc, not_lt_of_ge hxc]
  by_cases hcB : c ∈ B
  · have hset : {x : ℝ | x ≤ c ∧ c ∈ B} = Set.Iic c := by ext x; simp [hcB]
    have hdisj : Disjoint (B ∩ Set.Ioi c) (Set.Iic c) :=
      disjoint_left.mpr fun x hx1 hx2 =>
        not_le_of_gt (Set.mem_Ioi.mp hx1.2) (Set.mem_Iic.mp hx2)
    rw [hpre, hset, measure_union hdisj measurableSet_Iic,
      Set.indicator_of_mem hcB, Pi.one_apply, mul_one]
  · have hset : {x : ℝ | x ≤ c ∧ c ∈ B} = ∅ := by ext x; simp [hcB]
    rw [hpre, hset, Set.union_empty, Set.indicator_of_notMem hcB, mul_zero, add_zero]

/-- PSE Result (2.22 distribution and mean under censoring).
Lower-censored expectation: `μ[max(X, c)] = ∫ ω in {X > c}, X ω ∂μ + c * μ.real {X ≤ c}`, for
`X` integrable on `{X > c}` only (one-sided integrability). -/
theorem result_2_22_distribution_mean_censoring_lower_mean {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hXm : AEMeasurable X μ) (c : ℝ)
    (hXi : IntegrableOn X {ω | c < X ω} μ) :
    μ[fun ω => max (X ω) c] = (∫ ω in {ω | c < X ω}, X ω ∂μ) + c * μ.real {ω | X ω ≤ c} := by
  set s : Set Ω := X ⁻¹' Ioi c
  have hs : NullMeasurableSet s μ := hXm.nullMeasurableSet_preimage measurableSet_Ioi
  have h1' : IntegrableOn (fun ω => max (X ω) c) s μ := by
    refine hXi.congr_fun_ae ?_
    filter_upwards [ae_restrict_mem₀ hs] with ω hω
    exact (max_eq_left (le_of_lt hω)).symm
  have h2' : IntegrableOn (fun ω => max (X ω) c) sᶜ μ := by
    refine ((integrable_const c).integrableOn).congr_fun_ae ?_
    filter_upwards [ae_restrict_mem₀ hs.compl] with ω hω
    exact (max_eq_right (not_lt.mp (show ¬ c < X ω from hω))).symm
  have hmax_int : Integrable (fun ω => max (X ω) c) μ := by
    have := h1'.union h2'
    rwa [union_compl_self, integrableOn_univ] at this
  rw [← integral_add_compl₀ hs hmax_int]
  have h1 : (∫ ω in s, max (X ω) c ∂μ) = ∫ ω in {ω | c < X ω}, X ω ∂μ :=
    setIntegral_congr_fun₀ hs fun ω hω => max_eq_left (le_of_lt hω)
  have h2 : (∫ ω in sᶜ, max (X ω) c ∂μ) = c * μ.real {ω | X ω ≤ c} := by
    have hcongr : (∫ ω in sᶜ, max (X ω) c ∂μ) = ∫ _ in sᶜ, c ∂μ :=
      setIntegral_congr_fun₀ hs.compl fun ω hω => max_eq_right (not_lt.mp hω)
    have hcompl : sᶜ = {ω | X ω ≤ c} := by ext ω; simp [s]
    rw [hcongr, setIntegral_const, smul_eq_mul, mul_comm, hcompl]
  rw [h1, h2]

/-- PSE Result (2.22 distribution and mean under censoring).
Combined law and mean decompositions under upper censoring (`min(X, c)`) and lower censoring
(`max(X, c)`). -/
theorem result_2_22_distribution_mean_censoring {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Integrable X μ) (c : ℝ) :
    (μ.map (fun ω => min (X ω) c) =
      (μ.map X).restrict (Iio c) + μ {ω | c ≤ X ω} • Measure.dirac c) ∧
    (μ[fun ω => min (X ω) c] = (∫ ω in {ω | X ω < c}, X ω ∂μ) + c * μ.real {ω | c ≤ X ω}) ∧
    (μ.map (fun ω => max (X ω) c) =
      (μ.map X).restrict (Ioi c) + μ {ω | X ω ≤ c} • Measure.dirac c) ∧
    (μ[fun ω => max (X ω) c] = (∫ ω in {ω | c < X ω}, X ω ∂μ) + c * μ.real {ω | X ω ≤ c}) :=
  ⟨result_2_22_distribution_mean_censoring_upper_law hX.aemeasurable c,
   result_2_22_distribution_mean_censoring_upper_mean hX.aemeasurable c hX.integrableOn,
   result_2_22_distribution_mean_censoring_lower_law hX.aemeasurable c,
   result_2_22_distribution_mean_censoring_lower_mean hX.aemeasurable c hX.integrableOn⟩

end Hansen_PSE.Ch02
