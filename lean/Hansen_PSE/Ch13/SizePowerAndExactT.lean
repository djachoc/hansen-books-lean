import Hansen_PSE.Common.StudentT
import Hansen_PSE.Ch06
import StatLean.HypothesisTesting.Tests.Defs
import StatLean.HypothesisTesting.Tests.PValue
import StatLean.HypothesisTesting.ForMathlib.QuantileFunction
import StatLean.HypothesisTesting.Bootstrap.Consistency

/-!
PSE Chapter 13: Hypothesis Testing, Size, Power, Critical Values, Exact t-Test, and p-Values.

Formalizes shared Chapter 13 testing definitions (`asymptoticSize`, `uniformSize`,
`uniformAsymptoticSize`, `tStat`, `sampleTStat`, `cdfPseudoInverse_eq_quantile`) and six
results:
* `result_13_5_one_sided_power_size`: Result (13.5 one-sided power and size).
* `theorem_13_1`: Theorem 13.1 (quantile critical value for upper-tailed tests).
* `result_13_6_two_sided_critical_value`: Result (13.6 two-sided critical value).
* `result_13_7_interpretation_nonrejection`: Result (13.7 interpretation of nonrejection).
* `theorem_13_2` (+ `theorem_13_2_similar`): Theorem 13.2 (exact finite-sample size of the normal
  t-test and similarity across `σ² > 0`).
* `result_13_15_p_value_rejection_rule`: Result (13.15 p-value rejection rule).
-/

set_option autoImplicit false

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Topology

namespace Hansen_PSE.Ch13

/-- PSE Definition 13.9.
Asymptotic size of a sequence of tests `φ n : 𝓧 n → ℝ` under null sample laws `P n`, defined as
`limsup_{n → ∞} E_{P n}[φ n]`. -/
def asymptoticSize {𝓧 : ℕ → Type*} [∀ n, MeasurableSpace (𝓧 n)]
    (P : ∀ n, Measure (𝓧 n)) (φ : ∀ n, 𝓧 n → ℝ) : ℝ :=
  Filter.limsup (fun n => StatLean.HypothesisTesting.powerAgainst (P n) (φ n)) atTop

/-- PSE Definition 13.10.
Uniform size `sup_{θ ∈ Θ₀} E_{P θ}[φ]` of a test `φ` over a composite null class `Θ₀`, indexed over
the subtype `Θ₀`. For an empty null class the real supremum evaluates to zero. -/
def uniformSize {Θ 𝓧 : Type*} [MeasurableSpace 𝓧]
    (P : Θ → Measure 𝓧) (Θ₀ : Set Θ) (φ : 𝓧 → ℝ) : ℝ :=
  ⨆ θ : Θ₀, StatLean.HypothesisTesting.power P φ θ.1

/-- PSE Result (13.17 uniform size control for the t-ratio).
Uniform asymptotic size `limsup_{n → ∞} sup_{θ ∈ Θ₀} E_{P n θ}[φ n]` of a sequence of tests `φ n`
over a composite null class `Θ₀`. -/
def uniformAsymptoticSize {Θ : Type*} {𝓧 : ℕ → Type*} [∀ n, MeasurableSpace (𝓧 n)]
    (P : ∀ n, Θ → Measure (𝓧 n)) (Θ₀ : Set Θ) (φ : ∀ n, 𝓧 n → ℝ) : ℝ :=
  Filter.limsup (fun n => uniformSize (P n) Θ₀ (φ n)) atTop

/-- PSE Theorem 13.2.
One-sample t-statistic `√n * (X̄_n - μ₀) / s_n` with sample standard deviation `s_n` of divisor
`n - 1` (defaulting to `0` on `{s_n = 0}` via real division). -/
def tStat {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (μ₀ : ℝ) (ω : Ω) : ℝ :=
  Real.sqrt n * (Hansen_PSE.Ch06.sampleMean X ω - μ₀) / Hansen_PSE.Ch06.sampleStdDev X ω

/-- PSE Theorem 13.2.
Coordinate-space one-sample t-statistic on `Fin n → ℝ` for testing mean `μ₀`. -/
def sampleTStat (n : ℕ) (μ₀ : ℝ) (x : Fin n → ℝ) : ℝ :=
  tStat (fun i y => y i) μ₀ x

/-- PSE Theorem 13.1.
Unification of `StatLean.HypothesisTesting.cdfPseudoInverse` and
`StatLean.HypothesisTesting.quantile`: both are definitionally `sInf {t : ℝ | p ≤ F t}`. -/
@[simp]
theorem cdfPseudoInverse_eq_quantile (F : ℝ → ℝ) (p : ℝ) :
    StatLean.HypothesisTesting.cdfPseudoInverse F p =
      StatLean.HypothesisTesting.quantile F p :=
  rfl

/-- PSE Result (13.5 one-sided power and size).
For probability laws `μ` (null law of `T`) and `ν` (alternative law of `T`) on `ℝ`, the upper-tail
rejection probability satisfies `ν (Ioi c) = 1 - cdf ν c` and `μ (Ioi c) = 1 - cdf μ c`. The size
`c ↦ μ.real (Ioi c)` is antitone in the critical value `c`, and the Type II error `c ↦ cdf ν c` is
monotone in `c`. -/
theorem result_13_5_one_sided_power_size (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (∀ c : ℝ, ν.real (Ioi c) = 1 - ProbabilityTheory.cdf ν c) ∧
      (∀ c : ℝ, μ.real (Ioi c) = 1 - ProbabilityTheory.cdf μ c) ∧
      Antitone (fun c : ℝ => μ.real (Ioi c)) ∧
      Monotone (ProbabilityTheory.cdf ν) := by
  have htail : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (c : ℝ),
      ρ.real (Ioi c) = 1 - ProbabilityTheory.cdf ρ c := by
    intro ρ _ c
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ProbabilityTheory.cdf_eq_real]
  refine ⟨htail ν, htail μ, ?_, ProbabilityTheory.monotone_cdf ν⟩
  intro a b hab
  dsimp only
  rw [htail μ a, htail μ b]
  linarith [ProbabilityTheory.monotone_cdf μ hab]

private lemma cdf_sublevel_nonempty_and_bddBelow (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    {y : ℝ | p ≤ ProbabilityTheory.cdf μ y}.Nonempty ∧
      BddBelow {y : ℝ | p ≤ ProbabilityTheory.cdf μ y} := by
  set F : ℝ → ℝ := ⇑(ProbabilityTheory.cdf μ)
  have hFcdf : StatLean.HypothesisTesting.IsCDF F := by
    have heq : F = fun x => (μ (Iic x)).toReal := by
      funext x
      change ProbabilityTheory.cdf μ x = _
      rw [ProbabilityTheory.cdf_eq_real, measureReal_def]
    rw [heq]
    exact StatLean.HypothesisTesting.isCDF_toReal_measure_Iic μ
  exact ⟨StatLean.HypothesisTesting.sublevel_nonempty hFcdf hp1,
    StatLean.HypothesisTesting.sublevel_bddBelow hFcdf hp0⟩

/-- PSE Theorem 13.1.
For any probability law `μ` on `ℝ` and `α ∈ (0, 1)`, let `c = quantile (cdf μ) (1 - α)`. Then:
1. `μ.real (Ioi c) ≤ α` (valid level `α` without continuity assumptions on `cdf μ`),
2. `μ.real (Ioi c) = α ↔ 1 - α ∈ range (cdf μ)`,
3. in particular, if `cdf μ` is continuous at `c`, then `μ.real (Ioi c) = α`. -/
theorem theorem_13_1 (μ : Measure ℝ) [IsProbabilityMeasure μ] {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    let c := StatLean.HypothesisTesting.quantile (⇑(ProbabilityTheory.cdf μ)) (1 - α)
    μ.real (Ioi c) ≤ α ∧
      (μ.real (Ioi c) = α ↔ 1 - α ∈ range (⇑(ProbabilityTheory.cdf μ))) ∧
      (ContinuousAt (⇑(ProbabilityTheory.cdf μ)) c → μ.real (Ioi c) = α) := by
  dsimp only
  set F : ℝ → ℝ := ⇑(ProbabilityTheory.cdf μ)
  set c : ℝ := StatLean.HypothesisTesting.quantile F (1 - α)
  obtain ⟨hne, hbdd⟩ := cdf_sublevel_nonempty_and_bddBelow μ (p := 1 - α) (by linarith) (by linarith)
  have hmono : Monotone F := ProbabilityTheory.monotone_cdf μ
  have hrc : ∀ y : ℝ, ContinuousWithinAt F (Ici y) y :=
    fun y => (ProbabilityTheory.cdf μ).right_continuous y
  have hgalois : ∀ x : ℝ, c ≤ x ↔ 1 - α ≤ F x :=
    fun x => StatLean.HypothesisTesting.quantile_le_iff hmono hrc hne hbdd
  have hFc_ge : 1 - α ≤ F c := (hgalois c).mp le_rfl
  have htail : μ.real (Ioi c) = 1 - F c :=
    (result_13_5_one_sided_power_size μ μ).2.1 c
  have hle : μ.real (Ioi c) ≤ α := by linarith
  refine ⟨hle, ?_, ?_⟩
  · constructor
    · intro heq
      exact ⟨c, by linarith⟩
    · rintro ⟨x₀, hx₀⟩
      have hcx : c ≤ x₀ := (hgalois x₀).mpr hx₀.symm.le
      have hFc_le : F c ≤ 1 - α := (hmono hcx).trans hx₀.le
      have hFc_eq : F c = 1 - α := le_antisymm hFc_le hFc_ge
      linarith
  · intro hcont
    have hlt_left : ∀ y : ℝ, y < c → F y < 1 - α := by
      intro y hy
      by_contra h
      exact not_le_of_gt hy ((hgalois y).mpr (not_lt.mp h))
    have htend : Tendsto F (𝓝[<] c) (𝓝 (F c)) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hFc_le : F c ≤ 1 - α := by
      refine le_of_tendsto htend ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (hlt_left y hy).le
    have hFc_eq : F c = 1 - α := le_antisymm hFc_le hFc_ge
    linarith

/-- PSE Theorem 13.1.
Boundary-randomized exact size at the quantile critical value: for any probability law `μ` on `ℝ`
and `α ∈ (0, 1)`, with `c = quantile (cdf μ) (1 - α)` and
`γ = (cdf μ c - (1 - α)) / μ{c}` (junk `0` when `μ{c} = 0`), one has `γ ∈ [0, 1]` and
`μ(c, ∞) + γ μ{c} = α`. -/
theorem theorem_13_1_randomized (μ : Measure ℝ) [IsProbabilityMeasure μ] {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    let c := StatLean.HypothesisTesting.quantile (⇑(ProbabilityTheory.cdf μ)) (1 - α)
    let γ := (ProbabilityTheory.cdf μ c - (1 - α)) / μ.real {c}
    0 ≤ γ ∧ γ ≤ 1 ∧ μ.real (Ioi c) + γ * μ.real {c} = α := by
  dsimp only
  set G := ProbabilityTheory.cdf μ with hG
  set F : ℝ → ℝ := ⇑G with hF
  set c : ℝ := StatLean.HypothesisTesting.quantile F (1 - α) with hc
  have hmono : Monotone F := ProbabilityTheory.monotone_cdf μ
  have hrc : ∀ y : ℝ, ContinuousWithinAt F (Ici y) y := fun y => G.right_continuous y
  have hne : {y : ℝ | 1 - α ≤ F y}.Nonempty := by
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      ((ProbabilityTheory.tendsto_cdf_atTop μ).eventually_const_lt (show 1 - α < 1 by linarith))
    exact ⟨M, (hM M le_rfl).le⟩
  have hbdd : BddBelow {y : ℝ | 1 - α ≤ F y} := by
    obtain ⟨b, hb⟩ := eventually_atBot.mp
      ((ProbabilityTheory.tendsto_cdf_atBot μ).eventually_lt_const
        (show (0 : ℝ) < 1 - α by linarith))
    refine ⟨b, fun y hy => ?_⟩
    by_contra h
    exact absurd (hb y (not_le.mp h).le) (not_lt.mpr hy)
  have hgalois : ∀ x : ℝ, c ≤ x ↔ 1 - α ≤ F x :=
    fun x => StatLean.HypothesisTesting.quantile_le_iff hmono hrc hne hbdd
  have hFc : 1 - α ≤ F c := (hgalois c).mp le_rfl
  have hlt_left : ∀ y : ℝ, y < c → F y < 1 - α := by
    intro y hy
    by_contra h
    exact not_le_of_gt hy ((hgalois y).mpr (not_lt.mp h))
  have htail : μ.real (Ioi c) = 1 - F c := (result_13_5_one_sided_power_size μ μ).2.1 c
  set L : ℝ := Function.leftLim F c with hL
  have hLle : L ≤ F c := hmono.leftLim_le le_rfl
  have hLbound : L ≤ 1 - α := by
    have htend : Tendsto F (𝓝[<] c) (𝓝 L) := hmono.tendsto_leftLim c
    refine le_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hlt_left y hy).le
  have hsing : μ.real {c} = F c - L := by
    rw [measureReal_def, ← ProbabilityTheory.measure_cdf (μ := μ), G.measure_singleton c,
      ENNReal.toReal_ofReal (by linarith)]
  rw [hsing]
  rcases eq_or_lt_of_le (sub_nonneg.mpr hLle) with hj0 | hjpos
  · rw [← hj0, div_zero, mul_zero, add_zero, htail]
    exact ⟨le_rfl, zero_le_one, by linarith⟩
  · refine ⟨div_nonneg (by linarith) hjpos.le, (div_le_one hjpos).mpr (by linarith), ?_⟩
    rw [htail, div_mul_cancel₀ _ hjpos.ne']
    ring

private lemma measure_Iio_neg_eq_Ioi_of_map_neg (μ : Measure ℝ) (hsym : μ.map Neg.neg = μ) (t : ℝ) :
    μ (Iio (-t)) = μ (Ioi t) := by
  conv_lhs => rw [← hsym]
  rw [Measure.map_apply measurable_neg measurableSet_Iio]
  congr 1
  ext x
  simp

/-- PSE Result (13.6 two-sided critical value).
For a symmetric probability measure `μ` on `ℝ` (`μ.map Neg.neg = μ`) and `α ∈ (0, 1)`, let
`c = quantile (cdf μ) (1 - α / 2)`. Then `0 ≤ c`, `μ.real {x | c < |x|} = 2 * (1 - cdf μ c) ≤ α`,
and equality `μ.real {x | c < |x|} = α` holds whenever `cdf μ` is continuous at `c`. -/
theorem result_13_6_two_sided_critical_value (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsym : μ.map Neg.neg = μ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let c := StatLean.HypothesisTesting.quantile (⇑(ProbabilityTheory.cdf μ)) (1 - α / 2)
    0 ≤ c ∧
      μ.real {x : ℝ | c < |x|} = 2 * (1 - ProbabilityTheory.cdf μ c) ∧
      2 * (1 - ProbabilityTheory.cdf μ c) ≤ α ∧
      (ContinuousAt (⇑(ProbabilityTheory.cdf μ)) c → μ.real {x : ℝ | c < |x|} = α) := by
  dsimp only
  set F : ℝ → ℝ := ⇑(ProbabilityTheory.cdf μ)
  set c : ℝ := StatLean.HypothesisTesting.quantile F (1 - α / 2)
  have hα2_0 : 0 < α / 2 := by linarith
  have hα2_1 : α / 2 < 1 := by linarith
  obtain ⟨hne, _hbdd⟩ := cdf_sublevel_nonempty_and_bddBelow μ (p := 1 - α / 2) (by linarith) (by linarith)
  have hIio0_eq : μ.real (Iio 0) = μ.real (Ioi 0) := by
    have h := measure_Iio_neg_eq_Ioi_of_map_neg μ hsym 0
    simp only [neg_zero] at h
    simp [measureReal_def, h]
  have hIio0_le : μ.real (Iio 0) ≤ 1 / 2 := by
    have hdisj : Disjoint (Iio (0 : ℝ)) (Ioi 0) :=
      disjoint_left.mpr fun x hx1 hx2 => lt_asymm (mem_Iio.mp hx1) (mem_Ioi.mp hx2)
    have hunion : μ.real (Iio 0) + μ.real (Ioi 0) ≤ 1 := by
      rw [← measureReal_union hdisj measurableSet_Ioi]
      exact measureReal_le_one
    linarith
  have hc_nonneg : 0 ≤ c := by
    refine le_csInf hne fun y hy => ?_
    simp only [Set.mem_ofPred_eq] at hy
    by_contra hy_neg
    have hylt : y < 0 := not_le.mp hy_neg
    have hFy_le : F y ≤ μ.real (Iio 0) := by
      change ProbabilityTheory.cdf μ y ≤ _
      rw [ProbabilityTheory.cdf_eq_real]
      exact measureReal_mono fun z hz => lt_of_le_of_lt hz hylt
    linarith
  have hset_eq : {x : ℝ | c < |x|} = Iio (-c) ∪ Ioi c := by
    ext x
    simp only [Set.mem_ofPred_eq, lt_abs, mem_union, mem_Iio, mem_Ioi]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl (by linarith)
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl h
  have hdisj_c : Disjoint (Iio (-c)) (Ioi c) :=
    disjoint_left.mpr fun x hx1 hx2 => by linarith [mem_Iio.mp hx1, mem_Ioi.mp hx2]
  have hsym_c : μ.real (Iio (-c)) = μ.real (Ioi c) := by
    simp [measureReal_def, measure_Iio_neg_eq_Ioi_of_map_neg μ hsym c]
  have htail_c : μ.real (Ioi c) = 1 - F c :=
    (result_13_5_one_sided_power_size μ μ).2.1 c
  have hprob_eq : μ.real {x : ℝ | c < |x|} = 2 * (1 - F c) := by
    rw [hset_eq, measureReal_union hdisj_c measurableSet_Ioi, hsym_c, htail_c]
    ring
  obtain ⟨h1_le, _, h1_cont⟩ := theorem_13_1 μ hα2_0 hα2_1
  change μ.real (Ioi c) ≤ α / 2 at h1_le
  change ContinuousAt F c → μ.real (Ioi c) = α / 2 at h1_cont
  refine ⟨hc_nonneg, hprob_eq, by linarith, fun hcont => ?_⟩
  have heq := h1_cont hcont
  linarith

/-- PSE Result (13.6 two-sided critical value).
Exactness characterization: for a symmetric probability law `μ` on `ℝ` and `α ∈ (0, 1)`, with
`c = quantile (cdf μ) (1 - α / 2)`, the two-sided size `μ{x | c < |x|}` equals `α` if and only if
`1 - α / 2` lies in the range of `cdf μ`. -/
theorem result_13_6_two_sided_critical_value_iff (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsym : μ.map Neg.neg = μ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let c := StatLean.HypothesisTesting.quantile (⇑(ProbabilityTheory.cdf μ)) (1 - α / 2)
    (μ.real {x : ℝ | c < |x|} = α ↔ 1 - α / 2 ∈ range (⇑(ProbabilityTheory.cdf μ))) := by
  dsimp only
  set F : ℝ → ℝ := ⇑(ProbabilityTheory.cdf μ) with hF
  set c : ℝ := StatLean.HypothesisTesting.quantile F (1 - α / 2) with hc
  have h6 := result_13_6_two_sided_critical_value μ hsym hα0 hα1
  have h1 := theorem_13_1 μ (α := α / 2) (by linarith) (by linarith)
  have htail : μ.real (Ioi c) = 1 - F c := (result_13_5_one_sided_power_size μ μ).2.1 c
  have hprob : μ.real {x : ℝ | c < |x|} = 2 * (1 - F c) := by
    obtain ⟨_, h, _, _⟩ := h6
    exact h
  have hiff : μ.real (Ioi c) = α / 2 ↔ 1 - α / 2 ∈ range F := by
    obtain ⟨_, h, _⟩ := h1
    exact h
  rw [← hiff, hprob, htail]
  constructor <;> intro h <;> linarith

/-- PSE Result (13.7 interpretation of nonrejection).
If the acceptance region `S₀` has probability `1 - α` (`α < 1`) under the null product measure
`F₀^n` and `F₀^n ≪ F^n`, then `S₀` has strictly positive probability under `F^n`. -/
theorem result_13_7_interpretation_nonrejection {n : ℕ} (F₀ F : Measure ℝ)
    [IsProbabilityMeasure F₀] [IsProbabilityMeasure F]
    {S₀ : Set (Fin n → ℝ)} {α : ℝ} (hα : α < 1)
    (hS₀ : (Measure.pi fun _ : Fin n => F₀).real S₀ = 1 - α)
    (hac : Measure.pi (fun _ : Fin n => F₀) ≪ Measure.pi (fun _ : Fin n => F)) :
    0 < (Measure.pi fun _ : Fin n => F).real S₀ := by
  have hpos₀ : 0 < (Measure.pi fun _ : Fin n => F₀).real S₀ := by linarith
  have hne₀ : (Measure.pi fun _ : Fin n => F₀) S₀ ≠ 0 := by
    intro h0
    simp [measureReal_def, h0] at hpos₀
  have hne₁ : (Measure.pi fun _ : Fin n => F) S₀ ≠ 0 := fun h0 => hne₀ (hac h0)
  exact ENNReal.toReal_pos hne₁ (measure_ne_top _ _)

/-- PSE Theorem 13.2.
Exact finite-sample size of the one-sample normal t-tests: for `n ≥ 2` and i.i.d.
`X_i ~ N(μ₀, σ²)` (`v = σ² > 0`), the upper-tailed, lower-tailed, and two-sided t-tests using
`studentT (n - 1)` quantiles all have exact rejection probability `α` for every `v > 0`. -/
theorem theorem_13_2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → ℝ} (hm : ∀ i : Fin n, Measurable (X i))
    {μ₀ : ℝ} {v : ℝ≥0} (hv : 0 < v)
    (hind : iIndepFun X P) (hX : ∀ i : Fin n, HasLaw (X i) (gaussianReal μ₀ v) P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let q := StatLean.HypothesisTesting.quantile
      (⇑(ProbabilityTheory.cdf (Hansen_PSE.Common.studentT ((n : ℝ) - 1))))
    P.real {ω | q (1 - α) < tStat X μ₀ ω} = α ∧
      P.real {ω | tStat X μ₀ ω < q α} = α ∧
      P.real {ω | q (1 - α / 2) < |tStat X μ₀ ω|} = α := by
  dsimp only
  set r : ℝ := (n : ℝ) - 1
  have hr : 0 < r := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  set μT : Measure ℝ := Hansen_PSE.Common.studentT r
  have : IsProbabilityMeasure μT := Hansen_PSE.Common.isProbabilityMeasure_studentT hr
  set F : ℝ → ℝ := ⇑(ProbabilityTheory.cdf μT)
  set q : ℝ → ℝ := StatLean.HypothesisTesting.quantile F
  have hT_meas : Measurable (tStat X μ₀) :=
    (((Hansen_PSE.Ch06.measurable_sampleMean hm).sub_const μ₀).const_mul (Real.sqrt n)).div
      (Hansen_PSE.Ch06.measurable_sampleStdDev hm)
  have hT_law : P.map (tStat X μ₀) = μT :=
    Hansen_PSE.Ch06.theorem_6_13 P hn hm hv hind hX
  have hcont : Continuous F := Hansen_PSE.Common.continuous_cdf_studentT hr
  refine ⟨?_, ?_, ?_⟩
  · have hmap : P.real {ω | q (1 - α) < tStat X μ₀ ω} = μT.real (Ioi (q (1 - α))) := by
      rw [← hT_law, map_measureReal_apply hT_meas measurableSet_Ioi]
      rfl
    rw [hmap]
    exact (theorem_13_1 μT hα0 hα1).2.2 hcont.continuousAt
  · have hmap : P.real {ω | tStat X μ₀ ω < q α} = μT.real (Iio (q α)) := by
      rw [← hT_law, map_measureReal_apply hT_meas measurableSet_Iio]
      rfl
    have hIio_eq : μT.real (Iio (q α)) = F (q α) := by
      change μT.real (Iio (q α)) = ProbabilityTheory.cdf μT (q α)
      rw [ProbabilityTheory.cdf_eq_real, measureReal_def, measureReal_def,
        measure_congr Iio_ae_eq_Iic]
    rw [hmap, hIio_eq]
    exact Hansen_PSE.Common.cdf_quantile_studentT hr hα0 hα1
  · have hmeas_abs : MeasurableSet {t : ℝ | q (1 - α / 2) < |t|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    have hmap : P.real {ω | q (1 - α / 2) < |tStat X μ₀ ω|} =
        μT.real {t : ℝ | q (1 - α / 2) < |t|} := by
      rw [← hT_law, map_measureReal_apply hT_meas hmeas_abs]
      rfl
    rw [hmap]
    exact (result_13_6_two_sided_critical_value μT
      (Hansen_PSE.Common.studentT_map_neg r) hα0 hα1).2.2.2 hcont.continuousAt

/-- PSE Theorem 13.2.
Similarity (`StatLean.HypothesisTesting.IsSimilar`) of the two-sided normal t-test across the
composite null `{(μ, v) : ℝ × ℝ≥0 | μ = μ₀ ∧ 0 < v}`. -/
theorem theorem_13_2_similar {n : ℕ} (hn : 2 ≤ n) (μ₀ : ℝ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    let q := StatLean.HypothesisTesting.quantile
      (⇑(ProbabilityTheory.cdf (Hansen_PSE.Common.studentT ((n : ℝ) - 1)))) (1 - α / 2)
    let P_fam : ℝ × ℝ≥0 → Measure (Fin n → ℝ) :=
      fun p => Measure.pi (fun _ : Fin n => gaussianReal p.1 p.2)
    let Θ₀ : Set (ℝ × ℝ≥0) := {p | p.1 = μ₀ ∧ 0 < p.2}
    let φ : (Fin n → ℝ) → ℝ := Set.indicator {x | q < |sampleTStat n μ₀ x|} 1
    StatLean.HypothesisTesting.IsCriticalFn φ ∧
      StatLean.HypothesisTesting.IsSimilar P_fam Θ₀ α φ := by
  dsimp only
  set q := StatLean.HypothesisTesting.quantile
    (⇑(ProbabilityTheory.cdf (Hansen_PSE.Common.studentT ((n : ℝ) - 1)))) (1 - α / 2)
  have hT_meas : Measurable (sampleTStat n μ₀) :=
    (((Hansen_PSE.Ch06.measurable_sampleMean fun i => measurable_pi_apply i).sub_const μ₀).const_mul
      (Real.sqrt n)).div
      (Hansen_PSE.Ch06.measurable_sampleStdDev fun i => measurable_pi_apply i)
  have hR_meas : MeasurableSet {x : Fin n → ℝ | q < |sampleTStat n μ₀ x|} :=
    measurableSet_lt measurable_const hT_meas.abs
  refine ⟨⟨measurable_const.indicator hR_meas, fun x => ?_⟩, ?_⟩
  · by_cases hx : x ∈ {y : Fin n → ℝ | q < |sampleTStat n μ₀ y|} <;> simp [hx]
  · rintro ⟨μ, v⟩ ⟨rfl, hv⟩
    unfold StatLean.HypothesisTesting.power
    rw [integral_indicator_one hR_meas]
    have hind : iIndepFun (fun (i : Fin n) (x : Fin n → ℝ) => x i)
        (Measure.pi fun _ : Fin n => gaussianReal μ v) :=
      ProbabilityTheory.iIndepFun_pi (fun _ => aemeasurable_id)
    have hX : ∀ i : Fin n, HasLaw (fun x : Fin n → ℝ => x i) (gaussianReal μ v)
        (Measure.pi fun _ : Fin n => gaussianReal μ v) := fun i =>
      ⟨(measurable_pi_apply i).aemeasurable,
        (MeasureTheory.measurePreserving_eval (fun _ : Fin n => gaussianReal μ v) i).map_eq⟩
    exact (theorem_13_2 _ hn (fun i => measurable_pi_apply i) hv hind hX hα0 hα1).2.2

/-- PSE Result (13.15 p-value rejection rule).
For a probability law `μ` on `ℝ` with continuous CDF `G₀ = cdf μ` and `α ∈ (0, 1)`, let
`c = quantile G₀ (1 - α)`. Then:
1. for `μ`-a.e. `t`, `c < t ↔ 1 - G₀ t < α`,
2. if `G₀ t > 1 - α` for every `t > c` (in particular when `G₀` is strictly increasing), then
   `c < t ↔ 1 - G₀ t < α` holds for every `t : ℝ`. -/
theorem result_13_15_p_value_rejection_rule (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hcont : Continuous (ProbabilityTheory.cdf μ)) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let G₀ := ProbabilityTheory.cdf μ
    let c := StatLean.HypothesisTesting.quantile (⇑G₀) (1 - α)
    (∀ᵐ t ∂μ, (c < t ↔ 1 - G₀ t < α)) ∧
      ((∀ t : ℝ, c < t → 1 - α < G₀ t) → ∀ t : ℝ, (c < t ↔ 1 - G₀ t < α)) := by
  dsimp only
  set G₀ := ProbabilityTheory.cdf μ
  set F : ℝ → ℝ := ⇑G₀
  set c : ℝ := StatLean.HypothesisTesting.quantile F (1 - α)
  have hFcdf : StatLean.HypothesisTesting.IsCDF F := by
    have heq : F = fun x => (μ (Iic x)).toReal := by
      funext x
      change ProbabilityTheory.cdf μ x = _
      rw [ProbabilityTheory.cdf_eq_real, measureReal_def]
    rw [heq]
    exact StatLean.HypothesisTesting.isCDF_toReal_measure_Iic μ
  have hGc : G₀ c = 1 - α :=
    StatLean.HypothesisTesting.cdf_quantile_eq hFcdf hcont (by linarith) (by linarith)
  have hmono : Monotone G₀ := ProbabilityTheory.monotone_cdf μ
  have hrev : ∀ t : ℝ, 1 - G₀ t < α → c < t := by
    intro t ht
    by_contra hle
    have hGt_le : G₀ t ≤ G₀ c := hmono (not_lt.mp hle)
    linarith
  refine ⟨?_, ?_⟩
  · set S : Set ℝ := {t : ℝ | c < t ∧ G₀ t ≤ 1 - α}
    suffices hS0 : μ S = 0 by
      refine ae_iff.mpr ?_
      refine measure_mono_null (fun t ht => ?_) hS0
      simp only [Set.mem_ofPred_eq] at ht ⊢
      refine ⟨?_, ?_⟩
      · by_contra hnc
        exact ht ⟨fun h => absurd h hnc, hrev t⟩
      · by_contra hng
        have hg : 1 - G₀ t < α := by linarith [not_le.mp hng]
        exact ht ⟨fun _ => hg, hrev t⟩
    rcases S.eq_empty_or_nonempty with hS | hSne
    · rw [hS, measure_empty]
    · have hSbdd : BddAbove S := by
        obtain ⟨M, hM⟩ := eventually_atTop.mp
          ((ProbabilityTheory.tendsto_cdf_atTop μ).eventually_const_lt (show 1 - α < 1 by linarith))
        refine ⟨M, fun t ht => ?_⟩
        by_contra hgt
        have hlt := hM t (not_le.mp hgt).le
        exact not_lt_of_ge ht.2 hlt
      set b : ℝ := sSup S
      have hsub : S ⊆ Ioc c b := fun t ht => ⟨ht.1, le_csSup hSbdd ht⟩
      have hGb_le : G₀ b ≤ 1 - α := by
        have hclosed : IsClosed {t : ℝ | G₀ t ≤ 1 - α} :=
          isClosed_le hcont continuous_const
        have hb_mem : b ∈ closure S := (Real.isLUB_sSup hSne hSbdd).mem_closure hSne
        exact hclosed.closure_subset_iff.mpr (fun t ht => ht.2) hb_mem
      obtain ⟨t₀, ht₀⟩ := hSne
      have hcb : c ≤ b := le_trans ht₀.1.le (le_csSup hSbdd ht₀)
      have hGb_ge : 1 - α ≤ G₀ b := hGc ▸ hmono hcb
      have hGb_eq : G₀ b = G₀ c := by linarith
      have hIoc0 : μ (Ioc c b) = 0 := by
        rw [← ProbabilityTheory.measure_cdf (μ := μ), G₀.measure_Ioc c b, hGb_eq, sub_self,
          ENNReal.ofReal_zero]
      exact measure_mono_null hsub hIoc0
  · intro hstrict t
    exact ⟨fun hct => by linarith [hstrict t hct], hrev t⟩

/-- PSE Result (13.15 p-value rejection rule).
Exact characterization of pointwise agreement of the two rejection rules: for any probability law
`μ` on `ℝ` (no continuity assumed) and `α ∈ (0, 1)`, with `G₀ = cdf μ` and
`c = quantile G₀ (1 - α)`, the events `{t | c < t}` and `{t | 1 - G₀ t < α}` coincide for every `t`
if and only if `G₀ c = 1 - α` and `G₀ t > 1 - α` for every `t > c`. -/
theorem result_13_15_p_value_rejection_rule_iff (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let G₀ := ProbabilityTheory.cdf μ
    let c := StatLean.HypothesisTesting.quantile (⇑G₀) (1 - α)
    (∀ t : ℝ, (c < t ↔ 1 - G₀ t < α)) ↔ (G₀ c = 1 - α ∧ ∀ t : ℝ, c < t → 1 - α < G₀ t) := by
  dsimp only
  set G₀ := ProbabilityTheory.cdf μ
  set c : ℝ := StatLean.HypothesisTesting.quantile (⇑G₀) (1 - α)
  have hmono : Monotone G₀ := ProbabilityTheory.monotone_cdf μ
  have htail : μ.real (Ioi c) = 1 - G₀ c := (result_13_5_one_sided_power_size μ μ).2.1 c
  have hle : μ.real (Ioi c) ≤ α := by
    obtain ⟨h, _, _⟩ := theorem_13_1 μ hα0 hα1
    exact h
  have hGc_ge : 1 - α ≤ G₀ c := by linarith
  constructor
  · intro h
    have hc_not : ¬ (1 - G₀ c < α) := fun hlt => lt_irrefl c ((h c).mpr hlt)
    refine ⟨le_antisymm (by linarith [not_lt.mp hc_not]) hGc_ge, fun t ht => ?_⟩
    have := (h t).mp ht
    linarith
  · rintro ⟨hGc, hstrict⟩ t
    refine ⟨fun hct => by linarith [hstrict t hct], fun ht => ?_⟩
    by_contra hle'
    have hGt_le : G₀ t ≤ G₀ c := hmono (not_lt.mp hle')
    linarith

/-- PSE Result (13.15 p-value rejection rule).
Version without global continuity: for any probability law `μ` on `ℝ` and `0 < α` with
`G₀ = cdf μ`, `c = quantile G₀ (1 - α)` and `G₀ c = 1 - α` (true when `G₀` is continuous at `c`,
and for `α < 1` exactly when `1 - α ∈ range G₀`):
1. for `μ`-a.e. `t`, `c < t ↔ 1 - G₀ t < α`,
2. if `G₀ t > 1 - α` for every `t > c`, then `c < t ↔ 1 - G₀ t < α` for every `t : ℝ`. -/
theorem result_13_15_p_value_rejection_rule_of_cdf_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {α : ℝ} (hα0 : 0 < α)
    (hGc : ProbabilityTheory.cdf μ
      (StatLean.HypothesisTesting.quantile (⇑(ProbabilityTheory.cdf μ)) (1 - α)) = 1 - α) :
    let G₀ := ProbabilityTheory.cdf μ
    let c := StatLean.HypothesisTesting.quantile (⇑G₀) (1 - α)
    (∀ᵐ t ∂μ, (c < t ↔ 1 - G₀ t < α)) ∧
      ((∀ t : ℝ, c < t → 1 - α < G₀ t) → ∀ t : ℝ, (c < t ↔ 1 - G₀ t < α)) := by
  dsimp only
  set G₀ := ProbabilityTheory.cdf μ
  set c : ℝ := StatLean.HypothesisTesting.quantile (⇑G₀) (1 - α)
  have hmono : Monotone G₀ := ProbabilityTheory.monotone_cdf μ
  have hrev : ∀ t : ℝ, 1 - G₀ t < α → c < t := by
    intro t ht
    by_contra hle
    have hGt_le : G₀ t ≤ G₀ c := hmono (not_lt.mp hle)
    linarith
  refine ⟨?_, ?_⟩
  · set S : Set ℝ := {t : ℝ | c < t ∧ G₀ t ≤ 1 - α}
    suffices hS0 : μ S = 0 by
      refine ae_iff.mpr ?_
      refine measure_mono_null (fun t ht => ?_) hS0
      simp only [Set.mem_ofPred_eq] at ht ⊢
      refine ⟨?_, ?_⟩
      · by_contra hnc
        exact ht ⟨fun h => absurd h hnc, hrev t⟩
      · by_contra hng
        have hg : 1 - G₀ t < α := by linarith [not_le.mp hng]
        exact ht ⟨fun _ => hg, hrev t⟩
    rcases S.eq_empty_or_nonempty with hS | hSne
    · rw [hS, measure_empty]
    · have hSbdd : BddAbove S := by
        obtain ⟨M, hM⟩ := eventually_atTop.mp
          ((ProbabilityTheory.tendsto_cdf_atTop μ).eventually_const_lt
            (show 1 - α < 1 by linarith))
        refine ⟨M, fun t ht => ?_⟩
        by_contra hgt
        have hlt := hM t (not_le.mp hgt).le
        exact not_lt_of_ge ht.2 hlt
      set b : ℝ := sSup S
      have hleft : ∀ y : ℝ, y < b → G₀ y ≤ 1 - α := by
        intro y hy
        obtain ⟨s, hsS, hys⟩ := exists_lt_of_lt_csSup hSne hy
        exact (hmono hys.le).trans hsS.2
      have hLb : Function.leftLim (⇑G₀) b ≤ 1 - α := by
        have htend : Tendsto (⇑G₀) (𝓝[<] b) (𝓝 (Function.leftLim (⇑G₀) b)) :=
          hmono.tendsto_leftLim b
        refine le_of_tendsto htend ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact hleft y hy
      have hIoo : μ (Ioo c b) = 0 := by
        rw [← ProbabilityTheory.measure_cdf (μ := μ), G₀.measure_Ioo, ENNReal.ofReal_eq_zero]
        linarith
      have hb0 : μ (S ∩ {b}) = 0 := by
        by_cases hbS : b ∈ S
        · have hIoc : μ (Ioc c b) = 0 := by
            rw [← ProbabilityTheory.measure_cdf (μ := μ), G₀.measure_Ioc, ENNReal.ofReal_eq_zero]
            linarith [hbS.2]
          refine measure_mono_null (fun t ht => ?_) hIoc
          have htb : t = b := ht.2
          rw [htb]
          exact ⟨hbS.1, le_rfl⟩
        · rw [Set.inter_singleton_eq_empty.mpr hbS, measure_empty]
      have hsub : S ⊆ Ioo c b ∪ (S ∩ {b}) := by
        intro t ht
        rcases eq_or_lt_of_le (le_csSup hSbdd ht) with h | h
        · exact Or.inr ⟨ht, h⟩
        · exact Or.inl ⟨ht.1, h⟩
      exact measure_mono_null hsub (measure_union_null hIoo hb0)
  · intro hstrict t
    exact ⟨fun hct => by linarith [hstrict t hct], hrev t⟩

end Hansen_PSE.Ch13
