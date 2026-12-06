import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.CDF
import Mathlib.Probability.Density
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
PSE Chapter 2, Part 1: Laws, CDFs, Densities, and Transformations (Sections 2.4-2.12).
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Hansen_PSE.Ch02

/-! ### Section 2.4: Transformations of Discrete Random Variables -/

/-- PSE Result (2.4 transformation of a random variable).
If `X : Ω → ℝ` is measurable and `g : ℝ → ℝ` is Borel measurable, then the transformed random
variable `g ∘ X` is measurable. -/
theorem result_2_4_transformation_random_variable {Ω : Type*} [MeasurableSpace Ω]
    {g : ℝ → ℝ} {X : Ω → ℝ} (hg : Measurable g) (hX : Measurable X) :
    Measurable (g ∘ X) :=
  hg.comp hX

/-- PSE Result (2.4 transformation of a random variable).
Discrete-domain specialization: on a countable measurable singleton space `α`, every map
`g : α → ℝ` is measurable, so `g ∘ X` is measurable whenever `X : Ω → α` is measurable. -/
theorem result_2_4_transformation_random_variable_discrete {Ω α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (g : α → ℝ) {X : Ω → α} (hX : Measurable X) :
    Measurable (g ∘ X) :=
  (measurable_of_countable g).comp hX

/-- PSE Result (2.4 transformed probability mass function).
Probability mass function of `g(X)` for a discrete distribution `p : PMF α`: the mass at `y` sums
`p a` over all support points `a` mapped to `y`. -/
theorem result_2_4_transformed_probability_mass {α β : Type*} [DecidableEq β]
    (p : PMF α) (g : α → β) (y : β) :
    (p.map g) y = ∑' a, if y = g a then p a else 0 := by
  rw [PMF.map_apply]
  congr with a
  by_cases h : y = g a <;> simp [h]

/-- PSE Result (2.4 transformed probability mass function).
Measure-level consistency: pushing forward `p.toMeasure` along a measurable map `g` agrees with
`(p.map g).toMeasure`. -/
theorem result_2_4_transformed_probability_mass_toMeasure {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (p : PMF α) {g : α → β} (hg : Measurable g) :
    p.toMeasure.map g = (p.map g).toMeasure :=
  PMF.toMeasure_map g p hg

/-! ### Section 2.5: Expectation of Discrete Random Variables -/

/-- PSE Theorem 2.1.
Linearity of expectation under an affine transformation `a + b * X` for an integrable random
variable on a probability space. -/
theorem theorem_2_1 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : Integrable X μ) (a b : ℝ) :
    μ[fun ω => a + b * X ω] = a + b * μ[X] := by
  rw [integral_add (integrable_const a) (hX.const_mul b), integral_const, probReal_univ, one_smul,
    integral_const_mul]

/-- PSE Theorem 2.1.
Discrete specialization of linearity of expectation under `p.toMeasure` for `p : PMF ℝ`. -/
theorem theorem_2_1_pmf (p : PMF ℝ) (hp : Integrable id p.toMeasure) (a b : ℝ) :
    (∫ x, a + b * x ∂p.toMeasure) = a + b * ∫ x, x ∂p.toMeasure :=
  theorem_2_1 hp a b

/-! ### Section 2.7: Distribution Function -/

/-- PSE Result (2.7 discrete distribution function).
Ordered discrete probability law `∑' k, π k • δ_{τ k}` on `ℝ` associated with support points
`τ : ℕ → ℝ` and probability weights `π : ℕ → ℝ`. -/
def orderedDiscreteLaw (τ : ℕ → ℝ) (π : ℕ → ℝ) : Measure ℝ :=
  Measure.sum (fun k => ENNReal.ofReal (π k) • Measure.dirac (τ k))

/-- PSE Result (2.7 discrete distribution function).
Sanity lemma: `orderedDiscreteLaw τ π` is a probability measure whenever `π ≥ 0` and
`∑' k, π k = 1`. -/
theorem orderedDiscreteLaw_isProbabilityMeasure (τ : ℕ → ℝ) {π : ℕ → ℝ}
    (hπ0 : ∀ k, 0 ≤ π k) (hπ1 : HasSum π 1) :
    IsProbabilityMeasure (orderedDiscreteLaw τ π) := by
  refine ⟨?_⟩
  simp only [orderedDiscreteLaw, Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg hπ0 hπ1.summable, hπ1.tsum_eq, ENNReal.ofReal_one]

/-- PSE Result (2.7 discrete distribution function).
For an ordered discrete law with strictly increasing support points `τ : ℕ → ℝ` and nonnegative
masses `π` summing to `1`, the CDF at `τ j` equals the cumulative sum `∑ k ∈ Finset.Iic j, π k`. -/
theorem result_2_7_discrete_distribution_function {τ : ℕ → ℝ} {π : ℕ → ℝ}
    (hτ : StrictMono τ) (hπ0 : ∀ k, 0 ≤ π k) (hπ1 : HasSum π 1) (j : ℕ) :
    cdf (orderedDiscreteLaw τ π) (τ j) = ∑ k ∈ Finset.Iic j, π k := by
  have : IsProbabilityMeasure (orderedDiscreteLaw τ π) :=
    orderedDiscreteLaw_isProbabilityMeasure τ hπ0 hπ1
  rw [cdf_eq_real, measureReal_def]
  have hmeas : orderedDiscreteLaw τ π (Iic (τ j)) =
      ENNReal.ofReal (∑ k ∈ Finset.Iic j, π k) := by
    simp only [orderedDiscreteLaw, Measure.sum_apply _ measurableSet_Iic, Measure.smul_apply,
      Measure.dirac_apply' _ measurableSet_Iic, smul_eq_mul]
    have hterm : (fun k => ENNReal.ofReal (π k) * (Iic (τ j)).indicator 1 (τ k)) =
        fun k => if k ∈ Finset.Iic j then ENNReal.ofReal (π k) else 0 := by
      ext k
      by_cases hkj : k ≤ j
      · have hτkj : τ k ∈ Iic (τ j) := mem_Iic.mpr (hτ.monotone hkj)
        simp [Finset.mem_Iic.mpr hkj, Set.indicator_of_mem hτkj]
      · have hτkj : τ k ∉ Iic (τ j) := fun hle => hkj (hτ.le_iff_le.mp (mem_Iic.mp hle))
        have hk_not : k ∉ Finset.Iic j := by simpa [Finset.mem_Iic] using hkj
        rw [Set.indicator_of_notMem hτkj, mul_zero]
        simp [hk_not]
    rw [hterm, tsum_eq_sum (s := Finset.Iic j) (fun k hk => by simp [hk]),
      ENNReal.ofReal_sum_of_nonneg (fun k _ => hπ0 k)]
    exact Finset.sum_congr rfl fun k hk => by simp [hk]
  rw [hmeas, ENNReal.toReal_ofReal (Finset.sum_nonneg fun k _ => hπ0 k)]

/-- PSE Result (2.7 discrete distribution function).
Below the first support point the distribution function vanishes: `cdf law x = 0` for
`x < τ 0`, completing the step-function description (first jump of size `π 0` at `τ 0`). -/
theorem result_2_7_discrete_distribution_function_below {τ π : ℕ → ℝ} (hτ : StrictMono τ)
    (hπ0 : ∀ k, 0 ≤ π k) (hπ1 : HasSum π 1) {x : ℝ} (hx : x < τ 0) :
    cdf (orderedDiscreteLaw τ π) x = 0 := by
  have : IsProbabilityMeasure (orderedDiscreteLaw τ π) :=
    orderedDiscreteLaw_isProbabilityMeasure τ hπ0 hπ1
  rw [cdf_eq_real, measureReal_def]
  have h0 : orderedDiscreteLaw τ π (Iic x) = 0 := by
    simp only [orderedDiscreteLaw, Measure.sum_apply _ measurableSet_Iic, Measure.smul_apply,
      Measure.dirac_apply' _ measurableSet_Iic, smul_eq_mul]
    refine ENNReal.tsum_eq_zero.mpr fun k => ?_
    have hk : τ k ∉ Iic x := fun h =>
      absurd (hx.trans_le (hτ.monotone (Nat.zero_le k))) (not_lt.mpr (mem_Iic.mp h))
    rw [Set.indicator_of_notMem hk, mul_zero]
  rw [h0, ENNReal.toReal_zero]

/-- PSE Result (2.7 discrete distribution function).
Step-function constancy between consecutive support points: for `x ∈ [τ j, τ (j + 1))`,
`cdf (orderedDiscreteLaw τ π) x = ∑ k ∈ Finset.Iic j, π k`. -/
theorem result_2_7_discrete_distribution_function_step {τ : ℕ → ℝ} {π : ℕ → ℝ}
    (hτ : StrictMono τ) (hπ0 : ∀ k, 0 ≤ π k) (hπ1 : HasSum π 1) (j : ℕ) {x : ℝ}
    (hx : x ∈ Ico (τ j) (τ (j + 1))) :
    cdf (orderedDiscreteLaw τ π) x = ∑ k ∈ Finset.Iic j, π k := by
  have : IsProbabilityMeasure (orderedDiscreteLaw τ π) :=
    orderedDiscreteLaw_isProbabilityMeasure τ hπ0 hπ1
  rw [cdf_eq_real, measureReal_def]
  have hmeas : orderedDiscreteLaw τ π (Iic x) =
      ENNReal.ofReal (∑ k ∈ Finset.Iic j, π k) := by
    simp only [orderedDiscreteLaw, Measure.sum_apply _ measurableSet_Iic, Measure.smul_apply,
      Measure.dirac_apply' _ measurableSet_Iic, smul_eq_mul]
    have hterm : (fun k => ENNReal.ofReal (π k) * (Iic x).indicator 1 (τ k)) =
        fun k => if k ∈ Finset.Iic j then ENNReal.ofReal (π k) else 0 := by
      ext k
      by_cases hkj : k ≤ j
      · have hτkx : τ k ∈ Iic x := mem_Iic.mpr ((hτ.monotone hkj).trans hx.1)
        simp [Finset.mem_Iic.mpr hkj, Set.indicator_of_mem hτkx]
      · have hjk1 : j + 1 ≤ k := Nat.succ_le_of_lt (Nat.lt_of_not_ge hkj)
        have hτkx : τ k ∉ Iic x := not_le_of_gt (hx.2.trans_le (hτ.monotone hjk1))
        have hk_not : k ∉ Finset.Iic j := by simpa [Finset.mem_Iic] using hkj
        rw [Set.indicator_of_notMem hτkx, mul_zero]
        simp [hk_not]
    rw [hterm, tsum_eq_sum (s := Finset.Iic j) (fun k hk => by simp [hk]),
      ENNReal.ofReal_sum_of_nonneg (fun k _ => hπ0 k)]
    exact Finset.sum_congr rfl fun k hk => by simp [hk]
  rw [hmeas, ENNReal.toReal_ofReal (Finset.sum_nonneg fun k _ => hπ0 k)]

/-- PSE Theorem 2.2.
Part 1: the CDF of a probability measure on `ℝ` is non-decreasing (`Monotone`). -/
theorem theorem_2_2_part1 (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Monotone (cdf μ) :=
  monotone_cdf μ

/-- PSE Theorem 2.2.
Part 2: `lim_{x → -∞} cdf μ x = 0`. -/
theorem theorem_2_2_part2 (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Tendsto (cdf μ) atBot (𝓝 0) :=
  tendsto_cdf_atBot μ

/-- PSE Theorem 2.2.
Part 3: `lim_{x → +∞} cdf μ x = 1`. -/
theorem theorem_2_2_part3 (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Tendsto (cdf μ) atTop (𝓝 1) :=
  tendsto_cdf_atTop μ

/-- PSE Theorem 2.2.
Part 4: `cdf μ` is right-continuous at every point `x : ℝ`. -/
theorem theorem_2_2_part4 (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    ContinuousWithinAt (cdf μ) (Ici x) x :=
  (cdf μ).right_continuous x

/-- PSE Theorem 2.2.
Combined four fundamental properties of the CDF of a probability measure `μ` on `ℝ`:
monotonicity, limit `0` at `-∞`, limit `1` at `+∞`, and right-continuity everywhere. -/
theorem theorem_2_2 (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Monotone (cdf μ) ∧
    Tendsto (cdf μ) atBot (𝓝 0) ∧
    Tendsto (cdf μ) atTop (𝓝 1) ∧
    (∀ x : ℝ, ContinuousWithinAt (cdf μ) (Ici x) x) :=
  ⟨theorem_2_2_part1 μ, theorem_2_2_part2 μ, theorem_2_2_part3 μ, theorem_2_2_part4 μ⟩

/-! ### Section 2.8: Continuous Random Variables -/

/-- PSE Result (2.8 interval probability).
For any probability measure `μ` on `ℝ`, the probability of `(a, b]` is `ofReal (cdf μ b - cdf μ a)`. -/
theorem result_2_8_interval_probability (μ : Measure ℝ) [IsProbabilityMeasure μ] (a b : ℝ) :
    μ (Ioc a b) = ENNReal.ofReal (cdf μ b - cdf μ a) := by
  calc
    μ (Ioc a b) = (cdf μ).measure (Ioc a b) := by rw [measure_cdf]
    _ = ENNReal.ofReal (cdf μ b - cdf μ a) := StieltjesFunction.measure_Ioc (cdf μ) a b

/-- PSE Result (2.8 interval probability).
Real-valued interval probability for `a ≤ b`: `μ.real (Ioc a b) = cdf μ b - cdf μ a`. -/
theorem result_2_8_interval_probability_real (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {a b : ℝ} (hab : a ≤ b) :
    μ.real (Ioc a b) = cdf μ b - cdf μ a := by
  rw [measureReal_def, result_2_8_interval_probability,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (monotone_cdf μ hab))]

/-- PSE Result (2.8 point probabilities for continuous variables).
If `cdf μ` is continuous at `x`, then the singleton `{x}` has probability zero. -/
theorem result_2_8_point_probabilities_continuous (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {x : ℝ} (hcont : ContinuousAt (cdf μ) x) :
    μ {x} = 0 := by
  have hleft : Function.leftLim (cdf μ) x = cdf μ x :=
    hcont.continuousWithinAt.leftLim_eq
  calc
    μ {x} = (cdf μ).measure {x} := by rw [measure_cdf]
    _ = ENNReal.ofReal (cdf μ x - Function.leftLim (cdf μ) x) :=
      StieltjesFunction.measure_singleton (cdf μ) x
    _ = 0 := by simp [hleft]

/-- PSE Result (2.8 point probabilities for continuous variables).
Under continuity of `cdf μ` at `x`, strict and weak tail probabilities coincide:
`μ.real (Iio x) = cdf μ x`, `μ.real (Iic x) = cdf μ x`, and
`μ.real (Ici x) = μ.real (Ioi x) = 1 - cdf μ x`. -/
theorem result_2_8_point_probabilities_continuous_tails (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {x : ℝ} (hcont : ContinuousAt (cdf μ) x) :
    μ.real (Iio x) = cdf μ x ∧
    μ.real (Iic x) = cdf μ x ∧
    μ.real (Ici x) = 1 - cdf μ x ∧
    μ.real (Ioi x) = 1 - cdf μ x := by
  have hpt : μ {x} = 0 := result_2_8_point_probabilities_continuous μ hcont
  have hpt_real : μ.real {x} = 0 := by simp [measureReal_def, hpt]
  have hIic : μ.real (Iic x) = cdf μ x := (cdf_eq_real μ x).symm
  have hIio : μ.real (Iio x) = cdf μ x := by
    have hunion : Iio x ∪ {x} = Iic x := Iio_union_right
    have hdisj : Disjoint (Iio x) ({x} : Set ℝ) := by simp
    have hadd := measureReal_union hdisj (measurableSet_singleton x) (μ := μ)
    rw [hunion, hpt_real, add_zero] at hadd
    exact hadd.symm.trans hIic
  have hIci : μ.real (Ici x) = 1 - cdf μ x := by
    have hcompl : (Iio x)ᶜ = Ici x := compl_Iio
    rw [← hcompl, probReal_compl_eq_one_sub measurableSet_Iio, hIio]
  have hIoi : μ.real (Ioi x) = 1 - cdf μ x := by
    have hcompl : (Iic x)ᶜ = Ioi x := compl_Iic
    rw [← hcompl, probReal_compl_eq_one_sub measurableSet_Iic, hIic]
  exact ⟨hIio, hIic, hIci, hIoi⟩

/-! ### Section 2.10: Density Functions -/

/-- PSE Theorem 2.3.
Characterization of probability densities (`ℝ≥0∞`-valued form): for measurable `f : ℝ → ℝ≥0∞`,
`volume.withDensity f` is a probability measure if and only if `∫⁻ x, f x = 1`. -/
theorem theorem_2_3 {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    IsProbabilityMeasure (volume.withDensity f) ↔ ∫⁻ x, f x = 1 := by
  let _ := hf
  rw [isProbabilityMeasure_iff, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]

/-- PSE Theorem 2.3.
Real-valued characterization of probability densities: for a nonnegative integrable function
`f : ℝ → ℝ`, `volume.withDensity (fun x => ENNReal.ofReal (f x))` is a probability measure
if and only if `∫ x, f x = 1`. -/
theorem theorem_2_3_real {f : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hfi : Integrable f) :
    IsProbabilityMeasure (volume.withDensity fun x => ENNReal.ofReal (f x)) ↔ ∫ x, f x = 1 := by
  rw [isProbabilityMeasure_iff, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hfi (Filter.Eventually.of_forall hf0)]
  constructor
  · intro h
    have hto := congrArg ENNReal.toReal h
    have hint_nonneg : 0 ≤ ∫ x, f x := integral_nonneg hf0
    simpa [ENNReal.toReal_ofReal hint_nonneg] using hto
  · intro h
    rw [h, ENNReal.ofReal_one]

/-- PSE Theorem 2.3.
Necessity of nonnegativity (the (⇒) half of the book's iff): if an integrable `f : ℝ → ℝ` is the
density of a measure `μ` (`μ.real s = ∫ x in s, f x` for every measurable `s`), then `f ≥ 0`
Lebesgue-a.e. -/
theorem theorem_2_3_real_ae_nonneg {f : ℝ → ℝ} (hfi : Integrable f) (μ : Measure ℝ)
    (hμ : ∀ s, MeasurableSet s → μ.real s = ∫ x in s, f x) : 0 ≤ᵐ[volume] f :=
  ae_nonneg_of_forall_setIntegral_nonneg hfi fun s hs _ => (hμ s hs) ▸ measureReal_nonneg

/-- PSE Result (2.10 interval probability from a density).
For a real random variable `X` with density `pdf X μ volume`, the probability of `a ≤ X ≤ b`
equals the integral of `pdf X μ volume` over `Icc a b`. -/
theorem result_2_10_interval_probability_density {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {X : Ω → ℝ} [HasPDF X μ] (a b : ℝ) :
    μ (X ⁻¹' Icc a b) = ∫⁻ x in Icc a b, pdf X μ volume x := by
  rw [← Measure.map_apply_of_aemeasurable (HasPDF.aemeasurable X μ volume) measurableSet_Icc,
    map_eq_setLIntegral_pdf X μ volume measurableSet_Icc]

/-! ### Section 2.11-2.12: Transformations of Continuous Random Variables -/

/-- PSE Theorem 2.4.
Change-of-variables density formula for a strictly monotone (increasing or decreasing)
transformation `g` on an open set `𝒳` carrying probability `1`, with inverse `h` on `𝒴 = g '' 𝒳`
having derivative `h'` within `𝒴`. -/
theorem theorem_2_4 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → ℝ} [HasPDF X μ] {𝒳 : Set ℝ} (h𝒳 : IsOpen 𝒳) (hX𝒳 : μ (X ⁻¹' 𝒳) = 1)
    {g h h' : ℝ → ℝ} (hg : StrictMonoOn g 𝒳 ∨ StrictAntiOn g 𝒳)
    (hinv : LeftInvOn h g 𝒳)
    (hh' : ∀ y ∈ g '' 𝒳, HasDerivWithinAt h (h' y) (g '' 𝒳) y) :
    μ.map (g ∘ X) =
      volume.withDensity ((g '' 𝒳).indicator fun y =>
        pdf X μ volume (h y) * ENNReal.ofReal |h' y|) := by
  set 𝒴 : Set ℝ := g '' 𝒳
  have h𝒳m : MeasurableSet 𝒳 := h𝒳.measurableSet
  have h𝒴m : MeasurableSet 𝒴 := by
    rcases hg with hmono | hanti
    · exact h𝒳m.image_of_monotoneOn hmono.monotoneOn
    · exact h𝒳m.image_of_antitoneOn hanti.antitoneOn
  have hX_aem : AEMeasurable X μ := HasPDF.aemeasurable X μ volume
  have : IsProbabilityMeasure (μ.map X) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hX_aem MeasurableSet.univ, preimage_univ,
          measure_univ]⟩
  have hmap𝒳 : (μ.map X) 𝒳 = 1 := by
    rw [Measure.map_apply_of_aemeasurable hX_aem h𝒳m]
    exact hX𝒳
  have hmap𝒳c : (μ.map X) 𝒳ᶜ = 0 := by
    rwa [prob_compl_eq_zero_iff h𝒳m]
  have hrestr : (μ.map X).restrict 𝒳 = μ.map X :=
    Measure.restrict_eq_self_of_ae_mem hmap𝒳c
  have hg_aem : AEMeasurable g (μ.map X) := by
    rw [← hrestr]
    rcases hg with hmono | hanti
    · exact aemeasurable_restrict_of_monotoneOn h𝒳m hmono.monotoneOn
    · exact aemeasurable_restrict_of_antitoneOn h𝒳m hanti.antitoneOn
  have hinj_h : InjOn h 𝒴 := by
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ heq
    rw [hinv hx₁, hinv hx₂] at heq
    rw [heq]
  have hcont_h : ContinuousOn h 𝒴 := fun y hy => (hh' y hy).continuousWithinAt
  rw [← AEMeasurable.map_map_of_aemeasurable hg_aem hX_aem]
  ext B hBm
  rw [Measure.map_apply_of_aemeasurable hg_aem hBm, withDensity_apply _ hBm]
  have hB_eq : (μ.map X) (g ⁻¹' B) = (μ.map X) (𝒳 ∩ g ⁻¹' B) := by
    refine le_antisymm ?_ (measure_mono inter_subset_right)
    have hsub : g ⁻¹' B ⊆ (𝒳 ∩ g ⁻¹' B) ∪ 𝒳ᶜ := fun x hx =>
      (em (x ∈ 𝒳)).imp (fun hx𝒳 => ⟨hx𝒳, hx⟩) id
    calc
      (μ.map X) (g ⁻¹' B) ≤ (μ.map X) ((𝒳 ∩ g ⁻¹' B) ∪ 𝒳ᶜ) := measure_mono hsub
      _ ≤ (μ.map X) (𝒳 ∩ g ⁻¹' B) + (μ.map X) 𝒳ᶜ := measure_union_le _ _
      _ = (μ.map X) (𝒳 ∩ g ⁻¹' B) := by rw [hmap𝒳c, add_zero]
  have himg_eq : 𝒳 ∩ g ⁻¹' B = h '' (𝒴 ∩ B) := by
    ext x
    constructor
    · rintro ⟨hx𝒳, hgxB⟩
      exact ⟨g x, ⟨⟨x, hx𝒳, rfl⟩, hgxB⟩, hinv hx𝒳⟩
    · rintro ⟨y, ⟨⟨x₀, hx₀, rfl⟩, hgx₀B⟩, rfl⟩
      rw [hinv hx₀]
      exact ⟨hx₀, hgx₀B⟩
  have hs_meas : MeasurableSet (𝒴 ∩ B) := h𝒴m.inter hBm
  have himg_meas : MeasurableSet (h '' (𝒴 ∩ B)) :=
    hs_meas.image_of_continuousOn_injOn (hcont_h.mono inter_subset_left)
      (hinj_h.mono inter_subset_left)
  rw [hB_eq, himg_eq, map_eq_setLIntegral_pdf X μ volume himg_meas,
    lintegral_image_eq_lintegral_abs_deriv_mul hs_meas
      (fun y hy => (hh' y hy.1).mono inter_subset_left) (hinj_h.mono inter_subset_left)]
  rw [lintegral_indicator h𝒴m, Measure.restrict_restrict h𝒴m]
  refine setLIntegral_congr_fun hs_meas ?_
  intro y _
  exact mul_comm _ _

/-- PSE Result (2.12 density of a squared variable).
If `X` has density `pdf X μ volume` on `ℝ`, then `Y = X ^ 2` has density
`y ↦ (pdf X μ volume √y + pdf X μ volume (-√y)) / (2 √y)` on `(0, ∞)` and `0` elsewhere. -/
theorem result_2_12_density_squared_variable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {X : Ω → ℝ} [HasPDF X μ] :
    μ.map (fun ω => X ω ^ 2) =
      volume.withDensity ((Ioi (0 : ℝ)).indicator fun y =>
        (pdf X μ volume (Real.sqrt y) + pdf X μ volume (-Real.sqrt y)) /
          ENNReal.ofReal (2 * Real.sqrt y)) := by
  have hX_aem : AEMeasurable X μ := HasPDF.aemeasurable X μ volume
  have hsq_meas : Measurable (fun x : ℝ => x ^ 2) := measurable_id.pow_const 2
  have hcomp : (fun ω => X ω ^ 2) = (fun x : ℝ => x ^ 2) ∘ X := rfl
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hsq_meas.aemeasurable hX_aem]
  ext B hBm
  rw [Measure.map_apply hsq_meas hBm, withDensity_apply _ hBm]
  set S : Set ℝ := (fun x : ℝ => x ^ 2) ⁻¹' B
  have hSm : MeasurableSet S := hsq_meas hBm
  have hzero0 : (μ.map X) {(0 : ℝ)} = 0 :=
    HasPDF.absolutelyContinuous (by simp : (volume : Measure ℝ) {(0 : ℝ)} = 0)
  have hzero : (μ.map X) ({(0 : ℝ)} ∩ S) = 0 :=
    measure_mono_null inter_subset_left hzero0
  have hpart : S = (Ioi (0 : ℝ) ∩ S) ∪ (Iio (0 : ℝ) ∩ S) ∪ ({(0 : ℝ)} ∩ S) := by
    ext x
    simp only [mem_union, mem_inter_iff, mem_Ioi, mem_Iio, mem_singleton_iff]
    rcases lt_trichotomy x 0 with hx | rfl | hx <;> tauto
  have hdisj1 : Disjoint (Ioi (0 : ℝ) ∩ S) (Iio (0 : ℝ) ∩ S) :=
    (disjoint_left.mpr fun x hx1 hx2 =>
      lt_asymm (mem_Ioi.mp hx1) (mem_Iio.mp hx2)).mono inter_subset_left inter_subset_left
  have hdisj2 : Disjoint ((Ioi (0 : ℝ) ∩ S) ∪ (Iio (0 : ℝ) ∩ S)) ({(0 : ℝ)} ∩ S) := by
    rw [disjoint_union_left]
    refine ⟨?_, ?_⟩
    · exact (disjoint_singleton_right.mpr (by simp)).mono inter_subset_left inter_subset_left
    · exact (disjoint_singleton_right.mpr (by simp)).mono inter_subset_left inter_subset_left
  have hmeas_union : (μ.map X) S =
      (μ.map X) (Ioi (0 : ℝ) ∩ S) + (μ.map X) (Iio (0 : ℝ) ∩ S) := by
    calc
      (μ.map X) S = (μ.map X) ((Ioi (0 : ℝ) ∩ S) ∪ (Iio (0 : ℝ) ∩ S) ∪ ({(0 : ℝ)} ∩ S)) :=
        congrArg _ hpart
      _ = (μ.map X) ((Ioi (0 : ℝ) ∩ S) ∪ (Iio (0 : ℝ) ∩ S)) + (μ.map X) ({(0 : ℝ)} ∩ S) :=
        measure_union hdisj2 ((measurableSet_singleton 0).inter hSm)
      _ = (μ.map X) (Ioi (0 : ℝ) ∩ S) + (μ.map X) (Iio (0 : ℝ) ∩ S) := by
        rw [hzero, add_zero, measure_union hdisj1 (measurableSet_Iio.inter hSm)]
  set U : Set ℝ := Ioi (0 : ℝ) ∩ B
  have hUm : MeasurableSet U := measurableSet_Ioi.inter hBm
  have himg_pos : Ioi (0 : ℝ) ∩ S = Real.sqrt '' U := by
    ext x
    simp only [S, U, mem_inter_iff, mem_Ioi, mem_preimage, mem_image]
    constructor
    · rintro ⟨hx, hxB⟩
      exact ⟨x ^ 2, ⟨sq_pos_of_pos hx, hxB⟩, Real.sqrt_sq hx.le⟩
    · rintro ⟨y, ⟨hy, hyB⟩, rfl⟩
      exact ⟨Real.sqrt_pos.mpr hy, by rwa [Real.sq_sqrt hy.le]⟩
  have himg_neg : Iio (0 : ℝ) ∩ S = (fun y => -Real.sqrt y) '' U := by
    ext x
    simp only [S, U, mem_inter_iff, mem_Iio, mem_Ioi, mem_preimage, mem_image]
    constructor
    · rintro ⟨hx, hxB⟩
      refine ⟨x ^ 2, ⟨sq_pos_of_neg hx, hxB⟩, ?_⟩
      rw [Real.sqrt_sq_eq_abs, abs_of_neg hx, neg_neg]
    · rintro ⟨y, ⟨hy, hyB⟩, rfl⟩
      refine ⟨neg_lt_zero.mpr (Real.sqrt_pos.mpr hy), ?_⟩
      rw [neg_sq, Real.sq_sqrt hy.le]
      exact hyB
  have hinj_pos : InjOn Real.sqrt U := by
    intro y₁ hy₁ y₂ hy₂ heq
    have := congrArg (fun z => z ^ 2) heq
    simpa [Real.sq_sqrt hy₁.1.le, Real.sq_sqrt hy₂.1.le] using this
  have hinj_neg : InjOn (fun y => -Real.sqrt y) U := by
    intro y₁ hy₁ y₂ hy₂ heq
    exact hinj_pos hy₁ hy₂ (neg_inj.mp heq)
  have hderiv_pos : ∀ y ∈ U, HasDerivWithinAt Real.sqrt (1 / (2 * Real.sqrt y)) U y :=
    fun y hy => (Real.hasDerivAt_sqrt hy.1.ne').hasDerivWithinAt
  have hderiv_neg : ∀ y ∈ U,
      HasDerivWithinAt (fun y => -Real.sqrt y) (-(1 / (2 * Real.sqrt y))) U y :=
    fun y hy => (Real.hasDerivAt_sqrt hy.1.ne').neg.hasDerivWithinAt
  rw [hmeas_union,
    map_eq_setLIntegral_pdf X μ volume (measurableSet_Ioi.inter hSm),
    map_eq_setLIntegral_pdf X μ volume (measurableSet_Iio.inter hSm),
    himg_pos, himg_neg,
    lintegral_image_eq_lintegral_abs_deriv_mul hUm hderiv_pos hinj_pos,
    lintegral_image_eq_lintegral_abs_deriv_mul hUm hderiv_neg hinj_neg,
    ← lintegral_add_left' (by fun_prop)]
  rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
  refine setLIntegral_congr_fun hUm ?_
  intro y hy
  have hpos : 0 < 2 * Real.sqrt y := by
    have : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy.1
    positivity
  have habs1 : ENNReal.ofReal |1 / (2 * Real.sqrt y)| = (ENNReal.ofReal (2 * Real.sqrt y))⁻¹ := by
    rw [abs_of_pos (one_div_pos.mpr hpos), one_div, ENNReal.ofReal_inv_of_pos hpos]
  have habs2 : ENNReal.ofReal |-(1 / (2 * Real.sqrt y))| =
      (ENNReal.ofReal (2 * Real.sqrt y))⁻¹ := by
    rw [abs_neg, habs1]
  dsimp only
  rw [habs1, habs2, div_eq_mul_inv, add_mul,
    mul_comm _ (pdf X μ volume _), mul_comm _ (pdf X μ volume _)]

end Hansen_PSE.Ch02
