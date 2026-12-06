import Hansen_PSE.Common.TendstoInMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.StrongLaw
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
PSE Chapter 7, Part 1: Limits, Convergence in Probability, Chebyshev & Markov Inequalities,
Scalar/Vector Weak Laws of Large Numbers, and Continuous Mapping (Sections 7.2-7.10).
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Finset Real
open scoped ENNReal NNReal Topology

namespace Hansen_PSE.Ch07

/-! ### Sections 7.2-7.3: Deterministic Limits and Convergence in Probability -/

/-- PSE Result (7.2 uniqueness of the limit).
If a real sequence `a : ℕ → ℝ` converges to both `x` and `y`, then `x = y`. -/
theorem result_7_2_uniqueness_limit {a : ℕ → ℝ} {x y : ℝ}
    (hx : Tendsto a atTop (𝓝 x)) (hy : Tendsto a atTop (𝓝 y)) :
    x = y :=
  tendsto_nhds_unique hx hy

/-- PSE Result (7.3 upper-tail criterion for convergence in probability).
For measurable real random variables `Z n` on a probability space `(Ω, μ)` and `c : ℝ`,
`∀ δ > 0, μ {|Z_n - c| ≤ δ} → 1` if and only if `∀ δ > 0, μ {|Z_n - c| > δ} → 0`. -/
theorem result_7_3_upper_tail_criterion_convergence
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ℕ → Ω → ℝ} (hZ : ∀ n, Measurable (Z n)) (c : ℝ) :
    (∀ δ > 0, Tendsto (fun n => μ {ω | |Z n ω - c| ≤ δ}) atTop (𝓝 1)) ↔
      (∀ δ > 0, Tendsto (fun n => μ {ω | δ < |Z n ω - c|}) atTop (𝓝 0)) := by
  refine forall₂_congr fun δ _ => ?_
  let s : ℕ → Set Ω := fun n => {ω | |Z n ω - c| ≤ δ}
  have hs_meas : ∀ n, MeasurableSet (s n) := fun n =>
    measurableSet_le (continuous_abs.measurable.comp ((hZ n).sub_const c)) measurable_const
  have hs_compl : ∀ n, (s n)ᶜ = {ω | δ < |Z n ω - c|} := fun n => by
    ext ω
    simp [s]
  simp_rw [← hs_compl]
  rw [← ENNReal.tendsto_toReal_iff (fun n => measure_ne_top μ (s n)) ENNReal.one_ne_top,
    ← ENNReal.tendsto_toReal_iff (fun n => measure_ne_top μ (s n)ᶜ) ENNReal.zero_ne_top]
  simp only [ENNReal.toReal_one, ENNReal.toReal_zero]
  have hreal : ∀ n, (μ (s n)ᶜ).toReal = 1 - (μ (s n)).toReal := fun n => by
    change μ.real (s n)ᶜ = 1 - μ.real (s n)
    exact probReal_compl_eq_one_sub (hs_meas n)
  simp_rw [hreal]
  constructor
  · intro h
    simpa using h.const_sub (1 : ℝ)
  · intro h
    have hsub := h.const_sub (1 : ℝ)
    simpa [sub_sub_cancel] using hsub

/-- PSE Result (7.3 upper-tail criterion for convergence in probability).
Equivalence between `TendstoInMeasure` (closed tail `δ ≤ |Z_n - c|`) and strict upper-tail
convergence `∀ δ > 0, μ {δ < |Z_n - c|} → 0` via the sandwich `{> δ} ⊆ {≥ δ} ⊆ {> δ/2}`. -/
theorem result_7_3_tendstoInMeasure_iff_upper_tail
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : ℕ → Ω → ℝ} (c : ℝ) :
    TendstoInMeasure μ Z atTop (fun _ => c) ↔
      ∀ δ > 0, Tendsto (fun n => μ {ω | δ < |Z n ω - c|}) atTop (𝓝 0) := by
  rw [tendstoInMeasure_iff_norm]
  simp_rw [Real.norm_eq_abs]
  constructor
  · intro h δ hδ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h δ hδ)
      (fun _ => zero_le) fun n => measure_mono fun ω (hω : δ < |Z n ω - c|) => le_of_lt hω
  · intro h δ hδ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h (δ / 2) (half_pos hδ)) (fun _ => zero_le) fun n =>
        measure_mono fun ω (hω : δ ≤ |Z n ω - c|) => (half_lt_self hδ).trans_le hω

/-- PSE Result (7.3 upper-tail criterion for convergence in probability).
Links Definition 7.2 (`∀ δ > 0, μ {|Z_n - c| ≤ δ} → 1`) directly to Mathlib's
`TendstoInMeasure μ Z atTop (fun _ => c)`. -/
theorem result_7_3_upper_tail_criterion_convergence_iff_tendstoInMeasure
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ℕ → Ω → ℝ} (hZ : ∀ n, Measurable (Z n)) (c : ℝ) :
    (∀ δ > 0, Tendsto (fun n => μ {ω | |Z n ω - c| ≤ δ}) atTop (𝓝 1)) ↔
      TendstoInMeasure μ Z atTop (fun _ => c) :=
  (result_7_3_upper_tail_criterion_convergence hZ c).trans
    (result_7_3_tendstoInMeasure_iff_upper_tail c).symm

/-! ### Section 7.4: Chebyshev's and Markov's Inequalities -/

/-- PSE Theorem 7.1.
Chebyshev's Inequality (`L²` form): for `X ∈ L²(μ)` on a finite-measure space and `δ > 0`,
`μ {ω | δ ≤ |X ω - μ[X]|} ≤ ENNReal.ofReal (Var[X; μ] / δ ^ 2)`. -/
theorem theorem_7_1
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → ℝ} (hX : MemLp X 2 μ) {δ : ℝ} (hδ : 0 < δ) :
    μ {ω | δ ≤ |X ω - μ[X]|} ≤ ENNReal.ofReal (Var[X; μ] / δ ^ 2) :=
  meas_ge_le_variance_div_sq hX hδ

/-- PSE Theorem 7.1.
Chebyshev's Inequality in extended-variance (`evariance`) form, valid for any integrable `X`
(including infinite variance). -/
theorem theorem_7_1_evariance
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hX : Integrable X μ) {δ : ℝ≥0} (hδ : δ ≠ 0) :
    μ {ω | (δ : ℝ) ≤ |X ω - μ[X]|} ≤ evariance X μ / δ ^ 2 :=
  meas_ge_le_evariance_div_sq hX.aestronglyMeasurable hδ

/-- PSE Theorem 7.1.
Real-valued (`μ.real`) Chebyshev's Inequality for `X ∈ L²(μ)` and `δ > 0`. -/
theorem theorem_7_1_real
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → ℝ} (hX : MemLp X 2 μ) {δ : ℝ} (hδ : 0 < δ) :
    μ.real {ω | δ ≤ |X ω - μ[X]|} ≤ Var[X; μ] / δ ^ 2 := by
  have h := theorem_7_1 hX hδ
  have hrhs_nonneg : 0 ≤ Var[X; μ] / δ ^ 2 := div_nonneg (variance_nonneg X μ) (sq_nonneg δ)
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rwa [← measureReal_def, ENNReal.toReal_ofReal hrhs_nonneg] at hto

/-- PSE Theorem 7.2.
If each `Z n ∈ L²(μ)` and `Var[Z n; μ] → 0`, then `Z n - μ[Z n]` converges in probability to `0`. -/
theorem theorem_7_2
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Z : ℕ → Ω → ℝ} (hZ : ∀ n, MemLp (Z n) 2 μ)
    (hvar : Tendsto (fun n => Var[Z n; μ]) atTop (𝓝 0)) :
    TendstoInMeasure μ (fun n ω => Z n ω - μ[Z n]) atTop 0 := by
  rw [tendstoInMeasure_iff_norm]
  intro δ hδ
  have hlim : Tendsto (fun n => ENNReal.ofReal (Var[Z n; μ] / δ ^ 2)) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun n => Var[Z n; μ] / δ ^ 2) atTop (𝓝 0) := by
      simpa using hvar.div_const (δ ^ 2)
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) fun n => ?_
  simpa [Pi.zero_apply, sub_zero, Real.norm_eq_abs] using meas_ge_le_variance_div_sq (hZ n) hδ

/-- PSE Theorem 7.2.
Version with square integrability required only eventually: if `Z n ∈ L²(μ)` for all large `n`
and `Var[Z n; μ] → 0`, then `Z n - μ[Z n]` converges in probability to `0`. -/
theorem theorem_7_2_eventually
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Z : ℕ → Ω → ℝ} (hZ : ∀ᶠ n in atTop, MemLp (Z n) 2 μ)
    (hvar : Tendsto (fun n => Var[Z n; μ]) atTop (𝓝 0)) :
    TendstoInMeasure μ (fun n ω => Z n ω - μ[Z n]) atTop 0 := by
  rw [tendstoInMeasure_iff_norm]
  intro δ hδ
  have hlim : Tendsto (fun n => ENNReal.ofReal (Var[Z n; μ] / δ ^ 2)) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun n => Var[Z n; μ] / δ ^ 2) atTop (𝓝 0) := by
      simpa using hvar.div_const (δ ^ 2)
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hZ] with n hn
  simpa [Pi.zero_apply, sub_zero, Real.norm_eq_abs] using meas_ge_le_variance_div_sq hn hδ

/-- PSE Theorem 7.3.
Markov's Inequality with the truncated middle term (`lintegral` form, requiring no moment
condition): for `AEMeasurable X μ` and `δ > 0`,
`ofReal δ * μ {δ ≤ |X|} ≤ ∫⁻ ω, {δ ≤ |X|}.indicator (‖X ·‖ₑ) ω ∂μ ≤ ∫⁻ ω, ‖X ω‖ₑ ∂μ`. -/
theorem theorem_7_3
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hX : AEMeasurable X μ) {δ : ℝ} (hδ : 0 < δ) :
    ENNReal.ofReal δ * μ {ω | δ ≤ |X ω|} ≤
        ∫⁻ ω, {ω' | δ ≤ |X ω'|}.indicator (fun ω' => ‖X ω'‖ₑ) ω ∂μ ∧
      ∫⁻ ω, {ω' | δ ≤ |X ω'|}.indicator (fun ω' => ‖X ω'‖ₑ) ω ∂μ ≤
        ∫⁻ ω, ‖X ω‖ₑ ∂μ := by
  let S : Set Ω := {ω' | δ ≤ |X ω'|}
  let T : Set ℝ := {y : ℝ | δ ≤ |y|}
  let g : ℝ → ℝ≥0∞ := T.indicator fun y => ‖y‖ₑ
  have hg_meas : Measurable g :=
    measurable_id.enorm.indicator (measurableSet_le measurable_const continuous_abs.measurable)
  have hf_eq : (fun ω => S.indicator (fun ω' => ‖X ω'‖ₑ) ω) = g ∘ X := by
    ext ω
    by_cases hω : ω ∈ S
    · have hy : X ω ∈ T := hω
      simp [g, Function.comp_apply, Set.indicator_of_mem hω, Set.indicator_of_mem hy]
    · have hy : X ω ∉ T := hω
      simp [g, Function.comp_apply, Set.indicator_of_notMem hω, Set.indicator_of_notMem hy]
  have hf_aem : AEMeasurable (fun ω => S.indicator (fun ω' => ‖X ω'‖ₑ) ω) μ := by
    rw [hf_eq]
    exact hg_meas.comp_aemeasurable hX
  have hset : {ω | ENNReal.ofReal δ ≤ S.indicator (fun ω' => ‖X ω'‖ₑ) ω} = S := by
    ext ω
    by_cases hω : ω ∈ S
    · have hle : δ ≤ |X ω| := hω
      simp only [Set.mem_ofPred_eq, Set.indicator_of_mem hω, hω, iff_true,
        Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal hle
    · have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal δ := ENNReal.ofReal_pos.mpr hδ
      simp only [Set.mem_ofPred_eq, Set.indicator_of_notMem hω, hω, iff_false]
      exact not_le_of_gt hpos
  refine ⟨?_, lintegral_mono fun ω => Set.indicator_le_self _ _ ω⟩
  simpa [S, hset] using mul_meas_ge_le_lintegral₀ hf_aem (ENNReal.ofReal δ)

/-- PSE Theorem 7.3.
Markov's Inequality with the truncated middle term in real expectation form (`μ.real` and `∫`)
for `Integrable X μ` and `δ > 0`:
`μ.real {δ ≤ |X|} ≤ 𝔼[|X| 1{|X| ≥ δ}] / δ ≤ 𝔼[|X|] / δ`. -/
theorem theorem_7_3_real
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → ℝ} (hX : Integrable X μ) {δ : ℝ} (hδ : 0 < δ) :
    μ.real {ω | δ ≤ |X ω|} ≤
        (∫ ω, {ω' | δ ≤ |X ω'|}.indicator (fun ω' => |X ω'|) ω ∂μ) / δ ∧
      (∫ ω, {ω' | δ ≤ |X ω'|}.indicator (fun ω' => |X ω'|) ω ∂μ) / δ ≤
        (∫ ω, |X ω| ∂μ) / δ := by
  obtain ⟨h1, h2⟩ := theorem_7_3 hX.aestronglyMeasurable.aemeasurable hδ
  let S : Set Ω := {ω' | δ ≤ |X ω'|}
  let T : Set ℝ := {y : ℝ | δ ≤ |y|}
  have hint_abs : Integrable (fun ω => |X ω|) μ := hX.abs
  let g : ℝ → ℝ := T.indicator abs
  have hg_meas : Measurable g :=
    continuous_abs.measurable.indicator (measurableSet_le measurable_const continuous_abs.measurable)
  have hf_eq : (fun ω => S.indicator (fun ω' => |X ω'|) ω) = g ∘ X := by
    ext ω
    by_cases hω : ω ∈ S
    · have hy : X ω ∈ T := hω
      simp [g, Function.comp_apply, Set.indicator_of_mem hω, Set.indicator_of_mem hy]
    · have hy : X ω ∉ T := hω
      simp [g, Function.comp_apply, Set.indicator_of_notMem hω, Set.indicator_of_notMem hy]
  have hf_int : Integrable (fun ω => S.indicator (fun ω' => |X ω'|) ω) μ := by
    refine hint_abs.mono' ?_ (Filter.Eventually.of_forall fun ω => ?_)
    · rw [hf_eq]
      exact (hg_meas.comp_aemeasurable hX.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    · by_cases hω : ω ∈ S
      · simp [Set.indicator_of_mem hω]
      · simp [Set.indicator_of_notMem hω]
  have hlt_abs : (∫⁻ ω, ‖X ω‖ₑ ∂μ) < ⊤ := hX.2
  have hlt_ind : (∫⁻ ω, S.indicator (fun ω' => ‖X ω'‖ₑ) ω ∂μ) < ⊤ :=
    h2.trans_lt hlt_abs
  have hl1 : (∫⁻ ω, ‖X ω‖ₑ ∂μ).toReal = ∫ ω, |X ω| ∂μ := by
    have := ofReal_integral_norm_eq_lintegral_enorm hX
    rw [← this, ENNReal.toReal_ofReal (integral_nonneg fun ω => norm_nonneg _)]
    simp [Real.norm_eq_abs]
  have hl2 : (∫⁻ ω, S.indicator (fun ω' => ‖X ω'‖ₑ) ω ∂μ).toReal =
      ∫ ω, S.indicator (fun ω' => |X ω'|) ω ∂μ := by
    have hnorm_eq : ∀ ω, ‖S.indicator (fun ω' => |X ω'|) ω‖ₑ =
        S.indicator (fun ω' => ‖X ω'‖ₑ) ω := fun ω => by
      by_cases hω : ω ∈ S
      · simp [Set.indicator_of_mem hω]
      · simp [Set.indicator_of_notMem hω]
    have := ofReal_integral_norm_eq_lintegral_enorm hf_int
    simp_rw [hnorm_eq] at this
    rw [← this, ENNReal.toReal_ofReal (integral_nonneg fun ω => norm_nonneg _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    by_cases hω : ω ∈ S
    · simp [Set.indicator_of_mem hω]
    · simp [Set.indicator_of_notMem hω]
  have hr1 : δ * μ.real S ≤ ∫ ω, S.indicator (fun ω' => |X ω'|) ω ∂μ := by
    have hto := ENNReal.toReal_mono hlt_ind.ne h1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ.le, ← measureReal_def, hl2] at hto
  have hr2 : ∫ ω, S.indicator (fun ω' => |X ω'|) ω ∂μ ≤ ∫ ω, |X ω| ∂μ := by
    have hto := ENNReal.toReal_mono hlt_abs.ne h2
    rwa [hl2, hl1] at hto
  exact ⟨(le_div_iff₀' hδ).mpr hr1, div_le_div_of_nonneg_right hr2 hδ.le⟩

/-! ### Sections 7.5-7.10: Scalar & Vector Weak Laws of Large Numbers and Continuous Mapping -/

/-- PSE Result (7.5 weak law under finite variance).
For i.i.d. real random variables `X` with finite second moment (`MemLp (X 0) 2 μ`), the sample
mean `n⁻¹ * ∑_{i < n} X_i` converges in probability to `μ[X 0]`, proved via `Var[X̄_n] = σ² / n`
and Theorem 7.2. -/
theorem result_7_5_weak_law_finite_variance
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hL2 : MemLp (X 0) 2 μ) :
    TendstoInMeasure μ (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω)
      atTop (fun _ => μ[X 0]) := by
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  let Xbar : ℕ → Ω → ℝ := fun n ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω
  have hXi_L2 : ∀ i, MemLp (X i) 2 μ := fun i => (hident i).symm.memLp_snd hL2
  have hXbar_L2 : ∀ n, MemLp (Xbar n) 2 μ := fun n =>
    (memLp_finsetSum (Finset.range n) fun i _ => hXi_L2 i).const_mul (n : ℝ)⁻¹
  have hXbar_mean : ∀ {n : ℕ}, 1 ≤ n → μ[Xbar n] = μ[X 0] := by
    intro n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Xbar]
    rw [integral_const_mul, integral_finsetSum (Finset.range n) fun i _ =>
      (hXi_L2 i).integrable one_le_two]
    have himean : ∀ i, μ[X i] = μ[X 0] := fun i => (hident i).integral_eq
    simp only [himean, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hn0]
  have hXbar_var : Tendsto (fun n => Var[Xbar n; μ]) atTop (𝓝 0) := by
    have hvar_eq : ∀ᶠ n : ℕ in atTop, Var[Xbar n; μ] = Var[X 0; μ] / (n : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      change Var[(fun ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω); μ] = _
      rw [variance_const_mul]
      have hcongr : Var[(fun ω => ∑ i ∈ Finset.range n, X i ω); μ] =
          Var[∑ i ∈ Finset.range n, X i; μ] :=
        variance_congr (Filter.Eventually.of_forall fun ω => (Finset.sum_apply ω _ X).symm)
      rw [hcongr, IndepFun.variance_sum (fun i _ => hXi_L2 i)
        (fun i _ j _ hij => hindep.indepFun hij)]
      have hivar : ∀ i, Var[X i; μ] = Var[X 0; μ] := fun i => (hident i).variance_eq
      simp only [hivar, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [hn0]
    exact (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).congr'
      (hvar_eq.mono fun _ h => h.symm)
  have hcentered := theorem_7_2 hXbar_L2 hXbar_var
  have hshift := Hansen_PSE.Common.tendstoInMeasure_comp_continuousAt_const
    (h := fun y : ℝ => y + μ[X 0]) (continuous_id.add continuous_const).continuousAt hcentered
  refine hshift.congr' ?_ (Filter.Eventually.of_forall fun _ => zero_add _)
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine Filter.Eventually.of_forall fun ω => ?_
  dsimp
  rw [hXbar_mean hn, sub_add_cancel]

/-- PSE Result (7.5 weak law under finite variance).
Chebyshev weak law: for square-integrable, pairwise uncorrelated real random variables with a
common mean `m` and uniformly bounded variances `Var[X_i] ≤ σ2`, the sample mean
`n⁻¹ * ∑_{i < n} X_i` converges in probability to `m`. -/
theorem result_7_5_weak_law_finite_variance_uncorrelated
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {m σ2 : ℝ}
    (hL2 : ∀ i, MemLp (X i) 2 μ) (hmean : ∀ i, μ[X i] = m)
    (huncorr : Pairwise fun i j => cov[X i, X j; μ] = 0)
    (hvar : ∀ i, Var[X i; μ] ≤ σ2) :
    TendstoInMeasure μ (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω)
      atTop (fun _ => m) := by
  let Xbar : ℕ → Ω → ℝ := fun n ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω
  have hXbar_L2 : ∀ n, MemLp (Xbar n) 2 μ := fun n =>
    (memLp_finsetSum (Finset.range n) fun i _ => hL2 i).const_mul (n : ℝ)⁻¹
  have hXbar_mean : ∀ {n : ℕ}, 1 ≤ n → μ[Xbar n] = m := by
    intro n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Xbar]
    rw [integral_const_mul, integral_finsetSum (Finset.range n) fun i _ =>
      (hL2 i).integrable one_le_two]
    simp only [hmean, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hn0]
  have hvar_le : ∀ {n : ℕ}, 1 ≤ n → Var[Xbar n; μ] ≤ σ2 / n := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    change Var[(fun ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω); μ] ≤ _
    rw [variance_const_mul, variance_fun_sum' fun i _ => hL2 i]
    have hdiag : ∀ i ∈ Finset.range n,
        ∑ j ∈ Finset.range n, cov[X i, X j; μ] = Var[X i; μ] := by
      intro i hi
      rw [Finset.sum_eq_single i (fun j _ hji => huncorr (Ne.symm hji))
        (fun h => absurd hi h)]
      exact covariance_self (hL2 i).aestronglyMeasurable.aemeasurable
    rw [Finset.sum_congr rfl hdiag]
    have hsum : ∑ i ∈ Finset.range n, Var[X i; μ] ≤ n * σ2 := by
      calc ∑ i ∈ Finset.range n, Var[X i; μ] ≤ ∑ _i ∈ Finset.range n, σ2 :=
            Finset.sum_le_sum fun i _ => hvar i
        _ = n * σ2 := by simp
    calc ((n : ℝ)⁻¹) ^ 2 * ∑ i ∈ Finset.range n, Var[X i; μ]
        ≤ ((n : ℝ)⁻¹) ^ 2 * (n * σ2) := by gcongr
      _ = σ2 / n := by field_simp
  have hXbar_var : Tendsto (fun n => Var[Xbar n; μ]) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ => σ2 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Filter.Eventually.of_forall fun n => variance_nonneg _ _) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact hvar_le hn
  have hcentered := theorem_7_2 hXbar_L2 hXbar_var
  have hshift := Hansen_PSE.Common.tendstoInMeasure_comp_continuousAt_const
    (h := fun y : ℝ => y + m) (continuous_id.add continuous_const).continuousAt hcentered
  refine hshift.congr' ?_ (Filter.Eventually.of_forall fun _ => zero_add _)
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine Filter.Eventually.of_forall fun ω => ?_
  dsimp
  rw [hXbar_mean hn, sub_add_cancel]

/-- PSE Theorem 7.4.
Weak Law of Large Numbers (Khinchin's WLLN): for i.i.d. integrable real random variables `X`,
the sample mean `n⁻¹ * ∑_{i < n} X_i` converges in probability to `μ[X 0]`. -/
theorem theorem_7_4
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hint : Integrable (X 0) μ) :
    TendstoInMeasure μ (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω)
      atTop (fun _ => μ[X 0]) := by
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  have hae := ProbabilityTheory.strong_law_ae_real X hint
    (fun _ _ hij => hindep.indepFun hij) hident
  have hX_ae : ∀ i, AEStronglyMeasurable (X i) μ :=
    fun i => (hident i).aestronglyMeasurable_fst
  have hf_ae : ∀ n : ℕ, AEStronglyMeasurable
      (fun ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω) μ := fun n =>
    ((Finset.aestronglyMeasurable_sum (Finset.range n) fun i _ => hX_ae i).congr
      (Filter.Eventually.of_forall fun ω => Finset.sum_apply ω _ X)).const_mul (n : ℝ)⁻¹
  refine tendstoInMeasure_of_tendsto_ae hf_ae ?_
  filter_upwards [hae] with ω hω
  simpa [div_eq_inv_mul] using hω

/-- PSE Theorem 7.4.
Weak Law of Large Numbers under pairwise independence: for pairwise independent, identically
distributed, integrable real random variables `X` on a probability space, the sample mean
`n⁻¹ * ∑_{i < n} X_i` converges in probability to `μ[X 0]`. -/
theorem theorem_7_4_pairwise
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hindep : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hint : Integrable (X 0) μ) :
    TendstoInMeasure μ (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω)
      atTop (fun _ => μ[X 0]) := by
  have hae := ProbabilityTheory.strong_law_ae_real X hint hindep hident
  have hX_ae : ∀ i, AEStronglyMeasurable (X i) μ :=
    fun i => (hident i).aestronglyMeasurable_fst
  have hf_ae : ∀ n : ℕ, AEStronglyMeasurable
      (fun ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω) μ := fun n =>
    ((Finset.aestronglyMeasurable_sum (Finset.range n) fun i _ => hX_ae i).congr
      (Filter.Eventually.of_forall fun ω => Finset.sum_apply ω _ X)).const_mul (n : ℝ)⁻¹
  refine tendstoInMeasure_of_tendsto_ae hf_ae ?_
  filter_upwards [hae] with ω hω
  simpa [div_eq_inv_mul] using hω

/-- PSE Theorem 7.4.
`L¹` form of the Weak Law of Large Numbers established by the book's truncation proof ((7.11)):
for pairwise independent, identically distributed, integrable real random variables,
`𝔼|n⁻¹ ∑_{i < n} X_i - 𝔼[X_0]| → 0`. -/
theorem theorem_7_4_L1
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} (hindep : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hint : Integrable (X 0) μ) :
    Tendsto (fun n : ℕ => ∫ ω, |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω - μ[X 0]| ∂μ)
      atTop (𝓝 0) := by
  have hLp := ProbabilityTheory.strong_law_Lp le_rfl ENNReal.one_ne_top X
    (memLp_one_iff_integrable.mpr hint) hindep hident
  have hX_ae : ∀ i, AEStronglyMeasurable (X i) μ :=
    fun i => (hident i).aestronglyMeasurable_fst
  have hf_ae : ∀ n : ℕ, AEStronglyMeasurable
      (fun ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω - μ[X 0]) μ := fun n =>
    (((Finset.aestronglyMeasurable_sum (Finset.range n) fun i _ => hX_ae i).congr
      (Filter.Eventually.of_forall fun ω => Finset.sum_apply ω _ X)).const_mul (n : ℝ)⁻¹).sub
      aestronglyMeasurable_const
  have heq : ∀ n : ℕ, ∫ ω, |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω - μ[X 0]| ∂μ =
      (eLpNorm (fun ω => (n : ℝ)⁻¹ • (∑ i ∈ Finset.range n, X i ω) - μ[X 0]) 1 μ).toReal := by
    intro n
    simp only [smul_eq_mul]
    rw [eLpNorm_one_eq_lintegral_enorm (hf_ae n), ← integral_norm_eq_lintegral_enorm (hf_ae n)]
    simp only [Real.norm_eq_abs]
  simp_rw [heq]
  have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hLp
  simpa only [ENNReal.toReal_zero, Function.comp_def] using h

/-- PSE Theorem 7.5.
Consistency of the sample mean: under i.i.d. sampling with `Integrable (X 0) μ`, `X̄_n` is
consistent for the population expectation `μ[X 0]`. -/
theorem theorem_7_5
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hint : Integrable (X 0) μ) :
    TendstoInMeasure μ (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω)
      atTop (fun _ => μ[X 0]) :=
  theorem_7_4 hindep hident hint

/-- PSE Theorem 7.5.
Model form of sample-mean consistency: for a probability law `P` on `S`, measurable `g : S → ℝ`
with `Integrable g P`, and i.i.d. draws `X` with `μ.map (X 0) = P`, the empirical average
`n⁻¹ * ∑_{i < n} g (X_i) - ∫ g ∂P` converges in probability to `0`. -/
theorem theorem_7_5_model
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {P : Measure S} [IsProbabilityMeasure P] {μ : Measure Ω}
    {g : S → ℝ} (hg_meas : Measurable g) (hg_int : Integrable g P)
    {X : ℕ → Ω → S} (hX_aem : ∀ i, AEMeasurable (X i) μ)
    (hindep : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hlaw : μ.map (X 0) = P) :
    TendstoInMeasure μ
      (fun (n : ℕ) ω => (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, g (X i ω)) - ∫ s, g s ∂P)
      atTop 0 := by
  have hY_indep : iIndepFun (fun i => g ∘ X i) μ :=
    hindep.comp (fun _ => g) (fun _ => hg_meas)
  have hY_ident : ∀ i, IdentDistrib (g ∘ X i) (g ∘ X 0) μ μ :=
    fun i => (hident i).comp hg_meas
  have hY0_int : Integrable (g ∘ X 0) μ := by
    rw [← hlaw] at hg_int
    exact (integrable_map_measure hg_int.aestronglyMeasurable (hX_aem 0)).mp hg_int
  have hmean : (∫ ω, g (X 0 ω) ∂μ) = ∫ s, g s ∂P := by
    have hmap := integral_map (hX_aem 0)
      (by rw [hlaw]; exact hg_int.aestronglyMeasurable : AEStronglyMeasurable g (μ.map (X 0)))
    simpa [hlaw] using hmap.symm
  have hwlln := theorem_7_4 hY_indep hY_ident hY0_int
  have hsub := Hansen_PSE.Common.tendstoInMeasure_comp_continuousAt_const
    (h := fun y : ℝ => y - ∫ s, g s ∂P) (continuous_id.sub continuous_const).continuousAt hwlln
  refine hsub.congr_right (Filter.Eventually.of_forall fun _ => ?_)
  simp [Function.comp_apply, hmean]

/-- PSE Theorem 7.6.
Equivalence between Euclidean-norm convergence in probability and coordinatewise convergence in
probability in `EuclideanSpace ℝ (Fin m)` (Definition 7.9). -/
theorem theorem_7_6_coord_iff
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m : ℕ}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin m)} {c : EuclideanSpace ℝ (Fin m)} :
    TendstoInMeasure μ Z atTop (fun _ => c) ↔
      ∀ j : Fin m, TendstoInMeasure μ (fun n ω => Z n ω j) atTop (fun _ => c j) :=
  Hansen_PSE.Common.tendstoInMeasure_euclideanSpace_iff_coord

/-- PSE Theorem 7.6.
Weak Law of Large Numbers for random vectors: for i.i.d. integrable random vectors
`X : ℕ → Ω → EuclideanSpace ℝ (Fin m)` (`𝔼‖X_0‖ < ∞`), `(n : ℝ)⁻¹ • ∑_{i < n} X_i` converges in
probability to `μ[X 0]`. -/
theorem theorem_7_6
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m : ℕ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin m)} (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hint : Integrable (X 0) μ) :
    TendstoInMeasure μ (fun (n : ℕ) ω => (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω)
      atTop (fun _ => μ[X 0]) := by
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  have hae := ProbabilityTheory.strong_law_ae X hint
    (fun _ _ hij => hindep.indepFun hij) hident
  have hX_ae : ∀ i, AEStronglyMeasurable (X i) μ :=
    fun i => (hident i).aestronglyMeasurable_fst
  have hf_ae : ∀ n : ℕ, AEStronglyMeasurable
      (fun ω => (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω) μ := fun n =>
    ((Finset.aestronglyMeasurable_sum (Finset.range n) fun i _ => hX_ae i).congr
      (Filter.Eventually.of_forall fun ω => Finset.sum_apply ω _ X)).fun_const_smul (n : ℝ)⁻¹
  exact tendstoInMeasure_of_tendsto_ae hf_ae hae

/-- PSE Theorem 7.7.
Continuous Mapping Theorem (CMT) for convergence in probability to a constant: if `Z_n →p c`
between pseudo-metric spaces `E, F` and `h : E → F` is continuous at `c`, then `h(Z_n) →p h(c)`. -/
theorem theorem_7_7
    {Ω E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [PseudoMetricSpace E] [PseudoMetricSpace F]
    {Z : ℕ → Ω → E} {c : E} {h : E → F}
    (hh : ContinuousAt h c) (hZ : TendstoInMeasure μ Z atTop (fun _ => c)) :
    TendstoInMeasure μ (fun n ω => h (Z n ω)) atTop (fun _ => h c) :=
  Hansen_PSE.Common.tendstoInMeasure_comp_continuousAt_const hh hZ

/-- PSE Theorem 7.8.
Consistency of smooth/continuous plug-in estimators: if `X_i` are i.i.d. in `S`,
`g : S → EuclideanSpace ℝ (Fin m)` is measurable with `Integrable (g ∘ X 0) μ`, and `h` is
continuous at `θ := μ[g ∘ X 0]`, then `h (n⁻¹ • ∑_{i < n} g (X_i)) →p h θ`. -/
theorem theorem_7_8
    {S Ω F : Type*} [MeasurableSpace S] [MeasurableSpace Ω] [PseudoMetricSpace F]
    {μ : Measure Ω} {m : ℕ}
    {X : ℕ → Ω → S} (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    {g : S → EuclideanSpace ℝ (Fin m)} (hg : Measurable g)
    (hint : Integrable (g ∘ X 0) μ)
    {h : EuclideanSpace ℝ (Fin m) → F} (hh : ContinuousAt h (μ[g ∘ X 0])) :
    TendstoInMeasure μ (fun (n : ℕ) ω => h ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, g (X i ω)))
      atTop (fun _ => h (μ[g ∘ X 0])) := by
  have hY_indep : iIndepFun (fun i => g ∘ X i) μ := hindep.comp (fun _ => g) (fun _ => hg)
  have hY_ident : ∀ i, IdentDistrib (g ∘ X i) (g ∘ X 0) μ μ := fun i => (hident i).comp hg
  exact theorem_7_7 hh (theorem_7_6 hY_indep hY_ident hint)

end Hansen_PSE.Ch07
