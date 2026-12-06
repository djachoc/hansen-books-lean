import Hansen_PSE.Common.MultivariateGaussian
import Hansen_PSE.Common.TendstoInMeasure
import StatLean.AsymptoticStatistics.ForMathlib.Prohorov
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
Shared Piece: Continuous Mapping Theorem (a.e. Continuity) and Stochastic Order (`O_p` / `o_p`).

Provides reusable weak-convergence mapping and stochastic-order infrastructure:
(1) `tendstoInDistribution_comp_of_ae_continuousAt`: general Mann-Wald Continuous Mapping Theorem
  between Polish/Borel pseudo-metric spaces under `∀ᵐ ω' ∂P', ContinuousAt h (Z₀ ω')` (Theorem 8.6).
(2) `BoundedInProbability μ X l r`: eventual `O_p(r_i)` predicate (`∀ ε > 0, ∃ M ≥ 0,
  limsup (μ i {M * |r i| < ‖X i ·‖}) ≤ ENNReal.ofReal ε`), matching PSE Definition 8.14 across
  heterogeneous sample spaces `Ω i`.
(3) `IsLittleOpF μ X l r`: `o_p(r_i)` predicate (`∀ ε > 0, μ i {ε * |r i| < ‖X i ·‖} → 0`).
(4) Full `O_p` / `o_p` calculus: comparison (`IsLittleOpF.boundedInProbability`,
  `BoundedInProbability.isLittleOpF_of_tendsto_ratio`), sums (`BoundedInProbability.add`,
  `IsLittleOpF.add`, mixed `o_p + O_p = O_p`), products (`BoundedInProbability.mul`,
  `IsLittleOpF.mul_boundedInProbability`, `BoundedInProbability.mul_isLittleOpF`, `IsLittleOpF.mul`),
  scalar/rate rescaling, distributional convergence implies `O_p(1)` via Prokhorov tightness
  (`tendstoInDistribution_boundedInProbability`), and `δ`-moment Markov bounds
  (`boundedInProbability_of_lintegral_rpow_le`, `isLittleOpF_of_lintegral_rpow_le`).

Reused across Chapters 8, 9, 10, 11, and 18.
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Hansen_PSE.Common

/-- Mann-Wald Continuous Mapping Theorem for convergence in distribution: if `Z` converges in
distribution to `Z₀` along a countably generated filter `l`, `h : E → F` is Borel measurable, and
`h` is `P'`-almost everywhere continuous at `Z₀`, then `h ∘ Z` converges in distribution to
`h ∘ Z₀`. -/
theorem tendstoInDistribution_comp_of_ae_continuousAt
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {Ω' : Type*} [MeasurableSpace Ω']
    {E F : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    [PseudoMetricSpace F] [MeasurableSpace F] [BorelSpace F]
    {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : ∀ i, Ω i → E} {Z₀ : Ω' → E} {h : E → F}
    (hZ : TendstoInDistribution Z l Z₀ P P')
    (hh_meas : Measurable h)
    (hh_cont : ∀ᵐ ω' ∂P', ContinuousAt h (Z₀ ω')) :
    TendstoInDistribution (fun i ω => h (Z i ω)) l (fun ω' => h (Z₀ ω')) P P' where
  forall_aemeasurable i := hh_meas.comp_aemeasurable (hZ.forall_aemeasurable i)
  aemeasurable_limit := hh_meas.comp_aemeasurable hZ.aemeasurable_limit
  tendsto := by
    have : ∀ i, IsProbabilityMeasure ((P i).map (Z i)) :=
      fun i => isProbabilityMeasure_map_of_aemeasurable (hZ.forall_aemeasurable i)
    have : IsProbabilityMeasure (P'.map Z₀) :=
      isProbabilityMeasure_map_of_aemeasurable hZ.aemeasurable_limit
    have : ∀ i, IsProbabilityMeasure ((P i).map (fun ω => h (Z i ω))) :=
      fun i => isProbabilityMeasure_map_of_aemeasurable
        (hh_meas.comp_aemeasurable (hZ.forall_aemeasurable i))
    have : IsProbabilityMeasure (P'.map (fun ω' => h (Z₀ ω'))) :=
      isProbabilityMeasure_map_of_aemeasurable
        (hh_meas.comp_aemeasurable hZ.aemeasurable_limit)
    let μX : ι → ProbabilityMeasure E := fun i => ⟨(P i).map (Z i), inferInstance⟩
    let μX₀ : ProbabilityMeasure E := ⟨P'.map Z₀, inferInstance⟩
    let μY : ι → ProbabilityMeasure F := fun i => ⟨(P i).map (fun ω => h (Z i ω)), inferInstance⟩
    let μY₀ : ProbabilityMeasure F := ⟨P'.map (fun ω' => h (Z₀ ω')), inferInstance⟩
    change Tendsto μY l (𝓝 μY₀)
    obtain rfl | hl := l.eq_or_neBot
    · simp
    refine MeasureTheory.tendsto_of_forall_isClosed_limsup_le fun C hC => ?_
    rw [← ENNReal.coe_le_coe,
      ENNReal.ofNNReal_limsup (isBoundedUnder_of_eventually_le (a := 1)
        (Eventually.of_forall fun _ => by simp))]
    have hmap_i : (fun i => ((μY i C : ℝ≥0) : ℝ≥0∞)) = fun i => (μX i : Measure E) (h ⁻¹' C) := by
      ext i
      rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
      change ((P i).map (h ∘ Z i)) C = ((P i).map (Z i)) (h ⁻¹' C)
      rw [← AEMeasurable.map_map_of_aemeasurable hh_meas.aemeasurable (hZ.forall_aemeasurable i),
        Measure.map_apply hh_meas hC.measurableSet]
    have hmap_0 : ((μY₀ C : ℝ≥0) : ℝ≥0∞) = (μX₀ : Measure E) (h ⁻¹' C) := by
      rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
      change (P'.map (h ∘ Z₀)) C = (P'.map Z₀) (h ⁻¹' C)
      rw [← AEMeasurable.map_map_of_aemeasurable hh_meas.aemeasurable hZ.aemeasurable_limit,
        Measure.map_apply hh_meas hC.measurableSet]
    rw [hmap_i, hmap_0]
    let D : Set E := {x : E | ¬ ContinuousAt h x}
    have hD_meas : MeasurableSet D := (measurableSet_of_continuousAt h).compl
    have hD_null : (μX₀ : Measure E) D = 0 := by
      change (P'.map Z₀) D = 0
      rw [Measure.map_apply_of_aemeasurable hZ.aemeasurable_limit hD_meas]
      exact ae_iff.mp hh_cont
    have hcl_sub : closure (h ⁻¹' C) ⊆ h ⁻¹' C ∪ D := by
      intro x hx
      by_cases hcont : ContinuousAt h x
      · left
        change h x ∈ C
        rw [← hC.closure_eq, mem_closure_iff_nhds]
        intro V hV
        obtain ⟨y, hyV, hyC⟩ := mem_closure_iff_nhds.mp hx (h ⁻¹' V) (hcont hV)
        exact ⟨h y, hyV, hyC⟩
      · exact Or.inr hcont
    calc limsup (fun i => (μX i : Measure E) (h ⁻¹' C)) l
        ≤ limsup (fun i => (μX i : Measure E) (closure (h ⁻¹' C))) l := by
          refine limsup_le_limsup (Eventually.of_forall fun _ => measure_mono subset_closure)
      _ ≤ (μX₀ : Measure E) (closure (h ⁻¹' C)) :=
          ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hZ.tendsto isClosed_closure
      _ ≤ (μX₀ : Measure E) (h ⁻¹' C ∪ D) := measure_mono hcl_sub
      _ ≤ (μX₀ : Measure E) (h ⁻¹' C) + (μX₀ : Measure E) D := measure_union_le _ _
      _ = (μX₀ : Measure E) (h ⁻¹' C) := by rw [hD_null, add_zero]

/-- Stochastic boundedness `X = O_p(r)` along filter `l` across family of sample spaces `(Ω i, μ i)`:
for every `ε > 0`, there exists `M ≥ 0` such that
`limsup_{i → l} μ_i {ω | M * |r_i| < ‖X_i(ω)‖} ≤ ε`. -/
def BoundedInProbability {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : Type*} [SeminormedAddCommGroup E]
    (μ : ∀ i, Measure (Ω i)) (X : ∀ i, Ω i → E) (l : Filter ι) (r : ι → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 ≤ M ∧
    limsup (fun i => (μ i) {ω | M * |r i| < ‖X i ω‖}) l ≤ ENNReal.ofReal ε

/-- Convergence in probability at rate `r`, `X = o_p(r)`, along filter `l` across family of sample
spaces `(Ω i, μ i)`: for every `ε > 0`, `μ_i {ω | ε * |r_i| < ‖X_i(ω)‖} → 0`. -/
def IsLittleOpF {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : Type*} [SeminormedAddCommGroup E]
    (μ : ∀ i, Measure (Ω i)) (X : ∀ i, Ω i → E) (l : Filter ι) (r : ι → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun i => (μ i) {ω | ε * |r i| < ‖X i ω‖}) l (𝓝 0)

/-- An `ℝ≥0∞`-valued function tends to `0` if its `limsup` is bounded by `ENNReal.ofReal ε` for all
`ε > 0`. -/
theorem ennreal_tendsto_zero_of_forall_limsup_le_ofReal {ι : Type*} {l : Filter ι}
    {u : ι → ℝ≥0∞} (h : ∀ ε : ℝ, 0 < ε → limsup u l ≤ ENNReal.ofReal ε) :
    Tendsto u l (𝓝 0) := by
  have hls : limsup u l = 0 := by
    refine le_antisymm ?_ zero_le
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    simpa using h (ε : ℝ) (NNReal.coe_pos.mpr hε)
  exact tendsto_of_le_liminf_of_limsup_le (by simp) (by rw [hls])

/-- Subadditivity of `limsup` in `ℝ≥0∞` along an arbitrary filter `l` (no `CountableInterFilter`
assumption needed). -/
theorem ennreal_limsup_add_le {ι : Type*} {l : Filter ι} (u v : ι → ℝ≥0∞) :
    limsup (fun i => u i + v i) l ≤ limsup u l + limsup v l := by
  obtain rfl | hl := l.eq_or_neBot
  · simp
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ hlt_top => ?_
  have hu_top : limsup u l < ⊤ := lt_of_le_of_lt le_self_add hlt_top
  have hv_top : limsup v l < ⊤ := lt_of_le_of_lt le_add_self hlt_top
  have hδ2 : (0 : ℝ≥0∞) < (δ : ℝ≥0∞) / 2 := ENNReal.div_pos (by exact_mod_cast hδ.ne') (by norm_num)
  have hu_ev : ∀ᶠ i in l, u i < limsup u l + (δ : ℝ≥0∞) / 2 :=
    eventually_lt_of_limsup_lt (ENNReal.lt_add_right hu_top.ne hδ2.ne')
  have hv_ev : ∀ᶠ i in l, v i < limsup v l + (δ : ℝ≥0∞) / 2 :=
    eventually_lt_of_limsup_lt (ENNReal.lt_add_right hv_top.ne hδ2.ne')
  have hsum_ev : ∀ᶠ i in l, u i + v i ≤ (limsup u l + limsup v l) + δ := by
    filter_upwards [hu_ev, hv_ev] with i hui hvi
    calc u i + v i
        ≤ (limsup u l + (δ : ℝ≥0∞) / 2) + (limsup v l + (δ : ℝ≥0∞) / 2) :=
          add_le_add hui.le hvi.le
      _ = (limsup u l + limsup v l) + ((δ : ℝ≥0∞) / 2 + (δ : ℝ≥0∞) / 2) := by ac_rfl
      _ = (limsup u l + limsup v l) + δ := by rw [ENNReal.add_halves]
  exact (limsup_le_limsup hsum_ev).trans (by simp)

/-- `o_p(r)` implies `O_p(r)`. -/
theorem IsLittleOpF.boundedInProbability {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : Type*} [SeminormedAddCommGroup E] {μ : ∀ i, Measure (Ω i)} {X : ∀ i, Ω i → E}
    {l : Filter ι} {r : ι → ℝ} (h : IsLittleOpF μ X l r) :
    BoundedInProbability μ X l r := by
  intro ε _hε
  refine ⟨1, zero_le_one, ?_⟩
  obtain rfl | hl := l.eq_or_neBot
  · simp
  rw [(h 1 one_pos).limsup_eq]
  exact zero_le

/-- Eventual congruence of rate sequences for `BoundedInProbability`. -/
theorem BoundedInProbability.congr_rate {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : Type*} [SeminormedAddCommGroup E] {μ : ∀ i, Measure (Ω i)} {X : ∀ i, Ω i → E}
    {l : Filter ι} {r s : ι → ℝ}
    (hX : BoundedInProbability μ X l r) (hrs : ∀ᶠ i in l, |r i| = |s i|) :
    BoundedInProbability μ X l s := by
  intro ε hε
  obtain ⟨M, hM0, hM⟩ := hX ε hε
  refine ⟨M, hM0, ?_⟩
  have hev : (fun i => (μ i) {ω | M * |s i| < ‖X i ω‖}) =ᶠ[l]
      fun i => (μ i) {ω | M * |r i| < ‖X i ω‖} :=
    hrs.mono fun i hi => by simp [hi]
  rwa [limsup_congr hev]

/-- Eventual congruence of rate sequences for `IsLittleOpF`. -/
theorem IsLittleOpF.congr_rate {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : Type*} [SeminormedAddCommGroup E] {μ : ∀ i, Measure (Ω i)} {X : ∀ i, Ω i → E}
    {l : Filter ι} {r s : ι → ℝ}
    (hX : IsLittleOpF μ X l r) (hrs : ∀ᶠ i in l, |r i| = |s i|) :
    IsLittleOpF μ X l s := by
  intro ε hε
  refine (hX ε hε).congr' ?_
  filter_upwards [hrs] with i hi
  simp [hi]

/-- If `X = O_p(a)`, `b > 0` eventually, and `a / b → 0`, then `X = o_p(b)`. -/
theorem BoundedInProbability.isLittleOpF_of_tendsto_ratio {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {E : Type*} [SeminormedAddCommGroup E]
    {μ : ∀ i, Measure (Ω i)} {X : ∀ i, Ω i → E} {l : Filter ι} {a b : ι → ℝ}
    (hX : BoundedInProbability μ X l a)
    (hb : ∀ᶠ i in l, 0 < b i)
    (hratio : Tendsto (fun i => a i / b i) l (𝓝 0)) :
    IsLittleOpF μ X l b := by
  intro δ hδ
  refine ennreal_tendsto_zero_of_forall_limsup_le_ofReal fun ε hε => ?_
  obtain ⟨M, _hM0, hM⟩ := hX ε hε
  set M' : ℝ := max M 1
  have hlim : Tendsto (fun i => M' * |a i / b i|) l (𝓝 0) := by
    simpa using (continuous_abs.tendsto 0 |>.comp hratio).const_mul M'
  have hev : ∀ᶠ i in l, {ω | δ * |b i| < ‖X i ω‖} ⊆ {ω | M * |a i| < ‖X i ω‖} := by
    filter_upwards [hb, hlim.eventually (Iio_mem_nhds hδ)] with i hbi hlt ω hω
    have hbi_abs : |b i| = b i := abs_of_pos hbi
    rw [abs_div, hbi_abs] at hlt
    have hMa : M' * |a i| < δ * |b i| := by
      rw [hbi_abs]
      exact (div_lt_iff₀ hbi).mp (by simpa [mul_div_assoc] using hlt)
    have hMM' : M * |a i| ≤ M' * |a i| :=
      mul_le_mul_of_nonneg_right (le_max_left M 1) (abs_nonneg _)
    exact (hMM'.trans_lt hMa).trans hω
  exact (limsup_le_limsup (hev.mono fun _ hi => measure_mono hi)).trans hM

/-- Rescaling by a positive sequence: if `s_i • X_i = O_p(1)` and `s_i > 0` eventually, then
`X_i = O_p(s_i⁻¹)`. -/
theorem BoundedInProbability.of_smul_inv {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : ∀ i, Measure (Ω i)} {X : ∀ i, Ω i → E} {l : Filter ι} {s : ι → ℝ}
    (hs : ∀ᶠ i in l, 0 < s i)
    (h : BoundedInProbability μ (fun i ω => s i • X i ω) l 1) :
    BoundedInProbability μ X l (fun i => (s i)⁻¹) := by
  intro ε hε
  obtain ⟨M, hM0, hM⟩ := h ε hε
  refine ⟨M, hM0, ?_⟩
  have hev : (fun i => (μ i) {ω | M * |(s i)⁻¹| < ‖X i ω‖}) =ᶠ[l]
      fun i => (μ i) {ω | M * |(1 : ι → ℝ) i| < ‖s i • X i ω‖} := by
    filter_upwards [hs] with i hsi
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, abs_inv, Pi.one_apply, abs_one, mul_one,
      norm_smul, Real.norm_eq_abs, abs_of_pos hsi]
    rw [← div_eq_mul_inv, div_lt_iff₀ hsi, mul_comm (‖X i ω‖) (s i)]
  rwa [limsup_congr hev]

/-- Sum rule `O_p(r) + O_p(r) = O_p(r)`. -/
theorem BoundedInProbability.add {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : Type*} [SeminormedAddCommGroup E] {μ : ∀ i, Measure (Ω i)} {X Y : ∀ i, Ω i → E}
    {l : Filter ι} {r : ι → ℝ}
    (hX : BoundedInProbability μ X l r) (hY : BoundedInProbability μ Y l r) :
    BoundedInProbability μ (fun i ω => X i ω + Y i ω) l r := by
  intro ε hε
  obtain ⟨M₁, hM₁0, hM₁⟩ := hX (ε / 2) (half_pos hε)
  obtain ⟨M₂, hM₂0, hM₂⟩ := hY (ε / 2) (half_pos hε)
  refine ⟨M₁ + M₂, add_nonneg hM₁0 hM₂0, ?_⟩
  have hsub : ∀ i, (μ i) {ω | (M₁ + M₂) * |r i| < ‖X i ω + Y i ω‖} ≤
      (μ i) {ω | M₁ * |r i| < ‖X i ω‖} + (μ i) {ω | M₂ * |r i| < ‖Y i ω‖} := by
    intro i
    refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    change (M₁ + M₂) * |r i| < ‖X i ω + Y i ω‖ at hω
    have htri : ‖X i ω + Y i ω‖ ≤ ‖X i ω‖ + ‖Y i ω‖ := norm_add_le _ _
    rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    by_contra hnot
    rcases not_or.mp hnot with ⟨h1, h2⟩
    linarith [not_lt.mp h1, not_lt.mp h2, add_mul M₁ M₂ |r i|]
  calc limsup (fun i => (μ i) {ω | (M₁ + M₂) * |r i| < ‖X i ω + Y i ω‖}) l
      ≤ limsup (fun i => (μ i) {ω | M₁ * |r i| < ‖X i ω‖} + (μ i) {ω | M₂ * |r i| < ‖Y i ω‖}) l :=
        limsup_le_limsup (Eventually.of_forall hsub)
    _ ≤ limsup (fun i => (μ i) {ω | M₁ * |r i| < ‖X i ω‖}) l +
          limsup (fun i => (μ i) {ω | M₂ * |r i| < ‖Y i ω‖}) l := ennreal_limsup_add_le _ _
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hM₁ hM₂
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

/-- Sum rule `o_p(r) + o_p(r) = o_p(r)`. -/
theorem IsLittleOpF.add {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : Type*} [SeminormedAddCommGroup E] {μ : ∀ i, Measure (Ω i)} {X Y : ∀ i, Ω i → E}
    {l : Filter ι} {r : ι → ℝ}
    (hX : IsLittleOpF μ X l r) (hY : IsLittleOpF μ Y l r) :
    IsLittleOpF μ (fun i ω => X i ω + Y i ω) l r := by
  intro ε hε
  have hsum : Tendsto (fun i =>
      (μ i) {ω | (ε / 2) * |r i| < ‖X i ω‖} + (μ i) {ω | (ε / 2) * |r i| < ‖Y i ω‖}) l (𝓝 0) := by
    simpa using (hX (ε / 2) (half_pos hε)).add (hY (ε / 2) (half_pos hε))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) fun i => ?_
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  change ε * |r i| < ‖X i ω + Y i ω‖ at hω
  have htri : ‖X i ω + Y i ω‖ ≤ ‖X i ω‖ + ‖Y i ω‖ := norm_add_le _ _
  rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  by_contra hnot
  rcases not_or.mp hnot with ⟨h1, h2⟩
  linarith [not_lt.mp h1, not_lt.mp h2,
    show (ε / 2) * |r i| + (ε / 2) * |r i| = ε * |r i| from by ring]

/-- Mixed sum rule `o_p(r) + O_p(r) = O_p(r)`. -/
theorem IsLittleOpF.add_boundedInProbability {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {E : Type*} [SeminormedAddCommGroup E]
    {μ : ∀ i, Measure (Ω i)} {X Y : ∀ i, Ω i → E} {l : Filter ι} {r : ι → ℝ}
    (hX : IsLittleOpF μ X l r) (hY : BoundedInProbability μ Y l r) :
    BoundedInProbability μ (fun i ω => X i ω + Y i ω) l r :=
  hX.boundedInProbability.add hY

/-- Mixed sum rule `O_p(r) + o_p(r) = O_p(r)`. -/
theorem BoundedInProbability.add_isLittleOpF {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {E : Type*} [SeminormedAddCommGroup E]
    {μ : ∀ i, Measure (Ω i)} {X Y : ∀ i, Ω i → E} {l : Filter ι} {r : ι → ℝ}
    (hX : BoundedInProbability μ X l r) (hY : IsLittleOpF μ Y l r) :
    BoundedInProbability μ (fun i ω => X i ω + Y i ω) l r :=
  hX.add hY.boundedInProbability

/-- Product rule `O_p(r) * O_p(s) = O_p(r * s)`. -/
theorem BoundedInProbability.mul {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {R : Type*} [SeminormedRing R] {μ : ∀ i, Measure (Ω i)} {X Y : ∀ i, Ω i → R}
    {l : Filter ι} {r s : ι → ℝ}
    (hX : BoundedInProbability μ X l r) (hY : BoundedInProbability μ Y l s) :
    BoundedInProbability μ (fun i ω => X i ω * Y i ω) l (fun i => r i * s i) := by
  intro ε hε
  obtain ⟨M₁, hM₁0, hM₁⟩ := hX (ε / 2) (half_pos hε)
  obtain ⟨M₂, hM₂0, hM₂⟩ := hY (ε / 2) (half_pos hε)
  refine ⟨M₁ * M₂, mul_nonneg hM₁0 hM₂0, ?_⟩
  have hsub : ∀ i, (μ i) {ω | (M₁ * M₂) * |r i * s i| < ‖X i ω * Y i ω‖} ≤
      (μ i) {ω | M₁ * |r i| < ‖X i ω‖} + (μ i) {ω | M₂ * |s i| < ‖Y i ω‖} := by
    intro i
    refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    change (M₁ * M₂) * |r i * s i| < ‖X i ω * Y i ω‖ at hω
    have hnorm : ‖X i ω * Y i ω‖ ≤ ‖X i ω‖ * ‖Y i ω‖ := norm_mul_le _ _
    rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    by_contra hnot
    rcases not_or.mp hnot with ⟨h1, h2⟩
    have hprod : ‖X i ω‖ * ‖Y i ω‖ ≤ (M₁ * |r i|) * (M₂ * |s i|) :=
      mul_le_mul (not_lt.mp h1) (not_lt.mp h2) (norm_nonneg _) (mul_nonneg hM₁0 (abs_nonneg _))
    have heq : (M₁ * M₂) * |r i * s i| = (M₁ * |r i|) * (M₂ * |s i|) := by
      rw [abs_mul]; ring
    linarith
  calc limsup (fun i => (μ i) {ω | (M₁ * M₂) * |r i * s i| < ‖X i ω * Y i ω‖}) l
      ≤ limsup (fun i => (μ i) {ω | M₁ * |r i| < ‖X i ω‖} + (μ i) {ω | M₂ * |s i| < ‖Y i ω‖}) l :=
        limsup_le_limsup (Eventually.of_forall hsub)
    _ ≤ limsup (fun i => (μ i) {ω | M₁ * |r i| < ‖X i ω‖}) l +
          limsup (fun i => (μ i) {ω | M₂ * |s i| < ‖Y i ω‖}) l := ennreal_limsup_add_le _ _
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hM₁ hM₂
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

/-- Mixed product rule `o_p(r) * O_p(s) = o_p(r * s)`. -/
theorem IsLittleOpF.mul_boundedInProbability {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {R : Type*} [SeminormedRing R]
    {μ : ∀ i, Measure (Ω i)} {X Y : ∀ i, Ω i → R} {l : Filter ι} {r s : ι → ℝ}
    (hX : IsLittleOpF μ X l r) (hY : BoundedInProbability μ Y l s) :
    IsLittleOpF μ (fun i ω => X i ω * Y i ω) l (fun i => r i * s i) := by
  obtain rfl | hl := l.eq_or_neBot
  · intro _ _; simp
  intro δ hδ
  refine ennreal_tendsto_zero_of_forall_limsup_le_ofReal fun ε hε => ?_
  obtain ⟨M, _hM0, hM⟩ := hY ε hε
  set M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le one_pos (le_max_right M 1)
  have hsub : ∀ i, (μ i) {ω | δ * |r i * s i| < ‖X i ω * Y i ω‖} ≤
      (μ i) {ω | (δ / M') * |r i| < ‖X i ω‖} + (μ i) {ω | M * |s i| < ‖Y i ω‖} := by
    intro i
    refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    change δ * |r i * s i| < ‖X i ω * Y i ω‖ at hω
    have hnorm : ‖X i ω * Y i ω‖ ≤ ‖X i ω‖ * ‖Y i ω‖ := norm_mul_le _ _
    rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    by_contra hnot
    rcases not_or.mp hnot with ⟨h1, h2⟩
    have h2' : ‖Y i ω‖ ≤ M' * |s i| :=
      (not_lt.mp h2).trans (mul_le_mul_of_nonneg_right (le_max_left M 1) (abs_nonneg _))
    have hprod : ‖X i ω‖ * ‖Y i ω‖ ≤ ((δ / M') * |r i|) * (M' * |s i|) :=
      mul_le_mul (not_lt.mp h1) h2' (norm_nonneg _)
        (mul_nonneg (div_pos hδ hM'_pos).le (abs_nonneg _))
    have heq : ((δ / M') * |r i|) * (M' * |s i|) = δ * |r i * s i| := by
      rw [abs_mul]
      field_simp [hM'_pos.ne']
    linarith
  have hX_ls : limsup (fun i => (μ i) {ω | (δ / M') * |r i| < ‖X i ω‖}) l = 0 :=
    (hX (δ / M') (div_pos hδ hM'_pos)).limsup_eq
  calc limsup (fun i => (μ i) {ω | δ * |r i * s i| < ‖X i ω * Y i ω‖}) l
      ≤ limsup (fun i => (μ i) {ω | (δ / M') * |r i| < ‖X i ω‖} +
          (μ i) {ω | M * |s i| < ‖Y i ω‖}) l := limsup_le_limsup (Eventually.of_forall hsub)
    _ ≤ limsup (fun i => (μ i) {ω | (δ / M') * |r i| < ‖X i ω‖}) l +
          limsup (fun i => (μ i) {ω | M * |s i| < ‖Y i ω‖}) l := ennreal_limsup_add_le _ _
    _ = limsup (fun i => (μ i) {ω | M * |s i| < ‖Y i ω‖}) l := by rw [hX_ls, zero_add]
    _ ≤ ENNReal.ofReal ε := hM

/-- Mixed product rule `O_p(r) * o_p(s) = o_p(r * s)`. -/
theorem BoundedInProbability.mul_isLittleOpF {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {R : Type*} [SeminormedRing R]
    {μ : ∀ i, Measure (Ω i)} {X Y : ∀ i, Ω i → R} {l : Filter ι} {r s : ι → ℝ}
    (hX : BoundedInProbability μ X l r) (hY : IsLittleOpF μ Y l s) :
    IsLittleOpF μ (fun i ω => X i ω * Y i ω) l (fun i => r i * s i) := by
  obtain rfl | hl := l.eq_or_neBot
  · intro _ _; simp
  intro δ hδ
  refine ennreal_tendsto_zero_of_forall_limsup_le_ofReal fun ε hε => ?_
  obtain ⟨M, _hM0, hM⟩ := hX ε hε
  set M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le one_pos (le_max_right M 1)
  have hsub : ∀ i, (μ i) {ω | δ * |r i * s i| < ‖X i ω * Y i ω‖} ≤
      (μ i) {ω | M * |r i| < ‖X i ω‖} + (μ i) {ω | (δ / M') * |s i| < ‖Y i ω‖} := by
    intro i
    refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    change δ * |r i * s i| < ‖X i ω * Y i ω‖ at hω
    have hnorm : ‖X i ω * Y i ω‖ ≤ ‖X i ω‖ * ‖Y i ω‖ := norm_mul_le _ _
    rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    by_contra hnot
    rcases not_or.mp hnot with ⟨h1, h2⟩
    have h1' : ‖X i ω‖ ≤ M' * |r i| :=
      (not_lt.mp h1).trans (mul_le_mul_of_nonneg_right (le_max_left M 1) (abs_nonneg _))
    have hprod : ‖X i ω‖ * ‖Y i ω‖ ≤ (M' * |r i|) * ((δ / M') * |s i|) :=
      mul_le_mul h1' (not_lt.mp h2) (norm_nonneg _)
        (mul_nonneg hM'_pos.le (abs_nonneg _))
    have heq : (M' * |r i|) * ((δ / M') * |s i|) = δ * |r i * s i| := by
      rw [abs_mul]
      field_simp [hM'_pos.ne']
    linarith
  have hY_ls : limsup (fun i => (μ i) {ω | (δ / M') * |s i| < ‖Y i ω‖}) l = 0 :=
    (hY (δ / M') (div_pos hδ hM'_pos)).limsup_eq
  calc limsup (fun i => (μ i) {ω | δ * |r i * s i| < ‖X i ω * Y i ω‖}) l
      ≤ limsup (fun i => (μ i) {ω | M * |r i| < ‖X i ω‖} +
          (μ i) {ω | (δ / M') * |s i| < ‖Y i ω‖}) l := limsup_le_limsup (Eventually.of_forall hsub)
    _ ≤ limsup (fun i => (μ i) {ω | M * |r i| < ‖X i ω‖}) l +
          limsup (fun i => (μ i) {ω | (δ / M') * |s i| < ‖Y i ω‖}) l := ennreal_limsup_add_le _ _
    _ = limsup (fun i => (μ i) {ω | M * |r i| < ‖X i ω‖}) l := by rw [hY_ls, add_zero]
    _ ≤ ENNReal.ofReal ε := hM

/-- Product rule `o_p(r) * o_p(s) = o_p(r * s)`. -/
theorem IsLittleOpF.mul {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {R : Type*} [SeminormedRing R] {μ : ∀ i, Measure (Ω i)} {X Y : ∀ i, Ω i → R}
    {l : Filter ι} {r s : ι → ℝ}
    (hX : IsLittleOpF μ X l r) (hY : IsLittleOpF μ Y l s) :
    IsLittleOpF μ (fun i ω => X i ω * Y i ω) l (fun i => r i * s i) :=
  hX.mul_boundedInProbability hY.boundedInProbability

/-- Convergence in distribution in a Polish normed group implies `O_p(1)` via Prokhorov tightness. -/
theorem tendstoInDistribution_boundedInProbability
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {Ω' : Type*} [MeasurableSpace Ω']
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : ∀ n, Ω n → E} {Z₀ : Ω' → E}
    (hZ : TendstoInDistribution Z atTop Z₀ P P') :
    BoundedInProbability P Z atTop 1 := by
  have : ∀ n, IsProbabilityMeasure ((P n).map (Z n)) :=
    fun n => isProbabilityMeasure_map_of_aemeasurable (hZ.forall_aemeasurable n)
  have : IsProbabilityMeasure (P'.map Z₀) :=
    isProbabilityMeasure_map_of_aemeasurable hZ.aemeasurable_limit
  have hwc : AsymptoticStatistics.WeakConverges (fun n => (P n).map (Z n)) (P'.map Z₀) :=
    (tendstoInDistribution_iff_weakConverges hZ.forall_aemeasurable hZ.aemeasurable_limit).mp hZ
  have htight : IsTightMeasureSet (Set.range (fun n => (P n).map (Z n))) :=
    AsymptoticStatistics.Prohorov.weakConverges_range_tight _ (P'.map Z₀) hwc
  intro ε hε
  obtain ⟨K, hK_compact, hK⟩ :=
    (AsymptoticStatistics.Prohorov.isTightMeasureSet_range_iff_singleton_tight _).mp htight
      (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
  obtain ⟨r, hr⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hK_compact.isBounded
  set M : ℝ := max r 0
  refine ⟨M, le_max_right r 0, ?_⟩
  have hS_meas : MeasurableSet {x : E | M < ‖x‖} :=
    measurableSet_lt measurable_const continuous_norm.measurable
  have hSKc : {x : E | M < ‖x‖} ⊆ Kᶜ := by
    intro x hx hxK
    have hxball : x ∈ Metric.closedBall (0 : E) M :=
      (hr.trans (Metric.closedBall_subset_closedBall (le_max_left r 0))) hxK
    simp only [Metric.mem_closedBall, dist_zero_right] at hxball
    exact not_le_of_gt hx hxball
  have hall : ∀ n, (P n) {ω | M * |(1 : ℕ → ℝ) n| < ‖Z n ω‖} ≤ ENNReal.ofReal ε := by
    intro n
    simp only [Pi.one_apply, abs_one, mul_one]
    have hmap : (P n) {ω | M < ‖Z n ω‖} = ((P n).map (Z n)) {x : E | M < ‖x‖} :=
      (Measure.map_apply_of_aemeasurable (hZ.forall_aemeasurable n) hS_meas).symm
    rw [hmap]
    exact (measure_mono hSKc).trans (hK n)
  exact (limsup_le_limsup (Eventually.of_forall hall)).trans (by simp)

/-- Markov `δ`-moment bound for `O_p`: if `∫⁻ ‖Z_i‖ₑ^δ ∂P_i ≤ M * a_i` eventually (`δ > 0`, `a_i > 0`),
then `Z = O_p(a^{1/δ})`. -/
theorem boundedInProbability_of_lintegral_rpow_le
    {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {P : ∀ i, Measure (Ω i)} {Z : ∀ i, Ω i → E}
    (hZ : ∀ i, AEMeasurable (Z i) (P i))
    {δ : ℝ} (hδ : 0 < δ) {a : ι → ℝ} (ha : ∀ᶠ i in l, 0 < a i)
    {M : ℝ} (hbound : ∀ᶠ i in l, ∫⁻ ω, ‖Z i ω‖ₑ ^ δ ∂(P i) ≤ ENNReal.ofReal (M * a i)) :
    BoundedInProbability P Z l (fun i => (a i) ^ (1 / δ)) := by
  intro ε hε
  obtain rfl | hl := l.eq_or_neBot
  · exact ⟨0, le_rfl, by simp⟩
  set M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le one_pos (le_max_right M 1)
  set B : ℝ := (M' / ε) ^ (1 / δ)
  have hB_pos : 0 < B := Real.rpow_pos_of_pos (div_pos hM'_pos hε) (1 / δ)
  refine ⟨B, hB_pos.le, ?_⟩
  have hev : ∀ᶠ i in l, (P i) {ω | B * |(a i) ^ (1 / δ)| < ‖Z i ω‖} ≤ ENNReal.ofReal ε := by
    filter_upwards [ha, hbound] with i hai hbi
    have hai_rpow_pos : 0 < (a i) ^ (1 / δ) := Real.rpow_pos_of_pos hai (1 / δ)
    have hthresh_pos : 0 < (M' / ε) * a i := mul_pos (div_pos hM'_pos hε) hai
    have hB_pow : (B * |(a i) ^ (1 / δ)|) ^ δ = (M' / ε) * a i := by
      rw [abs_of_pos hai_rpow_pos, Real.mul_rpow hB_pos.le hai_rpow_pos.le,
        ← Real.rpow_mul (div_pos hM'_pos hε).le,
        ← Real.rpow_mul hai.le, one_div_mul_cancel hδ.ne', Real.rpow_one, Real.rpow_one]
    have hsub : {ω | B * |(a i) ^ (1 / δ)| < ‖Z i ω‖} ⊆
        {ω | ENNReal.ofReal ((M' / ε) * a i) ≤ ‖Z i ω‖ₑ ^ δ} := by
      intro ω hω
      change B * |(a i) ^ (1 / δ)| < ‖Z i ω‖ at hω
      have hrpow_lt : (B * |(a i) ^ (1 / δ)|) ^ δ < ‖Z i ω‖ ^ δ :=
        Real.rpow_lt_rpow (mul_pos hB_pos (abs_pos.mpr hai_rpow_pos.ne')).le hω hδ
      rw [hB_pow] at hrpow_lt
      rw [Set.mem_ofPred_eq, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hδ.le]
      exact ENNReal.ofReal_le_ofReal hrpow_lt.le
    have hf_aem : AEMeasurable (fun ω => ‖Z i ω‖ₑ ^ δ) (P i) :=
      ((hZ i).enorm).pow_const δ
    have hc0 : ENNReal.ofReal ((M' / ε) * a i) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr hthresh_pos).ne'
    calc (P i) {ω | B * |(a i) ^ (1 / δ)| < ‖Z i ω‖}
        ≤ (P i) {ω | ENNReal.ofReal ((M' / ε) * a i) ≤ ‖Z i ω‖ₑ ^ δ} := measure_mono hsub
      _ ≤ (∫⁻ ω, ‖Z i ω‖ₑ ^ δ ∂(P i)) / ENNReal.ofReal ((M' / ε) * a i) :=
          meas_ge_le_lintegral_div hf_aem hc0 ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (M' * a i) / ENNReal.ofReal ((M' / ε) * a i) := by
          gcongr
          exact hbi.trans (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (le_max_left M 1) hai.le))
      _ = ENNReal.ofReal ((M' * a i) / ((M' / ε) * a i)) :=
          (ENNReal.ofReal_div_of_pos hthresh_pos).symm
      _ = ENNReal.ofReal ε := by
          congr 1
          field_simp [hM'_pos.ne', hε.ne', hai.ne']
  exact (limsup_le_limsup hev).trans (by simp)

/-- Markov `δ`-moment bound for `o_p`: if for every `c > 0`, `∫⁻ ‖Z_i‖ₑ^δ ∂P_i ≤ c * a_i` eventually
(`δ > 0`, `a_i > 0`), then `Z = o_p(a^{1/δ})`. -/
theorem isLittleOpF_of_lintegral_rpow_le
    {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {P : ∀ i, Measure (Ω i)} {Z : ∀ i, Ω i → E}
    (hZ : ∀ i, AEMeasurable (Z i) (P i))
    {δ : ℝ} (hδ : 0 < δ) {a : ι → ℝ} (ha : ∀ᶠ i in l, 0 < a i)
    (hbound : ∀ c : ℝ, 0 < c → ∀ᶠ i in l, ∫⁻ ω, ‖Z i ω‖ₑ ^ δ ∂(P i) ≤ ENNReal.ofReal (c * a i)) :
    IsLittleOpF P Z l (fun i => (a i) ^ (1 / δ)) := by
  obtain rfl | hl := l.eq_or_neBot
  · intro _ _; simp
  intro η hη
  refine ennreal_tendsto_zero_of_forall_limsup_le_ofReal fun ε hε => ?_
  have hηδ_pos : 0 < η ^ δ := Real.rpow_pos_of_pos hη δ
  set c : ℝ := ε * η ^ δ
  have hc_pos : 0 < c := mul_pos hε hηδ_pos
  have hev : ∀ᶠ i in l, (P i) {ω | η * |(a i) ^ (1 / δ)| < ‖Z i ω‖} ≤ ENNReal.ofReal ε := by
    filter_upwards [ha, hbound c hc_pos] with i hai hbi
    have hai_rpow_pos : 0 < (a i) ^ (1 / δ) := Real.rpow_pos_of_pos hai (1 / δ)
    have hthresh_pos : 0 < η ^ δ * a i := mul_pos hηδ_pos hai
    have hη_pow : (η * |(a i) ^ (1 / δ)|) ^ δ = η ^ δ * a i := by
      rw [abs_of_pos hai_rpow_pos, Real.mul_rpow hη.le hai_rpow_pos.le,
        ← Real.rpow_mul hai.le, one_div_mul_cancel hδ.ne', Real.rpow_one]
    have hsub : {ω | η * |(a i) ^ (1 / δ)| < ‖Z i ω‖} ⊆
        {ω | ENNReal.ofReal (η ^ δ * a i) ≤ ‖Z i ω‖ₑ ^ δ} := by
      intro ω hω
      change η * |(a i) ^ (1 / δ)| < ‖Z i ω‖ at hω
      have hrpow_lt : (η * |(a i) ^ (1 / δ)|) ^ δ < ‖Z i ω‖ ^ δ :=
        Real.rpow_lt_rpow (mul_pos hη (abs_pos.mpr hai_rpow_pos.ne')).le hω hδ
      rw [hη_pow] at hrpow_lt
      rw [Set.mem_ofPred_eq, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hδ.le]
      exact ENNReal.ofReal_le_ofReal hrpow_lt.le
    have hf_aem : AEMeasurable (fun ω => ‖Z i ω‖ₑ ^ δ) (P i) :=
      ((hZ i).enorm).pow_const δ
    have hc0 : ENNReal.ofReal (η ^ δ * a i) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr hthresh_pos).ne'
    calc (P i) {ω | η * |(a i) ^ (1 / δ)| < ‖Z i ω‖}
        ≤ (P i) {ω | ENNReal.ofReal (η ^ δ * a i) ≤ ‖Z i ω‖ₑ ^ δ} := measure_mono hsub
      _ ≤ (∫⁻ ω, ‖Z i ω‖ₑ ^ δ ∂(P i)) / ENNReal.ofReal (η ^ δ * a i) :=
          meas_ge_le_lintegral_div hf_aem hc0 ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (c * a i) / ENNReal.ofReal (η ^ δ * a i) := by gcongr
      _ = ENNReal.ofReal ((c * a i) / (η ^ δ * a i)) :=
          (ENNReal.ofReal_div_of_pos hthresh_pos).symm
      _ = ENNReal.ofReal ε := by
          congr 1
          dsimp [c]
          field_simp [hηδ_pos.ne', hai.ne']
  exact (limsup_le_limsup hev).trans (by simp)

end Hansen_PSE.Common
