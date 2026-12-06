import Hansen_METRICS.Ch16.ADFSampleComponents

/-! # ECON Theorem 16.14: boundedness and convergence in probability for real statistics

Elementary closure rules for real statistics that are bounded in probability or that
converge to zero in probability, used to control the augmented Dickey-Fuller
nuisance terms with second moments only. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace Hansen_METRICS.Ch16

variable {Ω : Type*} [MeasurableSpace Ω]

/-- ECON Theorem 16.14. A sequence of real statistics is bounded in probability. -/
def ADFBoundedInProb (P : Measure Ω) (Z : ℕ → Ω → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ᶠ n in atTop, P {ω | M < |Z n ω|} ≤ ENNReal.ofReal ε

/-- ECON Theorem 16.14. Convergence to zero in probability through real tolerances. -/
theorem adf_tendstoInMeasure_zero_iff {P : Measure Ω} {Z : ℕ → Ω → ℝ} :
    TendstoInMeasure P Z atTop (fun _ => 0) ↔
      ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η →
        ∀ᶠ n in atTop, P {ω | ε ≤ |Z n ω|} ≤ ENNReal.ofReal η := by
  rw [tendstoInMeasure_iff_norm]
  simp only [sub_zero, Real.norm_eq_abs]
  constructor
  · intro h ε hε η hη
    exact ENNReal.tendsto_nhds_zero.1 (h ε hε) _ (ENNReal.ofReal_pos.2 hη)
  · intro h ε hε
    refine ENNReal.tendsto_nhds_zero.2 fun δ hδ => ?_
    by_cases htop : δ = ⊤
    · exact Eventually.of_forall fun _ => htop ▸ le_top
    · have hpos : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' htop
      filter_upwards [h ε hε δ.toReal hpos] with n hn
      rwa [ENNReal.ofReal_toReal htop] at hn

private theorem adf_ofReal_half (η : ℝ) (hη : 0 < η) :
    ENNReal.ofReal (η/2) + ENNReal.ofReal (η/2) = ENNReal.ofReal η := by
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- ECON Theorem 16.14. Bounded in probability is inherited by smaller statistics. -/
theorem ADFBoundedInProb.mono {P : Measure Ω} {Z W : ℕ → Ω → ℝ}
    (h : ADFBoundedInProb P W) (hle : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, |Z n ω| ≤ |W n ω|) :
    ADFBoundedInProb P Z := by
  intro ε hε
  obtain ⟨M, hM⟩ := h ε hε
  refine ⟨M, ?_⟩
  filter_upwards [hM, hle] with n hn hl
  refine (measure_mono_ae ?_).trans hn
  filter_upwards [hl] with ω hω hZ
  exact lt_of_lt_of_le hZ hω

/-- ECON Theorem 16.14. A bounded-in-probability bound can be taken nonnegative and large. -/
theorem ADFBoundedInProb.exists_ge {P : Measure Ω} {Z : ℕ → Ω → ℝ}
    (h : ADFBoundedInProb P Z) (ε : ℝ) (hε : 0 < ε) (M₀ : ℝ) :
    ∃ M : ℝ, M₀ ≤ M ∧ ∀ᶠ n in atTop, P {ω | M < |Z n ω|} ≤ ENNReal.ofReal ε := by
  obtain ⟨M, hM⟩ := h ε hε
  refine ⟨max M M₀, le_max_right _ _, ?_⟩
  filter_upwards [hM] with n hn
  exact (measure_mono fun ω (hω : max M M₀ < |Z n ω|) =>
    (show M < |Z n ω| from (le_max_left _ _).trans_lt hω)).trans hn

/-- ECON Theorem 16.14. Sums of statistics bounded in probability are bounded in probability. -/
theorem ADFBoundedInProb.add {P : Measure Ω} {Z W : ℕ → Ω → ℝ}
    (hZ : ADFBoundedInProb P Z) (hW : ADFBoundedInProb P W) :
    ADFBoundedInProb P (fun n ω => Z n ω + W n ω) := by
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := hZ (ε/2) (by positivity)
  obtain ⟨M₂, hM₂⟩ := hW (ε/2) (by positivity)
  refine ⟨M₁ + M₂, ?_⟩
  filter_upwards [hM₁, hM₂] with n h₁ h₂
  have hsub : {ω | M₁ + M₂ < |Z n ω + W n ω|} ⊆
      {ω | M₁ < |Z n ω|} ∪ {ω | M₂ < |W n ω|} := by
    intro ω hω
    by_contra hc
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hc hω
    linarith [abs_add_le (Z n ω) (W n ω)]
  calc P _ ≤ P ({ω | M₁ < |Z n ω|} ∪ {ω | M₂ < |W n ω|}) := measure_mono hsub
    _ ≤ P {ω | M₁ < |Z n ω|} + P {ω | M₂ < |W n ω|} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (ε/2) + ENNReal.ofReal (ε/2) := add_le_add h₁ h₂
    _ = ENNReal.ofReal ε := adf_ofReal_half ε hε

/-- ECON Theorem 16.14. Products of statistics bounded in probability are bounded in probability. -/
theorem ADFBoundedInProb.mul {P : Measure Ω} {Z W : ℕ → Ω → ℝ}
    (hZ : ADFBoundedInProb P Z) (hW : ADFBoundedInProb P W) :
    ADFBoundedInProb P (fun n ω => Z n ω * W n ω) := by
  intro ε hε
  obtain ⟨M₁, h0₁, hM₁⟩ := hZ.exists_ge (ε/2) (by positivity) 0
  obtain ⟨M₂, h0₂, hM₂⟩ := hW.exists_ge (ε/2) (by positivity) 0
  refine ⟨M₁ * M₂, ?_⟩
  filter_upwards [hM₁, hM₂] with n h₁ h₂
  have hsub : {ω | M₁ * M₂ < |Z n ω * W n ω|} ⊆
      {ω | M₁ < |Z n ω|} ∪ {ω | M₂ < |W n ω|} := by
    intro ω hω
    by_contra hc
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hc hω
    rw [abs_mul] at hω
    have := mul_le_mul hc.1 hc.2 (abs_nonneg _) h0₁
    linarith
  calc P _ ≤ P ({ω | M₁ < |Z n ω|} ∪ {ω | M₂ < |W n ω|}) := measure_mono hsub
    _ ≤ P {ω | M₁ < |Z n ω|} + P {ω | M₂ < |W n ω|} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (ε/2) + ENNReal.ofReal (ε/2) := add_le_add h₁ h₂
    _ = ENNReal.ofReal ε := adf_ofReal_half ε hε

/-- ECON Theorem 16.14. Statistics converging in probability to a constant are bounded in probability. -/
theorem adf_boundedInProb_of_tendstoInMeasure {P : Measure Ω} {Z : ℕ → Ω → ℝ} {c : ℝ}
    (h : TendstoInMeasure P Z atTop (fun _ => c)) : ADFBoundedInProb P Z := by
  intro ε hε
  refine ⟨|c| + 1, ?_⟩
  rw [tendstoInMeasure_iff_norm] at h
  filter_upwards [ENNReal.tendsto_nhds_zero.1 (h 1 one_pos) _ (ENNReal.ofReal_pos.2 hε)] with n hn
  refine (measure_mono fun ω (hω : |c| + 1 < |Z n ω|) => ?_).trans hn
  change 1 ≤ ‖Z n ω - c‖
  rw [Real.norm_eq_abs]
  have := abs_sub_abs_le_abs_sub (Z n ω) c
  linarith

/-- ECON Theorem 16.14. Statistics with bounded absolute first moments are bounded in probability. -/
theorem adf_boundedInProb_of_integral_le {P : Measure Ω} [IsFiniteMeasure P]
    {Z : ℕ → Ω → ℝ} {K : ℝ} (hI : ∀ᶠ n in atTop, Integrable (Z n) P)
    (hK : ∀ᶠ n in atTop, ∫ ω, |Z n ω| ∂P ≤ K) : ADFBoundedInProb P Z := by
  intro ε hε
  set M : ℝ := max K 0 / ε + 1 with hMdef
  have hM : 0 < M := by positivity
  have hMε : M * ε = max K 0 + ε := by
    rw [hMdef]
    field_simp
  refine ⟨M, ?_⟩
  filter_upwards [hI, hK] with n hIn hKn
  have hmk := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω => abs_nonneg (Z n ω)) hIn.abs M
  have hp : P.real {ω | M ≤ |Z n ω|} ≤ ε := by
    by_contra hc
    push Not at hc
    have h1 : M * ε < M * P.real {ω | M ≤ |Z n ω|} := mul_lt_mul_of_pos_left hc hM
    have h2 : max K 0 ≥ K := le_max_left _ _
    linarith
  calc P {ω | M < |Z n ω|} ≤ P {ω | M ≤ |Z n ω|} :=
        measure_mono fun ω (h : M < |Z n ω|) => show M ≤ |Z n ω| from le_of_lt h
    _ = ENNReal.ofReal (P.real {ω | M ≤ |Z n ω|}) := (ofReal_measureReal).symm
    _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hp

/-- ECON Theorem 16.14. A fixed measurable random variable is bounded in probability. -/
theorem adf_boundedInProb_fixed {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → ℝ}
    (hf : Measurable f) : ADFBoundedInProb P (fun _ => f) := by
  intro ε hε
  have h := tendsto_measure_iInter_atTop (μ := P) (s := fun M : ℕ => {ω | (M : ℝ) < |f ω|})
    (fun _ => (measurableSet_lt measurable_const hf.abs).nullMeasurableSet)
    (fun a b hab ω (hω : (b : ℝ) < |f ω|) =>
      show (a : ℝ) < |f ω| from lt_of_le_of_lt (Nat.cast_le.2 hab) hω)
    ⟨0, measure_ne_top _ _⟩
  have hempty : (⋂ M : ℕ, {ω | (M : ℝ) < |f ω|}) = ∅ := by
    ext ω
    simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_lt]
    exact exists_nat_ge _
  rw [hempty, measure_empty] at h
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_nhds_zero.1 h _ (ENNReal.ofReal_pos.2 hε)).exists
  exact ⟨N, Eventually.of_forall fun _ => hN⟩

/-- ECON Theorem 16.14. A deterministic constant is bounded in probability. -/
theorem adf_boundedInProb_const {P : Measure Ω} (c : ℝ) :
    ADFBoundedInProb P (fun _ _ => c) := by
  intro ε hε
  refine ⟨|c|, Eventually.of_forall fun _ => ?_⟩
  have : {ω : Ω | |c| < |c|} = ∅ := by ext; simp
  rw [this, measure_empty]
  exact zero_le

/-- ECON Theorem 16.14. Sums of statistics converging to zero in probability converge to zero. -/
theorem adf_tendstoInMeasure_zero_add {P : Measure Ω} {Z W : ℕ → Ω → ℝ}
    (hZ : TendstoInMeasure P Z atTop (fun _ => 0)) (hW : TendstoInMeasure P W atTop (fun _ => 0)) :
    TendstoInMeasure P (fun n ω => Z n ω + W n ω) atTop (fun _ => 0) := by
  rw [adf_tendstoInMeasure_zero_iff] at hZ hW ⊢
  intro ε hε η hη
  filter_upwards [hZ (ε/2) (by positivity) (η/2) (by positivity),
    hW (ε/2) (by positivity) (η/2) (by positivity)] with n h₁ h₂
  have hsub : {ω | ε ≤ |Z n ω + W n ω|} ⊆
      {ω | ε/2 ≤ |Z n ω|} ∪ {ω | ε/2 ≤ |W n ω|} := by
    intro ω hω
    by_contra hc
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hc hω
    linarith [abs_add_le (Z n ω) (W n ω)]
  calc P _ ≤ P ({ω | ε/2 ≤ |Z n ω|} ∪ {ω | ε/2 ≤ |W n ω|}) := measure_mono hsub
    _ ≤ P {ω | ε/2 ≤ |Z n ω|} + P {ω | ε/2 ≤ |W n ω|} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (η/2) + ENNReal.ofReal (η/2) := add_le_add h₁ h₂
    _ = ENNReal.ofReal η := adf_ofReal_half η hη

/-- ECON Theorem 16.14. The zero statistic converges to zero in probability. -/
theorem adf_tendstoInMeasure_zero_zero {P : Measure Ω} :
    TendstoInMeasure P (fun (_ : ℕ) (_ : Ω) => (0 : ℝ)) atTop (fun _ => 0) := by
  rw [adf_tendstoInMeasure_zero_iff]
  intro ε hε η _
  refine Eventually.of_forall fun _ => ?_
  have : {ω : Ω | ε ≤ |(0 : ℝ)|} = ∅ := by
    ext
    simp only [abs_zero, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
    exact hε
  rw [this, measure_empty]
  exact zero_le

/-- ECON Theorem 16.14. Finite sums of statistics converging to zero in probability. -/
theorem adf_tendstoInMeasure_zero_sum {P : Measure Ω} {ι : Type*} (s : Finset ι)
    (Z : ι → ℕ → Ω → ℝ) (h : ∀ i ∈ s, TendstoInMeasure P (Z i) atTop (fun _ => 0)) :
    TendstoInMeasure P (fun n ω => ∑ i ∈ s, Z i n ω) atTop (fun _ => 0) := by
  have hs := Finset.sum_induction Z
    (fun F : ℕ → Ω → ℝ => TendstoInMeasure P F atTop (fun _ => 0))
    (fun F G hF hG => adf_tendstoInMeasure_zero_add hF hG) adf_tendstoInMeasure_zero_zero h
  convert hs using 2 with n
  funext ω
  simp only [Finset.sum_apply]

/-- ECON Theorem 16.14. Finite sums of statistics bounded in probability. -/
theorem adf_boundedInProb_sum {P : Measure Ω} {ι : Type*} (s : Finset ι)
    (Z : ι → ℕ → Ω → ℝ) (h : ∀ i ∈ s, ADFBoundedInProb P (Z i)) :
    ADFBoundedInProb P (fun n ω => ∑ i ∈ s, Z i n ω) := by
  have hs := Finset.sum_induction Z (fun F : ℕ → Ω → ℝ => ADFBoundedInProb P F)
    (fun F G hF hG => hF.add hG) (adf_boundedInProb_const 0) h
  convert hs using 2 with n
  funext ω
  simp only [Finset.sum_apply]

/-- ECON Theorem 16.14. Domination by a statistic converging to zero in probability. -/
theorem adf_tendstoInMeasure_zero_of_abs_le {P : Measure Ω} {Z W : ℕ → Ω → ℝ}
    (hW : TendstoInMeasure P W atTop (fun _ => 0))
    (hle : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, |Z n ω| ≤ |W n ω|) :
    TendstoInMeasure P Z atTop (fun _ => 0) := by
  rw [adf_tendstoInMeasure_zero_iff] at hW ⊢
  intro ε hε η hη
  filter_upwards [hW ε hε η hη, hle] with n hn hl
  refine (measure_mono_ae ?_).trans hn
  filter_upwards [hl] with ω hω hZ
  exact le_trans hZ hω

/-- ECON Theorem 16.14. A bounded statistic times one converging to zero converges to zero. -/
theorem adf_tendstoInMeasure_zero_mul {P : Measure Ω} {Z W : ℕ → Ω → ℝ}
    (hZ : ADFBoundedInProb P Z) (hW : TendstoInMeasure P W atTop (fun _ => 0)) :
    TendstoInMeasure P (fun n ω => Z n ω * W n ω) atTop (fun _ => 0) := by
  rw [adf_tendstoInMeasure_zero_iff] at hW ⊢
  intro ε hε η hη
  obtain ⟨M, hM1, hM⟩ := hZ.exists_ge (η/2) (by positivity) 1
  have hMpos : 0 < M := by linarith
  filter_upwards [hM, hW (ε/M) (div_pos hε hMpos) (η/2) (by positivity)] with n h₁ h₂
  have hsub : {ω | ε ≤ |Z n ω * W n ω|} ⊆
      {ω | M < |Z n ω|} ∪ {ω | ε/M ≤ |W n ω|} := by
    intro ω hω
    by_contra hc
    simp only [mem_union, mem_ofPred_eq, not_or, not_le, not_lt] at hc hω
    rw [abs_mul] at hω
    have h3 : |W n ω| * M < ε := (lt_div_iff₀ hMpos).1 hc.2
    have h4 := mul_le_mul_of_nonneg_right hc.1 (abs_nonneg (W n ω))
    nlinarith
  calc P _ ≤ P ({ω | M < |Z n ω|} ∪ {ω | ε/M ≤ |W n ω|}) := measure_mono hsub
    _ ≤ P {ω | M < |Z n ω|} + P {ω | ε/M ≤ |W n ω|} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (η/2) + ENNReal.ofReal (η/2) := add_le_add h₁ h₂
    _ = ENNReal.ofReal η := adf_ofReal_half η hη

/-- ECON Theorem 16.14. A deterministic null sequence converges to zero in probability. -/
theorem adf_tendstoInMeasure_seq_zero {P : Measure Ω} {c : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 0)) :
    TendstoInMeasure P (fun n (_ : Ω) => c n) atTop (fun _ => 0) := by
  rw [adf_tendstoInMeasure_zero_iff]
  intro ε hε η _
  filter_upwards [Metric.tendsto_nhds.1 hc ε hε] with n hn
  have : {ω : Ω | ε ≤ |c n|} = ∅ := by
    ext
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
    simpa [Real.dist_eq] using hn
  rw [this, measure_empty]
  exact zero_le

/-- ECON Theorem 16.14. Statistics converging to zero in probability are bounded in probability. -/
theorem adf_boundedInProb_of_zero {P : Measure Ω} {Z : ℕ → Ω → ℝ}
    (h : TendstoInMeasure P Z atTop (fun _ => 0)) : ADFBoundedInProb P Z :=
  adf_boundedInProb_of_tendstoInMeasure h

/-- ECON Theorem 16.14. Absolute first moments tending to zero give convergence in probability. -/
theorem adf_tendstoInMeasure_zero_of_integral {P : Measure Ω} [IsFiniteMeasure P]
    {Z : ℕ → Ω → ℝ} (hI : ∀ᶠ n in atTop, Integrable (Z n) P)
    (h : Tendsto (fun n => ∫ ω, |Z n ω| ∂P) atTop (𝓝 0)) :
    TendstoInMeasure P Z atTop (fun _ => 0) := by
  rw [adf_tendstoInMeasure_zero_iff]
  intro ε hε η hη
  filter_upwards [hI, Metric.tendsto_nhds.1 h (ε*η) (by positivity)] with n hIn hn
  have hmk := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω => abs_nonneg (Z n ω)) hIn.abs ε
  have hlt : ∫ ω, |Z n ω| ∂P < ε * η := by
    rw [Real.dist_eq, sub_zero] at hn
    exact lt_of_le_of_lt (le_abs_self _) hn
  have hp : P.real {ω | ε ≤ |Z n ω|} ≤ η := by
    by_contra hc
    push Not at hc
    nlinarith [mul_lt_mul_of_pos_left hc hε]
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal hp

/-- ECON Theorem 16.14. Coordinatewise convergence in probability of a finite vector. -/
theorem adf_tendstoInMeasure_pi {P : Measure Ω} {ι E : Type*} [Fintype ι]
    [PseudoMetricSpace E] {Z : ℕ → Ω → ι → E} {c : ι → E}
    (h : ∀ i, TendstoInMeasure P (fun n ω => Z n ω i) atTop (fun _ => c i)) :
    TendstoInMeasure P Z atTop (fun _ => c) := by
  simp only [tendstoInMeasure_iff_dist] at h ⊢
  intro ε hε
  have hsum : Tendsto (fun n => ∑ i, P {ω | ε ≤ dist (Z n ω i) (c i)}) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset ι) fun i _ => h i ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun n => zero_le) (fun n => ?_)
  calc P {ω | ε ≤ dist (Z n ω) c} ≤ P (⋃ i, {ω | ε ≤ dist (Z n ω i) (c i)}) := by
        refine measure_mono fun ω hω => ?_
        by_contra hc
        simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_le] at hc
        exact (not_le.2 ((dist_pi_lt_iff hε).2 hc)) hω
    _ ≤ ∑ i, P {ω | ε ≤ dist (Z n ω i) (c i)} := measure_iUnion_fintype_le _ _

/-- ECON Theorem 16.14. Joint convergence in probability of a pair. -/
theorem adf_tendstoInMeasure_prod {P : Measure Ω} {E F : Type*}
    [PseudoMetricSpace E] [PseudoMetricSpace F] {X : ℕ → Ω → E} {Z : ℕ → Ω → F}
    {a : E} {b : F} (hX : TendstoInMeasure P X atTop (fun _ => a))
    (hZ : TendstoInMeasure P Z atTop (fun _ => b)) :
    TendstoInMeasure P (fun n ω => (X n ω, Z n ω)) atTop (fun _ => (a, b)) := by
  rw [tendstoInMeasure_iff_dist] at hX hZ ⊢
  intro ε hε
  have hsum := (hX ε hε).add (hZ ε hε)
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun n => zero_le) (fun n => ?_)
  calc P {ω | ε ≤ dist (X n ω, Z n ω) (a, b)} ≤
        P ({ω | ε ≤ dist (X n ω) a} ∪ {ω | ε ≤ dist (Z n ω) b}) := by
        refine measure_mono fun ω hω => ?_
        simp only [mem_ofPred_eq, Prod.dist_eq, le_max_iff] at hω
        simpa only [mem_union, mem_ofPred_eq] using hω
    _ ≤ _ := measure_union_le _ _

end Hansen_METRICS.Ch16
