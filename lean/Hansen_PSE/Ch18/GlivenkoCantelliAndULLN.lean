import StatLean.AsymptoticStatistics.EmpiricalProcess.EmpiricalDistribution
import StatLean.AsymptoticStatistics.EmpiricalProcess.UniformEntropyLimitAssembly
import Hansen_PSE.Common.UniformLLN
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
Chapter 18: Empirical Process Theory, Glivenko-Cantelli, Bracketing Bounds, and Uniform LLN.

Formalizes Sections 18.3-18.5 of Hansen (2022), *Probability and Statistics for Economists*:
* `theorem_18_1`: Glivenko-Cantelli Theorem (`AEStronglyMeasurable`, almost-sure, in-probability,
  and outer-probability uniform convergence of `empiricalCDF` to `cdf P` for any Borel probability
  measure `P` on `ℝ`).
* `result_18_4_covering_bound_bracketing_numbers`: Covering-number bounds from `L_r(Q)` bracketing
  numbers (`1 ≤ r`) for both strict internal open-ball covers (`N_r(ε, Q) ≤ N_{[]}(ε', L_r(Q))` for
  `0 < ε' < ε`) and external closed-ball covers on `Lp ℝ r Q`
  (`N^{\mathrm{ext}}_r(ε, Q) ≤ N_{[]}(2ε, L_r(Q))`).
* `theorem_18_2`: Uniform Law of Large Numbers for vector-valued functions
  `g : 𝒳 → Θ → EuclideanSpace ℝ (Fin d)` (and scalar `theorem_18_2_scalar`) under (a) finite
  `L_1(P)` bracketing numbers, (b) pointwise measurability + finite uniform `L_1` covering numbers,
  or (c) compact pseudo-metric `Θ` + `P`-a.e. continuity, yielding convergence to `0` both in outer
  probability and almost surely.
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory
open AsymptoticStatistics.EmpiricalProcess
open scoped ENNReal NNReal Topology

namespace Hansen_PSE.Ch18

/-! ## Helper lemmas for outer probability -/

private lemma outerMeasureStar_le_measure_local {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : Set Ω) :
    μ.outerMeasureStar A ≤ μ A := by
  rw [measure_eq_iInf]
  refine le_iInf fun t => le_iInf fun hAt => le_iInf fun ht => ?_
  calc μ.outerMeasureStar A
      ≤ ∫⁻ ω, t.indicator 1 ω ∂μ :=
        iInf_le (fun U : {U : Ω → ℝ≥0∞ // Measurable U ∧ A.indicator 1 ≤ U} =>
          ∫⁻ ω, (U : Ω → ℝ≥0∞) ω ∂μ)
          ⟨t.indicator 1, measurable_one.indicator ht,
            Set.indicator_le_indicator_of_subset hAt fun _ => zero_le⟩
    _ = μ t := lintegral_indicator_one ht

private lemma outerMeasureStar_mono_set {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {A B : Set Ω} (hAB : A ⊆ B) :
    μ.outerMeasureStar A ≤ μ.outerMeasureStar B :=
  outerExpectation_mono (Set.indicator_le_indicator_of_subset hAB fun _ => zero_le)

private lemma outerMeasureStar_union_le_local {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A B : Set Ω) :
    μ.outerMeasureStar (A ∪ B) ≤ μ.outerMeasureStar A + μ.outerMeasureStar B := by
  refine (outerExpectation_mono (X := (A ∪ B).indicator 1)
    (Y := A.indicator 1 + B.indicator 1) fun ω => ?_).trans (outerExpectation_add_le _ _)
  refine Set.indicator_apply_le fun hω => ?_
  rcases hω with hA | hB
  · simp [hA]
  · simp [hB]

private lemma outerMeasureStar_biUnion_finset_le {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Finset ι) (A : ι → Set Ω) :
    μ.outerMeasureStar (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, μ.outerMeasureStar (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [Measure.outerMeasureStar, outerExpectation_const]
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (outerMeasureStar_union_le_local μ _ _).trans (add_le_add le_rfl ih)

/-! ## Section 18.3: Theorem 18.1 (Glivenko-Cantelli) -/

/-- PSE Theorem 18.1 (empirical CDF right-continuity).
Right-continuity of the empirical distribution function `θ ↦ empiricalCDF n x θ` at every
threshold `θ₀ : ℝ`, valid for all `n : ℕ` (including `n = 0`). -/
lemma right_continuous_empiricalCDF (n : ℕ) (x : Fin n → ℝ) (θ₀ : ℝ) :
    ContinuousWithinAt (empiricalCDF n x) (Set.Ici θ₀) θ₀ := by
  classical
  let T_gt : Finset (Fin n) := Finset.univ.filter fun i => θ₀ < x i
  rcases T_gt.eq_empty_or_nonempty with h_empty | h_ne
  · have heq : ∀ θ ∈ Set.Ici θ₀, empiricalCDF n x θ = empiricalCDF n x θ₀ := by
      intro θ hθ
      rw [empiricalCDF_eq_count, empiricalCDF_eq_count]
      have hset : (Finset.univ.filter fun i : Fin n => x i ≤ θ) =
          Finset.univ.filter fun i : Fin n => x i ≤ θ₀ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hxi : x i ≤ θ₀ := by
          by_contra hgt
          have hi : i ∈ T_gt := Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_of_not_ge hgt⟩
          rw [h_empty] at hi
          exact Finset.notMem_empty i hi
        exact ⟨fun _ => hxi, fun _ => hxi.trans hθ⟩
      rw [hset]
    exact continuousWithinAt_const.congr heq rfl
  · let m : ℝ := T_gt.inf' h_ne fun i => x i
    have hθ₀_lt_m : θ₀ < m := (Finset.lt_inf'_iff h_ne).mpr fun i hi => (Finset.mem_filter.mp hi).2
    have hmem_nhds : Set.Ico θ₀ m ∈ 𝓝[Set.Ici θ₀] θ₀ :=
      Ico_mem_nhdsGE hθ₀_lt_m
    have hev : empiricalCDF n x =ᶠ[𝓝[Set.Ici θ₀] θ₀] fun _ => empiricalCDF n x θ₀ := by
      filter_upwards [hmem_nhds] with θ ⟨hθ_ge, hθ_lt⟩
      rw [empiricalCDF_eq_count, empiricalCDF_eq_count]
      have hset : (Finset.univ.filter fun i : Fin n => x i ≤ θ) =
          Finset.univ.filter fun i : Fin n => x i ≤ θ₀ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hxi_θ
          by_contra hgt
          have hi : i ∈ T_gt := Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_of_not_ge hgt⟩
          have hm_le : m ≤ x i := Finset.inf'_le (fun j => x j) hi
          linarith
        · exact fun hxi => hxi.trans hθ_ge
      rw [hset]
    exact continuousWithinAt_const.congr_of_eventuallyEq hev rfl

private lemma abs_empiricalCDF_sub_cdf_le_two
    (P : Measure ℝ) [IsProbabilityMeasure P] (n : ℕ) (x : Fin n → ℝ) (θ : ℝ) :
    |empiricalCDF n x θ - cdf P θ| ≤ 2 := by
  have he0 : 0 ≤ empiricalCDF n x θ := by
    rw [empiricalCDF_eq_count]; positivity
  have he1 : empiricalCDF n x θ ≤ 1 := by
    rw [empiricalCDF_eq_count]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hcard : ((Finset.univ.filter fun i : Fin n => x i ≤ θ).card : ℝ) ≤ n := by
        exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
      exact (inv_mul_le_iff₀ (Nat.cast_pos.mpr hn)).mpr (by linarith)
  rw [abs_le]
  exact ⟨by linarith [cdf_le_one P θ], by linarith [cdf_nonneg P θ]⟩

/-- PSE Theorem 18.1 (rational skeleton reduction).
Right-rational countable-supremum reduction for the Kolmogorov-Smirnov deviation:
`⨆ θ : ℝ, |empiricalCDF n x θ - cdf P θ| = ⨆ q : ℚ, |empiricalCDF n x q - cdf P q|`. -/
lemma ciSup_abs_empiricalCDF_sub_cdf_eq_rat
    (P : Measure ℝ) [IsProbabilityMeasure P] (n : ℕ) (x : Fin n → ℝ) :
    (⨆ θ : ℝ, |empiricalCDF n x θ - cdf P θ|) =
      ⨆ q : ℚ, |empiricalCDF n x (q : ℝ) - cdf P (q : ℝ)| := by
  have hbdd_R : BddAbove (Set.range fun θ : ℝ => |empiricalCDF n x θ - cdf P θ|) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨θ, rfl⟩
    exact abs_empiricalCDF_sub_cdf_le_two P n x θ
  have hbdd_Q : BddAbove (Set.range fun q : ℚ => |empiricalCDF n x (q : ℝ) - cdf P (q : ℝ)|) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨q, rfl⟩
    exact abs_empiricalCDF_sub_cdf_le_two P n x (q : ℝ)
  refine le_antisymm ?_ (ciSup_le fun q => le_ciSup hbdd_R (q : ℝ))
  refine ciSup_le fun θ => ?_
  obtain ⟨q, -, hθq, hq_lim⟩ := Real.exists_seq_rat_strictAnti_tendsto θ
  have hq_within : Tendsto (fun k => (q k : ℝ)) atTop (𝓝[Set.Ici θ] θ) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hq_lim
      (Eventually.of_forall fun k => (hθq k).le)
  have hrc : ContinuousWithinAt (fun t : ℝ => |empiricalCDF n x t - cdf P t|) (Set.Ici θ) θ :=
    ((right_continuous_empiricalCDF n x θ).sub ((cdf P).right_continuous θ)).abs
  have htend : Tendsto (fun k => |empiricalCDF n x (q k : ℝ) - cdf P (q k : ℝ)|) atTop
      (𝓝 |empiricalCDF n x θ - cdf P θ|) :=
    hrc.tendsto.comp hq_within
  exact le_of_tendsto' htend fun k => le_ciSup hbdd_Q (q k)

/-- PSE Theorem 18.1.
Glivenko-Cantelli Theorem: if `X : ℕ → Ω → ℝ` are i.i.d. real random variables on `(Ω, μ)`
with common law `P` and cumulative distribution function `F = cdf P`, then the supremum deviation
`sup_{θ ∈ ℝ} |F_n(θ) - F(θ)|` is `AEStronglyMeasurable` for every `n` and converges to `0`
almost surely, in probability (`TendstoInMeasure`), and in outer probability. -/
theorem theorem_18_1
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Measure ℝ) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ)
    (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hlaw : μ.map (X 0) = P) :
    (∀ n : ℕ, AEStronglyMeasurable
      (fun ω => ⨆ θ : ℝ, |empiricalCDF n (fun i : Fin n => X i.val ω) θ - cdf P θ|) μ) ∧
    (∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ => ⨆ θ : ℝ, |empiricalCDF n (fun i : Fin n => X i.val ω) θ - cdf P θ|)
      atTop (𝓝 0)) ∧
    TendstoInMeasure μ
      (fun (n : ℕ) ω => ⨆ θ : ℝ, |empiricalCDF n (fun i : Fin n => X i.val ω) θ - cdf P θ|)
      atTop (fun _ => (0 : ℝ)) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto
      (fun n : ℕ => μ.outerMeasureStar
        {ω | ε < ⨆ θ : ℝ, |empiricalCDF n (fun i : Fin n => X i.val ω) θ - cdf P θ|})
      atTop (𝓝 0)) := by
  have hX_aem : ∀ i, AEMeasurable (X i) μ := fun i => (hident i).aemeasurable_fst
  let X' : ℕ → Ω → ℝ := fun i => (hX_aem i).mk (X i)
  have hX'_meas : ∀ i, Measurable (X' i) := fun i => (hX_aem i).measurable_mk
  have hX'_ae : ∀ i, X i =ᵐ[μ] X' i := fun i => (hX_aem i).ae_eq_mk
  have hae_all : ∀ᵐ ω ∂μ, ∀ i : ℕ, X i ω = X' i ω := ae_all_iff.mpr hX'_ae
  have hindep' : Pairwise fun i j => IndepFun (X' i) (X' j) μ :=
    fun i j hij => (hindep.indepFun hij).congr (hX'_ae i) (hX'_ae j)
  have hident' : ∀ i, IdentDistrib (X' i) (X' 0) μ μ := fun i =>
    ((IdentDistrib.of_ae_eq (hX'_meas i).aemeasurable (hX'_ae i).symm).trans (hident i)).trans
      (IdentDistrib.of_ae_eq (hX_aem 0) (hX'_ae 0))
  have hlaw' : μ.map (X' 0) = P := by
    rw [← Measure.map_congr (hX'_ae 0), hlaw]
  -- 1. `AEStronglyMeasurable` via rational skeleton:
  have haesm : ∀ n : ℕ, AEStronglyMeasurable
      (fun ω => ⨆ θ : ℝ, |empiricalCDF n (fun i : Fin n => X i.val ω) θ - cdf P θ|) μ := by
    intro n
    have hrat_aem : AEMeasurable
        (fun ω => ⨆ q : ℚ, |empiricalCDF n (fun i : Fin n => X i.val ω) (q : ℝ) - cdf P (q : ℝ)|)
        μ := by
      refine AEMeasurable.iSup fun q => ?_
      have hsum : AEMeasurable
          (fun ω => ∑ i : Fin n, halfLineIndicator (q : ℝ) (X i.val ω)) μ :=
        Finset.aemeasurable_fun_sum _ fun i _ =>
          (measurable_halfLineIndicator (q : ℝ)).comp_aemeasurable (hX_aem i.val)
      have hedf : AEMeasurable
          (fun ω => empiricalCDF n (fun i : Fin n => X i.val ω) (q : ℝ)) μ :=
        hsum.const_mul (n : ℝ)⁻¹
      exact (hedf.sub_const (cdf P (q : ℝ))).norm
    refine hrat_aem.aestronglyMeasurable.congr (ae_of_all μ fun ω => ?_)
    exact (ciSup_abs_empiricalCDF_sub_cdf_eq_rat P n (fun i : Fin n => X i.val ω)).symm
  -- 2. Almost-sure convergence from `halfLine_isPGlivenkoCantelli P`:
  have hgc := halfLine_isPGlivenkoCantelli P hX'_meas hindep' hident' hlaw'
  have hae : ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ => ⨆ θ : ℝ, |empiricalCDF n (fun i : Fin n => X i.val ω) θ - cdf P θ|)
      atTop (𝓝 0) := by
    filter_upwards [hgc, hae_all] with ω hω_gc hω_eq
    have htoReal : Tendsto
        (fun n : ℕ => (supNormOver halfLineIndicatorClass
          (fun f => (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, f (X' j ω) - ∫ y, f y ∂P)).toReal)
        atTop (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hω_gc
    refine squeeze_zero (fun n => ?_) (fun n => ?_) htoReal
    · have hbdd' : BddAbove (Set.range fun θ : ℝ =>
          |empiricalCDF n (fun i : Fin n => X i.val ω) θ - cdf P θ|) := by
        refine ⟨2, ?_⟩
        rintro _ ⟨θ, rfl⟩
        exact abs_empiricalCDF_sub_cdf_le_two P n (fun i : Fin n => X i.val ω) θ
      exact (abs_nonneg _).trans (le_ciSup hbdd' (0 : ℝ))
    · set z_n : (ℝ → ℝ) → ℝ := fun f =>
        (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, f (X' j ω) - ∫ y, f y ∂P
      set Sn := supNormOver halfLineIndicatorClass z_n
      have hSn_le : Sn ≤ ENNReal.ofReal 2 := by
        refine iSup₂_le fun f hf => ?_
        rcases hf with ⟨θ, rfl⟩
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp [z_n]
        have hsum_eq : ∑ j ∈ Finset.range n, halfLineIndicator θ (X' j ω) =
            ∑ i : Fin n, halfLineIndicator θ (X i.val ω) := by
          rw [← Fin.sum_univ_eq_sum_range]
          exact Finset.sum_congr rfl fun i _ => by rw [hω_eq i.val]
        rw [hsum_eq, integral_halfLineIndicator P θ]
        exact abs_empiricalCDF_sub_cdf_le_two P n (fun i : Fin n => X i.val ω) θ
      have hSn_top : Sn ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hSn_le
      refine ciSup_le fun θ => ?_
      have hmem : halfLineIndicator θ ∈ halfLineIndicatorClass := ⟨θ, rfl⟩
      have hle_Sn : ENNReal.ofReal |z_n (halfLineIndicator θ)| ≤ Sn :=
        le_supNormOver (F := halfLineIndicatorClass) (z := z_n) hmem
      dsimp [z_n] at hle_Sn
      have hsum_eq : ∑ j ∈ Finset.range n, halfLineIndicator θ (X' j ω) =
          ∑ i : Fin n, halfLineIndicator θ (X i.val ω) := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun i _ => by rw [hω_eq i.val]
      rw [hsum_eq, integral_halfLineIndicator P θ] at hle_Sn
      have hr := ENNReal.toReal_mono hSn_top hle_Sn
      rw [ENNReal.toReal_ofReal (abs_nonneg _)] at hr
      exact hr
  -- 3. `TendstoInMeasure` and outer-probability convergence:
  have hinm : TendstoInMeasure μ
      (fun (n : ℕ) ω => ⨆ θ : ℝ, |empiricalCDF n (fun i : Fin n => X i.val ω) θ - cdf P θ|)
      atTop (fun _ => (0 : ℝ)) :=
    tendstoInMeasure_of_tendsto_ae haesm hae
  have houter : ∀ ε : ℝ, 0 < ε → Tendsto
      (fun n : ℕ => μ.outerMeasureStar
        {ω | ε < ⨆ θ : ℝ, |empiricalCDF n (fun i : Fin n => X i.val ω) θ - cdf P θ|})
      atTop (𝓝 0) := by
    intro ε hε
    have hm := (tendstoInMeasure_iff_norm.mp hinm) ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm
      (fun _ => zero_le) fun n => ?_
    refine (outerMeasureStar_le_measure_local μ _).trans (measure_mono fun ω hω => ?_)
    change ε < _ at hω
    change ε ≤ ‖_ - (0 : ℝ)‖
    rw [sub_zero, Real.norm_eq_abs]
    exact hω.le.trans (le_abs_self _)
  exact ⟨haesm, hae, hinm, houter⟩

/-! ## Section 18.4: Result 18.4 (Covering bound from bracketing numbers) -/

/-- PSE Result (18.4 covering bound from bracketing numbers) (internal open-ball `L_r(Q)` covering number).
The strict internal open-ball `L_r(Q)` covering number `N_r(ε, Q)` of a function class `F`
(matching PSE Definition 18.3: minimal number of open `L_r(Q)`-balls of radius `ε` centered at
members of `F` needed to cover `F`). -/
def internalOpenLpCoveringNumber
    {α : Type*} [MeasurableSpace α] (ε : ℝ) (F : Set (α → ℝ)) (r : ℝ≥0∞) (Q : Measure α) : ℕ∞ :=
  ⨅ (S : Finset (α → ℝ))
    (_ : (↑S : Set (α → ℝ)) ⊆ F ∧
      ∀ f ∈ F, ∃ g ∈ S, eLpNorm (f - g) r Q < ENNReal.ofReal ε),
    (S.card : ℕ∞)

/-- PSE Result (18.4 covering bound from bracketing numbers) (internal open-ball bound).
For any measure `Q`, measurable class `F`, exponent `r : ℝ≥0∞`, and `ε' ≤ ε`,
`N_r(ε, Q) ≤ N_{[]}(ε', L_r(Q))` (in particular for `0 < ε' < ε`). -/
theorem internalOpenLpCoveringNumber_le_bracketingNumber
    {α : Type*} [MeasurableSpace α]
    (Q : Measure α) (F : Set (α → ℝ)) (r : ℝ≥0∞)
    (hF_meas : ∀ f ∈ F, AEStronglyMeasurable f Q)
    {ε' ε : ℝ} (hε : ε' ≤ ε) :
    internalOpenLpCoveringNumber ε F r Q ≤ bracketingNumber ε' F r Q := by
  classical
  unfold bracketingNumber
  refine le_iInf fun k => le_iInf fun ⟨l, u, hbr, hcov⟩ => ?_
  let P_hit : Fin k → Prop := fun i => ∃ f ∈ F, ∀ x, l i x ≤ f x ∧ f x ≤ u i x
  let I : Finset (Fin k) := Finset.univ.filter P_hit
  have hrep_ex : ∀ i ∈ I, ∃ g ∈ F, ∀ x, l i x ≤ g x ∧ g x ≤ u i x :=
    fun i hi => (Finset.mem_filter.mp hi).2
  let rep : ∀ i ∈ I, α → ℝ := fun i hi => Classical.choose (hrep_ex i hi)
  have hrep_spec : ∀ (i : Fin k) (hi : i ∈ I),
      rep i hi ∈ F ∧ ∀ x, l i x ≤ rep i hi x ∧ rep i hi x ≤ u i x :=
    fun i hi => Classical.choose_spec (hrep_ex i hi)
  let S : Finset (α → ℝ) := I.attach.image fun p => rep p.1 p.2
  have hS_sub : (↑S : Set (α → ℝ)) ⊆ F := by
    intro g hg
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hg)
    exact (hrep_spec p.1 p.2).1
  have hS_cov : ∀ f ∈ F, ∃ g ∈ S, eLpNorm (f - g) r Q < ENNReal.ofReal ε := by
    intro f hf
    obtain ⟨i, hi_f⟩ := hcov f hf
    have hi_I : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨f, hf, hi_f⟩⟩
    refine ⟨rep i hi_I, Finset.mem_image.mpr ⟨⟨i, hi_I⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
    have hpt : ∀ x, ‖(f - rep i hi_I) x‖ ≤ ‖(fun y => u i y - l i y) x‖ := by
      intro x
      have hf_lo := (hi_f x).1
      have hf_hi := (hi_f x).2
      have hr_lo := ((hrep_spec i hi_I).2 x).1
      have hr_hi := ((hrep_spec i hi_I).2 x).2
      simp only [Pi.sub_apply, Real.norm_eq_abs]
      rw [abs_of_nonneg (by linarith : 0 ≤ u i x - l i x), abs_sub_le_iff]
      exact ⟨by linarith, by linarith⟩
    have haesm_diff : AEStronglyMeasurable (f - rep i hi_I) Q :=
      (hF_meas f hf).sub (hF_meas _ (hrep_spec i hi_I).1)
    calc eLpNorm (f - rep i hi_I) r Q
        ≤ eLpNorm (fun y => u i y - l i y) r Q := eLpNorm_mono haesm_diff hpt
      _ < ENNReal.ofReal ε' := (hbr i).size_lt
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hε
  have hcard : S.card ≤ k :=
    Finset.card_image_le.trans
      (by rw [Finset.card_attach]; exact (Finset.card_filter_le _ _).trans (by simp))
  unfold internalOpenLpCoveringNumber
  refine (iInf_le_of_le S (iInf_le_of_le ⟨hS_sub, hS_cov⟩ le_rfl)).trans ?_
  exact_mod_cast hcard

/-- PSE Result (18.4 covering bound from bracketing numbers) (external closed-ball bound).
Viewing `F ⊆ L_r(Q)` inside the Banach space `Lp ℝ r Q` (`1 ≤ r`), for every `ε ≥ 0`,
`Metric.externalCoveringNumber ⟨ε, hε⟩ F_lp ≤ bracketingNumber (2 * ε) F r Q`. -/
theorem externalCoveringNumber_toLp_le_bracketingNumber
    {α : Type*} [MeasurableSpace α]
    (Q : Measure α) (F : Set (α → ℝ)) (r : ℝ≥0∞) [Fact (1 ≤ r)]
    (hF_lp : ∀ f ∈ F, MemLp f r Q) {ε : ℝ} (hε : 0 ≤ ε) :
    Metric.externalCoveringNumber ⟨ε, hε⟩
      {h : Lp ℝ r Q | ∃ (f : α → ℝ) (hf : f ∈ F), h = (hF_lp f hf).toLp f} ≤
      bracketingNumber (2 * ε) F r Q := by
  classical
  let ε_nn : ℝ≥0 := ⟨ε, hε⟩
  change Metric.externalCoveringNumber ε_nn _ ≤ _
  unfold bracketingNumber
  refine le_iInf fun k => le_iInf fun ⟨l, u, hbr, hcov⟩ => ?_
  let mid : Fin k → α → ℝ := fun i => (2 : ℝ)⁻¹ • (l i + u i)
  have hmid_lp : ∀ i : Fin k, MemLp (mid i) r Q :=
    fun i => ((hbr i).memLp_lower.add (hbr i).memLp_upper).const_smul (2 : ℝ)⁻¹
  let C_fin : Finset (Lp ℝ r Q) := Finset.univ.image fun i : Fin k => (hmid_lp i).toLp (mid i)
  have hC_cov : Metric.IsCover ε_nn
      {h : Lp ℝ r Q | ∃ (f : α → ℝ) (hf : f ∈ F), h = (hF_lp f hf).toLp f}
      (↑C_fin : Set (Lp ℝ r Q)) := by
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨i, hi_f⟩ := hcov f hf
    refine ⟨(hmid_lp i).toLp (mid i),
      Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩), ?_⟩
    simp only [Set.mem_ofPred_eq, Lp.edist_toLp_toLp]
    have hpt : ∀ x, ‖(f - mid i) x‖ ≤ ‖((2 : ℝ)⁻¹ • fun y => u i y - l i y) x‖ := by
      intro x
      have hlo := (hi_f x).1
      have hhi := (hi_f x).2
      simp only [mid, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Real.norm_eq_abs]
      rw [abs_of_nonneg (by linarith : 0 ≤ (2 : ℝ)⁻¹ * (u i x - l i x)), abs_le]
      exact ⟨by linarith, by linarith⟩
    have haesm_diff : AEStronglyMeasurable (f - mid i) Q :=
      (hF_lp f hf).aestronglyMeasurable.sub (hmid_lp i).aestronglyMeasurable
    calc eLpNorm (f - mid i) r Q
        ≤ eLpNorm ((2 : ℝ)⁻¹ • fun y => u i y - l i y) r Q := eLpNorm_mono haesm_diff hpt
      _ = ‖(2 : ℝ)⁻¹‖ₑ * eLpNorm (fun y => u i y - l i y) r Q :=
          eLpNorm_const_smul (2 : ℝ)⁻¹ (fun y => u i y - l i y) r Q
      _ ≤ ENNReal.ofReal (2 : ℝ)⁻¹ * ENNReal.ofReal (2 * ε) := by
          rw [Real.enorm_eq_ofReal (by positivity)]
          gcongr
          exact (hbr i).size_lt.le
      _ = ENNReal.ofReal ((2 : ℝ)⁻¹ * (2 * ε)) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ = (ε_nn : ℝ≥0∞) := by
          have heq : (2 : ℝ)⁻¹ * (2 * ε) = ε := by ring
          rw [heq, ENNReal.ofReal_eq_coe_nnreal hε]
          rfl
  calc Metric.externalCoveringNumber ε_nn _
      ≤ (↑C_fin : Set (Lp ℝ r Q)).encard := hC_cov.externalCoveringNumber_le_encard
    _ = (C_fin.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard C_fin
    _ ≤ (k : ℕ∞) := by
      exact_mod_cast (Finset.card_image_le.trans (by simp))

/-- PSE Result (18.4 covering bound from bracketing numbers).
For any probability measure `Q`, exponent `r ≥ 1` (`[Fact (1 ≤ r)]`), and `0 < ε' < ε`:
1. With internal centres and strict open `L_r(Q)`-balls (PSE Definition 18.3),
   `N_r(ε, Q) ≤ N_{[]}(ε', L_r(Q))`.
2. With external closed `L_r(Q)`-balls (`Metric.externalCoveringNumber` on `Lp ℝ r Q`),
   `N^{\mathrm{ext}}_r(ε, Q) ≤ N_{[]}(2ε, L_r(Q))`. -/
theorem result_18_4_covering_bound_bracketing_numbers
    {α : Type*} [MeasurableSpace α]
    (Q : Measure α) [IsProbabilityMeasure Q]
    (F : Set (α → ℝ)) (r : ℝ≥0∞) [Fact (1 ≤ r)]
    (hF_lp : ∀ f ∈ F, MemLp f r Q)
    {ε' ε : ℝ} (hε' : 0 < ε') (hε'_lt : ε' < ε) :
    internalOpenLpCoveringNumber ε F r Q ≤ bracketingNumber ε' F r Q ∧
    Metric.externalCoveringNumber ⟨ε, (hε'.trans hε'_lt).le⟩
      {h : Lp ℝ r Q | ∃ (f : α → ℝ) (hf : f ∈ F), h = (hF_lp f hf).toLp f} ≤
      bracketingNumber (2 * ε) F r Q :=
  ⟨internalOpenLpCoveringNumber_le_bracketingNumber Q F r
      (fun f hf => (hF_lp f hf).aestronglyMeasurable) hε'_lt.le,
    externalCoveringNumber_toLp_le_bracketingNumber Q F r hF_lp (hε'.trans hε'_lt).le⟩

/-! ## Section 18.5: Theorem 18.2 (Uniform Law of Large Numbers) -/

/-- PSE Theorem 18.2 (envelope outer `L_1` norm finiteness).
`Integrable G P` implies `outerLpNorm P G 1 < ⊤`, without requiring `Measurable G`. -/
lemma outerLpNorm_one_lt_top_of_integrable
    {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} {G : 𝒳 → ℝ}
    (hG : Integrable G P) :
    UniformEntropyStructural.outerLpNorm P G 1 < ⊤ := by
  unfold UniformEntropyStructural.outerLpNorm
  simp only [inv_one, ENNReal.rpow_one]
  let G₀ : 𝒳 → ℝ := hG.aestronglyMeasurable.mk G
  have hG₀_meas : Measurable G₀ := hG.aestronglyMeasurable.measurable_mk
  have hG_ae : G =ᵐ[P] G₀ := hG.aestronglyMeasurable.ae_eq_mk
  have hfun_ae : (fun x => ENNReal.ofReal |G x|) =ᵐ[P] (fun x => ENNReal.ofReal |G₀ x|) :=
    hG_ae.fun_comp fun y => ENNReal.ofReal |y|
  have hmeas_G₀ : Measurable (fun x => ENNReal.ofReal |G₀ x|) :=
    hG₀_meas.abs.ennreal_ofReal
  rw [outerExpectation_congr_ae hfun_ae, outerExpectation_eq_lintegral hmeas_G₀]
  have hnorm_ae : (fun x => ENNReal.ofReal |G₀ x|) =ᵐ[P] (fun x => ‖G x‖ₑ) := by
    filter_upwards [hG_ae] with x hx
    rw [← hx, Real.enorm_eq_ofReal_abs]
  rw [lintegral_congr_ae hnorm_ae]
  exact hG.hasFiniteIntegral

/-- PSE Theorem 18.2 (compact continuous `L_1(P)` bracketing, van der Vaart 1998 Example 19.8).
If `Θ` is a compact pseudo-metric space, `x ↦ g x θ` is measurable for each `θ`, `G` is a
measurable `P`-integrable envelope (`∀ θ x, |g x θ| ≤ G x`), and `θ ↦ g x θ` is continuous for
`P`-a.e. `x`, then `{g(·, θ) : θ ∈ Θ}` admits a finite `ε`-`L_1(P)` bracketing cover for every
`ε > 0`. -/
theorem hasFiniteBracketingCover_L1_of_compact_continuous
    {𝒳 Θ : Type*} [MeasurableSpace 𝒳] [PseudoMetricSpace Θ] [CompactSpace Θ]
    (P : Measure 𝒳) [IsProbabilityMeasure P]
    {g : 𝒳 → Θ → ℝ} (hg_meas : ∀ θ : Θ, Measurable (fun x => g x θ))
    {G : 𝒳 → ℝ} (hG_meas : Measurable G) (hG_int : Integrable G P)
    (hg_env : ∀ (θ : Θ) (x : 𝒳), |g x θ| ≤ G x)
    (hg_cont : ∀ᵐ x ∂P, Continuous (fun θ => g x θ)) :
    ∀ ε : ℝ, 0 < ε →
      HasFiniteBracketingCover (Set.range fun θ : Θ => fun x => g x θ) ε 1 P := by
  classical
  intro ε hε
  rcases isEmpty_or_nonempty Θ with hΘ_empty | hΘ_ne
  · have hempty : (Set.range fun θ : Θ => fun x => g x θ) = ∅ :=
      Set.range_eq_empty_iff.mpr hΘ_empty
    rw [hempty]
    exact HasFiniteBracketingCover.empty ε 1 P
  have hnull : P {x : 𝒳 | ¬ Continuous (fun θ => g x θ)} = 0 := mem_ae_iff.mp hg_cont
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hnull
  have hcont_off : ∀ x : 𝒳, x ∉ N → Continuous (fun θ => g x θ) := by
    intro x hxN
    by_contra hnc
    exact hxN (hN_sub hnc)
  let r_k : ℕ → ℝ := fun k => ((k : ℝ) + 1)⁻¹
  have hr_pos : ∀ k : ℕ, 0 < r_k k := fun k => by dsimp [r_k]; positivity
  -- Local `ε`-bracket around each `θ₁ : Θ`:
  have h_local : ∀ θ₁ : Θ, ∃ (δ : ℝ) (l u : 𝒳 → ℝ),
      0 < δ ∧ IsEpsBracket ε l u 1 P ∧
      ∀ θ : Θ, dist θ θ₁ < δ → ∀ x : 𝒳, l x ≤ g x θ ∧ g x θ ≤ u x := by
    intro θ₁
    let U_k : ℕ → Set Θ := fun k => Metric.ball θ₁ (r_k k)
    have hU_sep : ∀ k : ℕ, TopologicalSpace.SeparableSpace (U_k k) := fun k =>
      (isCompact_univ.totallyBounded.subset (Set.subset_univ _)).isSeparable.separableSpace
    let D_k : ∀ k : ℕ, Set (U_k k) := fun k =>
      let _ := hU_sep k
      Classical.choose (TopologicalSpace.exists_countable_dense (U_k k))
    have hDk_spec : ∀ k : ℕ, (D_k k).Countable ∧ Dense (D_k k) := fun k => by
      let _ := hU_sep k
      exact Classical.choose_spec (TopologicalSpace.exists_countable_dense (U_k k))
    let l_k : ℕ → 𝒳 → ℝ := fun k =>
      N.piecewise (fun x => -G x) (fun x => ⨅ d : D_k k, g x d.1)
    let u_k : ℕ → 𝒳 → ℝ := fun k =>
      N.piecewise G (fun x => ⨆ d : D_k k, g x d.1)
    have hl_meas : ∀ k : ℕ, Measurable (l_k k) := by
      intro k
      have : Countable (D_k k) := (hDk_spec k).1.to_subtype
      exact Measurable.piecewise hN_meas hG_meas.neg (Measurable.iInf fun d => hg_meas d.1)
    have hu_meas : ∀ k : ℕ, Measurable (u_k k) := by
      intro k
      have : Countable (D_k k) := (hDk_spec k).1.to_subtype
      exact Measurable.piecewise hN_meas hG_meas (Measurable.iSup fun d => hg_meas d.1)
    have h_lu_prop : ∀ (k : ℕ) (x : 𝒳),
        -G x ≤ l_k k x ∧ u_k k x ≤ G x ∧
        ∀ θ : Θ, dist θ θ₁ < r_k k → l_k k x ≤ g x θ ∧ g x θ ≤ u_k k x := by
      intro k x
      have : Nonempty (U_k k) := ⟨⟨θ₁, Metric.mem_ball_self (hr_pos k)⟩⟩
      have : Nonempty (D_k k) := (hDk_spec k).2.nonempty.to_subtype
      by_cases hxN : x ∈ N
      · simp only [l_k, u_k, Set.piecewise_eq_of_mem _ _ _ hxN]
        refine ⟨le_rfl, le_rfl, fun θ _ => ?_⟩
        exact ⟨neg_le_of_abs_le (hg_env θ x), le_of_abs_le (hg_env θ x)⟩
      · simp only [l_k, u_k, Set.piecewise_eq_of_notMem _ _ _ hxN]
        have hcx : Continuous (fun θ => g x θ) := hcont_off x hxN
        have hlo : -G x ≤ ⨅ d : D_k k, g x d.1 :=
          le_ciInf fun d => neg_le_of_abs_le (hg_env d.1 x)
        have hhi : (⨆ d : D_k k, g x d.1) ≤ G x :=
          ciSup_le fun d => le_of_abs_le (hg_env d.1 x)
        refine ⟨hlo, hhi, fun θ hdist => ?_⟩
        let v : U_k k := ⟨θ, Metric.mem_ball.mpr hdist⟩
        have hf_pos_cont : Continuous (fun w : U_k k => g x w.1) := hcx.comp continuous_subtype_val
        have hf_neg_cont : Continuous (fun w : U_k k => -g x w.1) := hf_pos_cont.neg
        have h_upper : g x θ ≤ ⨆ d : D_k k, g x d.1 :=
          Hansen_PSE.Common.le_ciSup_dense (hDk_spec k).2 hf_pos_cont
            (C := G x) (fun w => le_of_abs_le (hg_env w.1 x)) v
        have h_lower_neg : -g x θ ≤ ⨆ d : D_k k, -g x d.1 :=
          Hansen_PSE.Common.le_ciSup_dense (hDk_spec k).2 hf_neg_cont
            (C := G x) (fun w => by have hw := neg_le_of_abs_le (hg_env w.1 x); linarith) v
        have hbdd_D : BddBelow (Set.range fun d : D_k k => g x d.1) := by
          refine ⟨-G x, ?_⟩
          rintro _ ⟨d, rfl⟩
          exact neg_le_of_abs_le (hg_env d.1 x)
        have h_lower : (⨅ d : D_k k, g x d.1) ≤ g x θ := by
          have : -(⨆ d : D_k k, -g x d.1) ≤ g x θ := neg_le.mp h_lower_neg
          refine le_trans ?_ this
          exact le_neg.mpr (ciSup_le fun d => neg_le_neg (ciInf_le hbdd_D d))
        exact ⟨h_lower, h_upper⟩
    have h_br_k : ∀ k : ℕ, IsBracket (l_k k) (u_k k) := fun k x => by
      have hθ₁ := (h_lu_prop k x).2.2 θ₁ (by simp [hr_pos k])
      exact hθ₁.1.trans hθ₁.2
    have hl_lp : ∀ k : ℕ, MemLp (l_k k) 1 P := fun k => by
      rw [memLp_one_iff_integrable]
      refine hG_int.mono' (hl_meas k).aestronglyMeasurable (ae_of_all P fun x => ?_)
      have hp := h_lu_prop k x
      have hmid := hp.2.2 θ₁ (by simp [hr_pos k])
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨hp.1, hmid.1.trans (hmid.2.trans hp.2.1)⟩
    have hu_lp : ∀ k : ℕ, MemLp (u_k k) 1 P := fun k => by
      rw [memLp_one_iff_integrable]
      refine hG_int.mono' (hu_meas k).aestronglyMeasurable (ae_of_all P fun x => ?_)
      have hp := h_lu_prop k x
      have hmid := hp.2.2 θ₁ (by simp [hr_pos k])
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨hp.1.trans (hmid.1.trans hmid.2), hp.2.1⟩
    -- DCT as `k → ∞`:
    have htend_ae : ∀ᵐ x ∂P, Tendsto (fun k => u_k k x - l_k k x) atTop (𝓝 0) := by
      filter_upwards [compl_mem_ae_iff.mpr hN_zero] with x hxN
      have hcx : ContinuousAt (fun θ => g x θ) θ₁ := (hcont_off x hxN).continuousAt
      rw [Metric.tendsto_atTop]
      intro η hη
      obtain ⟨γ, hγ, hball⟩ := Metric.continuousAt_iff.mp hcx (η / 3) (by positivity)
      obtain ⟨K, hK⟩ := exists_nat_gt γ⁻¹
      refine ⟨K, fun k hk => ?_⟩
      have hrk_lt : r_k k < γ := by
        dsimp [r_k]
        rw [inv_lt_comm₀ (by positivity) hγ]
        exact hK.trans (by exact_mod_cast Nat.lt_succ_of_le hk)
      have hnn : 0 ≤ u_k k x - l_k k x := sub_nonneg.mpr (h_br_k k x)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
      simp only [l_k, u_k, Set.piecewise_eq_of_notMem _ _ _ hxN]
      have : Nonempty (U_k k) := ⟨⟨θ₁, Metric.mem_ball_self (hr_pos k)⟩⟩
      have : Nonempty (D_k k) := (hDk_spec k).2.nonempty.to_subtype
      have hu_le : (⨆ d : D_k k, g x d.1) ≤ g x θ₁ + η / 3 := by
        refine ciSup_le fun d => ?_
        have hd_lt : dist d.1.1 θ₁ < γ := (Metric.mem_ball.mp d.1.2).trans hrk_lt
        have hb := hball hd_lt
        rw [Real.dist_eq, abs_lt] at hb
        linarith
      have hl_ge : g x θ₁ - η / 3 ≤ ⨅ d : D_k k, g x d.1 := by
        refine le_ciInf fun d => ?_
        have hd_lt : dist d.1.1 θ₁ < γ := (Metric.mem_ball.mp d.1.2).trans hrk_lt
        have hb := hball hd_lt
        rw [Real.dist_eq, abs_lt] at hb
        linarith
      linarith
    have hint_lim : Tendsto (fun k => ∫ x, (u_k k x - l_k k x) ∂P) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∫ _x, (0 : ℝ) ∂P from (integral_zero _ _).symm]
      refine tendsto_integral_of_dominated_convergence (fun x => 2 * G x)
        (fun k => ((hu_meas k).sub (hl_meas k)).aestronglyMeasurable)
        (hG_int.const_mul 2) (fun k => ae_of_all P fun x => ?_) htend_ae
      have hnn : 0 ≤ u_k k x - l_k k x := sub_nonneg.mpr (h_br_k k x)
      have hp := h_lu_prop k x
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      linarith [hp.1, hp.2.1]
    obtain ⟨k₀, hk₀⟩ := (hint_lim.eventually (Iio_mem_nhds hε)).exists
    have hbr₀ : IsEpsBracket ε (l_k k₀) (u_k k₀) 1 P := by
      refine ⟨h_br_k k₀, hl_meas k₀, hu_meas k₀, hl_lp k₀, hu_lp k₀, ?_⟩
      have hnn : ∀ x, 0 ≤ u_k k₀ x - l_k k₀ x := fun x => sub_nonneg.mpr (h_br_k k₀ x)
      have hint_sub : Integrable (fun x => u_k k₀ x - l_k k₀ x) P :=
        (memLp_one_iff_integrable.mp (hu_lp k₀)).sub (memLp_one_iff_integrable.mp (hl_lp k₀))
      rw [eLpNorm_one_eq_lintegral_enorm hint_sub.aestronglyMeasurable]
      have hen : (fun x => ‖u_k k₀ x - l_k k₀ x‖ₑ) =
          fun x => ENNReal.ofReal (u_k k₀ x - l_k k₀ x) :=
        funext fun x => Real.enorm_eq_ofReal (hnn x)
      rw [hen, ← ofReal_integral_eq_lintegral_ofReal hint_sub (ae_of_all P hnn)]
      exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr hk₀
    exact ⟨r_k k₀, l_k k₀, u_k k₀, hr_pos k₀, hbr₀, fun θ hdist x => (h_lu_prop k₀ x).2.2 θ hdist⟩
  choose δ l_loc u_loc hδ_pos hbr_loc hcov_loc using h_local
  have hcover_univ : (Set.univ : Set Θ) ⊆ ⋃ θ₁ : Θ, Metric.ball θ₁ (δ θ₁) := fun θ _ =>
    Set.mem_iUnion.mpr ⟨θ, Metric.mem_ball_self (hδ_pos θ)⟩
  obtain ⟨s, hs_cov⟩ := isCompact_univ.elim_finite_subcover
    (fun θ₁ : Θ => Metric.ball θ₁ (δ θ₁)) (fun _ => Metric.isOpen_ball) hcover_univ
  let e : Fin s.card ≃ s := s.equivFin.symm
  refine ⟨s.card, fun i => l_loc (e i).1, fun i => u_loc (e i).1,
    fun i => hbr_loc (e i).1, ?_⟩
  rintro _ ⟨θ, rfl⟩
  have hmem := hs_cov (Set.mem_univ θ)
  simp only [Set.mem_iUnion, Metric.mem_ball] at hmem
  obtain ⟨θ₁, hθ₁_s, hdist⟩ := hmem
  exact ⟨e.symm ⟨θ₁, hθ₁_s⟩, fun x => by simpa using hcov_loc θ₁ θ hdist x⟩

private theorem ulln_scalar_of_finiteBracketingCover_L1_measurable
    {Ω 𝒳 Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] [Nonempty Θ]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Measure 𝒳) [IsProbabilityMeasure P]
    {X : ℕ → Ω → 𝒳}
    (hX_meas : ∀ i, Measurable (X i))
    (hindep : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hlaw : μ.map (X 0) = P)
    {g : 𝒳 → Θ → ℝ}
    (hg_int : ∀ θ : Θ, Integrable (fun x => g x θ) P)
    {G : 𝒳 → ℝ} (hG_int : Integrable G P)
    (hg_env : ∀ (θ : Θ) (x : 𝒳), |g x θ| ≤ G x)
    (h_bracket : ∀ ε : ℝ, 0 < ε →
      HasFiniteBracketingCover (Set.range fun θ : Θ => fun x => g x θ) ε 1 P) :
    (∀ ε : ℝ, 0 < ε → Tendsto
      (fun n : ℕ => μ.outerMeasureStar
        {ω | ε < ⨆ θ : Θ, |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (X i ω) θ - ∫ x, g x θ ∂P|})
      atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ => ⨆ θ : Θ, |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (X i ω) θ - ∫ x, g x θ ∂P|)
      atTop (𝓝 0)) := by
  let 𝓕 : Set (𝒳 → ℝ) := Set.range fun θ : Θ => fun x => g x θ
  have h𝓕_int : ∀ f ∈ 𝓕, Integrable f P := by
    rintro _ ⟨θ, rfl⟩
    exact hg_int θ
  have hbdd_sup : ∀ (n : ℕ) (ω : Ω),
      BddAbove (Set.range fun θ : Θ =>
        |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (X i ω) θ - ∫ x, g x θ ∂P|) := by
    intro n ω
    refine ⟨(n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, G (X i ω)) + ∫ x, G x ∂P, ?_⟩
    rintro _ ⟨θ, rfl⟩
    calc |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (X i ω) θ - ∫ x, g x θ ∂P|
        ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (X i ω) θ| + |∫ x, g x θ ∂P| := abs_sub _ _
      _ ≤ (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, |g (X i ω) θ|) + ∫ x, |g x θ| ∂P := by
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹)]
          exact add_le_add
            (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity))
            abs_integral_le_integral_abs
      _ ≤ (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, G (X i ω)) + ∫ x, G x ∂P :=
          add_le_add
            (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hg_env θ (X i ω))
              (by positivity))
            (integral_mono (hg_int θ).abs hG_int (hg_env θ))
  have hgc := isPGlivenkoCantelli_of_finite_bracketing_L1 𝓕 P h𝓕_int
    (fun ε hε => h_bracket ε hε) hX_meas hindep hident hlaw
  have hae : ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ => ⨆ θ : Θ, |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (X i ω) θ - ∫ x, g x θ ∂P|)
      atTop (𝓝 0) := by
    filter_upwards [hgc] with ω hω_gc
    have htoReal : Tendsto
        (fun n : ℕ => (supNormOver 𝓕
          (fun f => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (X i ω) - ∫ x, f x ∂P)).toReal)
        atTop (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hω_gc
    refine squeeze_zero (fun n => ?_) (fun n => ?_) htoReal
    · exact (abs_nonneg _).trans (le_ciSup (hbdd_sup n ω) (Classical.arbitrary Θ))
    · set z_n : (𝒳 → ℝ) → ℝ := fun f =>
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (X i ω) - ∫ x, f x ∂P
      set Sn := supNormOver 𝓕 z_n
      obtain ⟨C_bd, hC_bd⟩ := hbdd_sup n ω
      have hSn_le : Sn ≤ ENNReal.ofReal C_bd := by
        refine iSup₂_le fun f hf => ?_
        rcases hf with ⟨θ, rfl⟩
        exact ENNReal.ofReal_le_ofReal (hC_bd ⟨θ, rfl⟩)
      have hSn_top : Sn ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hSn_le
      refine ciSup_le fun θ => ?_
      have hmem : (fun x => g x θ) ∈ 𝓕 := ⟨θ, rfl⟩
      have hle_Sn : ENNReal.ofReal |z_n (fun x => g x θ)| ≤ Sn :=
        le_supNormOver (F := 𝓕) (z := z_n) hmem
      have hr := ENNReal.toReal_mono hSn_top hle_Sn
      rw [ENNReal.toReal_ofReal (abs_nonneg _)] at hr
      exact hr
  have houter : ∀ ε : ℝ, 0 < ε → Tendsto
      (fun n : ℕ => μ.outerMeasureStar
        {ω | ε < ⨆ θ : Θ, |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (X i ω) θ - ∫ x, g x θ ∂P|})
      atTop (𝓝 0) := by
    intro ε hε
    obtain ⟨m, l, u, hbr, hcov⟩ := h_bracket (ε / 3) (by positivity)
    let D_br : ℕ → Ω → ℝ := fun n ω =>
      ∑ r : Fin m,
        (|(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, l r (X i ω) - ∫ x, l r x ∂P| +
          |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, u r (X i ω) - ∫ x, u r x ∂P|)
    have hD_meas : ∀ n : ℕ, Measurable (D_br n) := by
      intro n
      refine Finset.measurable_sum _ fun r _ => ?_
      have hl_m : Measurable (fun ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, l r (X i ω) -
          ∫ x, l r x ∂P) :=
        (measurable_const.mul (Finset.measurable_sum _ fun i _ =>
          (hbr r).measurable_lower.comp (hX_meas i))).sub measurable_const
      have hu_m : Measurable (fun ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, u r (X i ω) -
          ∫ x, u r x ∂P) :=
        (measurable_const.mul (Finset.measurable_sum _ fun i _ =>
          (hbr r).measurable_upper.comp (hX_meas i))).sub measurable_const
      exact hl_m.abs.add hu_m.abs
    have hslln_single : ∀ {h : 𝒳 → ℝ}, Measurable h → Integrable h P →
        ∀ᵐ ω ∂μ, Tendsto
          (fun n : ℕ => |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, h (X i ω) - ∫ x, h x ∂P|)
          atTop (𝓝 0) := by
      intro h hh_m hh_int
      have hY_ind : Pairwise fun i j => IndepFun (fun ω => h (X i ω)) (fun ω => h (X j ω)) μ :=
        fun i j hij => (hindep hij).comp hh_m hh_m
      have hY_id : ∀ i, IdentDistrib (fun ω => h (X i ω)) (fun ω => h (X 0 ω)) μ μ :=
        fun i => (hident i).comp hh_m
      have hh_map : Integrable h (μ.map (X 0)) := by rwa [hlaw]
      have hY_int : Integrable (fun ω => h (X 0 ω)) μ :=
        (integrable_map_measure hh_map.aestronglyMeasurable (hX_meas 0).aemeasurable).mp hh_map
      have hint_eq : ∫ x, h x ∂P = ∫ ω, h (X 0 ω) ∂μ := by
        rw [← hlaw]
        exact integral_map (hX_meas 0).aemeasurable hh_map.aestronglyMeasurable
      have hslln := ProbabilityTheory.strong_law_ae_real (fun i ω => h (X i ω)) hY_int hY_ind hY_id
      filter_upwards [hslln] with ω hω
      rw [hint_eq]
      set c₀ : ℝ := ∫ ω', h (X 0 ω') ∂μ
      have hconv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, h (X i ω))
          atTop (𝓝 c₀) := by
        simpa only [div_eq_inv_mul, c₀] using hω
      have hsub_t := (hconv.sub (tendsto_const_nhds (x := c₀))).abs
      simpa using hsub_t
    have hD_ae : ∀ᵐ ω ∂μ, Tendsto (fun n => D_br n ω) atTop (𝓝 0) := by
      have hall : ∀ r : Fin m, ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ =>
          |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, l r (X i ω) - ∫ x, l r x ∂P| +
          |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, u r (X i ω) - ∫ x, u r x ∂P|) atTop (𝓝 0) := by
        intro r
        have hl_t := hslln_single (hbr r).measurable_lower ((hbr r).memLp_lower.integrable le_rfl)
        have hu_t := hslln_single (hbr r).measurable_upper ((hbr r).memLp_upper.integrable le_rfl)
        filter_upwards [hl_t, hu_t] with ω h1 h2
        simpa using h1.add h2
      filter_upwards [ae_all_iff.mpr hall] with ω hω
      simpa using tendsto_finsetSum Finset.univ fun r _ => hω r
    have hD_inm : TendstoInMeasure μ D_br atTop (fun _ => (0 : ℝ)) :=
      tendstoInMeasure_of_tendsto_ae (fun n => (hD_meas n).aestronglyMeasurable) hD_ae
    have hD_prob := (tendstoInMeasure_iff_norm.mp hD_inm) (ε / 3) (by positivity)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hD_prob
      (fun _ => zero_le) fun n => ?_
    have hsub : {ω : Ω | ε < ⨆ θ : Θ,
        |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (X i ω) θ - ∫ x, g x θ ∂P|} ⊆
        {ω : Ω | ε / 3 ≤ ‖D_br n ω - 0‖} := by
      intro ω hω
      change ε < _ at hω
      change ε / 3 ≤ ‖D_br n ω - 0‖
      rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]
      by_contra hlt_D
      push Not at hlt_D
      have hsup_le : (⨆ θ : Θ,
          |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (X i ω) θ - ∫ x, g x θ ∂P|) ≤ 2 * (ε / 3) := by
        refine ciSup_le fun θ => ?_
        obtain ⟨r, hr_cov⟩ := hcov (fun x => g x θ) ⟨θ, rfl⟩
        have hr_sum_lt : |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, l r (X i ω) - ∫ x, l r x ∂P| +
            |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, u r (X i ω) - ∫ x, u r x ∂P| < ε / 3 :=
          (Finset.single_le_sum (fun j _ => by positivity) (Finset.mem_univ r)).trans_lt hlt_D
        have hl_err : |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, l r (X i ω) - ∫ x, l r x ∂P| < ε / 3 :=
          by linarith [abs_nonneg ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, u r (X i ω) - ∫ x, u r x ∂P)]
        have hu_err : |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, u r (X i ω) - ∫ x, u r x ∂P| < ε / 3 :=
          by linarith [abs_nonneg ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, l r (X i ω) - ∫ x, l r x ∂P)]
        have hl_int : Integrable (l r) P := (hbr r).memLp_lower.integrable le_rfl
        have hu_int : Integrable (u r) P := (hbr r).memLp_upper.integrable le_rfl
        have h_ul_nn : ∀ x, 0 ≤ u r x - l r x := fun x => sub_nonneg.mpr ((hbr r).isBracket x)
        have hsize : ∫ x, u r x ∂P - ∫ x, l r x ∂P < ε / 3 := by
          rw [← integral_sub hu_int hl_int]
          have hint_sub : Integrable (fun x => u r x - l r x) P := hu_int.sub hl_int
          have he : eLpNorm (fun x => u r x - l r x) 1 P =
              ENNReal.ofReal (∫ x, (u r x - l r x) ∂P) := by
            rw [eLpNorm_one_eq_lintegral_enorm hint_sub.aestronglyMeasurable]
            have hen : (fun x => ‖u r x - l r x‖ₑ) =
                fun x => ENNReal.ofReal (u r x - l r x) :=
              funext fun x => Real.enorm_eq_ofReal (h_ul_nn x)
            rw [hen, ← ofReal_integral_eq_lintegral_ofReal hint_sub (ae_of_all P h_ul_nn)]
          have hlt_e := (hbr r).size_lt
          rw [he] at hlt_e
          exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hlt_e
        have hsum_lo : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, l r (X i ω) ≤
            (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (X i ω) θ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (hr_cov (X i ω)).1)
            (by positivity)
        have hsum_hi : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (X i ω) θ ≤
            (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, u r (X i ω) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (hr_cov (X i ω)).2)
            (by positivity)
        have hint_lo : ∫ x, l r x ∂P ≤ ∫ x, g x θ ∂P :=
          integral_mono hl_int (hg_int θ) fun x => (hr_cov x).1
        have hint_hi : ∫ x, g x θ ∂P ≤ ∫ x, u r x ∂P :=
          integral_mono (hg_int θ) hu_int fun x => (hr_cov x).2
        rw [abs_le]
        exact ⟨by linarith [(abs_lt.mp hl_err).1], by linarith [(abs_lt.mp hu_err).2]⟩
      linarith
    exact (outerMeasureStar_mono_set μ hsub).trans (outerMeasureStar_le_measure_local μ _)
  exact ⟨houter, hae⟩

/-- PSE Theorem 18.2 (scalar `L_1(P)` bracketing ULLN).
Core scalar ULLN engine from finite `L_1(P)` bracketing covers: delivers both outer-probability
convergence `P*(sup_θ |ḡ_n(θ) - E g(X, θ)| > ε) → 0` and almost-sure convergence
`sup_θ |ḡ_n(θ) - E g(X, θ)| → 0` a.s. -/
theorem ulln_scalar_of_finiteBracketingCover_L1
    {Ω 𝒳 Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Measure 𝒳) [IsProbabilityMeasure P]
    {X : ℕ → Ω → 𝒳}
    (hindep : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hlaw : μ.map (X 0) = P)
    {g : 𝒳 → Θ → ℝ}
    (hg_int : ∀ θ : Θ, Integrable (fun x => g x θ) P)
    {G : 𝒳 → ℝ} (hG_int : Integrable G P)
    (hg_env : ∀ (θ : Θ) (x : 𝒳), |g x θ| ≤ G x)
    (h_bracket : ∀ ε : ℝ, 0 < ε →
      HasFiniteBracketingCover (Set.range fun θ : Θ => fun x => g x θ) ε 1 P) :
    (∀ ε : ℝ, 0 < ε → Tendsto
      (fun n : ℕ => μ.outerMeasureStar
        {ω | ε < ⨆ θ : Θ, |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (X i ω) θ - ∫ x, g x θ ∂P|})
      atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ => ⨆ θ : Θ, |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (X i ω) θ - ∫ x, g x θ ∂P|)
      atTop (𝓝 0)) := by
  rcases isEmpty_or_nonempty Θ with hΘ_empty | hΘ_ne
  · have hzero : ∀ (n : ℕ) (ω : Ω),
        (⨆ θ : Θ, |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (X i ω) θ - ∫ x, g x θ ∂P|) = 0 := by
      intro n ω; simp
    simp_rw [hzero]
    refine ⟨fun ε hε => ?_, ae_of_all μ fun _ => tendsto_const_nhds⟩
    have hempty : {ω : Ω | ε < (0 : ℝ)} = ∅ := by ext ω; simp [not_lt_of_ge hε.le]
    simp_rw [hempty]
    have h0 : μ.outerMeasureStar (∅ : Set Ω) = 0 := by
      simp [Measure.outerMeasureStar, outerExpectation_const]
    simp_rw [h0]
    exact tendsto_const_nhds
  have hX_aem : ∀ i, AEMeasurable (X i) μ := fun i => (hident i).aemeasurable_fst
  let X' : ℕ → Ω → 𝒳 := fun i => (hX_aem i).mk (X i)
  have hX'_meas : ∀ i, Measurable (X' i) := fun i => (hX_aem i).measurable_mk
  have hX'_ae : ∀ i, X i =ᵐ[μ] X' i := fun i => (hX_aem i).ae_eq_mk
  have hae_all : ∀ᵐ ω ∂μ, ∀ i : ℕ, X i ω = X' i ω := ae_all_iff.mpr hX'_ae
  have hindep' : Pairwise fun i j => IndepFun (X' i) (X' j) μ :=
    fun i j hij => (hindep hij).congr (hX'_ae i) (hX'_ae j)
  have hident' : ∀ i, IdentDistrib (X' i) (X' 0) μ μ := fun i =>
    ((IdentDistrib.of_ae_eq (hX'_meas i).aemeasurable (hX'_ae i).symm).trans (hident i)).trans
      (IdentDistrib.of_ae_eq (hX_aem 0) (hX'_ae 0))
  have hlaw' : μ.map (X' 0) = P := by
    rw [← Measure.map_congr (hX'_ae 0), hlaw]
  obtain ⟨houter', hae'⟩ := ulln_scalar_of_finiteBracketingCover_L1_measurable
    μ P hX'_meas hindep' hident' hlaw' hg_int hG_int hg_env h_bracket
  have hcongr_sup : ∀ᵐ ω ∂μ, ∀ n : ℕ,
      (⨆ θ : Θ, |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (X i ω) θ - ∫ x, g x θ ∂P|) =
      (⨆ θ : Θ, |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (X' i ω) θ - ∫ x, g x θ ∂P|) := by
    filter_upwards [hae_all] with ω hω n
    refine iSup_congr fun θ => ?_
    have hsum : ∑ i ∈ Finset.range n, g (X i ω) θ = ∑ i ∈ Finset.range n, g (X' i ω) θ :=
      Finset.sum_congr rfl fun i _ => by rw [hω i]
    rw [hsum]
  refine ⟨fun ε hε => ?_, ?_⟩
  · have hstar_eq : ∀ n : ℕ,
        μ.outerMeasureStar
          {ω | ε < ⨆ θ : Θ, |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (X i ω) θ - ∫ x, g x θ ∂P|} =
        μ.outerMeasureStar
          {ω | ε < ⨆ θ : Θ, |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (X' i ω) θ - ∫ x, g x θ ∂P|} := by
      intro n
      apply outerExpectation_congr_ae
      filter_upwards [hcongr_sup] with ω hω
      by_cases h : ε < ⨆ θ : Θ, |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (X' i ω) θ - ∫ x, g x θ ∂P|
      · have h1 : ω ∈ {ξ | ε < ⨆ θ : Θ, |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (X i ξ) θ - ∫ x, g x θ ∂P|} := by
          change ε < _; rwa [hω n]
        have h2 : ω ∈ {ξ | ε < ⨆ θ : Θ, |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (X' i ξ) θ - ∫ x, g x θ ∂P|} := h
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      · have h1 : ω ∉ {ξ | ε < ⨆ θ : Θ, |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (X i ξ) θ - ∫ x, g x θ ∂P|} := by
          change ¬ (ε < _); rwa [hω n]
        have h2 : ω ∉ {ξ | ε < ⨆ θ : Θ, |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (X' i ξ) θ - ∫ x, g x θ ∂P|} := h
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    simp_rw [hstar_eq]
    exact houter' ε hε
  · filter_upwards [hae', hcongr_sup] with ω hω hsup
    simpa only [funext hsup] using hω

/-- PSE Theorem 18.2 (Scalar version).
Uniform Law of Large Numbers (scalar `g : 𝒳 → Θ → ℝ`): if `X_i` are i.i.d. with law `P`,
`x ↦ g x θ` is measurable for every `θ`, `G` is an integrable envelope (`∀ θ x, |g x θ| ≤ G x`),
and one of the following holds:
(a) finite `L_1(P)` bracketing numbers `∀ ε > 0, HasFiniteBracketingCover 𝓕 ε 1 P`,
(b) pointwise measurability `IsPointwiseMeasurable 𝓕` and finite uniform `L_1` covering
  numbers `∀ ε > 0, uniformLpCoveringNumber 𝓕 G 1 ε < ⊤`, or
(c) `Θ` is a compact pseudo-metric space and `θ ↦ g x θ` is continuous for `P`-a.e. `x`,

then `sup_θ |ḡ_n(θ) - E g(X, θ)| → 0` both in outer probability (`P*(sup_θ |...| > ε) → 0`) and
almost surely. -/
theorem theorem_18_2_scalar
    {Ω 𝒳 Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Measure 𝒳) [IsProbabilityMeasure P]
    (X : ℕ → Ω → 𝒳)
    (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hlaw : μ.map (X 0) = P)
    (g : 𝒳 → Θ → ℝ)
    (hg_meas : ∀ θ : Θ, Measurable (fun x => g x θ))
    (G : 𝒳 → ℝ)
    (hG_int : Integrable G P)
    (hg_env : ∀ (θ : Θ) (x : 𝒳), |g x θ| ≤ G x)
    (hcond :
      (∀ ε : ℝ, 0 < ε →
        HasFiniteBracketingCover (Set.range fun θ : Θ => fun x => g x θ) ε 1 P) ∨
      (UniformEntropyStructural.IsPointwiseMeasurable
          (Set.range fun θ : Θ => fun x => g x θ) ∧
        ∀ ε : ℝ, 0 < ε →
          UniformEntropyStructural.uniformLpCoveringNumber
            (Set.range fun θ : Θ => fun x => g x θ) G 1 ε < ⊤) ∨
      (∃ (mΘ : PseudoMetricSpace Θ),
        @CompactSpace Θ mΘ.toUniformSpace.toTopologicalSpace ∧
        ∀ᵐ x ∂P, @Continuous Θ ℝ mΘ.toUniformSpace.toTopologicalSpace _ (fun θ => g x θ))) :
    (∀ ε : ℝ, 0 < ε → Tendsto
      (fun n : ℕ => μ.outerMeasureStar
        {ω | ε < ⨆ θ : Θ, |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (X i ω) θ - ∫ x, g x θ ∂P|})
      atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ => ⨆ θ : Θ, |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (X i ω) θ - ∫ x, g x θ ∂P|)
      atTop (𝓝 0)) := by
  have hg_int : ∀ θ : Θ, Integrable (fun x => g x θ) P := fun θ =>
    hG_int.mono' (hg_meas θ).aestronglyMeasurable (ae_of_all P fun x => by
      simpa [Real.norm_eq_abs] using hg_env θ x)
  have hpair : Pairwise fun i j => IndepFun (X i) (X j) μ := fun _ _ hij => hindep.indepFun hij
  rcases hcond with h_a | h_b | ⟨mΘ, hcomp, hcont⟩
  · exact ulln_scalar_of_finiteBracketingCover_L1 μ P hpair hident hlaw hg_int hG_int hg_env h_a
  · rcases isEmpty_or_nonempty Θ with hΘ_empty | hΘ_ne
    · refine ulln_scalar_of_finiteBracketingCover_L1 μ P hpair hident hlaw
        hg_int hG_int hg_env fun ε _ => ?_
      have hempty : (Set.range fun θ : Θ => fun x => g x θ) = ∅ :=
        Set.range_eq_empty_iff.mpr hΘ_empty
      rw [hempty]
      exact HasFiniteBracketingCover.empty ε 1 P
    · have hG_nn : ∀ x : 𝒳, 0 ≤ G x := fun x =>
        (abs_nonneg _).trans (hg_env (Classical.arbitrary Θ) x)
      have hEnv : UniformEntropyStructural.IsEnvelope
          (Set.range fun θ : Θ => fun x => g x θ) G := by
        refine ⟨hG_nn, ?_⟩
        rintro _ ⟨θ, rfl⟩ x
        exact hg_env θ x
      have hF_meas : ∀ f ∈ (Set.range fun θ : Θ => fun x => g x θ), Measurable f := by
        rintro _ ⟨θ, rfl⟩
        exact hg_meas θ
      have hG1 : UniformEntropyStructural.outerLpNorm P G 1 < ⊤ :=
        outerLpNorm_one_lt_top_of_integrable hG_int
      have hbr := uniformCovering_finiteBracketing_L1
        (Set.range fun θ : Θ => fun x => g x θ) G P hF_meas h_b.1 hEnv hG1 h_b.2
      exact ulln_scalar_of_finiteBracketingCover_L1 μ P hpair hident hlaw hg_int hG_int hg_env hbr
  · let _ : PseudoMetricSpace Θ := mΘ
    let _ : CompactSpace Θ := hcomp
    have hX0_aem : AEMeasurable (X 0) μ := (hident 0).aemeasurable_fst
    have hG_X0 : Integrable (fun ω => G (X 0 ω)) μ := by
      have hG_map : Integrable G (μ.map (X 0)) := by rwa [hlaw]
      exact (integrable_map_measure hG_map.aestronglyMeasurable hX0_aem).mp hG_map
    have hbd_map : ∀ᵐ x ∂(μ.map (X 0)), ∀ θ ∈ (Set.univ : Set Θ), ‖g x θ‖ ≤ G x := by
      rw [hlaw]
      exact ae_of_all P fun x θ _ => by simpa [Real.norm_eq_abs] using hg_env θ x
    have hct_map : ∀ᵐ x ∂(μ.map (X 0)), ContinuousOn (g x) (Set.univ : Set Θ) := by
      rw [hlaw]
      exact hcont.mono fun x hx => hx.continuousOn
    obtain ⟨_haesm, hae_univ, hinm_univ⟩ := Hansen_PSE.Common.uniform_lln_compact
      hindep hident isCompact_univ (fun θ _ => hg_meas θ) hG_X0 hbd_map hct_map
    have hsup_eq : ∀ (n : ℕ) (ω : Ω),
        (⨆ β : (Set.univ : Set Θ),
          ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, g (X i ω) β.1 - ∫ ω', g (X 0 ω') β.1 ∂μ‖) =
        ⨆ θ : Θ, |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (X i ω) θ - ∫ x, g x θ ∂P| := by
      intro n ω
      have hint_eq : ∀ θ : Θ, ∫ ω', g (X 0 ω') θ ∂μ = ∫ x, g x θ ∂P := fun θ => by
        rw [← hlaw]
        exact (integral_map hX0_aem (hg_meas θ).aestronglyMeasurable).symm
      let e_univ : (Set.univ : Set Θ) ≃ Θ := Equiv.Set.univ Θ
      refine e_univ.iSup_congr fun β => ?_
      simp [e_univ, Real.norm_eq_abs, smul_eq_mul, hint_eq β.1]
    simp_rw [hsup_eq] at hae_univ hinm_univ
    refine ⟨fun ε hε => ?_, hae_univ⟩
    have hm := (tendstoInMeasure_iff_norm.mp hinm_univ) ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm
      (fun _ => zero_le) fun n => ?_
    refine (outerMeasureStar_le_measure_local μ _).trans (measure_mono fun ω hω => ?_)
    change ε < _ at hω
    change ε ≤ ‖_ - (0 : ℝ)‖
    rw [sub_zero, Real.norm_eq_abs]
    exact hω.le.trans (le_abs_self _)

private def euclidCoordCLM {d : ℕ} (m : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) m).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).toContinuousLinearMap

/-- PSE Theorem 18.2.
Uniform Law of Large Numbers (vector-valued `g : 𝒳 → Θ → EuclideanSpace ℝ (Fin d)`):
let `X : ℕ → Ω → 𝒳` be i.i.d. on `(Ω, μ)` with common law `P`, `x ↦ g x θ` measurable for each
`θ`, and `G` a `P`-integrable envelope (`∀ θ x, ‖g x θ‖ ≤ G x`). Suppose one of the following
holds:
(a) for every coordinate `m : Fin d` and `ε > 0`, the coordinate class
  `𝓕_m = {x ↦ (g x θ)_m : θ ∈ Θ}` admits a finite `ε`-`L_1(P)` bracketing cover,
(b) for every coordinate `m : Fin d`, `𝓕_m` is pointwise measurable and has finite uniform
  `L_1` covering numbers `∀ ε > 0, uniformLpCoveringNumber 𝓕_m G 1 ε < ⊤`, or
(c) `Θ` is a compact pseudo-metric space and `θ ↦ g x θ` is continuous for `P`-a.e. `x`.

Then `sup_θ ‖ḡ_n(θ) - E g(X, θ)‖ → 0` both in outer probability
(`∀ ε > 0, P*(sup_θ ‖ḡ_n(θ) - E g(X, θ)‖ > ε) → 0`) and almost surely. -/
theorem theorem_18_2
    {Ω 𝒳 Θ : Type*} {d : ℕ} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Measure 𝒳) [IsProbabilityMeasure P]
    (X : ℕ → Ω → 𝒳)
    (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hlaw : μ.map (X 0) = P)
    (g : 𝒳 → Θ → EuclideanSpace ℝ (Fin d))
    (hg_meas : ∀ θ : Θ, Measurable (fun x => g x θ))
    (G : 𝒳 → ℝ)
    (hG_int : Integrable G P)
    (hg_env : ∀ (θ : Θ) (x : 𝒳), ‖g x θ‖ ≤ G x)
    (hcond :
      (∀ (m : Fin d) (ε : ℝ), 0 < ε →
        HasFiniteBracketingCover
          (Set.range fun θ : Θ => fun x => (g x θ).ofLp m) ε 1 P) ∨
      (∀ m : Fin d,
        UniformEntropyStructural.IsPointwiseMeasurable
          (Set.range fun θ : Θ => fun x => (g x θ).ofLp m) ∧
        ∀ ε : ℝ, 0 < ε →
          UniformEntropyStructural.uniformLpCoveringNumber
            (Set.range fun θ : Θ => fun x => (g x θ).ofLp m) G 1 ε < ⊤) ∨
      (∃ (mΘ : PseudoMetricSpace Θ),
        @CompactSpace Θ mΘ.toUniformSpace.toTopologicalSpace ∧
        ∀ᵐ x ∂P, @Continuous Θ (EuclideanSpace ℝ (Fin d))
          mΘ.toUniformSpace.toTopologicalSpace _ (fun θ => g x θ))) :
    (∀ ε : ℝ, 0 < ε → Tendsto
      (fun n : ℕ => μ.outerMeasureStar
        {ω | ε < ⨆ θ : Θ, ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, g (X i ω) θ - ∫ x, g x θ ∂P‖})
      atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ => ⨆ θ : Θ, ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, g (X i ω) θ - ∫ x, g x θ ∂P‖)
      atTop (𝓝 0)) := by
  classical
  rcases isEmpty_or_nonempty Θ with hΘ_empty | hΘ_ne
  · have hzero : ∀ (n : ℕ) (ω : Ω),
        (⨆ θ : Θ, ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, g (X i ω) θ - ∫ x, g x θ ∂P‖) = 0 := by
      intro n ω; simp
    simp_rw [hzero]
    refine ⟨fun ε hε => ?_, ae_of_all μ fun _ => tendsto_const_nhds⟩
    have hempty : {ω : Ω | ε < (0 : ℝ)} = ∅ := by ext ω; simp [not_lt_of_ge hε.le]
    simp_rw [hempty]
    have h0 : μ.outerMeasureStar (∅ : Set Ω) = 0 := by
      simp [Measure.outerMeasureStar, outerExpectation_const]
    simp_rw [h0]
    exact tendsto_const_nhds
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have hzero : ∀ (n : ℕ) (ω : Ω),
        (⨆ θ : Θ, ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, g (X i ω) θ - ∫ x, g x θ ∂P‖) = 0 := by
      intro n ω
      have hv0 : ∀ θ : Θ, ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, g (X i ω) θ - ∫ x, g x θ ∂P‖ = 0 := by
        intro θ
        exact norm_eq_zero.mpr (Subsingleton.elim _ _)
      simp_rw [hv0, ciSup_const]
    simp_rw [hzero]
    refine ⟨fun ε hε => ?_, ae_of_all μ fun _ => tendsto_const_nhds⟩
    have hempty : {ω : Ω | ε < (0 : ℝ)} = ∅ := by ext ω; simp [not_lt_of_ge hε.le]
    simp_rw [hempty]
    have h0 : μ.outerMeasureStar (∅ : Set Ω) = 0 := by
      simp [Measure.outerMeasureStar, outerExpectation_const]
    simp_rw [h0]
    exact tendsto_const_nhds
  -- Apply `theorem_18_2_scalar` to each coordinate `m : Fin d`:
  have hcoord : ∀ m : Fin d,
      (∀ ε : ℝ, 0 < ε → Tendsto
        (fun n : ℕ => μ.outerMeasureStar
          {ω | ε < ⨆ θ : Θ,
            |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (g (X i ω) θ).ofLp m -
              ∫ x, (g x θ).ofLp m ∂P|})
        atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂μ, Tendsto
        (fun n : ℕ => ⨆ θ : Θ,
          |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (g (X i ω) θ).ofLp m -
            ∫ x, (g x θ).ofLp m ∂P|)
        atTop (𝓝 0)) := by
    intro m
    have hm_meas : ∀ θ : Θ, Measurable (fun x => (g x θ).ofLp m) := fun θ =>
      (euclidCoordCLM m).continuous.measurable.comp (hg_meas θ)
    have hm_env : ∀ (θ : Θ) (x : 𝒳), |(g x θ).ofLp m| ≤ G x := fun θ x => by
      have h1 : ‖(g x θ).ofLp m‖ ≤ ‖g x θ‖ := PiLp.norm_apply_le (g x θ) m
      simpa [Real.norm_eq_abs] using h1.trans (hg_env θ x)
    refine theorem_18_2_scalar μ P X hindep hident hlaw (fun x θ => (g x θ).ofLp m)
      hm_meas G hG_int hm_env ?_
    rcases hcond with h_a | h_b | ⟨mΘ, hcomp, hcont⟩
    · exact Or.inl (h_a m)
    · exact Or.inr (Or.inl (h_b m))
    · refine Or.inr (Or.inr ⟨mΘ, hcomp, hcont.mono fun x hx => ?_⟩)
      let _ : PseudoMetricSpace Θ := mΘ
      exact (euclidCoordCLM m).continuous.comp hx
  -- Pointwise norm-to-coordinate-sum bound:
  have hg_int : ∀ θ : Θ, Integrable (fun x => g x θ) P := fun θ =>
    hG_int.mono' (hg_meas θ).aestronglyMeasurable (ae_of_all P fun x => hg_env θ x)
  have hbdd_vec : ∀ (n : ℕ) (ω : Ω),
      BddAbove (Set.range fun θ : Θ =>
        ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, g (X i ω) θ - ∫ x, g x θ ∂P‖) := by
    intro n ω
    refine ⟨(n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, G (X i ω)) + ∫ x, G x ∂P, ?_⟩
    rintro _ ⟨θ, rfl⟩
    calc ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, g (X i ω) θ - ∫ x, g x θ ∂P‖
        ≤ ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, g (X i ω) θ‖ + ‖∫ x, g x θ ∂P‖ := norm_sub_le _ _
      _ ≤ (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, ‖g (X i ω) θ‖) + ∫ x, ‖g x θ‖ ∂P := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹)]
          exact add_le_add
            (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity))
            (norm_integral_le_integral_norm _)
      _ ≤ (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, G (X i ω)) + ∫ x, G x ∂P :=
          add_le_add
            (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hg_env θ (X i ω))
              (by positivity))
            (integral_mono (hg_int θ).norm hG_int (hg_env θ))
  have hbdd_coord : ∀ (m : Fin d) (n : ℕ) (ω : Ω),
      BddAbove (Set.range fun θ : Θ =>
        |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (g (X i ω) θ).ofLp m - ∫ x, (g x θ).ofLp m ∂P|) := by
    intro m n ω
    obtain ⟨C_v, hC_v⟩ := hbdd_vec n ω
    refine ⟨C_v, ?_⟩
    rintro _ ⟨θ, rfl⟩
    dsimp only
    have hproj : ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, g (X i ω) θ - ∫ x, g x θ ∂P).ofLp m =
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (g (X i ω) θ).ofLp m - ∫ x, (g x θ).ofLp m ∂P := by
      let pr := euclidCoordCLM m
      change pr ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, g (X i ω) θ - ∫ x, g x θ ∂P) = _
      rw [map_sub, map_smul, map_sum, ← ContinuousLinearMap.integral_comp_comm pr (hg_int θ)]
      rfl
    rw [← hproj, ← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ m).trans (hC_v ⟨θ, rfl⟩)
  have hsup_le_sum : ∀ (n : ℕ) (ω : Ω),
      (⨆ θ : Θ, ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, g (X i ω) θ - ∫ x, g x θ ∂P‖) ≤
      ∑ m : Fin d, ⨆ θ : Θ,
        |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (g (X i ω) θ).ofLp m - ∫ x, (g x θ).ofLp m ∂P| := by
    intro n ω
    refine ciSup_le fun θ => ?_
    set v : EuclideanSpace ℝ (Fin d) :=
      (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, g (X i ω) θ - ∫ x, g x θ ∂P
    have hv_sum : v = ∑ m : Fin d, v.ofLp m • PiLp.single 2 m (1 : ℝ) := by
      ext j
      simp [Pi.single_apply]
    have hv_norm : ‖v‖ ≤ ∑ m : Fin d, |v.ofLp m| := by
      conv_lhs => rw [hv_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
      rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
    refine hv_norm.trans (Finset.sum_le_sum fun m _ => ?_)
    have hproj : v.ofLp m =
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (g (X i ω) θ).ofLp m - ∫ x, (g x θ).ofLp m ∂P := by
      let pr := euclidCoordCLM m
      change pr v = _
      dsimp [v]
      rw [map_sub, map_smul, map_sum, ← ContinuousLinearMap.integral_comp_comm pr (hg_int θ)]
      rfl
    rw [hproj]
    exact le_ciSup (hbdd_coord m n ω) θ
  -- Assemble outer-probability and almost-sure conclusions:
  refine ⟨?_, ?_⟩
  · intro ε hε
    have hd_real : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
    have hsub : ∀ n : ℕ,
        {ω : Ω | ε < ⨆ θ : Θ, ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, g (X i ω) θ - ∫ x, g x θ ∂P‖} ⊆
        ⋃ m ∈ (Finset.univ : Finset (Fin d)),
          {ω : Ω | ε / d < ⨆ θ : Θ,
            |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (g (X i ω) θ).ofLp m -
              ∫ x, (g x θ).ofLp m ∂P|} := by
      intro n ω hω
      change ε < _ at hω
      have hlt_sum : ε < ∑ m : Fin d, ⨆ θ : Θ,
          |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (g (X i ω) θ).ofLp m - ∫ x, (g x θ).ofLp m ∂P| :=
        hω.trans_le (hsup_le_sum n ω)
      by_contra hall
      simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_ofPred_eq, not_exists,
        not_lt, forall_true_left] at hall
      have hsum_le : (∑ m : Fin d, ⨆ θ : Θ,
          |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (g (X i ω) θ).ofLp m -
            ∫ x, (g x θ).ofLp m ∂P|) ≤ ε := by
        calc (∑ m : Fin d, _) ≤ ∑ _m : Fin d, (ε / d) := Finset.sum_le_sum fun m _ => hall m
          _ = d * (ε / d) := by simp
          _ = ε := mul_div_cancel₀ ε hd_real.ne'
      linarith
    have hsum_tend : Tendsto
        (fun n : ℕ => ∑ m ∈ (Finset.univ : Finset (Fin d)), μ.outerMeasureStar
          {ω : Ω | ε / d < ⨆ θ : Θ,
            |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (g (X i ω) θ).ofLp m -
              ∫ x, (g x θ).ofLp m ∂P|})
        atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun m _ =>
        (hcoord m).1 (ε / d) (div_pos hε hd_real)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_tend
      (fun _ => zero_le) fun n => ?_
    exact (outerMeasureStar_mono_set μ (hsub n)).trans
      (outerMeasureStar_biUnion_finset_le μ Finset.univ _)
  · have hae_coords : ∀ᵐ ω ∂μ, ∀ m : Fin d, Tendsto
        (fun n : ℕ => ⨆ θ : Θ,
          |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (g (X i ω) θ).ofLp m -
            ∫ x, (g x θ).ofLp m ∂P|)
        atTop (𝓝 0) :=
      ae_all_iff.mpr fun m => (hcoord m).2
    filter_upwards [hae_coords] with ω hω
    have hsum_lim : Tendsto
        (fun n : ℕ => ∑ m : Fin d, ⨆ θ : Θ,
          |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (g (X i ω) θ).ofLp m -
            ∫ x, (g x θ).ofLp m ∂P|)
        atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun m _ => hω m
    refine squeeze_zero (fun n => ?_) (fun n => hsup_le_sum n ω) hsum_lim
    exact (norm_nonneg _).trans (le_ciSup (hbdd_vec n ω) (Classical.arbitrary Θ))

/-- PSE Theorem 18.2.
Part (c) bracketing under weaker hypotheses: on a compact pseudo-metric `Θ`, if
`θ ↦ g x θ` is continuous at each fixed `θ₀` for `P`-a.e. `x` (the null set may depend on `θ₀`)
and `g(x, ·)` is separable through a countable `D ⊆ Θ`, then `{g(·, θ)}` has a
finite `ε`-`L_1(P)` bracketing cover for every `ε > 0`. The envelope `G` need not be measurable. -/
theorem hasFiniteBracketingCover_L1_of_compact_continuousAt
    {𝒳 Θ : Type*} [MeasurableSpace 𝒳] [PseudoMetricSpace Θ] [CompactSpace Θ]
    (P : Measure 𝒳) [IsProbabilityMeasure P]
    {g : 𝒳 → Θ → ℝ} (hg_meas : ∀ θ : Θ, Measurable (fun x => g x θ))
    {G : 𝒳 → ℝ} (hG_int : Integrable G P)
    (hg_env : ∀ (θ : Θ) (x : 𝒳), |g x θ| ≤ G x)
    (hg_cont : ∀ θ₀ : Θ, ∀ᵐ x ∂P, ContinuousAt (fun θ => g x θ) θ₀)
    {D : Set Θ} (hD : D.Countable)
    (hg_sep : ∀ (x : 𝒳) (θ : Θ), ∃ v : ℕ → Θ, (∀ j, v j ∈ D) ∧
      Tendsto v atTop (𝓝 θ) ∧ Tendsto (fun j => g x (v j)) atTop (𝓝 (g x θ))) :
    ∀ ε : ℝ, 0 < ε →
      HasFiniteBracketingCover (Set.range fun θ : Θ => fun x => g x θ) ε 1 P := by
  classical
  intro ε hε
  let r_k : ℕ → ℝ := fun k => ((k : ℝ) + 1)⁻¹
  have hr_pos : ∀ k : ℕ, 0 < r_k k := fun k => by dsimp [r_k]; positivity
  -- Local `ε`-bracket around each `θ₁ : Θ`:
  have h_local : ∀ θ₁ : Θ, ∃ (δ : ℝ) (l u : 𝒳 → ℝ),
      0 < δ ∧ IsEpsBracket ε l u 1 P ∧
      ∀ θ : Θ, dist θ θ₁ < δ → ∀ x : 𝒳, l x ≤ g x θ ∧ g x θ ≤ u x := by
    intro θ₁
    let D_k : ℕ → Set Θ := fun k => D ∩ Metric.ball θ₁ (r_k k)
    have hDk_count : ∀ k : ℕ, Countable (D_k k) := fun k =>
      (hD.mono Set.inter_subset_left).to_subtype
    have hDk_ne : ∀ (k : ℕ) (x : 𝒳), Nonempty (D_k k) := by
      intro k x
      obtain ⟨w, hwD, hw_tend, -⟩ := hg_sep x θ₁
      obtain ⟨j, hj⟩ := (hw_tend.eventually (Metric.ball_mem_nhds θ₁ (hr_pos k))).exists
      exact ⟨⟨w j, hwD j, hj⟩⟩
    let l_k : ℕ → 𝒳 → ℝ := fun k x => ⨅ d : D_k k, g x d.1
    let u_k : ℕ → 𝒳 → ℝ := fun k x => ⨆ d : D_k k, g x d.1
    have hl_meas : ∀ k : ℕ, Measurable (l_k k) := by
      intro k
      have := hDk_count k
      exact Measurable.iInf fun d => hg_meas d.1
    have hu_meas : ∀ k : ℕ, Measurable (u_k k) := by
      intro k
      have := hDk_count k
      exact Measurable.iSup fun d => hg_meas d.1
    have h_lu_prop : ∀ (k : ℕ) (x : 𝒳),
        -G x ≤ l_k k x ∧ u_k k x ≤ G x ∧
        ∀ θ : Θ, dist θ θ₁ < r_k k → l_k k x ≤ g x θ ∧ g x θ ≤ u_k k x := by
      intro k x
      have := hDk_ne k x
      have hbddA : BddAbove (Set.range fun d : D_k k => g x d.1) :=
        ⟨G x, by rintro _ ⟨d, rfl⟩; exact le_of_abs_le (hg_env d.1 x)⟩
      have hbddB : BddBelow (Set.range fun d : D_k k => g x d.1) :=
        ⟨-G x, by rintro _ ⟨d, rfl⟩; exact neg_le_of_abs_le (hg_env d.1 x)⟩
      refine ⟨le_ciInf fun d => neg_le_of_abs_le (hg_env d.1 x),
        ciSup_le fun d => le_of_abs_le (hg_env d.1 x), fun θ hθ => ?_⟩
      obtain ⟨v, hvD, hv_tend, hgv_tend⟩ := hg_sep x θ
      have hball : ∀ᶠ j in atTop, v j ∈ Metric.ball θ₁ (r_k k) :=
        hv_tend.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr hθ))
      constructor
      · refine ge_of_tendsto hgv_tend (hball.mono fun j hj => ?_)
        exact ciInf_le hbddB (⟨v j, hvD j, hj⟩ : D_k k)
      · refine le_of_tendsto hgv_tend (hball.mono fun j hj => ?_)
        exact le_ciSup hbddA (⟨v j, hvD j, hj⟩ : D_k k)
    have h_br_k : ∀ k : ℕ, IsBracket (l_k k) (u_k k) := fun k x => by
      have hθ₁ := (h_lu_prop k x).2.2 θ₁ (by simp [hr_pos k])
      exact hθ₁.1.trans hθ₁.2
    have hl_lp : ∀ k : ℕ, MemLp (l_k k) 1 P := fun k => by
      rw [memLp_one_iff_integrable]
      refine hG_int.mono' (hl_meas k).aestronglyMeasurable (ae_of_all P fun x => ?_)
      have hp := h_lu_prop k x
      have hmid := hp.2.2 θ₁ (by simp [hr_pos k])
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨hp.1, hmid.1.trans (hmid.2.trans hp.2.1)⟩
    have hu_lp : ∀ k : ℕ, MemLp (u_k k) 1 P := fun k => by
      rw [memLp_one_iff_integrable]
      refine hG_int.mono' (hu_meas k).aestronglyMeasurable (ae_of_all P fun x => ?_)
      have hp := h_lu_prop k x
      have hmid := hp.2.2 θ₁ (by simp [hr_pos k])
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨hp.1.trans (hmid.1.trans hmid.2), hp.2.1⟩
    -- Width `→ 0` off the `θ₁`-dependent null set, then DCT as `k → ∞`:
    have htend_ae : ∀ᵐ x ∂P, Tendsto (fun k => u_k k x - l_k k x) atTop (𝓝 0) := by
      filter_upwards [hg_cont θ₁] with x hcx
      rw [Metric.tendsto_atTop]
      intro η hη
      obtain ⟨γ, hγ, hball⟩ := Metric.continuousAt_iff.mp hcx (η / 3) (by positivity)
      obtain ⟨K, hK⟩ := exists_nat_gt γ⁻¹
      refine ⟨K, fun k hk => ?_⟩
      have hrk_lt : r_k k < γ := by
        dsimp [r_k]
        rw [inv_lt_comm₀ (by positivity) hγ]
        exact hK.trans (by exact_mod_cast Nat.lt_succ_of_le hk)
      have hnn : 0 ≤ u_k k x - l_k k x := sub_nonneg.mpr (h_br_k k x)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
      have := hDk_ne k x
      have hu_le : u_k k x ≤ g x θ₁ + η / 3 := by
        refine ciSup_le fun d => ?_
        have hd_lt : dist d.1 θ₁ < γ := (Metric.mem_ball.mp d.2.2).trans hrk_lt
        have hb := hball hd_lt
        rw [Real.dist_eq, abs_lt] at hb
        linarith
      have hl_ge : g x θ₁ - η / 3 ≤ l_k k x := by
        refine le_ciInf fun d => ?_
        have hd_lt : dist d.1 θ₁ < γ := (Metric.mem_ball.mp d.2.2).trans hrk_lt
        have hb := hball hd_lt
        rw [Real.dist_eq, abs_lt] at hb
        linarith
      linarith
    have hint_lim : Tendsto (fun k => ∫ x, (u_k k x - l_k k x) ∂P) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∫ _x, (0 : ℝ) ∂P from (integral_zero _ _).symm]
      refine tendsto_integral_of_dominated_convergence (fun x => 2 * G x)
        (fun k => ((hu_meas k).sub (hl_meas k)).aestronglyMeasurable)
        (hG_int.const_mul 2) (fun k => ae_of_all P fun x => ?_) htend_ae
      have hnn : 0 ≤ u_k k x - l_k k x := sub_nonneg.mpr (h_br_k k x)
      have hp := h_lu_prop k x
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      linarith [hp.1, hp.2.1]
    obtain ⟨k₀, hk₀⟩ := (hint_lim.eventually (Iio_mem_nhds hε)).exists
    have hbr₀ : IsEpsBracket ε (l_k k₀) (u_k k₀) 1 P := by
      refine ⟨h_br_k k₀, hl_meas k₀, hu_meas k₀, hl_lp k₀, hu_lp k₀, ?_⟩
      have hnn : ∀ x, 0 ≤ u_k k₀ x - l_k k₀ x := fun x => sub_nonneg.mpr (h_br_k k₀ x)
      have hint_sub : Integrable (fun x => u_k k₀ x - l_k k₀ x) P :=
        (memLp_one_iff_integrable.mp (hu_lp k₀)).sub (memLp_one_iff_integrable.mp (hl_lp k₀))
      rw [eLpNorm_one_eq_lintegral_enorm hint_sub.aestronglyMeasurable]
      have hen : (fun x => ‖u_k k₀ x - l_k k₀ x‖ₑ) =
          fun x => ENNReal.ofReal (u_k k₀ x - l_k k₀ x) :=
        funext fun x => Real.enorm_eq_ofReal (hnn x)
      rw [hen, ← ofReal_integral_eq_lintegral_ofReal hint_sub (ae_of_all P hnn)]
      exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr hk₀
    exact ⟨r_k k₀, l_k k₀, u_k k₀, hr_pos k₀, hbr₀, fun θ hdist x => (h_lu_prop k₀ x).2.2 θ hdist⟩
  -- Finite subcover by compactness:
  choose δ l_loc u_loc hδ_pos hbr_loc hcov_loc using h_local
  have hcover_univ : (Set.univ : Set Θ) ⊆ ⋃ θ₁ : Θ, Metric.ball θ₁ (δ θ₁) := fun θ _ =>
    Set.mem_iUnion.mpr ⟨θ, Metric.mem_ball_self (hδ_pos θ)⟩
  obtain ⟨s, hs_cov⟩ := isCompact_univ.elim_finite_subcover
    (fun θ₁ : Θ => Metric.ball θ₁ (δ θ₁)) (fun _ => Metric.isOpen_ball) hcover_univ
  let e : Fin s.card ≃ s := s.equivFin.symm
  refine ⟨s.card, fun i => l_loc (e i).1, fun i => u_loc (e i).1,
    fun i => hbr_loc (e i).1, ?_⟩
  rintro _ ⟨θ, rfl⟩
  have hmem := hs_cov (Set.mem_univ θ)
  simp only [Set.mem_iUnion, Metric.mem_ball] at hmem
  obtain ⟨θ₁, hθ₁_s, hdist⟩ := hmem
  exact ⟨e.symm ⟨θ₁, hθ₁_s⟩, fun x => by simpa using hcov_loc θ₁ θ hdist x⟩

/-- PSE Theorem 18.2 (Scalar version).
Variant of `theorem_18_2_scalar` whose part (c) takes weaker pointwise hypotheses: `Θ`
compact pseudo-metric, `θ ↦ g x θ` continuous at each fixed `θ₀` for `P`-a.e. `x`, and `g(x, ·)`
separable through a countable `D ⊆ Θ`. Parts (a) and (b) are unchanged. -/
theorem theorem_18_2_scalar_continuousAt
    {Ω 𝒳 Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Measure 𝒳) [IsProbabilityMeasure P]
    (X : ℕ → Ω → 𝒳)
    (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hlaw : μ.map (X 0) = P)
    (g : 𝒳 → Θ → ℝ)
    (hg_meas : ∀ θ : Θ, Measurable (fun x => g x θ))
    (G : 𝒳 → ℝ)
    (hG_int : Integrable G P)
    (hg_env : ∀ (θ : Θ) (x : 𝒳), |g x θ| ≤ G x)
    (hcond :
      (∀ ε : ℝ, 0 < ε →
        HasFiniteBracketingCover (Set.range fun θ : Θ => fun x => g x θ) ε 1 P) ∨
      (UniformEntropyStructural.IsPointwiseMeasurable
          (Set.range fun θ : Θ => fun x => g x θ) ∧
        ∀ ε : ℝ, 0 < ε →
          UniformEntropyStructural.uniformLpCoveringNumber
            (Set.range fun θ : Θ => fun x => g x θ) G 1 ε < ⊤) ∨
      (∃ (mΘ : PseudoMetricSpace Θ),
        @CompactSpace Θ mΘ.toUniformSpace.toTopologicalSpace ∧
        (∀ θ₀ : Θ, ∀ᵐ x ∂P,
          @ContinuousAt Θ ℝ mΘ.toUniformSpace.toTopologicalSpace _ (fun θ => g x θ) θ₀) ∧
        ∃ D : Set Θ, D.Countable ∧ ∀ (x : 𝒳) (θ : Θ), ∃ v : ℕ → Θ, (∀ j, v j ∈ D) ∧
          Tendsto v atTop (@nhds Θ mΘ.toUniformSpace.toTopologicalSpace θ) ∧
          Tendsto (fun j => g x (v j)) atTop (𝓝 (g x θ)))) :
    (∀ ε : ℝ, 0 < ε → Tendsto
      (fun n : ℕ => μ.outerMeasureStar
        {ω | ε < ⨆ θ : Θ, |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (X i ω) θ - ∫ x, g x θ ∂P|})
      atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ => ⨆ θ : Θ, |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (X i ω) θ - ∫ x, g x θ ∂P|)
      atTop (𝓝 0)) := by
  rcases hcond with h_a | h_b | ⟨mΘ, hcomp, hcont, D, hD, hsep⟩
  · exact theorem_18_2_scalar μ P X hindep hident hlaw g hg_meas G hG_int hg_env (Or.inl h_a)
  · exact theorem_18_2_scalar μ P X hindep hident hlaw g hg_meas G hG_int hg_env
      (Or.inr (Or.inl h_b))
  · let _ : PseudoMetricSpace Θ := mΘ
    have _ : CompactSpace Θ := hcomp
    exact theorem_18_2_scalar μ P X hindep hident hlaw g hg_meas G hG_int hg_env
      (Or.inl (hasFiniteBracketingCover_L1_of_compact_continuousAt P hg_meas hG_int hg_env
        hcont hD hsep))

/-- PSE Theorem 18.2.
Variant of `theorem_18_2` (vector-valued `g`) whose part (c) takes weaker pointwise
hypotheses: `Θ` compact pseudo-metric, `θ ↦ g x θ` continuous at each fixed `θ₀` for `P`-a.e. `x`,
and `g(x, ·)` separable through a countable `D ⊆ Θ`. Each coordinate is then bracketed by
`hasFiniteBracketingCover_L1_of_compact_continuousAt`. Parts (a) and (b) are unchanged. -/
theorem theorem_18_2_continuousAt
    {Ω 𝒳 Θ : Type*} {d : ℕ} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Measure 𝒳) [IsProbabilityMeasure P]
    (X : ℕ → Ω → 𝒳)
    (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hlaw : μ.map (X 0) = P)
    (g : 𝒳 → Θ → EuclideanSpace ℝ (Fin d))
    (hg_meas : ∀ θ : Θ, Measurable (fun x => g x θ))
    (G : 𝒳 → ℝ)
    (hG_int : Integrable G P)
    (hg_env : ∀ (θ : Θ) (x : 𝒳), ‖g x θ‖ ≤ G x)
    (hcond :
      (∀ (m : Fin d) (ε : ℝ), 0 < ε →
        HasFiniteBracketingCover
          (Set.range fun θ : Θ => fun x => (g x θ).ofLp m) ε 1 P) ∨
      (∀ m : Fin d,
        UniformEntropyStructural.IsPointwiseMeasurable
          (Set.range fun θ : Θ => fun x => (g x θ).ofLp m) ∧
        ∀ ε : ℝ, 0 < ε →
          UniformEntropyStructural.uniformLpCoveringNumber
            (Set.range fun θ : Θ => fun x => (g x θ).ofLp m) G 1 ε < ⊤) ∨
      (∃ (mΘ : PseudoMetricSpace Θ),
        @CompactSpace Θ mΘ.toUniformSpace.toTopologicalSpace ∧
        (∀ θ₀ : Θ, ∀ᵐ x ∂P, @ContinuousAt Θ (EuclideanSpace ℝ (Fin d))
          mΘ.toUniformSpace.toTopologicalSpace _ (fun θ => g x θ) θ₀) ∧
        ∃ D : Set Θ, D.Countable ∧ ∀ (x : 𝒳) (θ : Θ), ∃ v : ℕ → Θ, (∀ j, v j ∈ D) ∧
          Tendsto v atTop (@nhds Θ mΘ.toUniformSpace.toTopologicalSpace θ) ∧
          Tendsto (fun j => g x (v j)) atTop (𝓝 (g x θ)))) :
    (∀ ε : ℝ, 0 < ε → Tendsto
      (fun n : ℕ => μ.outerMeasureStar
        {ω | ε < ⨆ θ : Θ, ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, g (X i ω) θ - ∫ x, g x θ ∂P‖})
      atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ => ⨆ θ : Θ, ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, g (X i ω) θ - ∫ x, g x θ ∂P‖)
      atTop (𝓝 0)) := by
  rcases hcond with h_a | h_b | ⟨mΘ, hcomp, hcont, D, hD, hsep⟩
  · exact theorem_18_2 μ P X hindep hident hlaw g hg_meas G hG_int hg_env (Or.inl h_a)
  · exact theorem_18_2 μ P X hindep hident hlaw g hg_meas G hG_int hg_env (Or.inr (Or.inl h_b))
  · let _ : PseudoMetricSpace Θ := mΘ
    have _ : CompactSpace Θ := hcomp
    refine theorem_18_2 μ P X hindep hident hlaw g hg_meas G hG_int hg_env (Or.inl fun m => ?_)
    have hcoord : Continuous (fun v : EuclideanSpace ℝ (Fin d) => v.ofLp m) :=
      by fun_prop
    refine hasFiniteBracketingCover_L1_of_compact_continuousAt P
      (fun θ => hcoord.measurable.comp (hg_meas θ)) hG_int (fun θ x => ?_)
      (fun θ₀ => (hcont θ₀).mono fun x hx => hcoord.continuousAt.comp hx) hD
      (fun x θ => ?_)
    · have h1 : ‖(g x θ).ofLp m‖ ≤ ‖g x θ‖ := PiLp.norm_apply_le (g x θ) m
      simpa [Real.norm_eq_abs] using h1.trans (hg_env θ x)
    · obtain ⟨v, hvD, hv, hgv⟩ := hsep x θ
      exact ⟨v, hvD, hv, (hcoord.tendsto _).comp hgv⟩

end Hansen_PSE.Ch18
