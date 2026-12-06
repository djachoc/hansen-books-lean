import Hansen_PSE.Common.StudentT
import Hansen_PSE.Ch06
import Hansen_PSE.Ch13.SizePowerAndExactT
import Hansen_PSE.Ch13.AsymptoticTAndNeymanPearson

/-!
PSE Chapter 14: Exact and Asymptotic Confidence Intervals.

Formalizes the shared coverage definitions (Definitions 14.2, 14.4, 14.6, 14.8 and test-inversion
confidence sets) together with Results 14.4, 14.5, 14.6, and 14.7 of Hansen (2022), *Probability
and Statistics for Economists*, Chapter 14 (Confidence Intervals).
-/

set_option autoImplicit false

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Topology

namespace Hansen_PSE.Ch14

/-- PSE Definition 14.2.
Coverage probability `P.real {ω | θ ∈ C ω}` of a set or interval estimator `C : Ω → Set Θ` at
parameter value `θ` under probability measure `P`. -/
def coverage {Ω Θ : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (C : Ω → Set Θ) (θ : Θ) : ℝ :=
  P.real {ω | θ ∈ C ω}

/-- PSE Definition 14.4.
Asymptotic coverage probability `liminf_{n → ∞} coverage (P n) (C n) θ` of a sequence of set or
interval estimators `C n : Ω n → Set Θ`. -/
def asymptoticCoverage {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {Θ : Type*}
    (P : ∀ n, Measure (Ω n)) (C : ∀ n, Ω n → Set Θ) (θ : Θ) : ℝ :=
  Filter.liminf (fun n => coverage (P n) (C n) θ) atTop

/-- PSE Definition 14.6.
Uniform coverage probability `⨅ f : 𝓕, coverage (P f.1) C (θ f.1)` of a set or interval estimator
`C : Ω → Set Θ` over a model class `𝓕 : Set ι`, indexed over the subtype `𝓕`. -/
def uniformCoverage {ι Ω Θ : Type*} [MeasurableSpace Ω]
    (P : ι → Measure Ω) (𝓕 : Set ι) (θ : ι → Θ) (C : Ω → Set Θ) : ℝ :=
  ⨅ f : 𝓕, coverage (P f.1) C (θ f.1)

/-- PSE Definition 14.8.
Asymptotic uniform coverage probability `liminf_{n → ∞} uniformCoverage (P n) 𝓕 θ (C n)` of a
sequence of set or interval estimators `C n` over a model class `𝓕 : Set ι`. -/
def uniformAsymptoticCoverage {ι Θ : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, ι → Measure (Ω n)) (𝓕 : Set ι) (θ : ι → Θ) (C : ∀ n, Ω n → Set Θ) : ℝ :=
  Filter.liminf (fun n => uniformCoverage (P n) 𝓕 θ (C n)) atTop

/-- PSE Definition (14.8 test inversion).
Confidence set `{θ : Θ | T θ ω ≤ c θ}` obtained by inverting test statistics `T θ` with critical
values `c θ`. -/
def invertedSet {Ω Θ : Type*} (T : Θ → Ω → ℝ) (c : Θ → ℝ) (ω : Ω) : Set Θ :=
  {θ : Θ | T θ ω ≤ c θ}

/-- PSE Result (14.4 exact interval for a normal mean).
Under i.i.d. `N(μ, σ²)` sampling (`v = σ² > 0`, `n ≥ 2`), let `q` be the `(1 - α / 2)`-quantile of
`studentT (n - 1)` (`α ∈ (0, 1)`). Then the division-free coverage event
`{|X̄_n - μ| ≤ q * s_n / √n}` (equivalently `μ ∈ [X̄_n - q * s_n / √n, X̄_n + q * s_n / √n]`) has
exact probability `1 - α`. -/
theorem result_14_4_exact_interval_normal_mean {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → ℝ}
    {μ : ℝ} {v : ℝ≥0} (hv : 0 < v)
    (hind : iIndepFun X P) (hX : ∀ i : Fin n, HasLaw (X i) (gaussianReal μ v) P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let q := StatLean.HypothesisTesting.quantile
      (⇑(ProbabilityTheory.cdf (Hansen_PSE.Common.studentT ((n : ℝ) - 1)))) (1 - α / 2)
    P.real {ω | |Hansen_PSE.Ch06.sampleMean X ω - μ| ≤
        q * Hansen_PSE.Ch06.sampleStdDev X ω / Real.sqrt n} = 1 - α ∧
      coverage P (fun ω => Icc
        (Hansen_PSE.Ch06.sampleMean X ω - q * Hansen_PSE.Ch06.sampleStdDev X ω / Real.sqrt n)
        (Hansen_PSE.Ch06.sampleMean X ω + q * Hansen_PSE.Ch06.sampleStdDev X ω / Real.sqrt n))
        μ = 1 - α := by
  dsimp only
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  set q := StatLean.HypothesisTesting.quantile
    (⇑(ProbabilityTheory.cdf (Hansen_PSE.Common.studentT ((n : ℝ) - 1)))) (1 - α / 2)
  let X' : Fin n → Ω → ℝ := fun i => (hX i).aemeasurable.mk (X i)
  have hm' : ∀ i : Fin n, Measurable (X' i) := fun i => (hX i).aemeasurable.measurable_mk
  have hae_i : ∀ i : Fin n, X i =ᵐ[P] X' i := fun i => (hX i).aemeasurable.ae_eq_mk
  have hae_all : ∀ᵐ ω ∂P, ∀ i : Fin n, X i ω = X' i ω := ae_all_iff.mpr hae_i
  have hind' : iIndepFun X' P := hind.congr hae_i
  have hX' : ∀ i : Fin n, HasLaw (X' i) (gaussianReal μ v) P :=
    fun i => (hX i).congr (hae_i i).symm
  have hn_pos : (0 : ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  -- Show `sampleStdDev X' > 0` `P`-a.e. via `(n - 1) s² / v ~ χ²_{n - 1}` having no atom at `0`:
  have hQ_law := (Hansen_PSE.Ch06.theorem_6_12 P hn hm' hv hind' hX').2.1
  let Q : Ω → ℝ := fun ω => ((n : ℝ) - 1) * Hansen_PSE.Ch06.sampleVar X' ω / (v : ℝ)
  have hQ_meas : Measurable Q :=
    ((Hansen_PSE.Ch06.measurable_sampleVar hm').const_mul ((n : ℝ) - 1)).div_const (v : ℝ)
  have hQ_zero : P {ω | Q ω = 0} = 0 := by
    have hpre : {ω | Q ω = 0} = Q ⁻¹' ({0} : Set ℝ) := rfl
    rw [hpre, ← Measure.map_apply hQ_meas (measurableSet_singleton 0), hQ_law]
    exact measure_singleton 0
  have hs_pos_ae : ∀ᵐ ω ∂P, 0 < Hansen_PSE.Ch06.sampleStdDev X' ω := by
    rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) hQ_zero
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hs_nn : 0 ≤ Hansen_PSE.Ch06.sampleStdDev X' ω :=
      Real.sqrt_nonneg _
    have hs0 : Hansen_PSE.Ch06.sampleStdDev X' ω = 0 := le_antisymm (not_lt.mp hω) hs_nn
    have hvar0 : Hansen_PSE.Ch06.sampleVar X' ω = 0 := by
      have hsq := Real.sq_sqrt (Hansen_PSE.Ch06.sampleVar_nonneg X' ω)
      rw [← Hansen_PSE.Ch06.sampleStdDev, hs0, sq, mul_zero] at hsq
      exact hsq.symm
    simp [Q, hvar0]
  have hrej_eq := (Hansen_PSE.Ch13.theorem_13_2 P hn hm' hv hind' hX' hα0 hα1).2.2
  change P.real {ω | q < |Hansen_PSE.Ch13.tStat X' μ ω|} = α at hrej_eq
  have hT_meas : Measurable (Hansen_PSE.Ch13.tStat X' μ) :=
    (((Hansen_PSE.Ch06.measurable_sampleMean hm').sub_const μ).const_mul (Real.sqrt n)).div
      (Hansen_PSE.Ch06.measurable_sampleStdDev hm')
  have hR_meas : MeasurableSet {ω | q < |Hansen_PSE.Ch13.tStat X' μ ω|} :=
    measurableSet_lt measurable_const hT_meas.abs
  have hae_set :
      ({ω | |Hansen_PSE.Ch06.sampleMean X ω - μ| ≤
          q * Hansen_PSE.Ch06.sampleStdDev X ω / Real.sqrt n} : Set Ω) =ᵐ[P]
        {ω | q < |Hansen_PSE.Ch13.tStat X' μ ω|}ᶜ := by
    filter_upwards [hae_all, hs_pos_ae] with ω hω hs_pos
    have hmean_eq : Hansen_PSE.Ch06.sampleMean X ω = Hansen_PSE.Ch06.sampleMean X' ω := by
      simp [Hansen_PSE.Ch06.sampleMean, hω]
    have hstd_eq : Hansen_PSE.Ch06.sampleStdDev X ω = Hansen_PSE.Ch06.sampleStdDev X' ω := by
      simp [Hansen_PSE.Ch06.sampleStdDev, Hansen_PSE.Ch06.sampleVar, hmean_eq, hω]
    have hse_pos : 0 < Hansen_PSE.Ch06.sampleStdDev X' ω / Real.sqrt n :=
      div_pos hs_pos hsn_pos
    apply propext
    simp only [Set.mem_ofPred_eq, mem_compl_iff, not_lt, hmean_eq, hstd_eq,
      Hansen_PSE.Ch13.tStat]
    have habs_t :
        |Real.sqrt n * (Hansen_PSE.Ch06.sampleMean X' ω - μ) /
            Hansen_PSE.Ch06.sampleStdDev X' ω| =
          |Hansen_PSE.Ch06.sampleMean X' ω - μ| /
            (Hansen_PSE.Ch06.sampleStdDev X' ω / Real.sqrt n) := by
      rw [abs_div, abs_mul, abs_of_pos hsn_pos, abs_of_pos hs_pos]
      field_simp [hs_pos.ne', hsn_pos.ne']
    rw [habs_t, div_le_iff₀ hse_pos, mul_div_assoc]
  have hmain :
      P.real {ω | |Hansen_PSE.Ch06.sampleMean X ω - μ| ≤
          q * Hansen_PSE.Ch06.sampleStdDev X ω / Real.sqrt n} = 1 - α := by
    rw [measureReal_congr hae_set, probReal_compl_eq_one_sub hR_meas, hrej_eq]
  refine ⟨hmain, ?_⟩
  unfold coverage
  have hset_icc :
      {ω : Ω | μ ∈ Icc
        (Hansen_PSE.Ch06.sampleMean X ω - q * Hansen_PSE.Ch06.sampleStdDev X ω / Real.sqrt n)
        (Hansen_PSE.Ch06.sampleMean X ω + q * Hansen_PSE.Ch06.sampleStdDev X ω / Real.sqrt n)} =
      {ω : Ω | |Hansen_PSE.Ch06.sampleMean X ω - μ| ≤
        q * Hansen_PSE.Ch06.sampleStdDev X ω / Real.sqrt n} := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_Icc, abs_sub_le_iff]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [hset_icc, hmain]

/-- PSE Result (14.6 interval for an asymptotically normal t-ratio).
If a.e.-measurable estimators `θ_hat n, s n : Ω n → ℝ` satisfy `(θ_hat n - θ) / s n ⇝ Z` with
`Z ~ N(0, 1)` and `(P n).real {ω | 0 < s n ω} → 1`, then for every `α ∈ (0, 1)` with
`z = stdNormalQuantile (1 - α / 2)`, `(P n).real {ω | |θ_hat n ω - θ| ≤ z * s n ω} → 1 - α`
(and the confidence interval `[θ_hat n - z * s n, θ_hat n + z * s n]` has limiting coverage
`1 - α`). -/
theorem result_14_6_interval_asymptotically_normal_t
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    {θ_hat s : ∀ n, Ω n → ℝ}
    (hθ_meas : ∀ n, AEMeasurable (θ_hat n) (P n))
    (hs_meas : ∀ n, AEMeasurable (s n) (P n))
    {θ : ℝ} {Z : Ω' → ℝ}
    (ht : TendstoInDistribution (fun n ω => (θ_hat n ω - θ) / s n ω) atTop Z P P')
    (hZ : HasLaw Z (gaussianReal 0 1) P')
    (hs_pos : Tendsto (fun n => (P n).real {ω | 0 < s n ω}) atTop (𝓝 1))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let z := StatLean.HypothesisTesting.stdNormalQuantile (1 - α / 2)
    Tendsto (fun n => (P n).real {ω | |θ_hat n ω - θ| ≤ z * s n ω}) atTop (𝓝 (1 - α)) ∧
      Tendsto (fun n => coverage (P n)
        (fun ω => Icc (θ_hat n ω - z * s n ω) (θ_hat n ω + z * s n ω)) θ) atTop (𝓝 (1 - α)) := by
  dsimp only
  set z := StatLean.HypothesisTesting.stdNormalQuantile (1 - α / 2)
  let θ' : ∀ n, Ω n → ℝ := fun n => (hθ_meas n).mk (θ_hat n)
  let s' : ∀ n, Ω n → ℝ := fun n => (hs_meas n).mk (s n)
  have hθ'm : ∀ n, Measurable (θ' n) := fun n => (hθ_meas n).measurable_mk
  have hs'm : ∀ n, Measurable (s' n) := fun n => (hs_meas n).measurable_mk
  have hθ_ae : ∀ n, θ_hat n =ᵐ[P n] θ' n := fun n => (hθ_meas n).ae_eq_mk
  have hs_ae : ∀ n, s n =ᵐ[P n] s' n := fun n => (hs_meas n).ae_eq_mk
  let T' : ∀ n, Ω n → ℝ := fun n ω => (θ' n ω - θ) / s' n ω
  have hT'm : ∀ n, Measurable (T' n) := fun n => ((hθ'm n).sub_const θ).div (hs'm n)
  have hT_ae : ∀ n, (fun ω => (θ_hat n ω - θ) / s n ω) =ᵐ[P n] T' n := by
    intro n
    filter_upwards [hθ_ae n, hs_ae n] with ω h1 h2
    simp [T', h1, h2]
  have ht' : TendstoInDistribution T' atTop Z P P' := by
    refine ⟨fun n => (hT'm n).aemeasurable, hZ.aemeasurable, ?_⟩
    have hmap_eq : ∀ n, (P n).map (T' n) = (P n).map (fun ω => (θ_hat n ω - θ) / s n ω) :=
      fun n => Measure.map_congr (hT_ae n).symm
    refine ht.tendsto.congr fun n => ?_
    ext E_set
    change ((P n).map (fun ω => (θ_hat n ω - θ) / s n ω)) E_set = ((P n).map (T' n)) E_set
    rw [hmap_eq n]
  have hrej := (Hansen_PSE.Ch13.theorem_13_4 P P' ht' hZ hα0 hα1).2.2
  change Tendsto (fun n => (P n).real {ω | z < |T' n ω|}) atTop (𝓝 α) at hrej
  have hacc : Tendsto (fun n => (P n).real {ω | |T' n ω| ≤ z}) atTop (𝓝 (1 - α)) := by
    have h1 := tendsto_const_nhds (x := (1 : ℝ)).sub hrej
    refine h1.congr fun n => ?_
    have hcompl : {ω : Ω n | |T' n ω| ≤ z} = {ω : Ω n | z < |T' n ω|}ᶜ := by
      ext ω; simp [not_lt]
    have hmR : MeasurableSet {ω : Ω n | z < |T' n ω|} :=
      measurableSet_lt measurable_const (hT'm n).abs
    rw [hcompl, probReal_compl_eq_one_sub hmR]
  have hs'_pos : Tendsto (fun n => (P n).real {ω | 0 < s' n ω}) atTop (𝓝 1) := by
    refine hs_pos.congr fun n => measureReal_congr ?_
    filter_upwards [hs_ae n] with ω hω
    simp [hω]
  have hs'_bad : Tendsto (fun n => (P n).real {ω | 0 < s' n ω}ᶜ) atTop (𝓝 0) := by
    have h1 := tendsto_const_nhds (x := (1 : ℝ)).sub hs'_pos
    rw [sub_self] at h1
    refine h1.congr fun n => ?_
    exact (probReal_compl_eq_one_sub (measurableSet_lt measurable_const (hs'm n))).symm
  have hdiff : Tendsto (fun n =>
      (P n).real {ω | |θ' n ω - θ| ≤ z * s' n ω} - (P n).real {ω | |T' n ω| ≤ z})
      atTop (𝓝 0) := by
    refine squeeze_zero_norm ?_ hs'_bad
    intro n
    set A : Set (Ω n) := {ω | |θ' n ω - θ| ≤ z * s' n ω}
    set B : Set (Ω n) := {ω | |T' n ω| ≤ z}
    set G : Set (Ω n) := {ω | 0 < s' n ω}
    have hAG : A ∩ G = B ∩ G := by
      ext ω
      simp only [A, B, G, T', mem_inter_iff, Set.mem_ofPred_eq]
      refine ⟨fun ⟨h1, h2⟩ => ⟨?_, h2⟩, fun ⟨h1, h2⟩ => ⟨?_, h2⟩⟩
      · rw [abs_div, abs_of_pos h2, div_le_iff₀ h2]; exact h1
      · rw [abs_div, abs_of_pos h2, div_le_iff₀ h2] at h1; exact h1
    have hAB : A ⊆ B ∪ Gᶜ := fun ω hω => by
      by_cases hg : ω ∈ G
      · have hm : ω ∈ B ∩ G := by rw [← hAG]; exact ⟨hω, hg⟩
        exact Or.inl hm.1
      · exact Or.inr hg
    have hBA : B ⊆ A ∪ Gᶜ := fun ω hω => by
      by_cases hg : ω ∈ G
      · have hm : ω ∈ A ∩ G := by rw [hAG]; exact ⟨hω, hg⟩
        exact Or.inl hm.1
      · exact Or.inr hg
    have hle1 : (P n).real A ≤ (P n).real B + (P n).real Gᶜ :=
      (measureReal_mono hAB).trans (measureReal_union_le B Gᶜ)
    have hle2 : (P n).real B ≤ (P n).real A + (P n).real Gᶜ :=
      (measureReal_mono hBA).trans (measureReal_union_le A Gᶜ)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hA' : Tendsto (fun n => (P n).real {ω | |θ' n ω - θ| ≤ z * s' n ω}) atTop (𝓝 (1 - α)) := by
    have h := hacc.add hdiff
    rw [add_zero] at h
    exact h.congr fun n => by ring
  have hmain : Tendsto (fun n => (P n).real {ω | |θ_hat n ω - θ| ≤ z * s n ω})
      atTop (𝓝 (1 - α)) := by
    refine hA'.congr fun n => measureReal_congr ?_
    filter_upwards [hθ_ae n, hs_ae n] with ω h1 h2
    simp [h1, h2]
  refine ⟨hmain, ?_⟩
  refine hmain.congr fun n => ?_
  unfold coverage
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, mem_Icc, abs_sub_le_iff]
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- PSE Result (14.5 asymptotic interval for a sample mean).
For an i.i.d. sequence `X : ℕ → Ω → ℝ` with `MemLp (X 0) 2 P` and `0 < Var[X 0; P]`, let
`μ = ∫ ω, X 0 ω ∂P` and `z = stdNormalQuantile (1 - α / 2)` (`α ∈ (0, 1)`). Then
`P.real {ω | |X̄_n ω - μ| ≤ z * s_n ω / √n} → 1 - α` as `n → ∞`, and the confidence interval
`[X̄_n - z * s_n / √n, X̄_n + z * s_n / √n]` has asymptotic coverage `1 - α`. -/
theorem result_14_5_asymptotic_interval_sample_mean
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ i : ℕ, IdentDistrib (X i) (X 0) P P)
    (hL2 : MemLp (X 0) 2 P) (hvar : 0 < Var[X 0; P])
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let μ := ∫ ω, X 0 ω ∂P
    let z := StatLean.HypothesisTesting.stdNormalQuantile (1 - α / 2)
    let X_bar := fun (n : ℕ) => Hansen_PSE.Ch06.sampleMean (fun i : Fin n => X i.val)
    let s := fun (n : ℕ) => Hansen_PSE.Ch06.sampleStdDev (fun i : Fin n => X i.val)
    Tendsto (fun n => P.real {ω | |X_bar n ω - μ| ≤ z * s n ω / Real.sqrt n}) atTop (𝓝 (1 - α)) ∧
      asymptoticCoverage (fun _ => P)
        (fun n ω => Icc (X_bar n ω - z * s n ω / Real.sqrt n) (X_bar n ω + z * s n ω / Real.sqrt n))
        μ = 1 - α := by
  dsimp only
  set μ : ℝ := ∫ ω, X 0 ω ∂P
  set σ2 : ℝ := Var[X 0; P]
  set σ : ℝ := Real.sqrt σ2
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hvar
  have hσ_ne : σ ≠ 0 := hσ_pos.ne'
  have hX_aem : ∀ i : ℕ, AEMeasurable (X i) P :=
    fun i => ((hident i).memLp_iff.mpr hL2).aemeasurable
  let P_lim : Measure ℝ := gaussianReal 0 σ2.toNNReal
  have hY_law : HasLaw (id : ℝ → ℝ) P_lim P_lim := ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have hclt_raw := ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_sub
    (P := P) (P' := P_lim) hY_law hL2 hindep hident
  have hclt : TendstoInDistribution
      (fun (n : ℕ) ω => ((Real.sqrt (n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * μ)) / σ)
      atTop (fun y : ℝ => y / σ) (fun _ => P) P_lim :=
    hclt_raw.continuous_comp (g := fun y : ℝ => y / σ) (continuous_id.div_const σ)
  have hZ_law : HasLaw (fun y : ℝ => y / σ) (gaussianReal 0 1) P_lim := by
    have h1 := ProbabilityTheory.gaussianReal_div_const hY_law σ
    have hm0 : (0 : ℝ) / σ = 0 := zero_div σ
    have hv1 : σ2.toNNReal / NNReal.mk (σ ^ 2) (sq_nonneg σ) = 1 := by
      apply NNReal.eq
      simp only [NNReal.coe_div, Real.coe_toNNReal _ hvar.le, NNReal.coe_mk, NNReal.coe_one]
      rw [show σ ^ 2 = σ2 from Real.sq_sqrt hvar.le, div_self hvar.ne']
    rw [hm0, hv1] at h1
    exact h1
  let Y : ℕ → Ω → ℝ := fun i ω => X i ω - μ
  let W : ℕ → Ω → ℝ := fun i ω => (X i ω - μ) ^ 2
  have hY_indep : iIndepFun Y P :=
    hindep.comp (fun _ x => x - μ) (fun _ => measurable_sub_const μ)
  have hW_indep : iIndepFun W P :=
    hindep.comp (fun _ x => (x - μ) ^ 2) (fun _ => (measurable_sub_const μ).pow_const 2)
  have hY_ident : ∀ i : ℕ, IdentDistrib (Y i) (Y 0) P P :=
    fun i => (hident i).comp (measurable_sub_const μ)
  have hW_ident : ∀ i : ℕ, IdentDistrib (W i) (W 0) P P :=
    fun i => (hident i).comp ((measurable_sub_const μ).pow_const 2)
  have hY_int : Integrable (Y 0) P := (hL2.integrable one_le_two).sub (integrable_const μ)
  have hW_int : Integrable (W 0) P := (hL2.sub (memLp_const μ)).integrable_sq
  have hY_mean : (∫ ω, Y 0 ω ∂P) = 0 := by
    dsimp [Y]
    rw [integral_sub (hL2.integrable one_le_two) (integrable_const μ)]
    simp [μ]
  have hW_mean : (∫ ω, W 0 ω ∂P) = σ2 :=
    (variance_eq_integral (hX_aem 0)).symm
  have hslln_Y := ProbabilityTheory.strong_law_ae_real Y hY_int
    (fun i j hij => hY_indep.indepFun hij) hY_ident
  have hslln_W := ProbabilityTheory.strong_law_ae_real W hW_int
    (fun i j hij => hW_indep.indepFun hij) hW_ident
  rw [hY_mean] at hslln_Y
  rw [hW_mean] at hslln_W
  let X_bar_n : ℕ → Ω → ℝ := fun n => Hansen_PSE.Ch06.sampleMean (fun i : Fin n => X i.val)
  let s_n : ℕ → Ω → ℝ := fun n => Hansen_PSE.Ch06.sampleStdDev (fun i : Fin n => X i.val)
  let se_n : ℕ → Ω → ℝ := fun n ω => s_n n ω / Real.sqrt n
  have hX_bar_aem : ∀ n : ℕ, AEMeasurable (X_bar_n n) P := fun n =>
    (Finset.aemeasurable_fun_sum Finset.univ fun i _ => hX_aem i.val).const_mul _
  have hs_aem : ∀ n : ℕ, AEMeasurable (s_n n) P := fun n =>
    ((Finset.aemeasurable_fun_sum Finset.univ fun i _ =>
      ((hX_aem i.val).sub (hX_bar_aem n)).pow_const 2).const_mul _).sqrt
  have hse_aem : ∀ n : ℕ, AEMeasurable (se_n n) P := fun n => (hs_aem n).div_const _
  let V : ℕ → Ω → ℝ := fun n ω => if n = 0 then 1 else s_n n ω / σ
  have hV_aem : ∀ n : ℕ, AEMeasurable (V n) P := by
    intro n
    by_cases hn : n = 0
    · simp [V, hn, aemeasurable_const]
    · simp [V, hn, (hs_aem n).div_const σ]
  have hV_ae : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => V n ω) atTop (𝓝 1) := by
    filter_upwards [hslln_Y, hslln_W] with ω hYω hWω
    have hratio : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 1) := by
      have hev : (fun n : ℕ => (1 - (n : ℝ)⁻¹)⁻¹) =ᶠ[atTop]
          fun n : ℕ => (n : ℝ) / ((n : ℝ) - 1) := by
        filter_upwards [eventually_ge_atTop 2] with n _hn
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        field_simp [hn0]
      refine Tendsto.congr' hev ?_
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - (n : ℝ)⁻¹) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      simpa using h1.inv₀ (by norm_num)
    have hs2 : Tendsto (fun n : ℕ => Hansen_PSE.Ch06.sampleVar (fun i : Fin n => X i.val) ω)
        atTop (𝓝 σ2) := by
      have hev : (fun n : ℕ => ((n : ℝ) / ((n : ℝ) - 1)) *
          ((∑ i ∈ Finset.range n, W i ω) / (n : ℝ) -
            ((∑ i ∈ Finset.range n, Y i ω) / (n : ℝ)) ^ 2)) =ᶠ[atTop]
          fun n : ℕ => Hansen_PSE.Ch06.sampleVar (fun i : Fin n => X i.val) ω := by
        filter_upwards [eventually_ge_atTop 2] with n hn
        have hn_pos : 0 < n := by omega
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
        have hn1 : (n : ℝ) - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ n := by exact_mod_cast hn
          linarith
        have hid_var := Hansen_PSE.Ch06.pluginSampleVar_eq_sub hn_pos (fun i : Fin n => X i.val) μ ω
        unfold Hansen_PSE.Ch06.pluginSampleVar Hansen_PSE.Ch06.knownMeanSampleVar at hid_var
        dsimp only at hid_var
        have hsumW : (∑ i : Fin n, (X i.val ω - μ) ^ 2) = ∑ i ∈ Finset.range n, W i ω :=
          Fin.sum_univ_eq_sum_range (fun k => (X k ω - μ) ^ 2) n
        have hsumY : X_bar_n n ω - μ = (∑ i ∈ Finset.range n, Y i ω) / (n : ℝ) := by
          dsimp [X_bar_n, Hansen_PSE.Ch06.sampleMean]
          rw [Fin.sum_univ_eq_sum_range (fun k => X k ω) n]
          have hsub : (∑ x ∈ Finset.range n, Y x ω) =
              (∑ x ∈ Finset.range n, X x ω) - (n : ℝ) * μ := by
            simp [Y, Finset.sum_sub_distrib]
          rw [hsub]
          field_simp [hn0]
        unfold Hansen_PSE.Ch06.sampleVar
        have h1 : (∑ i : Fin n, (X i.val ω - X_bar_n n ω) ^ 2) =
            (∑ i : Fin n, (X i.val ω - μ) ^ 2) - (n : ℝ) * (X_bar_n n ω - μ) ^ 2 := by
          have hm := congrArg ((n : ℝ) * ·) hid_var
          field_simp [hn0] at hm
          linarith
        change _ = ((n : ℝ) - 1)⁻¹ * ∑ i : Fin n, (X i.val ω - X_bar_n n ω) ^ 2
        rw [h1, hsumW, hsumY]
        field_simp [hn0, hn1]
      refine Tendsto.congr' hev ?_
      have hW' : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, W i ω) / (n : ℝ)) atTop (𝓝 σ2) := by
        simpa [div_eq_inv_mul] using hWω
      have hY' : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, Y i ω) / (n : ℝ)) atTop (𝓝 0) := by
        simpa [div_eq_inv_mul] using hYω
      simpa using hratio.mul (hW'.sub (hY'.pow 2))
    have hstd : Tendsto (fun n : ℕ => s_n n ω / σ) atTop (𝓝 1) := by
      have h1 := ((Real.continuous_sqrt.tendsto σ2).comp hs2).div_const σ
      rwa [show Real.sqrt σ2 / σ = 1 from div_self hσ_ne] at h1
    refine hstd.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp [V, Nat.pos_iff_ne_zero.mp hn]
  have hV_inm : TendstoInMeasure P V atTop (fun _ => (1 : ℝ)) :=
    tendstoInMeasure_of_tendsto_ae (fun n => (hV_aem n).aestronglyMeasurable) hV_ae
  have hquot := Hansen_PSE.Ch13.tendstoInDistribution_div_of_tendstoInMeasure_one hclt hV_inm hV_aem
  have hquot_eq : (fun (n : ℕ) ω =>
      (((Real.sqrt (n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * μ)) / σ) / V n ω) =
      fun n ω => (X_bar_n n ω - μ) / se_n n ω := by
    funext n ω
    by_cases hn : n = 0
    · subst hn
      simp [V, se_n, s_n, X_bar_n, Hansen_PSE.Ch06.sampleMean, Hansen_PSE.Ch06.sampleStdDev,
        Hansen_PSE.Ch06.sampleVar]
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
      have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      have hsn_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_rpos).ne'
      have hsq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt hn_rpos.le
      simp only [V, ite_eq_right hn, se_n]
      have hnum : (Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * μ) =
          Real.sqrt n * (X_bar_n n ω - μ) := by
        dsimp [X_bar_n, Hansen_PSE.Ch06.sampleMean]
        rw [Fin.sum_univ_eq_sum_range (fun k => X k ω) n]
        field_simp [hn_rpos.ne', hsn_ne]
        rw [hsq]
      rw [hnum, div_div_div_cancel_right₀ hσ_ne, div_div_eq_mul_div, mul_comm (X_bar_n n ω - μ)]
  rw [hquot_eq] at hquot
  have hse_pos : Tendsto (fun n => P.real {ω | 0 < se_n n ω}) atTop (𝓝 1) := by
    have hV_tail : Tendsto (fun n => P.real {ω | (1 / 2 : ℝ) ≤ |V n ω - 1|}) atTop (𝓝 0) := by
      have h1 := (tendstoInMeasure_iff_norm.mp hV_inm) (1 / 2) (by norm_num)
      have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
      rw [ENNReal.toReal_zero] at h2
      refine h2.congr fun n => ?_
      simp [Function.comp_apply, measureReal_def, Real.norm_eq_abs]
    have hlow : Tendsto (fun n => 1 - P.real {ω | (1 / 2 : ℝ) ≤ |V n ω - 1|}) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds (x := (1 : ℝ)).sub hV_tail
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      let B : Set Ω := {ω | (1 / 2 : ℝ) ≤ |V n ω - 1|}
      have hsub : Bᶜ ⊆ {ω | 0 < se_n n ω} := by
        intro ω hω
        simp only [B, mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
        have hn_ne : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
        simp only [V, ite_eq_right hn_ne] at hω
        have hgt : 1 / 2 < s_n n ω / σ := by linarith [(abs_lt.mp hω).1]
        have hs_pos : 0 < s_n n ω := by
          have h1 : (0 : ℝ) < s_n n ω / σ := by linarith
          exact (div_pos_iff_of_pos_right hσ_pos).mp h1
        have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
        exact div_pos hs_pos hsn_pos
      have h1 : 1 ≤ P.real B + P.real Bᶜ := by
        have huniv : (univ : Set Ω) = B ∪ Bᶜ := (union_compl_self B).symm
        calc (1 : ℝ) = P.real univ := probReal_univ.symm
          _ = P.real (B ∪ Bᶜ) := by rw [huniv]
          _ ≤ P.real B + P.real Bᶜ := measureReal_union_le B Bᶜ
      have h2 : P.real Bᶜ ≤ P.real {ω | 0 < se_n n ω} := measureReal_mono hsub
      linarith
    · exact Eventually.of_forall fun _ => measureReal_le_one
  obtain ⟨h1, h2⟩ := result_14_6_interval_asymptotically_normal_t
    (fun _ => P) P_lim hX_bar_aem hse_aem hquot hZ_law hse_pos hα0 hα1
  set z := StatLean.HypothesisTesting.stdNormalQuantile (1 - α / 2)
  have h1' : Tendsto (fun n => P.real {ω | |X_bar_n n ω - μ| ≤ z * s_n n ω / Real.sqrt n})
      atTop (𝓝 (1 - α)) := by
    refine h1.congr fun n => ?_
    congr 1; ext ω; simp [se_n, mul_div_assoc]
  have h2' : Tendsto (fun n => coverage P
      (fun ω => Icc (X_bar_n n ω - z * s_n n ω / Real.sqrt n) (X_bar_n n ω + z * s_n n ω / Real.sqrt n))
      μ) atTop (𝓝 (1 - α)) := by
    refine h2.congr fun n => ?_
    unfold coverage; congr 1; ext ω; simp [se_n, mul_div_assoc]
  exact ⟨h1', h2'.liminf_eq⟩

/-- PSE Result (14.7 exact interval for a normal variance).
Under i.i.d. `N(μ, σ²)` sampling (`v = σ² > 0`, `n ≥ 2`), let `q_p` be the `p`-quantile of
`chiSquared (n - 1)` (`α ∈ (0, 1)`). Then `0 < q_{α/2} < q_{1-α/2}` and
`P.real {ω | (n - 1) s² / q_{1-α/2} ≤ σ² ≤ (n - 1) s² / q_{α/2}} = 1 - α`. -/
theorem result_14_7_exact_interval_normal_variance {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → ℝ}
    {μ : ℝ} {v : ℝ≥0} (hv : 0 < v)
    (hind : iIndepFun X P) (hX : ∀ i : Fin n, HasLaw (X i) (gaussianReal μ v) P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let q := StatLean.HypothesisTesting.quantile
      (⇑(ProbabilityTheory.cdf (Hansen_PSE.Common.chiSquared (n - 1))))
    0 < q (α / 2) ∧
      q (α / 2) < q (1 - α / 2) ∧
      P.real {ω | ((n : ℝ) - 1) * Hansen_PSE.Ch06.sampleVar X ω / q (1 - α / 2) ≤ (v : ℝ) ∧
          (v : ℝ) ≤ ((n : ℝ) - 1) * Hansen_PSE.Ch06.sampleVar X ω / q (α / 2)} = 1 - α ∧
      coverage P (fun ω => Icc
        (((n : ℝ) - 1) * Hansen_PSE.Ch06.sampleVar X ω / q (1 - α / 2))
        (((n : ℝ) - 1) * Hansen_PSE.Ch06.sampleVar X ω / q (α / 2))) (v : ℝ) = 1 - α := by
  dsimp only
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hk_pos : 0 < n - 1 := by omega
  have : NeZero (n - 1) := ⟨hk_pos.ne'⟩
  have hr_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hk_pos
  set ν : Measure ℝ := Hansen_PSE.Common.chiSquared (n - 1)
  set F : ℝ → ℝ := ⇑(ProbabilityTheory.cdf ν)
  set q : ℝ → ℝ := StatLean.HypothesisTesting.quantile F
  have hcont : Continuous (ProbabilityTheory.cdf ν) :=
    Hansen_PSE.Common.continuous_cdf_chiSqReal hr_pos
  have hFcdf : StatLean.HypothesisTesting.IsCDF F := by
    have heq : F = fun x => (ν (Iic x)).toReal := by
      funext x
      change ProbabilityTheory.cdf ν x = _
      rw [ProbabilityTheory.cdf_eq_real, measureReal_def]
    rw [heq]
    exact StatLean.HypothesisTesting.isCDF_toReal_measure_Iic ν
  have hFq_lo : F (q (α / 2)) = α / 2 :=
    StatLean.HypothesisTesting.cdf_quantile_eq hFcdf hcont (by linarith) (by linarith)
  have hFq_hi : F (q (1 - α / 2)) = 1 - α / 2 :=
    StatLean.HypothesisTesting.cdf_quantile_eq hFcdf hcont (by linarith) (by linarith)
  have hF0 : F 0 = 0 := by
    change ProbabilityTheory.cdf ν 0 = 0
    have hν0 : ν (Iic 0) = 0 := Hansen_PSE.Common.chiSqReal_Iic_zero hr_pos
    rw [ProbabilityTheory.cdf_eq_real, measureReal_def, hν0, ENNReal.toReal_zero]
  have hmono : Monotone F := ProbabilityTheory.monotone_cdf ν
  have hq_lo_pos : 0 < q (α / 2) := by
    by_contra hle
    have hFle : F (q (α / 2)) ≤ F 0 := hmono (not_lt.mp hle)
    linarith
  have hq_lt : q (α / 2) < q (1 - α / 2) := by
    by_contra hle
    have hFle : F (q (1 - α / 2)) ≤ F (q (α / 2)) := hmono (not_lt.mp hle)
    linarith
  have hq_hi_pos : 0 < q (1 - α / 2) := lt_trans hq_lo_pos hq_lt
  have hv_real : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  let X' : Fin n → Ω → ℝ := fun i => (hX i).aemeasurable.mk (X i)
  have hm' : ∀ i : Fin n, Measurable (X' i) := fun i => (hX i).aemeasurable.measurable_mk
  have hae_i : ∀ i : Fin n, X i =ᵐ[P] X' i := fun i => (hX i).aemeasurable.ae_eq_mk
  have hae_all : ∀ᵐ ω ∂P, ∀ i : Fin n, X i ω = X' i ω := ae_all_iff.mpr hae_i
  have hind' : iIndepFun X' P := hind.congr hae_i
  have hX' : ∀ i : Fin n, HasLaw (X' i) (gaussianReal μ v) P :=
    fun i => (hX i).congr (hae_i i).symm
  have hQ_law : P.map (fun ω => ((n : ℝ) - 1) * Hansen_PSE.Ch06.sampleVar X' ω / (v : ℝ)) = ν :=
    (Hansen_PSE.Ch06.theorem_6_12 P hn hm' hv hind' hX').2.1
  let Q : Ω → ℝ := fun ω => ((n : ℝ) - 1) * Hansen_PSE.Ch06.sampleVar X' ω / (v : ℝ)
  have hQ_meas : Measurable Q :=
    ((Hansen_PSE.Ch06.measurable_sampleVar hm').const_mul ((n : ℝ) - 1)).div_const (v : ℝ)
  have hae_ev :
      ({ω | ((n : ℝ) - 1) * Hansen_PSE.Ch06.sampleVar X ω / q (1 - α / 2) ≤ (v : ℝ) ∧
          (v : ℝ) ≤ ((n : ℝ) - 1) * Hansen_PSE.Ch06.sampleVar X ω / q (α / 2)} : Set Ω) =ᵐ[P]
        Q ⁻¹' Icc (q (α / 2)) (q (1 - α / 2)) := by
    filter_upwards [hae_all] with ω hω
    have hvar_eq : Hansen_PSE.Ch06.sampleVar X ω = Hansen_PSE.Ch06.sampleVar X' ω := by
      have hmean_eq : Hansen_PSE.Ch06.sampleMean X ω = Hansen_PSE.Ch06.sampleMean X' ω := by
        simp [Hansen_PSE.Ch06.sampleMean, hω]
      simp [Hansen_PSE.Ch06.sampleVar, hmean_eq, hω]
    apply propext
    simp only [mem_preimage, mem_Icc, Q, hvar_eq]
    rw [div_le_iff₀ hq_hi_pos, le_div_iff₀ hq_lo_pos, le_div_iff₀ hv_real, div_le_iff₀ hv_real]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hIcc_prob : ν.real (Icc (q (α / 2)) (q (1 - α / 2))) = 1 - α := by
    have hsub : Icc (q (α / 2)) (q (1 - α / 2)) ⊆ Ioc (q (α / 2)) (q (1 - α / 2)) ∪ {q (α / 2)} :=
      fun x hx => by
        rcases eq_or_lt_of_le hx.1 with rfl | hlt
        · exact Or.inr rfl
        · exact Or.inl ⟨hlt, hx.2⟩
    have heq_m : ν (Icc (q (α / 2)) (q (1 - α / 2))) = ν (Ioc (q (α / 2)) (q (1 - α / 2))) := by
      refine le_antisymm ?_ (measure_mono Ioc_subset_Icc_self)
      calc ν (Icc (q (α / 2)) (q (1 - α / 2)))
          ≤ ν (Ioc (q (α / 2)) (q (1 - α / 2)) ∪ {q (α / 2)}) := measure_mono hsub
        _ ≤ ν (Ioc (q (α / 2)) (q (1 - α / 2))) + ν {q (α / 2)} := measure_union_le _ _
        _ = ν (Ioc (q (α / 2)) (q (1 - α / 2))) := by simp
    have hdisj : ν (Iic (q (1 - α / 2))) =
        ν (Iic (q (α / 2))) + ν (Ioc (q (α / 2)) (q (1 - α / 2))) := by
      rw [← measure_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc,
        Iic_union_Ioc_eq_Iic hq_lt.le]
    have hreal_add : F (q (1 - α / 2)) =
        F (q (α / 2)) + ν.real (Ioc (q (α / 2)) (q (1 - α / 2))) := by
      change ProbabilityTheory.cdf ν (q (1 - α / 2)) =
        ProbabilityTheory.cdf ν (q (α / 2)) + _
      rw [ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real,
        measureReal_def, measureReal_def, measureReal_def, hdisj,
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    have hIoc_prob : ν.real (Ioc (q (α / 2)) (q (1 - α / 2))) = 1 - α := by linarith
    simpa [measureReal_def, heq_m] using hIoc_prob
  have hmain :
      P.real {ω | ((n : ℝ) - 1) * Hansen_PSE.Ch06.sampleVar X ω / q (1 - α / 2) ≤ (v : ℝ) ∧
          (v : ℝ) ≤ ((n : ℝ) - 1) * Hansen_PSE.Ch06.sampleVar X ω / q (α / 2)} = 1 - α := by
    rw [measureReal_congr hae_ev, ← map_measureReal_apply hQ_meas measurableSet_Icc,
      hQ_law, hIcc_prob]
  exact ⟨hq_lo_pos, hq_lt, hmain, hmain⟩

end Hansen_PSE.Ch14
