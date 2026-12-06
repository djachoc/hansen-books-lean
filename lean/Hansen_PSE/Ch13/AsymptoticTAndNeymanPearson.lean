import Hansen_PSE.Ch13.SizePowerAndExactT
import Hansen_PSE.Common.TendstoInMeasure
import StatLean.HypothesisTesting.NeymanPearson.Lemma
import StatLean.AsymptoticStatistics.ForMathlib.PiWithDensity
import StatLean.AsymptoticStatistics.ForMathlib.IIdJointLaw
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.StrongLaw
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
PSE Chapter 13: Hypothesis Testing, Asymptotic t-Tests and Neyman-Pearson Theory.

Formalizes four Chapter 13 results:
* `theorem_13_4`: Theorem 13.4 (asymptotic size `α` for asymptotically standard-normal test
  statistics under upper, lower, and two-sided normal critical values).
* `theorem_13_3` (+ `theorem_13_3_pi`, `tendstoInDistribution_div_of_tendstoInMeasure_one`):
  Theorem 13.3 (asymptotic size `α` of the one-sample t-test under i.i.d. finite positive variance).
* `theorem_13_5` (+ `rnDensity`, `hasDensity_rnDensity`): Theorem 13.5 (Neyman-Pearson Lemma for
  arbitrary probability measures via Radon-Nikodym densities wrt `P₀ + P₁`).
* `result_13_11_most_powerful_normal_mean_test`: Result (13.11 most powerful normal mean test).
-/

set_option autoImplicit false

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Topology

namespace Hansen_PSE.Ch13

private lemma stdNormal_tail_upper {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (gaussianReal 0 1).real (Ioi (StatLean.HypothesisTesting.stdNormalQuantile (1 - α))) = α := by
  rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic,
    measureReal_def, ← StatLean.HypothesisTesting.normalCDF, ← StatLean.HypothesisTesting.stdNormalCDF]
  change 1 - StatLean.HypothesisTesting.stdNormalCDF
      (StatLean.HypothesisTesting.cdfPseudoInverse StatLean.HypothesisTesting.stdNormalCDF (1 - α)) = α
  linarith [StatLean.HypothesisTesting.cdf_quantile_eq
    StatLean.HypothesisTesting.isCDF_stdNormalCDF
    StatLean.HypothesisTesting.continuous_stdNormalCDF
    (p := 1 - α) (by linarith) (by linarith)]

private lemma stdNormal_tail_lower {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (gaussianReal 0 1).real (Iio (StatLean.HypothesisTesting.stdNormalQuantile α)) = α := by
  have : NullSingletonClass (gaussianReal 0 1) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
  have heq : (gaussianReal 0 1).real (Iio (StatLean.HypothesisTesting.stdNormalQuantile α)) =
      StatLean.HypothesisTesting.stdNormalCDF (StatLean.HypothesisTesting.stdNormalQuantile α) := by
    rw [StatLean.HypothesisTesting.stdNormalCDF, StatLean.HypothesisTesting.normalCDF,
      measureReal_def, measure_congr Iio_ae_eq_Iic]
  rw [heq]
  exact StatLean.HypothesisTesting.cdf_quantile_eq
    StatLean.HypothesisTesting.isCDF_stdNormalCDF
    StatLean.HypothesisTesting.continuous_stdNormalCDF hα0 hα1

private lemma stdNormal_tail_twoSided {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (gaussianReal 0 1).real
      {x : ℝ | StatLean.HypothesisTesting.stdNormalQuantile (1 - α / 2) < |x|} = α := by
  set c : ℝ := StatLean.HypothesisTesting.stdNormalQuantile (1 - α / 2)
  have hFc : StatLean.HypothesisTesting.stdNormalCDF c = 1 - α / 2 :=
    StatLean.HypothesisTesting.cdf_quantile_eq
      StatLean.HypothesisTesting.isCDF_stdNormalCDF
      StatLean.HypothesisTesting.continuous_stdNormalCDF (by linarith) (by linarith)
  have hF0 : StatLean.HypothesisTesting.stdNormalCDF 0 = 1 / 2 := by
    have hsym : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
      simpa using ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := 1)
    have : NullSingletonClass (gaussianReal 0 1) :=
      ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
    have hIio : (gaussianReal 0 1) (Iio 0) = (gaussianReal 0 1) (Ioi 0) := by
      conv_lhs => rw [← hsym]
      rw [Measure.map_apply measurable_neg measurableSet_Iio]
      congr 1; ext x; simp
    have hIic : (gaussianReal 0 1) (Iic 0) = (gaussianReal 0 1) (Iio 0) :=
      measure_congr Iio_ae_eq_Iic.symm
    have hsum : (gaussianReal 0 1).real (Iic 0) + (gaussianReal 0 1).real (Ioi 0) = 1 := by
      rw [← measureReal_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi, Iic_union_Ioi,
        probReal_univ]
    have heq_r : (gaussianReal 0 1).real (Iic 0) = (gaussianReal 0 1).real (Ioi 0) := by
      simp [measureReal_def, hIic, hIio]
    rw [StatLean.HypothesisTesting.stdNormalCDF, StatLean.HypothesisTesting.normalCDF,
      ← measureReal_def]
    linarith
  have hc0 : 0 ≤ c := by
    by_contra hlt
    have hlt' : c < 0 := not_le.mp hlt
    have hFc_lt : StatLean.HypothesisTesting.stdNormalCDF c <
        StatLean.HypothesisTesting.stdNormalCDF 0 :=
      StatLean.HypothesisTesting.strictMono_normalCDF 0 one_ne_zero hlt'
    linarith
  have hset : {x : ℝ | c < |x|} = Iio (-c) ∪ Ioi c := by
    ext x
    simp only [Set.mem_ofPred_eq, lt_abs, mem_union, mem_Iio, mem_Ioi]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl (by linarith)
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl h
  have hdisj : Disjoint (Iio (-c)) (Ioi c) :=
    disjoint_left.mpr fun x hx1 hx2 => by linarith [mem_Iio.mp hx1, mem_Ioi.mp hx2]
  have hsym_c : (gaussianReal 0 1).real (Iio (-c)) = (gaussianReal 0 1).real (Ioi c) := by
    have hsym : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
      simpa using ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := 1)
    have hm : (gaussianReal 0 1) (Iio (-c)) = (gaussianReal 0 1) (Ioi c) := by
      conv_lhs => rw [← hsym]
      rw [Measure.map_apply measurable_neg measurableSet_Iio]
      congr 1; ext x; simp
    simp [measureReal_def, hm]
  have hupper : (gaussianReal 0 1).real (Ioi c) = α / 2 :=
    stdNormal_tail_upper (by linarith) (by linarith)
  rw [hset, measureReal_union hdisj measurableSet_Ioi, hsym_c, hupper]
  ring

private lemma tendsto_probReal_of_tendstoInDistribution_null_frontier
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    {T : ∀ n, Ω n → ℝ} {Z : Ω' → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hT : TendstoInDistribution T atTop Z P P')
    (hZ : HasLaw Z ν P') {E : Set ℝ} (hEm : MeasurableSet E)
    (hbdry : ν (frontier E) = 0) :
    Tendsto (fun n => (P n).real (T n ⁻¹' E)) atTop (𝓝 (ν.real E)) := by
  have hprob_Z : IsProbabilityMeasure (P'.map Z) := by
    rw [hZ.map_eq]; infer_instance
  have hbdry_map : ((⟨P'.map Z, hprob_Z⟩ : ProbabilityMeasure ℝ) : Measure ℝ) (frontier E) = 0 := by
    change (P'.map Z) (frontier E) = 0
    rwa [hZ.map_eq]
  have hpm := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hT.tendsto hbdry_map
  change Tendsto (fun i => ((P i).map (T i)) E) atTop (𝓝 ((P'.map Z) E)) at hpm
  rw [hZ.map_eq] at hpm
  have hreal := (ENNReal.tendsto_toReal (measure_ne_top ν E)).comp hpm
  rw [← measureReal_def] at hreal
  refine hreal.congr fun n => ?_
  change (((P n).map (T n)) E).toReal = (P n).real (T n ⁻¹' E)
  rw [Measure.map_apply_of_aemeasurable (hT.forall_aemeasurable n) hEm, measureReal_def]

/-- PSE Theorem 13.4.
If a sequence of test statistics `T n : Ω n → ℝ` under `P n` converges in distribution to a
standard normal random variable `Z` (`HasLaw Z (gaussianReal 0 1) P'`), then for every `α ∈ (0, 1)`
the upper-tailed (`T n > z_{1-α}`), lower-tailed (`T n < z_α`), and two-sided (`|T n| > z_{1-α/2}`)
rejection probabilities all converge to `α`. -/
theorem theorem_13_4
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    {T : ∀ n, Ω n → ℝ} {Z : Ω' → ℝ}
    (hT : TendstoInDistribution T atTop Z P P')
    (hZ : HasLaw Z (gaussianReal 0 1) P')
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n => (P n).real {ω | StatLean.HypothesisTesting.stdNormalQuantile (1 - α) < T n ω})
        atTop (𝓝 α) ∧
      Tendsto (fun n => (P n).real {ω | T n ω < StatLean.HypothesisTesting.stdNormalQuantile α})
        atTop (𝓝 α) ∧
      Tendsto (fun n => (P n).real
          {ω | StatLean.HypothesisTesting.stdNormalQuantile (1 - α / 2) < |T n ω|})
        atTop (𝓝 α) := by
  have : NullSingletonClass (gaussianReal 0 1) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
  refine ⟨?_, ?_, ?_⟩
  · set c := StatLean.HypothesisTesting.stdNormalQuantile (1 - α)
    have hbdry : (gaussianReal 0 1) (frontier (Ioi c)) = 0 := by
      rw [frontier_Ioi]; exact measure_singleton c
    have h := tendsto_probReal_of_tendstoInDistribution_null_frontier P P' hT hZ
      measurableSet_Ioi hbdry
    rwa [stdNormal_tail_upper hα0 hα1] at h
  · set c := StatLean.HypothesisTesting.stdNormalQuantile α
    have hbdry : (gaussianReal 0 1) (frontier (Iio c)) = 0 := by
      rw [frontier_Iio]; exact measure_singleton c
    have h := tendsto_probReal_of_tendstoInDistribution_null_frontier P P' hT hZ
      measurableSet_Iio hbdry
    rwa [stdNormal_tail_lower hα0 hα1] at h
  · set c := StatLean.HypothesisTesting.stdNormalQuantile (1 - α / 2)
    let E : Set ℝ := {x : ℝ | c < |x|}
    have hE_open : IsOpen E := isOpen_lt continuous_const continuous_abs
    have hE_meas : MeasurableSet E := hE_open.measurableSet
    have hbdry : (gaussianReal 0 1) (frontier E) = 0 := by
      have hsub : frontier E ⊆ {c} ∪ {-c} := by
        intro x hx
        rw [frontier, Set.mem_sdiff, hE_open.interior_eq] at hx
        have hcl : c ≤ |x| :=
          (isClosed_le continuous_const continuous_abs).closure_subset_iff.mpr
            (fun y hy => le_of_lt hy) hx.1
        have heq : |x| = c := le_antisymm (not_lt.mp hx.2) hcl
        rcases abs_cases x with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inl (mem_singleton_iff.mpr (by linarith))
        · exact Or.inr (mem_singleton_iff.mpr (by linarith))
      refine measure_mono_null hsub (le_antisymm ?_ zero_le)
      calc (gaussianReal 0 1) ({c} ∪ {-c})
          ≤ (gaussianReal 0 1) {c} + (gaussianReal 0 1) {-c} := measure_union_le _ _
        _ = 0 := by simp
    have h := tendsto_probReal_of_tendstoInDistribution_null_frontier P P' hT hZ hE_meas hbdry
    rwa [stdNormal_tail_twoSided hα0 hα1] at h

/-- PSE Theorem 13.4.
Asymptotic size in the sense of `asymptoticSize` (PSE Definition 13.9): if measurable statistics
`T n` converge in distribution to a standard normal `Z`, the upper-tailed, lower-tailed and
two-sided normal-quantile tests all have `asymptoticSize` equal to `α`. -/
theorem theorem_13_4_asymptoticSize
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    {T : ∀ n, Ω n → ℝ} {Z : Ω' → ℝ}
    (hTm : ∀ n, Measurable (T n))
    (hT : TendstoInDistribution T atTop Z P P')
    (hZ : HasLaw Z (gaussianReal 0 1) P')
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    asymptoticSize P (fun n => Set.indicator
        {ω | StatLean.HypothesisTesting.stdNormalQuantile (1 - α) < T n ω} 1) = α ∧
      asymptoticSize P (fun n => Set.indicator
        {ω | T n ω < StatLean.HypothesisTesting.stdNormalQuantile α} 1) = α ∧
      asymptoticSize P (fun n => Set.indicator
        {ω | StatLean.HypothesisTesting.stdNormalQuantile (1 - α / 2) < |T n ω|} 1) = α := by
  obtain ⟨h1, h2, h3⟩ := theorem_13_4 P P' hT hZ hα0 hα1
  have hpow : ∀ (R : ∀ n, Set (Ω n)), (∀ n, MeasurableSet (R n)) →
      Tendsto (fun n => (P n).real (R n)) atTop (𝓝 α) →
      asymptoticSize P (fun n => Set.indicator (R n) 1) = α := by
    intro R hR hlim
    have heq : (fun n => StatLean.HypothesisTesting.powerAgainst (P n) (Set.indicator (R n) 1)) =
        fun n => (P n).real (R n) := by
      funext n
      exact integral_indicator_one (hR n)
    show Filter.limsup
      (fun n => StatLean.HypothesisTesting.powerAgainst (P n) (Set.indicator (R n) 1)) atTop = α
    rw [heq]
    exact hlim.limsup_eq
  exact ⟨hpow _ (fun n => measurableSet_lt measurable_const (hTm n)) h1,
    hpow _ (fun n => measurableSet_lt (hTm n) measurable_const) h2,
    hpow _ (fun n => measurableSet_lt measurable_const (hTm n).abs) h3⟩

/-- PSE Theorem 13.3.
Slutsky quotient lemma: if `U n` converges in distribution to `Z` under `P` and `V n` converges in
measure to `1`, then `U n / V n` converges in distribution to `Z` (proved via continuous truncation
`p.1 / max p.2 (1 / 2)` plus asymptotic equivalence on `{|V n - 1| < 1 / 2}`). -/
theorem tendstoInDistribution_div_of_tendstoInMeasure_one
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {U V : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (hU : TendstoInDistribution U atTop Z (fun _ => P) P')
    (hV : TendstoInMeasure P V atTop (fun _ => (1 : ℝ)))
    (hV_meas : ∀ n, AEMeasurable (V n) P) :
    TendstoInDistribution (fun n ω => U n ω / V n ω) atTop Z (fun _ => P) P' := by
  let g : ℝ × ℝ → ℝ := fun p => p.1 / max p.2 (1 / 2)
  have hg_cont : Continuous g :=
    continuous_fst.div (continuous_snd.max continuous_const) fun p =>
      (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_right p.2 (1 / 2))).ne'
  have hg_lim : TendstoInDistribution (fun n ω => g (U n ω, V n ω)) atTop
      (fun ω' => g (Z ω', 1)) (fun _ => P) P' :=
    hU.continuous_comp_prodMk_of_tendstoInMeasure_const hg_cont hV hV_meas
  have hgZ : (fun ω' => g (Z ω', 1)) = Z := by
    funext ω'
    dsimp [g]
    rw [max_eq_left (by norm_num : (1 / 2 : ℝ) ≤ 1), div_one]
  rw [hgZ] at hg_lim
  refine tendstoInDistribution_of_tendstoInMeasure_sub
    (X := fun n ω => g (U n ω, V n ω))
    (Y := fun n ω => U n ω / V n ω)
    Z hg_lim ?_ (fun n => (hU.forall_aemeasurable n).div (hV_meas n))
  rw [tendstoInMeasure_iff_norm]
  intro ε _hε
  have hV_norm := (tendstoInMeasure_iff_norm.mp hV) (1 / 2) (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hV_norm
    (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
  simp only [Pi.zero_apply, Pi.sub_apply, sub_zero, Set.mem_ofPred_eq] at hω ⊢
  by_contra hlt
  have hV_gt : 1 / 2 < V n ω := by
    have habs : |V n ω - 1| < 1 / 2 := by simpa [Real.norm_eq_abs] using not_le.mp hlt
    linarith [(abs_lt.mp habs).1]
  have hmax : max (V n ω) (1 / 2) = V n ω := max_eq_left hV_gt.le
  dsimp [g] at hω
  rw [hmax, sub_self, abs_zero] at hω
  linarith

/-- PSE Theorem 13.3.
Asymptotic size `α` of the one-sample t-test under i.i.d. sampling with finite positive variance:
if `X : ℕ → Ω → ℝ` is i.i.d. with `MemLp (X 0) 2 P`, `0 < Var[X 0; P]`, and `E[X 0] = μ₀`, then
for every `α ∈ (0, 1)` the upper-tailed, lower-tailed, and two-sided normal-quantile t-tests have
limiting rejection probability `α`. -/
theorem theorem_13_3 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ i : ℕ, IdentDistrib (X i) (X 0) P P)
    (hL2 : MemLp (X 0) 2 P) (hvar : 0 < Var[X 0; P])
    {μ₀ : ℝ} (hmean : (∫ ω, X 0 ω ∂P) = μ₀)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let T := fun (n : ℕ) => tStat (fun i : Fin n => X i.val) μ₀
    Tendsto (fun n => P.real {ω | StatLean.HypothesisTesting.stdNormalQuantile (1 - α) < T n ω})
        atTop (𝓝 α) ∧
      Tendsto (fun n => P.real {ω | T n ω < StatLean.HypothesisTesting.stdNormalQuantile α})
        atTop (𝓝 α) ∧
      Tendsto (fun n => P.real
          {ω | StatLean.HypothesisTesting.stdNormalQuantile (1 - α / 2) < |T n ω|})
        atTop (𝓝 α) := by
  dsimp only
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
  rw [hmean] at hclt_raw
  have hclt : TendstoInDistribution
      (fun (n : ℕ) ω => ((Real.sqrt (n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * μ₀)) / σ)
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
  let Y : ℕ → Ω → ℝ := fun i ω => X i ω - μ₀
  let W : ℕ → Ω → ℝ := fun i ω => (X i ω - μ₀) ^ 2
  have hY_indep : iIndepFun Y P :=
    hindep.comp (fun _ x => x - μ₀) (fun _ => measurable_sub_const μ₀)
  have hW_indep : iIndepFun W P :=
    hindep.comp (fun _ x => (x - μ₀) ^ 2) (fun _ => (measurable_sub_const μ₀).pow_const 2)
  have hY_ident : ∀ i : ℕ, IdentDistrib (Y i) (Y 0) P P :=
    fun i => (hident i).comp (measurable_sub_const μ₀)
  have hW_ident : ∀ i : ℕ, IdentDistrib (W i) (W 0) P P :=
    fun i => (hident i).comp ((measurable_sub_const μ₀).pow_const 2)
  have hY_int : Integrable (Y 0) P := (hL2.integrable one_le_two).sub (integrable_const μ₀)
  have hW_int : Integrable (W 0) P := (hL2.sub (memLp_const μ₀)).integrable_sq
  have hY_mean : (∫ ω, Y 0 ω ∂P) = 0 := by
    dsimp [Y]
    rw [integral_sub (hL2.integrable one_le_two) (integrable_const μ₀), hmean]
    simp
  have hW_mean : (∫ ω, W 0 ω ∂P) = σ2 := by
    have hv : Var[X 0; P] = ∫ ω, (X 0 ω - ∫ ω', X 0 ω' ∂P) ^ 2 ∂P :=
      variance_eq_integral (hX_aem 0)
    rw [hmean] at hv
    exact hv.symm
  have hslln_Y := ProbabilityTheory.strong_law_ae_real Y hY_int
    (fun i j hij => hY_indep.indepFun hij) hY_ident
  have hslln_W := ProbabilityTheory.strong_law_ae_real W hW_int
    (fun i j hij => hW_indep.indepFun hij) hW_ident
  rw [hY_mean] at hslln_Y
  rw [hW_mean] at hslln_W
  let V : ℕ → Ω → ℝ := fun n ω =>
    if n = 0 then 1 else Hansen_PSE.Ch06.sampleStdDev (fun i : Fin n => X i.val) ω / σ
  have hV_aem : ∀ n : ℕ, AEMeasurable (V n) P := by
    intro n
    by_cases hn : n = 0
    · simp [V, hn, aemeasurable_const]
    · simp only [V, ite_eq_right hn]
      have hmean_aem : AEMeasurable (Hansen_PSE.Ch06.sampleMean (fun i : Fin n => X i.val)) P :=
        (Finset.aemeasurable_fun_sum Finset.univ fun i _ => hX_aem i.val).const_mul _
      have hvar_aem : AEMeasurable (Hansen_PSE.Ch06.sampleVar (fun i : Fin n => X i.val)) P :=
        (Finset.aemeasurable_fun_sum Finset.univ fun i _ =>
          ((hX_aem i.val).sub hmean_aem).pow_const 2).const_mul _
      exact hvar_aem.sqrt.div_const σ
  have hV_ae : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => V n ω) atTop (𝓝 1) := by
    filter_upwards [hslln_Y, hslln_W] with ω hYω hWω
    have hratio : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 1) := by
      have hev : (fun n : ℕ => (1 - (n : ℝ)⁻¹)⁻¹) =ᶠ[atTop]
          fun n : ℕ => (n : ℝ) / ((n : ℝ) - 1) := by
        filter_upwards [eventually_ge_atTop 2] with n hn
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
        have hid_var := Hansen_PSE.Ch06.pluginSampleVar_eq_sub hn_pos (fun i : Fin n => X i.val) μ₀ ω
        unfold Hansen_PSE.Ch06.pluginSampleVar Hansen_PSE.Ch06.knownMeanSampleVar at hid_var
        dsimp only at hid_var
        have hsumW : (∑ i : Fin n, (X i.val ω - μ₀) ^ 2) = ∑ i ∈ Finset.range n, W i ω :=
          Fin.sum_univ_eq_sum_range (fun k => (X k ω - μ₀) ^ 2) n
        have hsumY : Hansen_PSE.Ch06.sampleMean (fun i : Fin n => X i.val) ω - μ₀ =
            (∑ i ∈ Finset.range n, Y i ω) / (n : ℝ) := by
          unfold Hansen_PSE.Ch06.sampleMean
          rw [Fin.sum_univ_eq_sum_range (fun k => X k ω) n]
          have hsub : (∑ x ∈ Finset.range n, Y x ω) =
              (∑ x ∈ Finset.range n, X x ω) - (n : ℝ) * μ₀ := by
            simp [Y, Finset.sum_sub_distrib]
          rw [hsub]
          field_simp [hn0]
        unfold Hansen_PSE.Ch06.sampleVar
        have h1 : (∑ i : Fin n,
            (X i.val ω - Hansen_PSE.Ch06.sampleMean (fun j : Fin n => X j.val) ω) ^ 2) =
            (∑ i : Fin n, (X i.val ω - μ₀) ^ 2) -
              (n : ℝ) * (Hansen_PSE.Ch06.sampleMean (fun j : Fin n => X j.val) ω - μ₀) ^ 2 := by
          have hm := congrArg ((n : ℝ) * ·) hid_var
          field_simp [hn0] at hm
          linarith
        rw [h1, hsumW, hsumY]
        field_simp [hn0, hn1]
      refine Tendsto.congr' hev ?_
      have hlim1 : Tendsto (fun n : ℕ => ((n : ℝ) / ((n : ℝ) - 1)) *
          ((∑ i ∈ Finset.range n, W i ω) / (n : ℝ) -
            ((∑ i ∈ Finset.range n, Y i ω) / (n : ℝ)) ^ 2))
          atTop (𝓝 (1 * (σ2 - 0 ^ 2))) := by
        refine hratio.mul ?_
        have hW' : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, W i ω) / (n : ℝ)) atTop (𝓝 σ2) := by
          simpa [div_eq_inv_mul] using hWω
        have hY' : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, Y i ω) / (n : ℝ)) atTop (𝓝 0) := by
          simpa [div_eq_inv_mul] using hYω
        exact hW'.sub (hY'.pow 2)
      simpa using hlim1
    have hstd : Tendsto (fun n : ℕ =>
        Hansen_PSE.Ch06.sampleStdDev (fun i : Fin n => X i.val) ω / σ) atTop (𝓝 1) := by
      have h1 := (Real.continuous_sqrt.tendsto σ2).comp hs2
      have h2 := h1.div_const σ
      rwa [show Real.sqrt σ2 / σ = 1 from div_self hσ_ne] at h2
    refine hstd.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp [V, Nat.pos_iff_ne_zero.mp hn]
  have hV_inm : TendstoInMeasure P V atTop (fun _ => (1 : ℝ)) :=
    tendstoInMeasure_of_tendsto_ae (fun n => (hV_aem n).aestronglyMeasurable) hV_ae
  have hquot := tendstoInDistribution_div_of_tendstoInMeasure_one hclt hV_inm hV_aem
  have hquot_eq : (fun (n : ℕ) ω =>
      (((Real.sqrt (n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * μ₀)) / σ) / V n ω) =
      fun n ω => tStat (fun i : Fin n => X i.val) μ₀ ω := by
    funext n ω
    by_cases hn : n = 0
    · subst hn
      simp [V, tStat, Hansen_PSE.Ch06.sampleMean, Hansen_PSE.Ch06.sampleStdDev,
        Hansen_PSE.Ch06.sampleVar]
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
      have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      have hsn_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_rpos).ne'
      have hsq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt hn_rpos.le
      simp only [V, ite_eq_right hn, tStat]
      have hnum : (Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * μ₀) =
          Real.sqrt n * (Hansen_PSE.Ch06.sampleMean (fun i : Fin n => X i.val) ω - μ₀) := by
        unfold Hansen_PSE.Ch06.sampleMean
        rw [Fin.sum_univ_eq_sum_range (fun k => X k ω) n]
        field_simp [hn_rpos.ne', hsn_ne]
        rw [hsq]
      rw [hnum, div_div_div_cancel_right₀ hσ_ne]
  rw [hquot_eq] at hquot
  exact theorem_13_4 (fun _ => P) P_lim hquot hZ_law hα0 hα1

/-- PSE Theorem 13.3.
Coordinate product-measure formulation of Theorem 13.3: for any probability law `F` on `ℝ` with
`MemLp id 2 F`, `0 < Var[id; F]`, and `∫ x, x ∂F = μ₀`, the sample t-tests under
`Measure.pi (fun _ : Fin n => F)` have asymptotic rejection probability `α`. -/
theorem theorem_13_3_pi (F : Measure ℝ) [IsProbabilityMeasure F]
    (hL2 : MemLp id 2 F) (hvar : 0 < Var[id; F]) {μ₀ : ℝ} (hmean : (∫ x : ℝ, x ∂F) = μ₀)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => F).real
        {x | StatLean.HypothesisTesting.stdNormalQuantile (1 - α) < sampleTStat n μ₀ x})
        atTop (𝓝 α) ∧
      Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => F).real
        {x | sampleTStat n μ₀ x < StatLean.HypothesisTesting.stdNormalQuantile α})
        atTop (𝓝 α) ∧
      Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => F).real
        {x | StatLean.HypothesisTesting.stdNormalQuantile (1 - α / 2) < |sampleTStat n μ₀ x|})
        atTop (𝓝 α) := by
  let P_inf : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => F)
  let X : ℕ → (ℕ → ℝ) → ℝ := fun k ω => ω k
  have hmp : ∀ k : ℕ, MeasurePreserving (X k) P_inf F :=
    fun k => measurePreserving_eval_infinitePi (fun _ : ℕ => F) k
  have hX_law : ∀ k : ℕ, HasLaw (X k) F P_inf :=
    fun k => ⟨(measurable_pi_apply k).aemeasurable, (hmp k).map_eq⟩
  have hindep : iIndepFun X P_inf := by
    have h := ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ => F)
      (X := fun _ (x : ℝ) => x) (fun _ => measurable_id)
    exact h
  have hident : ∀ k : ℕ, IdentDistrib (X k) (X 0) P_inf P_inf := fun k =>
    ⟨(measurable_pi_apply k).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      (hX_law k).map_eq.trans (hX_law 0).map_eq.symm⟩
  have hX0_id : IdentDistrib id (X 0) F P_inf :=
    ⟨aemeasurable_id, (measurable_pi_apply 0).aemeasurable,
      Measure.map_id.trans (hX_law 0).map_eq.symm⟩
  have hX0_L2 : MemLp (X 0) 2 P_inf := hX0_id.memLp_snd hL2
  have hX0_var : 0 < Var[X 0; P_inf] := hX0_id.variance_eq ▸ hvar
  have hX0_mean : (∫ ω, X 0 ω ∂P_inf) = μ₀ :=
    hX0_id.symm.integral_eq.trans hmean
  obtain ⟨h1, h2, h3⟩ := theorem_13_3 P_inf hindep hident hX0_L2 hX0_var hX0_mean hα0 hα1
  have hproj_eq : ∀ (n : ℕ) (S : Set ℝ), MeasurableSet S →
      P_inf.real {ω | tStat (fun i : Fin n => X i.val) μ₀ ω ∈ S} =
        (Measure.pi fun _ : Fin n => F).real (sampleTStat n μ₀ ⁻¹' S) := by
    intro n S hS
    have hT_meas : Measurable (sampleTStat n μ₀) :=
      (((Hansen_PSE.Ch06.measurable_sampleMean fun i => measurable_pi_apply i).sub_const μ₀).const_mul
        (Real.sqrt n)).div
        (Hansen_PSE.Ch06.measurable_sampleStdDev fun i => measurable_pi_apply i)
    exact (AsymptoticStatistics.pi_real_eq_infinitePi_real_of_truncate F n (hT_meas hS)).symm
  refine ⟨h1.congr fun n => hproj_eq n _ measurableSet_Ioi,
    h2.congr fun n => hproj_eq n _ measurableSet_Iio,
    h3.congr fun n => hproj_eq n _ (isOpen_lt continuous_const continuous_abs).measurableSet⟩

/-- PSE Theorem 13.3.
Asymptotic size in the sense of `asymptoticSize` (PSE Definition 13.9) for the one-sample t-tests
under `Measure.pi (fun _ : Fin n => F)` with `MemLp id 2 F`, `0 < Var[id; F]` and mean `μ₀`: the
upper-tailed, lower-tailed and two-sided normal-quantile tests all have `asymptoticSize = α`. -/
theorem theorem_13_3_pi_asymptoticSize (F : Measure ℝ) [IsProbabilityMeasure F]
    (hL2 : MemLp id 2 F) (hvar : 0 < Var[id; F]) {μ₀ : ℝ} (hmean : (∫ x : ℝ, x ∂F) = μ₀)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let P := fun n : ℕ => Measure.pi fun _ : Fin n => F
    asymptoticSize P (fun n => Set.indicator
        {x | StatLean.HypothesisTesting.stdNormalQuantile (1 - α) < sampleTStat n μ₀ x} 1) = α ∧
      asymptoticSize P (fun n => Set.indicator
        {x | sampleTStat n μ₀ x < StatLean.HypothesisTesting.stdNormalQuantile α} 1) = α ∧
      asymptoticSize P (fun n => Set.indicator
        {x | StatLean.HypothesisTesting.stdNormalQuantile (1 - α / 2) < |sampleTStat n μ₀ x|} 1)
        = α := by
  dsimp only
  obtain ⟨h1, h2, h3⟩ := theorem_13_3_pi F hL2 hvar hmean hα0 hα1
  have hT_meas : ∀ n : ℕ, Measurable (sampleTStat n μ₀) := fun n =>
    (((Hansen_PSE.Ch06.measurable_sampleMean fun i => measurable_pi_apply i).sub_const μ₀).const_mul
      (Real.sqrt n)).div
      (Hansen_PSE.Ch06.measurable_sampleStdDev fun i => measurable_pi_apply i)
  have hpow : ∀ (R : ∀ n : ℕ, Set (Fin n → ℝ)), (∀ n, MeasurableSet (R n)) →
      Tendsto (fun n => (Measure.pi fun _ : Fin n => F).real (R n)) atTop (𝓝 α) →
      asymptoticSize (fun n : ℕ => Measure.pi fun _ : Fin n => F)
        (fun n => Set.indicator (R n) 1) = α := by
    intro R hR hlim
    have heq : (fun n => StatLean.HypothesisTesting.powerAgainst
        (Measure.pi fun _ : Fin n => F) (Set.indicator (R n) 1)) =
        fun n => (Measure.pi fun _ : Fin n => F).real (R n) := by
      funext n
      exact integral_indicator_one (hR n)
    show Filter.limsup (fun n => StatLean.HypothesisTesting.powerAgainst
        (Measure.pi fun _ : Fin n => F) (Set.indicator (R n) 1)) atTop = α
    rw [heq]
    exact hlim.limsup_eq
  exact ⟨hpow _ (fun n => measurableSet_lt measurable_const (hT_meas n)) h1,
    hpow _ (fun n => measurableSet_lt (hT_meas n) measurable_const) h2,
    hpow _ (fun n => measurableSet_lt measurable_const (hT_meas n).abs) h3⟩

/-- PSE Theorem 13.5.
Real-valued Radon-Nikodym density `(P.rnDeriv μ x).toReal` of `P` with respect to a dominating
measure `μ`. -/
def rnDensity {𝓧 : Type*} [MeasurableSpace 𝓧] (P μ : Measure 𝓧) (x : 𝓧) : ℝ :=
  (P.rnDeriv μ x).toReal

/-- PSE Theorem 13.5.
Whenever `P ≪ μ` between `σ`-finite measures, `rnDensity P μ` satisfies
`StatLean.HypothesisTesting.HasDensity μ (rnDensity P μ) P`. -/
theorem hasDensity_rnDensity {𝓧 : Type*} [MeasurableSpace 𝓧]
    (P μ : Measure 𝓧) [SigmaFinite P] [SigmaFinite μ] (hac : P ≪ μ) :
    StatLean.HypothesisTesting.HasDensity μ (rnDensity P μ) P := by
  refine ⟨(P.measurable_rnDeriv μ).ennreal_toReal, fun _ => ENNReal.toReal_nonneg, ?_⟩
  have hcongr : μ.withDensity (fun x => ENNReal.ofReal (rnDensity P μ x)) =
      μ.withDensity (P.rnDeriv μ) := by
    refine withDensity_congr_ae ?_
    filter_upwards [P.rnDeriv_lt_top μ] with x hx
    exact ENNReal.ofReal_toReal hx.ne
  rw [hcongr, Measure.withDensity_rnDeriv_eq P μ hac]

/-- PSE Theorem 13.5.
Neyman-Pearson Lemma for arbitrary probability measures `P₀` and `P₁` on a measurable space `𝓧`:
taking `μ = P₀ + P₁` and `pᵢ = rnDensity Pᵢ μ`, for every `α ∈ [0, 1]` there exist threshold
`C : ℝ≥0∞` and randomization constant `γ ∈ [0, 1]` such that `npTest p₀ p₁ C γ` has exact size `α`
under `P₀` and is most powerful (`IsMostPowerful P₀ P₁ α`) among all level-`α` critical functions. -/
theorem theorem_13_5 {𝓧 : Type*} [MeasurableSpace 𝓧]
    (P₀ P₁ : Measure 𝓧) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    let μ := P₀ + P₁
    let p₀ := rnDensity P₀ μ
    let p₁ := rnDensity P₁ μ
    ∃ (C : ℝ≥0∞) (γ : ℝ), γ ∈ Icc (0 : ℝ) 1 ∧
      StatLean.HypothesisTesting.powerAgainst P₀ (StatLean.HypothesisTesting.npTest p₀ p₁ C γ) = α ∧
      StatLean.HypothesisTesting.IsMostPowerful P₀ P₁ α
        (StatLean.HypothesisTesting.npTest p₀ p₁ C γ) := by
  dsimp only
  set μ := P₀ + P₁
  have h₀ : StatLean.HypothesisTesting.HasDensity μ (rnDensity P₀ μ) P₀ :=
    hasDensity_rnDensity P₀ μ (Measure.AbsolutelyContinuous.rfl.add_right P₁)
  have h₁ : StatLean.HypothesisTesting.HasDensity μ (rnDensity P₁ μ) P₁ := by
    have hac₁ : P₁ ≪ P₁ + P₀ := Measure.AbsolutelyContinuous.rfl.add_right P₀
    rw [add_comm P₁ P₀] at hac₁
    exact hasDensity_rnDensity P₁ μ hac₁
  exact StatLean.HypothesisTesting.exists_mostPowerful μ P₀ P₁ h₀ h₁ hα

/-- PSE Theorem 13.5.
Necessity half of the Neyman-Pearson Lemma for arbitrary probability measures `P₀`, `P₁` with
`μ = P₀ + P₁` and `pᵢ = rnDensity Pᵢ μ`: every most powerful level-`α` critical function has
Neyman-Pearson shape `μ`-a.e. for some threshold `C`, and has exact size `α` unless some test of
size `< α` already has power `1`. -/
theorem theorem_13_5_necessity {𝓧 : Type*} [MeasurableSpace 𝓧]
    (P₀ P₁ : Measure 𝓧) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {α : ℝ} {φ : 𝓧 → ℝ} (hφ : StatLean.HypothesisTesting.IsMostPowerful P₀ P₁ α φ) :
    let μ := P₀ + P₁
    let p₀ := rnDensity P₀ μ
    let p₁ := rnDensity P₁ μ
    (∃ C : ℝ≥0∞, StatLean.HypothesisTesting.HasNPShape μ p₀ p₁ C φ) ∧
      ((¬ ∃ ψ, StatLean.HypothesisTesting.IsCriticalFn ψ ∧
          StatLean.HypothesisTesting.powerAgainst P₀ ψ < α ∧
          StatLean.HypothesisTesting.powerAgainst P₁ ψ = 1) →
        StatLean.HypothesisTesting.powerAgainst P₀ φ = α) := by
  dsimp only
  set μ := P₀ + P₁
  have h₀ : StatLean.HypothesisTesting.HasDensity μ (rnDensity P₀ μ) P₀ :=
    hasDensity_rnDensity P₀ μ (Measure.AbsolutelyContinuous.rfl.add_right P₁)
  have h₁ : StatLean.HypothesisTesting.HasDensity μ (rnDensity P₁ μ) P₁ := by
    have hac₁ : P₁ ≪ P₁ + P₀ := Measure.AbsolutelyContinuous.rfl.add_right P₀
    rw [add_comm P₁ P₀] at hac₁
    exact hasDensity_rnDensity P₁ μ hac₁
  exact StatLean.HypothesisTesting.npTest_necessity μ P₀ P₁ h₀ h₁ hφ

/-- PSE Result (13.11 most powerful normal mean test).
For `n ≥ 1`, known `σ > 0`, `θ₀ < θ₁`, and `α ∈ (0, 1)`, the one-sided z-test
`φ(x) = 1{√n(X̄_n - θ₀)/σ > z_{1-α}}` has exact size `α` under `P₀ = (N(θ₀, σ²))^n` and is most
powerful (`IsMostPowerful P₀ P₁ α φ`) against `P₁ = (N(θ₁, σ²))^n`. -/
theorem result_13_11_most_powerful_normal_mean_test
    {n : ℕ} (hn : 0 < n) {σ θ₀ θ₁ : ℝ} (hσ : 0 < σ) (hθ : θ₀ < θ₁)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    let P₀ : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => gaussianReal θ₀ v)
    let P₁ : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => gaussianReal θ₁ v)
    let Z_stat : (Fin n → ℝ) → ℝ := fun x =>
      Real.sqrt n * (Hansen_PSE.Ch06.sampleMean (fun i y => y i) x - θ₀) / σ
    let φ : (Fin n → ℝ) → ℝ :=
      Set.indicator {x : Fin n → ℝ | StatLean.HypothesisTesting.stdNormalQuantile (1 - α) < Z_stat x} 1
    StatLean.HypothesisTesting.powerAgainst P₀ φ = α ∧
      StatLean.HypothesisTesting.IsMostPowerful P₀ P₁ α φ := by
  dsimp only
  set v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv_coe : (v : ℝ) = σ ^ 2 := rfl
  have hv_ne : v ≠ 0 := by
    intro h0
    have : (v : ℝ) = 0 := by rw [h0]; rfl
    rw [hv_coe] at this
    nlinarith
  set P₀ : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => gaussianReal θ₀ v)
  set P₁ : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => gaussianReal θ₁ v)
  let μ : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => (volume : Measure ℝ))
  let pGaussian : ℝ → (Fin n → ℝ) → ℝ := fun θ x =>
    ∏ i : Fin n, ProbabilityTheory.gaussianPDFReal θ v (x i)
  have hp_hasDensity : ∀ θ : ℝ,
      StatLean.HypothesisTesting.HasDensity μ (pGaussian θ)
        (Measure.pi fun _ : Fin n => gaussianReal θ v) := by
    intro θ
    have hm : Measurable (pGaussian θ) :=
      Finset.measurable_prod Finset.univ fun i _ =>
        (ProbabilityTheory.measurable_gaussianPDFReal θ v).comp (measurable_pi_apply i)
    have hnn : ∀ x : Fin n → ℝ, 0 ≤ pGaussian θ x := fun x =>
      Finset.prod_nonneg fun i _ => ProbabilityTheory.gaussianPDFReal_nonneg θ v (x i)
    refine ⟨hm, hnn, ?_⟩
    have h1d : gaussianReal θ v = volume.withDensity (ProbabilityTheory.gaussianPDF θ v) :=
      ProbabilityTheory.gaussianReal_of_var_ne_zero θ hv_ne
    have : SigmaFinite (volume.withDensity (ProbabilityTheory.gaussianPDF θ v)) := by
      rw [← h1d]; infer_instance
    have hprod := MeasureTheory.pi_withDensity_prod
      (μ := fun _ : Fin n => (volume : Measure ℝ))
      (f := fun _ : Fin n => ProbabilityTheory.gaussianPDF θ v)
      (fun _ => ProbabilityTheory.measurable_gaussianPDF θ v)
    simp_rw [← h1d] at hprod
    rw [← hprod]
    refine withDensity_congr_ae (ae_of_all _ fun x => ?_)
    dsimp [pGaussian, ProbabilityTheory.gaussianPDF]
    rw [ENNReal.ofReal_prod_of_nonneg fun i _ => ProbabilityTheory.gaussianPDFReal_nonneg θ v (x i)]
  have h₀ := hp_hasDensity θ₀
  have h₁ := hp_hasDensity θ₁
  let Z_stat : (Fin n → ℝ) → ℝ := fun x =>
    Real.sqrt n * (Hansen_PSE.Ch06.sampleMean (fun i y => y i) x - θ₀) / σ
  have hZ_meas : Measurable Z_stat :=
    (((Hansen_PSE.Ch06.measurable_sampleMean fun i => measurable_pi_apply i).sub_const θ₀).const_mul
      (Real.sqrt n)).div_const σ
  set z_crit : ℝ := StatLean.HypothesisTesting.stdNormalQuantile (1 - α)
  let R : Set (Fin n → ℝ) := {x | z_crit < Z_stat x}
  have hR_meas : MeasurableSet R := measurableSet_lt measurable_const hZ_meas
  let φ : (Fin n → ℝ) → ℝ := Set.indicator R 1
  have hφ_crit : StatLean.HypothesisTesting.IsCriticalFn φ := by
    refine ⟨measurable_const.indicator hR_meas, fun x => ?_⟩
    by_cases hx : x ∈ R <;> simp [φ, hx]
  have hZ_law₀ : P₀.map Z_stat = gaussianReal 0 1 := by
    have hind₀ : iIndepFun (fun (i : Fin n) (x : Fin n → ℝ) => x i) P₀ :=
      ProbabilityTheory.iIndepFun_pi (fun _ => aemeasurable_id)
    have hX₀ : ∀ i : Fin n, HasLaw (fun x : Fin n → ℝ => x i) (gaussianReal θ₀ v) P₀ := fun i =>
      ⟨(measurable_pi_apply i).aemeasurable,
        (MeasureTheory.measurePreserving_eval (fun _ : Fin n => gaussianReal θ₀ v) i).map_eq⟩
    have hmean_law := Hansen_PSE.Ch06.theorem_6_11 P₀ hn hind₀ hX₀
    have hfun_eq : Z_stat =
        ((fun y : ℝ => (Real.sqrt n / σ) * y) ∘ (fun y : ℝ => y - θ₀) ∘
          Hansen_PSE.Ch06.sampleMean (fun i y => y i)) := by
      funext x; simp [Z_stat, Function.comp]; ring
    rw [hfun_eq, ← Measure.map_map (measurable_const_mul _)
      ((measurable_sub_const θ₀).comp (Hansen_PSE.Ch06.measurable_sampleMean fun i => measurable_pi_apply i)),
      ← Measure.map_map (measurable_sub_const θ₀)
        (Hansen_PSE.Ch06.measurable_sampleMean fun i => measurable_pi_apply i),
      hmean_law, ProbabilityTheory.gaussianReal_map_sub_const, sub_self,
      ProbabilityTheory.gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    simp only [NNReal.coe_mul, NNReal.coe_div, NNReal.coe_mk, NNReal.coe_natCast, NNReal.coe_one,
      hv_coe, div_pow, Real.sq_sqrt hn_rpos.le]
    field_simp [hn_rpos.ne', hσ.ne']
  have hsize : StatLean.HypothesisTesting.powerAgainst P₀ φ = α := by
    unfold StatLean.HypothesisTesting.powerAgainst
    rw [integral_indicator_one hR_meas]
    change P₀.real (Z_stat ⁻¹' Ioi z_crit) = α
    rw [← map_measureReal_apply hZ_meas measurableSet_Ioi, hZ_law₀]
    exact stdNormal_tail_upper hα0 hα1
  set a_slope : ℝ := (θ₁ - θ₀) * Real.sqrt n / σ
  have ha_pos : 0 < a_slope := by
    have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hθ_sub : 0 < θ₁ - θ₀ := sub_pos.mpr hθ
    positivity
  set b_const : ℝ := -((n : ℝ) * (θ₁ - θ₀) ^ 2) / (2 * σ ^ 2)
  set C_real : ℝ := Real.exp (a_slope * z_crit + b_const)
  have hC_pos : 0 < C_real := Real.exp_pos _
  have hratio_eq : ∀ x : Fin n → ℝ,
      pGaussian θ₁ x = Real.exp (a_slope * Z_stat x + b_const) * pGaussian θ₀ x := by
    intro x
    have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsn_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_rpos).ne'
    have hsq_n : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt hn_rpos.le
    have hterm : ∀ i : Fin n,
        ProbabilityTheory.gaussianPDFReal θ₁ v (x i) =
          Real.exp (((θ₁ - θ₀) * (x i - θ₀) - (θ₁ - θ₀) ^ 2 / 2) / σ ^ 2) *
            ProbabilityTheory.gaussianPDFReal θ₀ v (x i) := by
      intro i
      rw [ProbabilityTheory.gaussianPDFReal_def, ProbabilityTheory.gaussianPDFReal_def, hv_coe]
      set c_norm : ℝ := (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹
      change c_norm * Real.exp (-(x i - θ₁) ^ 2 / (2 * σ ^ 2)) =
        Real.exp (((θ₁ - θ₀) * (x i - θ₀) - (θ₁ - θ₀) ^ 2 / 2) / σ ^ 2) *
          (c_norm * Real.exp (-(x i - θ₀) ^ 2 / (2 * σ ^ 2)))
      rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
      congr 2
      field_simp [hσ.ne']
      ring
    dsimp [pGaussian]
    simp_rw [hterm, Finset.prod_mul_distrib, ← Real.exp_sum]
    congr 2
    have hsum_split :
        (∑ i : Fin n, ((θ₁ - θ₀) * (x i - θ₀) - (θ₁ - θ₀) ^ 2 / 2) / σ ^ 2) =
          ((θ₁ - θ₀) * (∑ i : Fin n, (x i - θ₀)) - (n : ℝ) * ((θ₁ - θ₀) ^ 2 / 2)) / σ ^ 2 := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmean_sum : ∑ i : Fin n, (x i - θ₀) =
        (n : ℝ) * (Hansen_PSE.Ch06.sampleMean (fun i y => y i) x - θ₀) := by
      unfold Hansen_PSE.Ch06.sampleMean
      dsimp only
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [hn_rpos.ne']
    rw [hsum_split, hmean_sum]
    dsimp [a_slope, Z_stat, b_const]
    field_simp [hσ.ne', hsn_ne]
    rw [hsq_n]
    ring
  have hp0_pos : ∀ x : Fin n → ℝ, 0 < pGaussian θ₀ x := fun x =>
    Finset.prod_pos fun i _ => ProbabilityTheory.gaussianPDFReal_pos θ₀ v (x i) hv_ne
  have hshape : StatLean.HypothesisTesting.HasNPShape μ (pGaussian θ₀) (pGaussian θ₁)
      (ENNReal.ofReal C_real) φ := by
    refine ⟨ae_of_all _ fun x hlt => ?_, ae_of_all _ fun x hlt => ?_⟩
    · rw [← ENNReal.ofReal_mul hC_pos.le,
        ENNReal.ofReal_lt_ofReal_iff (Finset.prod_pos fun i _ =>
          ProbabilityTheory.gaussianPDFReal_pos θ₁ v (x i) hv_ne)] at hlt
      change C_real * pGaussian θ₀ x < pGaussian θ₁ x at hlt
      rw [hratio_eq x, mul_lt_mul_iff_left₀ (hp0_pos x)] at hlt
      have hexp : a_slope * z_crit + b_const < a_slope * Z_stat x + b_const :=
        Real.exp_lt_exp.mp hlt
      have hz : z_crit < Z_stat x := lt_of_mul_lt_mul_left (by linarith) ha_pos.le
      exact Set.indicator_of_mem hz 1
    · rw [← ENNReal.ofReal_mul hC_pos.le,
        ENNReal.ofReal_lt_ofReal_iff (mul_pos hC_pos (hp0_pos x))] at hlt
      change pGaussian θ₁ x < C_real * pGaussian θ₀ x at hlt
      rw [hratio_eq x, mul_lt_mul_iff_left₀ (hp0_pos x)] at hlt
      have hexp : a_slope * Z_stat x + b_const < a_slope * z_crit + b_const :=
        Real.exp_lt_exp.mp hlt
      have hz : Z_stat x < z_crit := lt_of_mul_lt_mul_left (by linarith) ha_pos.le
      exact Set.indicator_of_notMem (not_lt_of_gt hz) 1
  exact ⟨hsize, StatLean.HypothesisTesting.isMostPowerful_of_npShape μ P₀ P₁ h₀ h₁ hφ_crit hsize hshape⟩

end Hansen_PSE.Ch13
