import Hansen_PSE.Common.KolmogorovMaximal
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.StrongLaw

/-!
PSE Chapter 7, Part 2: Non-Uniform and Uniform Weak Laws over Distribution Classes, Almost Sure
Convergence, Strong Law of Large Numbers, and Kolmogorov's Maximal Inequality (Sections 7.12-7.13).
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Finset Real
open scoped ENNReal NNReal Topology

namespace Hansen_PSE.Ch07

/-! ### Section 7.12: Non-Uniformity and Uniform Weak Laws Over Distribution Classes -/

/-- PSE Theorem 7.9.
Non-uniformity of the WLLN over `ℱ₁` (attained form): for every sample size `n ≥ 1` and every
threshold `ε > 0`, there exists a probability distribution `F` on `ℝ` with finite first absolute
moment (`Integrable id F`) under which `(Measure.pi fun _ : Fin n => F) {|X̄_n - 𝔼_F[X]| > ε} = 1`. -/
theorem theorem_7_9 {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Measure ℝ, IsProbabilityMeasure F ∧ Integrable id F ∧
      (Measure.pi fun _ : Fin n => F)
        {x : Fin n → ℝ | ε < |(∑ i : Fin n, x i) / n - ∫ y, y ∂F|} = 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let p : ℝ := 1 / (2 * (n : ℝ) + 1)
  have hp_pos : 0 < p := by positivity
  have hp_lt_one : p < 1 := by
    dsimp [p]
    rw [div_lt_one (by positivity)]
    linarith
  have h1mp_pos : 0 < 1 - p := sub_pos.mpr hp_lt_one
  let a : ℝ := 2 * ε
  let b : ℝ := -4 * (n : ℝ) * ε
  let F : Measure ℝ := ENNReal.ofReal (1 - p) • Measure.dirac a + ENNReal.ofReal p • Measure.dirac b
  have hF_univ : F Set.univ = 1 := by
    simp only [F, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add h1mp_pos.le hp_pos.le, sub_add_cancel, ENNReal.ofReal_one]
  have hF_prob : IsProbabilityMeasure F := ⟨hF_univ⟩
  have hF_int : Integrable id F := by
    have ha_int : Integrable id (Measure.dirac a) := integrable_dirac (by simp)
    have hb_int : Integrable id (Measure.dirac b) := integrable_dirac (by simp)
    exact (ha_int.smul_measure ENNReal.ofReal_ne_top).add_measure
      (hb_int.smul_measure ENNReal.ofReal_ne_top)
  have hF_mean : ∫ y, y ∂F = 0 := by
    have ha_int : Integrable id (ENNReal.ofReal (1 - p) • Measure.dirac a) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    have hb_int : Integrable id (ENNReal.ofReal p • Measure.dirac b) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    change ∫ y, id y ∂F = 0
    rw [integral_add_measure ha_int hb_int, integral_smul_measure, integral_smul_measure,
      integral_dirac id a, integral_dirac id b]
    simp only [id_eq, smul_eq_mul, ENNReal.toReal_ofReal h1mp_pos.le,
      ENNReal.toReal_ofReal hp_pos.le, p, a, b]
    have hdenom : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hdenom]
    ring
  have hF_pair : F ({a, b} : Set ℝ) = 1 := by
    have hab_meas : MeasurableSet ({a, b} : Set ℝ) :=
      (measurableSet_singleton a).union (measurableSet_singleton b)
    simp only [F, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hab_meas, Set.indicator_of_mem (Set.mem_insert a {b}),
      Set.indicator_of_mem (Set.mem_insert_of_mem a (Set.mem_singleton b)), Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add h1mp_pos.le hp_pos.le, sub_add_cancel, ENNReal.ofReal_one]
  have hpi_one :
      (Measure.pi fun _ : Fin n => F) (Set.pi Set.univ fun _ : Fin n => ({a, b} : Set ℝ)) = 1 := by
    rw [Measure.pi_pi]
    simp [hF_pair]
  have hsub : Set.pi Set.univ (fun _ : Fin n => ({a, b} : Set ℝ)) ⊆
      {x : Fin n → ℝ | ε < |(∑ i : Fin n, x i) / n - ∫ y, y ∂F|} := by
    intro x hx
    rw [Set.mem_ofPred_eq, hF_mean, sub_zero]
    by_cases hall : ∀ i : Fin n, x i = a
    · have hsum : (∑ i : Fin n, x i) = (n : ℝ) * a := by
        simp [hall]
      rw [hsum, mul_div_cancel_left₀ a hn_pos.ne', abs_of_pos (by dsimp [a]; positivity)]
      dsimp [a]
      linarith
    · obtain ⟨i₀, hi₀_ne⟩ := not_forall.mp hall
      have hi₀_mem : x i₀ = a ∨ x i₀ = b := hx i₀ (Set.mem_univ i₀)
      have hi₀_eq : x i₀ = b := hi₀_mem.resolve_left hi₀_ne
      have hle_a : ∀ i ∈ Finset.univ.erase i₀, x i ≤ a := by
        intro i _
        rcases hx i (Set.mem_univ i) with hxa | hxb
        · exact hxa.le
        · rw [hxb]
          dsimp [a, b]
          nlinarith
      have hsum_le : (∑ i : Fin n, x i) ≤ b + ((n : ℝ) - 1) * a := by
        rw [← Finset.add_sum_erase Finset.univ x (Finset.mem_univ i₀), hi₀_eq]
        have herase : ∑ i ∈ Finset.univ.erase i₀, x i ≤ ∑ _i ∈ Finset.univ.erase i₀, a :=
          Finset.sum_le_sum hle_a
        have hcard : ((Finset.univ.erase i₀ : Finset (Fin n)).card : ℝ) = (n : ℝ) - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin, Nat.cast_sub hn,
            Nat.cast_one]
        simp only [Finset.sum_const, nsmul_eq_mul, hcard] at herase
        linarith
      have hsum_lt : (∑ i : Fin n, x i) < -ε * (n : ℝ) := by
        dsimp [a, b] at hsum_le
        nlinarith
      have hdiv_lt : (∑ i : Fin n, x i) / (n : ℝ) < -ε := (div_lt_iff₀ hn_pos).mpr hsum_lt
      exact lt_abs.mpr (Or.inr (by linarith))
  refine ⟨F, hF_prob, hF_int, ?_⟩
  exact le_antisymm prob_le_one (hpi_one ▸ measure_mono hsub)

/-- PSE Theorem 7.9.
Supremum formulation of Theorem 7.9 (equation 7.2): for every `n ≥ 1` and `ε > 0`, the supremum
of `P_F^n {|X̄_n - 𝔼_F[X]| > ε}` over all integrable probability laws `F` equals `1`. -/
theorem theorem_7_9_iSup {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    (⨆ (F : Measure ℝ) (_ : IsProbabilityMeasure F) (_ : Integrable id F),
      (Measure.pi fun _ : Fin n => F)
        {x : Fin n → ℝ | ε < |(∑ i : Fin n, x i) / n - ∫ y, y ∂F|}) = 1 := by
  obtain ⟨F₀, hprob₀, hint₀, hone₀⟩ := theorem_7_9 hn hε
  refine le_antisymm ?_ ?_
  · refine iSup_le fun F => iSup_le fun hprob => iSup_le fun _ => ?_
    exact prob_le_one
  · refine le_iSup_of_le F₀ (le_iSup_of_le hprob₀ (le_iSup_of_le hint₀ ?_))
    exact hone₀.ge

private theorem pi_sampleMean_chebyshev
    {F : Measure ℝ} [IsProbabilityMeasure F] (hL2 : MemLp id 2 F)
    {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin n => F)
        {x : Fin n → ℝ | δ < |(∑ i : Fin n, x i) / n - ∫ y, y ∂F|} ≤
      ENNReal.ofReal (Var[id; F] / (δ ^ 2 * n)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let Pn : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => F
  let S : (Fin n → ℝ) → ℝ := fun x => ∑ i : Fin n, x i
  let Xbar : (Fin n → ℝ) → ℝ := fun x => (n : ℝ)⁻¹ * S x
  have hmp : ∀ i : Fin n, MeasurePreserving (fun x : Fin n → ℝ => x i) Pn F :=
    fun i => measurePreserving_eval (fun _ : Fin n => F) i
  have hXi_L2 : ∀ i : Fin n, MemLp (fun x : Fin n → ℝ => x i) 2 Pn :=
    fun i => hL2.comp_measurePreserving (hmp i)
  have hS_L2 : MemLp S 2 Pn := memLp_finsetSum Finset.univ fun i _ => hXi_L2 i
  have hXbar_L2 : MemLp Xbar 2 Pn := hS_L2.const_mul (n : ℝ)⁻¹
  have hXi_mean : ∀ i : Fin n, ∫ x, x i ∂Pn = ∫ y, y ∂F := fun i => by
    have hmap : Pn.map (fun x : Fin n → ℝ => x i) = F := (hmp i).map_eq
    have hi_aem : AEMeasurable (fun x : Fin n → ℝ => x i) Pn := (measurable_pi_apply i).aemeasurable
    have h := integral_map hi_aem (aestronglyMeasurable_id (μ := Pn.map (fun x : Fin n → ℝ => x i)))
    simpa [hmap] using h.symm
  have hXbar_mean : ∫ x, Xbar x ∂Pn = ∫ y, y ∂F := by
    simp only [Xbar, S]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ =>
      (hXi_L2 i).integrable one_le_two]
    simp only [hXi_mean, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  have hvar_S : Var[S; Pn] = (n : ℝ) * Var[id; F] := by
    have hv := ProbabilityTheory.variance_sum_pi (μ := fun _ : Fin n => F)
      (X := fun _ => id) (fun _ => hL2)
    have hcongr : Var[S; Pn] = Var[∑ i : Fin n, fun x : Fin n → ℝ => id (x i); Pn] :=
      variance_congr (Filter.Eventually.of_forall fun x =>
        (Finset.sum_apply x Finset.univ fun i (y : Fin n → ℝ) => id (y i)).symm)
    rw [hcongr, hv]
    simp
  have hvar_Xbar : Var[Xbar; Pn] = Var[id; F] / n := by
    change Var[(fun x => (n : ℝ)⁻¹ * S x); Pn] = _
    rw [variance_const_mul, hvar_S]
    field_simp [hn_pos.ne']
  have hsub : {x : Fin n → ℝ | δ < |(∑ i : Fin n, x i) / n - ∫ y, y ∂F|} ⊆
      {x : Fin n → ℝ | δ ≤ |Xbar x - Pn[Xbar]|} := by
    intro x hx
    rw [Set.mem_ofPred_eq] at hx ⊢
    rw [hXbar_mean]
    simpa [Xbar, S, div_eq_inv_mul] using hx.le
  calc
    Pn {x : Fin n → ℝ | δ < |(∑ i : Fin n, x i) / n - ∫ y, y ∂F|}
      ≤ Pn {x : Fin n → ℝ | δ ≤ |Xbar x - Pn[Xbar]|} := measure_mono hsub
    _ ≤ ENNReal.ofReal (Var[Xbar; Pn] / δ ^ 2) := meas_ge_le_variance_div_sq hXbar_L2 hδ
    _ = ENNReal.ofReal (Var[id; F] / (δ ^ 2 * n)) := by
      congr 1
      rw [hvar_Xbar, div_div, mul_comm (n : ℝ) (δ ^ 2)]

/-- PSE Theorem 7.10.
The bounded-variance distribution class
`𝓕₂(B) := {F | IsProbabilityMeasure F ∧ MemLp id 2 F ∧ Var[id; F] ≤ B}` on `ℝ`. -/
def boundedVarianceClass (B : ℝ) : Set (Measure ℝ) :=
  {F | IsProbabilityMeasure F ∧ MemLp id 2 F ∧ Var[id; F] ≤ B}

/-- PSE Theorem 7.10.
Sanity lemma: for any `B ≥ 0` and `c : ℝ`, the point mass `Measure.dirac c` belongs to
`boundedVarianceClass B`, witnessing that `boundedVarianceClass B` is nonempty. -/
theorem dirac_mem_boundedVarianceClass {B : ℝ} (hB : 0 ≤ B) (c : ℝ) :
    Measure.dirac c ∈ boundedVarianceClass B := by
  have hae : (id : ℝ → ℝ) =ᵐ[Measure.dirac c] fun _ => c :=
    (ae_dirac_iff (measurableSet_singleton c)).mpr rfl
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [MemLp, eLpNorm_congr_ae hae]
    exact memLp_const c
  · rw [variance_dirac]
    exact hB

/-- PSE Theorem 7.10.
Uniform finite-sample Chebyshev bound over `boundedVarianceClass B`: for all `F ∈ 𝓕₂(B)`,
`n ≥ 1`, and `ε > 0`, `P_F^n {|X̄_n - m(F)| > ε} ≤ ofReal (B / (ε² n))`. -/
theorem theorem_7_10_bound {B : ℝ} (_hB : 0 ≤ B) {F : Measure ℝ}
    (hF : F ∈ boundedVarianceClass B) {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi fun _ : Fin n => F)
        {x : Fin n → ℝ | ε < |(∑ i : Fin n, x i) / n - ∫ y, y ∂F|} ≤
      ENNReal.ofReal (B / (ε ^ 2 * n)) := by
  obtain ⟨hprob, hL2, hvar⟩ := hF
  refine (pi_sampleMean_chebyshev hL2 hn hε).trans (ENNReal.ofReal_le_ofReal ?_)
  exact div_le_div_of_nonneg_right hvar (by positivity)

/-- PSE Theorem 7.10.
Uniform convergence in probability over `boundedVarianceClass B`: for `B ≥ 0` and every `ε > 0`,
`⨆ F ∈ 𝓕₂(B), P_F^n {|X̄_n - m(F)| > ε} → 0` as `n → ∞`. -/
theorem theorem_7_10_tendsto {B : ℝ} (hB : 0 ≤ B) {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun n : ℕ => ⨆ F ∈ boundedVarianceClass B,
        (Measure.pi fun _ : Fin n => F)
          {x : Fin n → ℝ | ε < |(∑ i : Fin n, x i) / n - ∫ y, y ∂F|})
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (B / (ε ^ 2 * (n : ℝ)))) atTop (𝓝 0) := by
    have hreal : Tendsto (fun n : ℕ => B / (ε ^ 2 * (n : ℝ))) atTop (𝓝 0) := by
      simp_rw [← div_div]
      exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp hreal
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact iSup₂_le fun F hF => theorem_7_10_bound hB hF hn hε

/-- PSE Theorem 7.10.
Uniform WLLN over bounded-variance distributions `𝓕₂(B)` (`B ≥ 0`): establishes both the uniform
tail bound `ofReal (B / (ε² n))` and uniform convergence of the supremum to `0`. -/
theorem theorem_7_10 {B : ℝ} (hB : 0 ≤ B) :
    (∀ F ∈ boundedVarianceClass B, ∀ n ≥ 1, ∀ ε > 0,
      (Measure.pi fun _ : Fin n => F)
          {x : Fin n → ℝ | ε < |(∑ i : Fin n, x i) / n - ∫ y, y ∂F|} ≤
        ENNReal.ofReal (B / (ε ^ 2 * n))) ∧
    (∀ ε > 0, Tendsto
      (fun n : ℕ => ⨆ F ∈ boundedVarianceClass B,
        (Measure.pi fun _ : Fin n => F)
          {x : Fin n → ℝ | ε < |(∑ i : Fin n, x i) / n - ∫ y, y ∂F|})
      atTop (𝓝 0)) :=
  ⟨fun _ hF _ hn _ hε => theorem_7_10_bound hB hF hn hε, fun _ hε => theorem_7_10_tendsto hB hε⟩

/-- PSE Theorem 7.11.
The class `𝓕_* := {F | IsProbabilityMeasure F ∧ MemLp id 2 F}` of probability distributions on `ℝ`
with finite population variance `σ² < ∞`. -/
def finiteVarianceClass : Set (Measure ℝ) :=
  {F | IsProbabilityMeasure F ∧ MemLp id 2 F}

/-- PSE Theorem 7.11.
Sanity lemma: every point mass `Measure.dirac c` belongs to `finiteVarianceClass`. -/
theorem dirac_mem_finiteVarianceClass (c : ℝ) :
    Measure.dirac c ∈ finiteVarianceClass := by
  obtain ⟨hprob, hL2, _⟩ := dirac_mem_boundedVarianceClass le_rfl c
  exact ⟨hprob, hL2⟩

/-- PSE Theorem 7.11.
Division-free uniform finite-sample bound over `finiteVarianceClass`: for every `F ∈ 𝓕_*`,
`n ≥ 1`, and `ε > 0`, `P_F^n {|X̄_n - m(F)| > ε * σ_F} ≤ ofReal (1 / (ε² n))`, where
`σ_F := √Var[id; F]`. -/
theorem theorem_7_11_bound {F : Measure ℝ} (hF : F ∈ finiteVarianceClass)
    {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi fun _ : Fin n => F)
        {x : Fin n → ℝ | ε * Real.sqrt (Var[id; F]) < |(∑ i : Fin n, x i) / n - ∫ y, y ∂F|} ≤
      ENNReal.ofReal (1 / (ε ^ 2 * n)) := by
  obtain ⟨hprob, hL2⟩ := hF
  have hvar_nonneg : 0 ≤ Var[id; F] := variance_nonneg id F
  rcases eq_or_lt_of_le hvar_nonneg with hvar0 | hvar_pos
  · have hσ0 : Real.sqrt (Var[id; F]) = 0 := by rw [← hvar0, Real.sqrt_zero]
    rw [hσ0, mul_zero]
    have hnull : (Measure.pi fun _ : Fin n => F)
        {x : Fin n → ℝ | 0 < |(∑ i : Fin n, x i) / n - ∫ y, y ∂F|} = 0 := by
      have hsub : {x : Fin n → ℝ | 0 < |(∑ i : Fin n, x i) / n - ∫ y, y ∂F|} ⊆
          ⋃ k : ℕ, {x : Fin n → ℝ |
            (1 / ((k : ℝ) + 1)) < |(∑ i : Fin n, x i) / n - ∫ y, y ∂F|} := by
        intro x hx
        rw [Set.mem_ofPred_eq] at hx
        rw [Set.mem_iUnion]
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hx
        exact ⟨k, hk⟩
      refine measure_mono_null hsub (measure_iUnion_null fun k => ?_)
      have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have hcheb := pi_sampleMean_chebyshev hL2 hn hk_pos
      rw [← hvar0, zero_div, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at hcheb
      exact hcheb
    rw [hnull]
    exact zero_le
  · have hσ_pos : 0 < Real.sqrt (Var[id; F]) := Real.sqrt_pos.mpr hvar_pos
    have hδ_pos : 0 < ε * Real.sqrt (Var[id; F]) := mul_pos hε hσ_pos
    refine (pi_sampleMean_chebyshev hL2 hn hδ_pos).trans ?_
    apply le_of_eq
    congr 1
    rw [mul_pow, Real.sq_sqrt hvar_nonneg]
    have hv_ne : Var[id; F] ≠ 0 := hvar_pos.ne'
    field_simp [hv_ne]

/-- PSE Theorem 7.11.
Division-free uniform convergence in probability over `finiteVarianceClass`: for every `ε > 0`,
`⨆ F ∈ 𝓕_*, P_F^n {|X̄_n - m(F)| > ε * σ_F} → 0` as `n → ∞`. -/
theorem theorem_7_11_tendsto {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun n : ℕ => ⨆ F ∈ finiteVarianceClass,
        (Measure.pi fun _ : Fin n => F)
          {x : Fin n → ℝ | ε * Real.sqrt (Var[id; F]) < |(∑ i : Fin n, x i) / n - ∫ y, y ∂F|})
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / (ε ^ 2 * (n : ℝ)))) atTop (𝓝 0) := by
    have hreal : Tendsto (fun n : ℕ => 1 / (ε ^ 2 * (n : ℝ))) atTop (𝓝 0) := by
      simp_rw [← div_div]
      exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp hreal
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact iSup₂_le fun F hF => theorem_7_11_bound hF hn hε

/-- PSE Theorem 7.11.
Uniform WLLN for standard-deviation-rescaled deviations over `finiteVarianceClass` (division-free
form): establishes both the uniform `1 / (ε² n)` bound and uniform convergence to `0`. -/
theorem theorem_7_11 :
    (∀ F ∈ finiteVarianceClass, ∀ n ≥ 1, ∀ ε > 0,
      (Measure.pi fun _ : Fin n => F)
          {x : Fin n → ℝ | ε * Real.sqrt (Var[id; F]) < |(∑ i : Fin n, x i) / n - ∫ y, y ∂F|} ≤
        ENNReal.ofReal (1 / (ε ^ 2 * n))) ∧
    (∀ ε > 0, Tendsto
      (fun n : ℕ => ⨆ F ∈ finiteVarianceClass,
        (Measure.pi fun _ : Fin n => F)
          {x : Fin n → ℝ | ε * Real.sqrt (Var[id; F]) < |(∑ i : Fin n, x i) / n - ∫ y, y ∂F|})
      atTop (𝓝 0)) :=
  ⟨fun _ hF _ hn _ hε => theorem_7_11_bound hF hn hε, fun _ hε => theorem_7_11_tendsto hε⟩

/-- PSE Theorem 7.11.
Literal rescaled-observation form of Theorem 7.11 (`X_i^* = X_i / σ_F`): for all `ε > 0`,
`⨆ F ∈ 𝓕_*, P_F^n {|X̄_n^* - 𝔼_F[X^*]| > ε} → 0` as `n → ∞`. -/
theorem theorem_7_11_rescaled :
    ∀ ε > 0, Tendsto
      (fun n : ℕ => ⨆ F ∈ finiteVarianceClass,
        (Measure.pi fun _ : Fin n => F)
          {x : Fin n → ℝ | ε < |(∑ i : Fin n, x i / Real.sqrt (Var[id; F])) / n -
            ∫ y, y / Real.sqrt (Var[id; F]) ∂F|})
      atTop (𝓝 0) := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (theorem_7_11_tendsto hε)
    (Filter.Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n _hn
  refine iSup₂_mono fun F _hF => measure_mono fun x hx => ?_
  rw [Set.mem_ofPred_eq] at hx ⊢
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (Var[id; F])) with hσ0 | hσ_pos
  · simp only [← hσ0, div_zero, Finset.sum_const_zero, zero_div, integral_zero, sub_self,
      abs_zero] at hx
    linarith
  · rw [← Finset.sum_div, integral_div, div_right_comm, ← sub_div, abs_div,
      abs_of_pos hσ_pos, lt_div_iff₀ hσ_pos] at hx
    exact hx

/-- PSE Theorem 7.9.
Finite-variance form of Theorem 7.9: for every `n ≥ 1` and `ε > 0` the attaining two-point law
lies in `finiteVarianceClass`, so `P_F^n {|X̄_n - 𝔼_F[X]| > ε} = 1` for some finite-variance `F`. -/
theorem theorem_7_9_finiteVariance {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ F ∈ finiteVarianceClass,
      (Measure.pi fun _ : Fin n => F)
        {x : Fin n → ℝ | ε < |(∑ i : Fin n, x i) / n - ∫ y, y ∂F|} = 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let p : ℝ := 1 / (2 * (n : ℝ) + 1)
  have hp_pos : 0 < p := by positivity
  have hp_lt_one : p < 1 := by
    dsimp [p]
    rw [div_lt_one (by positivity)]
    linarith
  have h1mp_pos : 0 < 1 - p := sub_pos.mpr hp_lt_one
  let a : ℝ := 2 * ε
  let b : ℝ := -4 * (n : ℝ) * ε
  let F : Measure ℝ := ENNReal.ofReal (1 - p) • Measure.dirac a + ENNReal.ofReal p • Measure.dirac b
  have hF_univ : F Set.univ = 1 := by
    simp only [F, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add h1mp_pos.le hp_pos.le, sub_add_cancel, ENNReal.ofReal_one]
  have hF_prob : IsProbabilityMeasure F := ⟨hF_univ⟩
  have hF_mean : ∫ y, y ∂F = 0 := by
    have ha_int : Integrable id (ENNReal.ofReal (1 - p) • Measure.dirac a) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    have hb_int : Integrable id (ENNReal.ofReal p • Measure.dirac b) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    change ∫ y, id y ∂F = 0
    rw [integral_add_measure ha_int hb_int, integral_smul_measure, integral_smul_measure,
      integral_dirac id a, integral_dirac id b]
    simp only [id_eq, smul_eq_mul, ENNReal.toReal_ofReal h1mp_pos.le,
      ENNReal.toReal_ofReal hp_pos.le, p, a, b]
    have hdenom : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hdenom]
    ring
  have hab_meas : MeasurableSet ({a, b} : Set ℝ) :=
    (measurableSet_singleton a).union (measurableSet_singleton b)
  have hF_pair : F ({a, b} : Set ℝ) = 1 := by
    simp only [F, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hab_meas, Set.indicator_of_mem (Set.mem_insert a {b}),
      Set.indicator_of_mem (Set.mem_insert_of_mem a (Set.mem_singleton b)), Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add h1mp_pos.le hp_pos.le, sub_add_cancel, ENNReal.ofReal_one]
  have hF_L2 : MemLp id 2 F := by
    rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id]
    exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
  have hpi_one :
      (Measure.pi fun _ : Fin n => F) (Set.pi Set.univ fun _ : Fin n => ({a, b} : Set ℝ)) = 1 := by
    rw [Measure.pi_pi]
    simp [hF_pair]
  have hsub : Set.pi Set.univ (fun _ : Fin n => ({a, b} : Set ℝ)) ⊆
      {x : Fin n → ℝ | ε < |(∑ i : Fin n, x i) / n - ∫ y, y ∂F|} := by
    intro x hx
    rw [Set.mem_ofPred_eq, hF_mean, sub_zero]
    by_cases hall : ∀ i : Fin n, x i = a
    · have hsum : (∑ i : Fin n, x i) = (n : ℝ) * a := by
        simp [hall]
      rw [hsum, mul_div_cancel_left₀ a hn_pos.ne', abs_of_pos (by dsimp [a]; positivity)]
      dsimp [a]
      linarith
    · obtain ⟨i₀, hi₀_ne⟩ := not_forall.mp hall
      have hi₀_mem : x i₀ = a ∨ x i₀ = b := hx i₀ (Set.mem_univ i₀)
      have hi₀_eq : x i₀ = b := hi₀_mem.resolve_left hi₀_ne
      have hle_a : ∀ i ∈ Finset.univ.erase i₀, x i ≤ a := by
        intro i _
        rcases hx i (Set.mem_univ i) with hxa | hxb
        · exact hxa.le
        · rw [hxb]
          dsimp [a, b]
          nlinarith
      have hsum_le : (∑ i : Fin n, x i) ≤ b + ((n : ℝ) - 1) * a := by
        rw [← Finset.add_sum_erase Finset.univ x (Finset.mem_univ i₀), hi₀_eq]
        have herase : ∑ i ∈ Finset.univ.erase i₀, x i ≤ ∑ _i ∈ Finset.univ.erase i₀, a :=
          Finset.sum_le_sum hle_a
        have hcard : ((Finset.univ.erase i₀ : Finset (Fin n)).card : ℝ) = (n : ℝ) - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin, Nat.cast_sub hn,
            Nat.cast_one]
        simp only [Finset.sum_const, nsmul_eq_mul, hcard] at herase
        linarith
      have hsum_lt : (∑ i : Fin n, x i) < -ε * (n : ℝ) := by
        dsimp [a, b] at hsum_le
        nlinarith
      have hdiv_lt : (∑ i : Fin n, x i) / (n : ℝ) < -ε := (div_lt_iff₀ hn_pos).mpr hsum_lt
      exact lt_abs.mpr (Or.inr (by linarith))
  refine ⟨F, ⟨hF_prob, hF_L2⟩, ?_⟩
  exact le_antisymm prob_le_one (hpi_one ▸ measure_mono hsub)

/-- PSE Theorem 7.10.
The variance bound `B` must be fixed before forming the class: over the union of all
bounded-variance classes (`finiteVarianceClass`), the supremum of
`P_F^n {|X̄_n - 𝔼_F[X]| > ε}` equals `1` for every `n ≥ 1` and `ε > 0`. -/
theorem theorem_7_10_finiteVarianceClass_iSup_eq_one {n : ℕ} (hn : 1 ≤ n) {ε : ℝ}
    (hε : 0 < ε) :
    (⨆ F ∈ finiteVarianceClass,
      (Measure.pi fun _ : Fin n => F)
        {x : Fin n → ℝ | ε < |(∑ i : Fin n, x i) / n - ∫ y, y ∂F|}) = 1 := by
  obtain ⟨F₀, hF₀, hone₀⟩ := theorem_7_9_finiteVariance hn hε
  refine le_antisymm (iSup₂_le fun F hF => ?_) (le_iSup₂_of_le F₀ hF₀ hone₀.ge)
  have := hF.1
  exact prob_le_one

/-! ### Section 7.13: Almost Sure Convergence, Strong Law, and Kolmogorov's Inequality -/

/-- PSE Result (7.13 almost sure convergence implies convergence in probability).
On a finite-measure (in particular, probability) space, almost sure convergence `Z_n → c` a.e.
implies convergence in probability `TendstoInMeasure μ Z atTop (fun _ => c)`. -/
theorem result_7_13_almost_sure_convergence_implies
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Z : ℕ → Ω → ℝ} {c : ℝ}
    (hZ : ∀ n, AEStronglyMeasurable (Z n) μ)
    (has : ∀ᵐ ω ∂μ, Tendsto (fun n => Z n ω) atTop (𝓝 c)) :
    TendstoInMeasure μ Z atTop (fun _ => c) :=
  tendstoInMeasure_of_tendsto_ae hZ has

/-- PSE Result (7.13 almost sure convergence implies convergence in probability).
Random-limit form: on a finite-measure space, `Z_n → Z` almost everywhere implies
`TendstoInMeasure μ Z atTop Z∞`. -/
theorem result_7_13_almost_sure_convergence_implies_random
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Z : ℕ → Ω → ℝ} {Zlim : Ω → ℝ}
    (hZ : ∀ n, AEStronglyMeasurable (Z n) μ)
    (has : ∀ᵐ ω ∂μ, Tendsto (fun n => Z n ω) atTop (𝓝 (Zlim ω))) :
    TendstoInMeasure μ Z atTop Zlim :=
  tendstoInMeasure_of_tendsto_ae hZ has

/-- PSE Theorem 7.12.
Strong Law of Large Numbers (Kolmogorov's SLLN): for i.i.d. integrable real random variables `X`,
the sample mean `(∑_{i < n} X_i) / n` converges almost surely to `μ[X 0]`. -/
theorem theorem_7_12
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hint : Integrable (X 0) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, X i ω) / n) atTop (𝓝 μ[X 0]) :=
  ProbabilityTheory.strong_law_ae_real X hint (fun _ _ hij => hindep.indepFun hij) hident

/-- PSE Theorem 7.13.
Kolmogorov's Inequality: if `X_i` are mutually independent real random variables in `L²(μ)` with
`μ[X_i] = 0`, then for every `n : ℕ` and `ε > 0`,
`μ {ω | ε < max_{0 ≤ j ≤ n} |∑_{i < j} X_i(ω)|} ≤ ofReal (ε⁻² * ∑_{i < n} 𝔼[X_i²])`. -/
theorem theorem_7_13
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} (n : ℕ) (hindep : iIndepFun X μ)
    (hL2 : ∀ i, MemLp (X i) 2 μ) (hmean : ∀ i, μ[X i] = 0) {ε : ℝ} (hε : 0 < ε) :
    μ {ω | ε < (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun j => |∑ i ∈ Finset.range j, X i ω|)} ≤
      ENNReal.ofReal (ε⁻¹ ^ 2 * ∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ) :=
  Hansen_PSE.Common.kolmogorov_maximal_ineq n hindep hL2 hmean hε

/-- PSE Theorem 7.13.
Kolmogorov's Inequality over `1 ≤ j ≤ n` (`Finset.Icc 1 n`) for `n ≥ 1`. -/
theorem theorem_7_13_Icc
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {n : ℕ} (hn : 1 ≤ n) (hindep : iIndepFun X μ)
    (hL2 : ∀ i, MemLp (X i) 2 μ) (hmean : ∀ i, μ[X i] = 0) {ε : ℝ} (hε : 0 < ε) :
    μ {ω | ε < (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn)
        (fun j => |∑ i ∈ Finset.range j, X i ω|)} ≤
      ENNReal.ofReal (ε⁻¹ ^ 2 * ∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ) :=
  Hansen_PSE.Common.kolmogorov_maximal_ineq_Icc hn hindep hL2 hmean hε

/-- PSE Theorem 7.13.
Kolmogorov's Inequality with the moment conditions imposed only on the summands `X_0, …, X_{n-1}`
(`MemLp (X i) 2 μ` and `μ[X i] = 0` for `i < n`). -/
theorem theorem_7_13_of_lt
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} (n : ℕ) (hindep : iIndepFun X μ)
    (hL2 : ∀ i < n, MemLp (X i) 2 μ) (hmean : ∀ i < n, μ[X i] = 0) {ε : ℝ} (hε : 0 < ε) :
    μ {ω | ε < (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun j => |∑ i ∈ Finset.range j, X i ω|)} ≤
      ENNReal.ofReal (ε⁻¹ ^ 2 * ∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ) := by
  classical
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  let g : ℕ → ℝ → ℝ := fun i => if i < n then id else fun _ => 0
  let Y : ℕ → Ω → ℝ := fun i => g i ∘ X i
  have hg : ∀ i, Measurable (g i) := fun i => by
    by_cases h : i < n
    · simp only [g, h, ↓reduceIte]; exact measurable_id
    · simp only [g, h, ↓reduceIte]; exact measurable_const
  have hY_indep : iIndepFun Y μ := hindep.comp g hg
  have hYX : ∀ i < n, Y i = X i := fun i hi => by
    ext ω; simp [Y, g, hi]
  have hY0 : ∀ i, ¬ i < n → Y i = fun _ => 0 := fun i hi => by
    ext ω; simp [Y, g, hi]
  have hY_L2 : ∀ i, MemLp (Y i) 2 μ := fun i => by
    by_cases h : i < n
    · rw [hYX i h]; exact hL2 i h
    · rw [hY0 i h]; exact memLp_const 0
  have hY_mean : ∀ i, μ[Y i] = 0 := fun i => by
    by_cases h : i < n
    · rw [hYX i h]; exact hmean i h
    · rw [hY0 i h]; simp
  have key := Hansen_PSE.Common.kolmogorov_maximal_ineq n hY_indep hY_L2 hY_mean hε
  have hsum : ∀ j ∈ Finset.range (n + 1), ∀ ω,
      ∑ i ∈ Finset.range j, Y i ω = ∑ i ∈ Finset.range j, X i ω := by
    intro j hj ω
    refine Finset.sum_congr rfl fun i hi => ?_
    have hin : i < n := lt_of_lt_of_le (Finset.mem_range.mp hi)
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    rw [hYX i hin]
  have hset : {ω | ε < (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun j => |∑ i ∈ Finset.range j, Y i ω|)} =
      {ω | ε < (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun j => |∑ i ∈ Finset.range j, X i ω|)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.lt_sup'_iff]
    refine exists_congr fun j => and_congr_right fun hj => ?_
    rw [hsum j hj ω]
  have hrhs : ∑ i ∈ Finset.range n, ∫ ω, Y i ω ^ 2 ∂μ =
      ∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ :=
    Finset.sum_congr rfl fun i hi => by rw [hYX i (Finset.mem_range.mp hi)]
  rw [hset, hrhs] at key
  exact key

end Hansen_PSE.Ch07
