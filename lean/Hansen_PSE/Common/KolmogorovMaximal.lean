import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance

/-!
Shared Piece: Kolmogorov's Maximal Inequality.

Proves Kolmogorov's maximal inequality (Theorem 7.13) for partial sums of mutually independent,
mean-zero, square-integrable real random variables via the first-passage stopping decomposition
and block independence (`iIndepFun.indepFun_finset` + `IndepFun.integral_fun_mul_eq_mul_integral`).
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Finset Real
open scoped ENNReal NNReal Topology

namespace Hansen_PSE.Common

private theorem kolmogorov_maximal_ineq_of_measurable
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} (n : ℕ) (hindep : iIndepFun X μ)
    (hmeas : ∀ i, Measurable (X i)) (hL2 : ∀ i, MemLp (X i) 2 μ)
    (hmean : ∀ i, μ[X i] = 0) {ε : ℝ} (hε : 0 < ε) :
    μ {ω | ε < (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun j => |∑ i ∈ Finset.range j, X i ω|)} ≤
      ENNReal.ofReal (ε⁻¹ ^ 2 * ∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ) := by
  classical
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  let S : ℕ → Ω → ℝ := fun j ω => ∑ i ∈ Finset.range j, X i ω
  have hS_meas : ∀ j, Measurable (S j) := fun j =>
    Finset.measurable_sum (Finset.range j) fun i _ => hmeas i
  have hS_L2 : ∀ j, MemLp (S j) 2 μ := fun j =>
    memLp_finsetSum (Finset.range j) fun i _ => hL2 i
  have hS_int : ∀ j, Integrable (S j) μ := fun j => (hS_L2 j).integrable one_le_two
  have hS_mean : ∀ j, ∫ ω, S j ω ∂μ = 0 := fun j => by
    simp only [S]
    rw [integral_finsetSum (Finset.range j) fun i _ => (hL2 i).integrable one_le_two]
    exact Finset.sum_eq_zero fun i _ => hmean i
  let A : ℕ → Set Ω := fun k =>
    {ω | ε < |S k ω|} ∩ ⋂ j ∈ Finset.range k, {ω | |S j ω| ≤ ε}
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k =>
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp (hS_meas k))).inter
      (Finset.measurableSet_biInter (Finset.range k) fun j _ =>
        measurableSet_le (continuous_abs.measurable.comp (hS_meas j)) measurable_const)
  have hA_mem : ∀ {k ω}, ω ∈ A k ↔ ε < |S k ω| ∧ ∀ j ∈ Finset.range k, |S j ω| ≤ ε := by
    intro k ω
    simp [A]
  have hA_disj : Set.PairwiseDisjoint (↑(Finset.Icc 1 n) : Set ℕ) A := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h₁ h₂
    rw [hA_mem] at h₁ h₂
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact not_lt_of_ge (h₂.2 k₁ (Finset.mem_range.mpr hlt)) h₁.1
    · exact hne rfl
    · exact not_lt_of_ge (h₁.2 k₂ (Finset.mem_range.mpr hgt)) h₂.1
  let E_sup : Set Ω := {ω | ε < (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
    (fun j => |S j ω|)}
  have hUnion_eq : (⋃ k ∈ Finset.Icc 1 n, A k) = E_sup := by
    ext ω
    simp only [Set.mem_iUnion, E_sup, Set.mem_ofPred_eq, Finset.lt_sup'_iff]
    constructor
    · rintro ⟨k, hk, hω⟩
      rw [hA_mem] at hω
      exact ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2), hω.1⟩
    · rintro ⟨j₀, hj₀, hj₀_lt⟩
      have hex : ∃ j, ε < |S j ω| := ⟨j₀, hj₀_lt⟩
      let k := Nat.find hex
      have hk_spec : ε < |S k ω| := Nat.find_spec hex
      have hk_le_j₀ : k ≤ j₀ := Nat.find_le hj₀_lt
      have hk_le_n : k ≤ n := hk_le_j₀.trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₀))
      have hk_ge_1 : 1 ≤ k := by
        by_contra hk0
        have hk_eq : k = 0 := by omega
        simp only [hk_eq, S, Finset.range_zero, Finset.sum_empty, abs_zero] at hk_spec
        linarith
      refine ⟨k, Finset.mem_Icc.mpr ⟨hk_ge_1, hk_le_n⟩, hA_mem.mpr ⟨hk_spec, fun j hj => ?_⟩⟩
      exact not_lt.mp (Nat.find_min hex (Finset.mem_range.mp hj))
  have hA_bound : ∀ k ∈ Finset.Icc 1 n,
      ε ^ 2 * μ.real (A k) ≤ ∫ ω in A k, S n ω ^ 2 ∂μ := by
    intro k hk
    have hk_le_n : k ≤ n := (Finset.mem_Icc.mp hk).2
    let S_set := Finset.range k
    let T_set := Finset.Ico k n
    have hST_disj : Disjoint S_set T_set := by
      rw [Finset.disjoint_left]
      intro i hiS hiT
      have h1 := Finset.mem_range.mp hiS
      have h2 := (Finset.mem_Ico.mp hiT).1
      omega
    have hind_tuple : IndepFun (fun ω (i : S_set) => X i ω) (fun ω (i : T_set) => X i ω) μ :=
      hindep.indepFun_finset S_set T_set hST_disj hmeas
    let sTuple : (S_set → ℝ) → ℕ → ℝ := fun u j =>
      ∑ i : S_set, if (i : ℕ) < j then u i else 0
    have hsTuple_meas : ∀ j, Measurable (fun u : S_set → ℝ => sTuple u j) := fun j =>
      Finset.measurable_sum Finset.univ fun i _ => by
        by_cases hij : (i : ℕ) < j
        · simp only [hij, ↓reduceIte]
          exact measurable_pi_apply i
        · simp only [hij, ↓reduceIte]
          exact measurable_const
    have hsTuple_eq : ∀ {j : ℕ} (_hj : j ≤ k) (ω : Ω),
        sTuple (fun i : S_set => X i ω) j = S j ω := by
      intro j hj ω
      simp only [sTuple, S, Finset.univ_eq_attach]
      rw [Finset.sum_attach S_set (fun i => if i < j then X i ω else 0), ← Finset.sum_filter]
      congr 1
      ext i
      simp only [S_set, Finset.mem_filter, Finset.mem_range]
      omega
    let B_tuple : Set (S_set → ℝ) :=
      {u | ε < |sTuple u k|} ∩ ⋂ j ∈ Finset.range k, {u | |sTuple u j| ≤ ε}
    have hB_meas : MeasurableSet B_tuple :=
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp (hsTuple_meas k))).inter
        (Finset.measurableSet_biInter (Finset.range k) fun j _ =>
          measurableSet_le (continuous_abs.measurable.comp (hsTuple_meas j)) measurable_const)
    let φ : (S_set → ℝ) → ℝ := B_tuple.indicator fun u => sTuple u k
    have hφ_meas : Measurable φ := (hsTuple_meas k).indicator hB_meas
    have hφ_comp : (φ ∘ fun ω (i : S_set) => X i ω) = (A k).indicator (S k) := by
      ext ω
      have hmem : (fun i : S_set => X i ω) ∈ B_tuple ↔ ω ∈ A k := by
        simp only [B_tuple, A, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter,
          hsTuple_eq le_rfl ω]
        refine and_congr_right fun _ => forall_congr' fun j => forall_congr' fun hj => ?_
        rw [hsTuple_eq (Nat.le_of_lt (Finset.mem_range.mp hj)) ω]
      by_cases hω : ω ∈ A k
      · have hu : (fun i : S_set => X i ω) ∈ B_tuple := hmem.mpr hω
        simp [φ, Function.comp_apply, Set.indicator_of_mem hu, Set.indicator_of_mem hω,
          hsTuple_eq le_rfl ω]
      · have hu : (fun i : S_set => X i ω) ∉ B_tuple := fun h => hω (hmem.mp h)
        simp [φ, Function.comp_apply, Set.indicator_of_notMem hu, Set.indicator_of_notMem hω]
    let ψ : (T_set → ℝ) → ℝ := fun v => ∑ i : T_set, v i
    have hψ_meas : Measurable ψ :=
      Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i
    have hψ_comp : (ψ ∘ fun ω (i : T_set) => X i ω) = fun ω => S n ω - S k ω := by
      ext ω
      simp only [ψ, Function.comp_apply, Finset.univ_eq_attach, S]
      rw [Finset.sum_attach T_set (fun i => X i ω)]
      exact Finset.sum_Ico_eq_sub (fun i => X i ω) hk_le_n
    have hind_block : IndepFun ((A k).indicator (S k)) (fun ω => S n ω - S k ω) μ := by
      rw [← hφ_comp, ← hψ_comp]
      exact hind_tuple.comp hφ_meas hψ_meas
    have hcross_zero : ∫ ω, (A k).indicator (S k) ω * (S n ω - S k ω) ∂μ = 0 := by
      rw [hind_block.integral_fun_mul_eq_mul_integral
        ((hS_meas k).indicator (hA_meas k)).aestronglyMeasurable
        ((hS_meas n).sub (hS_meas k)).aestronglyMeasurable]
      have hdiff_mean : ∫ ω, (S n ω - S k ω) ∂μ = 0 := by
        rw [integral_sub (hS_int n) (hS_int k), hS_mean n, hS_mean k, sub_self]
      rw [hdiff_mean, mul_zero]
    have hSk2_int : Integrable ((A k).indicator fun ω => S k ω ^ 2) μ :=
      (hS_L2 k).integrable_sq.indicator (hA_meas k)
    have hRem2_int : Integrable ((A k).indicator fun ω => (S n ω - S k ω) ^ 2) μ :=
      ((hS_L2 n).sub (hS_L2 k)).integrable_sq.indicator (hA_meas k)
    have hCross_int : Integrable (fun ω => 2 * ((A k).indicator (S k) ω * (S n ω - S k ω))) μ :=
      (((hS_L2 k).indicator (hA_meas k)).integrable_mul ((hS_L2 n).sub (hS_L2 k))).const_mul 2
    have hdecomp : ∀ ω, (A k).indicator (fun ω' => S n ω' ^ 2) ω =
        (A k).indicator (fun ω' => S k ω' ^ 2) ω +
          2 * ((A k).indicator (S k) ω * (S n ω - S k ω)) +
          (A k).indicator (fun ω' => (S n ω' - S k ω') ^ 2) ω := fun ω => by
      by_cases hω : ω ∈ A k
      · simp only [Set.indicator_of_mem hω]
        ring
      · simp [Set.indicator_of_notMem hω]
    have hint_eq : ∫ ω in A k, S n ω ^ 2 ∂μ =
        (∫ ω in A k, S k ω ^ 2 ∂μ) +
          ∫ ω in A k, (S n ω - S k ω) ^ 2 ∂μ := by
      rw [← integral_indicator (hA_meas k), ← integral_indicator (hA_meas k),
        ← integral_indicator (hA_meas k)]
      simp_rw [hdecomp]
      have h12_int : Integrable (fun ω =>
          (A k).indicator (fun ω' => S k ω' ^ 2) ω +
            2 * ((A k).indicator (S k) ω * (S n ω - S k ω))) μ := hSk2_int.add hCross_int
      rw [integral_add h12_int hRem2_int,
        integral_add hSk2_int hCross_int, integral_const_mul, hcross_zero, mul_zero, add_zero]
    have hSk_le_Sn : ∫ ω in A k, S k ω ^ 2 ∂μ ≤ ∫ ω in A k, S n ω ^ 2 ∂μ := by
      rw [hint_eq]
      have hrem_nonneg : 0 ≤ ∫ ω in A k, (S n ω - S k ω) ^ 2 ∂μ :=
        setIntegral_nonneg (hA_meas k) fun ω _ => sq_nonneg (S n ω - S k ω)
      linarith
    have hε_le_Sk : ε ^ 2 * μ.real (A k) ≤ ∫ ω in A k, S k ω ^ 2 ∂μ := by
      have hconst : ε ^ 2 * μ.real (A k) = ∫ _ω in A k, ε ^ 2 ∂μ := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      rw [hconst]
      refine setIntegral_mono_on (integrableOn_const (hs := (measure_lt_top μ _).ne))
        (hS_L2 k).integrable_sq.integrableOn (hA_meas k) fun ω hω => ?_
      have hlt : ε < |S k ω| := (hA_mem.mp hω).1
      have hsq : ε ^ 2 ≤ |S k ω| ^ 2 := sq_le_sq' (by linarith) hlt.le
      simpa [sq_abs] using hsq
    exact hε_le_Sk.trans hSk_le_Sn
  have hsum_meas : μ.real E_sup = ∑ k ∈ Finset.Icc 1 n, μ.real (A k) := by
    rw [← hUnion_eq, measureReal_def, measure_biUnion_finset hA_disj fun k _ => hA_meas k,
      ENNReal.toReal_sum fun k _ => (measure_lt_top μ (A k)).ne]
    rfl
  have hsum_int : (∑ k ∈ Finset.Icc 1 n, ∫ ω in A k, S n ω ^ 2 ∂μ) =
      ∫ ω in (⋃ k ∈ Finset.Icc 1 n, A k), S n ω ^ 2 ∂μ :=
    (integral_biUnion_finset (Finset.Icc 1 n) (fun k _ => hA_meas k) hA_disj
      fun k _ => (hS_L2 n).integrable_sq.integrableOn).symm
  have hU_le_all : ∫ ω in (⋃ k ∈ Finset.Icc 1 n, A k), S n ω ^ 2 ∂μ ≤ ∫ ω, S n ω ^ 2 ∂μ :=
    setIntegral_le_integral (hS_L2 n).integrable_sq (Filter.Eventually.of_forall fun ω => sq_nonneg _)
  have hSn2_eq_sum : ∫ ω, S n ω ^ 2 ∂μ = ∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ := by
    have hvar_Sn : Var[S n; μ] = ∫ ω, S n ω ^ 2 ∂μ := by
      rw [variance_eq_integral (hS_meas n).aemeasurable, hS_mean n]
      simp
    have hvar_sum : Var[∑ i ∈ Finset.range n, X i; μ] = ∑ i ∈ Finset.range n, Var[X i; μ] :=
      IndepFun.variance_sum (fun i _ => hL2 i) (fun i _ j _ hij => hindep.indepFun hij)
    have hSn_congr : Var[S n; μ] = Var[∑ i ∈ Finset.range n, X i; μ] :=
      variance_congr (Filter.Eventually.of_forall fun ω => (Finset.sum_apply ω _ X).symm)
    rw [← hvar_Sn, hSn_congr, hvar_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [variance_eq_integral (hmeas i).aemeasurable, hmean i]
    simp
  have hmain_real : ε ^ 2 * μ.real E_sup ≤ ∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ := by
    calc
      ε ^ 2 * μ.real E_sup
        = ∑ k ∈ Finset.Icc 1 n, ε ^ 2 * μ.real (A k) := by rw [hsum_meas, Finset.mul_sum]
      _ ≤ ∑ k ∈ Finset.Icc 1 n, ∫ ω in A k, S n ω ^ 2 ∂μ := Finset.sum_le_sum hA_bound
      _ = ∫ ω in (⋃ k ∈ Finset.Icc 1 n, A k), S n ω ^ 2 ∂μ := hsum_int
      _ ≤ ∫ ω, S n ω ^ 2 ∂μ := hU_le_all
      _ = ∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ := hSn2_eq_sum
  have hreal_div : μ.real E_sup ≤ ε⁻¹ ^ 2 * ∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ := by
    have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε
    rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀' hε2_pos]
    exact hmain_real
  calc
    μ E_sup = ENNReal.ofReal (μ.real E_sup) := by
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
    _ ≤ ENNReal.ofReal (ε⁻¹ ^ 2 * ∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ) :=
        ENNReal.ofReal_le_ofReal hreal_div

/-- PSE Theorem 7.13.
Kolmogorov's Maximal Inequality: for mutually independent real random variables `X` in `L²(μ)`
with `𝔼[X_i] = 0` and any threshold `ε > 0`,
`μ {ω | ε < max_{0 ≤ j ≤ n} |∑_{i < j} X_i(ω)|} ≤ ofReal (ε⁻² * ∑_{i < n} 𝔼[X_i²])`. -/
theorem kolmogorov_maximal_ineq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} (n : ℕ) (hindep : iIndepFun X μ)
    (hL2 : ∀ i, MemLp (X i) 2 μ) (hmean : ∀ i, μ[X i] = 0) {ε : ℝ} (hε : 0 < ε) :
    μ {ω | ε < (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun j => |∑ i ∈ Finset.range j, X i ω|)} ≤
      ENNReal.ofReal (ε⁻¹ ^ 2 * ∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ) := by
  let Y : ℕ → Ω → ℝ := fun i => (hL2 i).aestronglyMeasurable.mk (X i)
  have hXY : ∀ i, X i =ᵐ[μ] Y i := fun i => (hL2 i).aestronglyMeasurable.ae_eq_mk
  have hY_meas : ∀ i, Measurable (Y i) :=
    fun i => (hL2 i).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hY_indep : iIndepFun Y μ := hindep.congr hXY
  have hY_L2 : ∀ i, MemLp (Y i) 2 μ := fun i => by
    rw [MemLp, ← eLpNorm_congr_ae (hXY i)]
    exact hL2 i
  have hY_mean : ∀ i, μ[Y i] = 0 := fun i => (integral_congr_ae (hXY i).symm).trans (hmean i)
  have hset_ae :
      ({ω | ε < (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun j => |∑ i ∈ Finset.range j, X i ω|)} : Set Ω) =ᵐ[μ]
      {ω | ε < (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun j => |∑ i ∈ Finset.range j, Y i ω|)} := by
    have hall : ∀ᵐ ω ∂μ, ∀ i, X i ω = Y i ω := ae_all_iff.mpr hXY
    filter_upwards [hall] with ω hω
    simp [hω]
  have hrhs_eq : (∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ) =
      ∑ i ∈ Finset.range n, ∫ ω, Y i ω ^ 2 ∂μ := by
    refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
    filter_upwards [hXY i] with ω hω
    rw [hω]
  rw [measure_congr hset_ae, hrhs_eq]
  exact kolmogorov_maximal_ineq_of_measurable n hY_indep hY_meas hY_L2 hY_mean hε

/-- PSE Theorem 7.13.
Kolmogorov's Maximal Inequality over `1 ≤ j ≤ n` (`Finset.Icc 1 n`), matching the printed index
set `\max_{1 ≤ j ≤ n} |∑_{i=1}^j X_i| > ε` for `n ≥ 1`. -/
theorem kolmogorov_maximal_ineq_Icc
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {n : ℕ} (hn : 1 ≤ n) (hindep : iIndepFun X μ)
    (hL2 : ∀ i, MemLp (X i) 2 μ) (hmean : ∀ i, μ[X i] = 0) {ε : ℝ} (hε : 0 < ε) :
    μ {ω | ε < (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn)
        (fun j => |∑ i ∈ Finset.range j, X i ω|)} ≤
      ENNReal.ofReal (ε⁻¹ ^ 2 * ∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ) := by
  have hset : {ω | ε < (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn)
      (fun j => |∑ i ∈ Finset.range j, X i ω|)} =
    {ω | ε < (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun j => |∑ i ∈ Finset.range j, X i ω|)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.lt_sup'_iff, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨j, ⟨_, hjn⟩, hj⟩
      exact ⟨j, Nat.lt_succ_of_le hjn, hj⟩
    · rintro ⟨j, hjn, hj⟩
      have hj1 : 1 ≤ j := by
        by_contra hj0
        have hjeq : j = 0 := by omega
        simp only [hjeq, Finset.range_zero, Finset.sum_empty, abs_zero] at hj
        linarith
      exact ⟨j, ⟨hj1, Nat.lt_succ_iff.mp hjn⟩, hj⟩
  rw [hset]
  exact kolmogorov_maximal_ineq n hindep hL2 hmean hε

end Hansen_PSE.Common
