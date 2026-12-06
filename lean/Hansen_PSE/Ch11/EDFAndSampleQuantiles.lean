import Hansen_PSE.Ch08.CLTAndContinuousMapping
import StatLean.AsymptoticStatistics.EmpiricalProcess.EmpiricalDistribution
import StatLean.MultipleTesting.ForMathlib.OrderStatistics
import StatLean.HypothesisTesting.ForMathlib.QuantileFunction
import Mathlib.Probability.StrongLaw

/-!
Chapter 11, Sections 11.12-11.13: Empirical Distribution Function and Sample Quantiles.

Formalizes `Result 11.12`, `Theorem 11.5`, `Theorem 11.6`, and `Result 11.13` of Hansen (2022),
*Probability and Statistics for Economists*.
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal Topology

namespace Hansen_PSE.Ch11

open Hansen_PSE.Common

/-! ### Section 11.12: Empirical Distribution Function (`Result 11.12` and `Theorem 11.5`) -/

/-- PSE Result (11.12 pointwise EDF consistency).
Multivariate empirical distribution function `F_n(x) = n⁻¹ ∑_{i<n} 1{X_i ∈ ∏_j (-∞, x_j]}`
(Definition 11.12, equation 11.3). -/
def orthantEDF {Ω : Type*} {m : ℕ}
    (X : ℕ → Ω → (Fin m → ℝ)) (n : ℕ) (ω : Ω) (x : Fin m → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
    (Set.pi Set.univ fun j => Set.Iic (x j)).indicator (fun _ => (1 : ℝ)) (X i ω)

/-- PSE Result (11.12 pointwise EDF consistency).
Multivariate cumulative distribution function `F(x) = P.real {ω | X_0 ω ∈ ∏_j (-∞, x_j]}`
(Definition 11.12). -/
def orthantCDF {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (X : ℕ → Ω → (Fin m → ℝ)) (P : Measure Ω) (x : Fin m → ℝ) : ℝ :=
  P.real {ω | X 0 ω ∈ Set.pi Set.univ fun j => Set.Iic (x j)}

/-- PSE Result (11.12 pointwise EDF consistency).
Pointwise almost-sure and in-probability consistency of the multivariate EDF `F_n(x)` to `F(x)`
for i.i.d. observations `X_i ∈ ℝ^m`. -/
theorem result_11_12_pointwise_edf_consistency
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ} {X : ℕ → Ω → (Fin m → ℝ)}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (x : Fin m → ℝ) :
    (∀ᵐ ω ∂P, Tendsto (fun n => orthantEDF X n ω x) atTop (𝓝 (orthantCDF X P x))) ∧
      TendstoInMeasure P (fun n ω => orthantEDF X n ω x) atTop (fun _ => orthantCDF X P x) := by
  let A : Set (Fin m → ℝ) := Set.pi Set.univ fun j => Set.Iic (x j)
  have hA_meas : MeasurableSet A := MeasurableSet.univ_pi fun _ => measurableSet_Iic
  let g : (Fin m → ℝ) → ℝ := A.indicator (fun _ => (1 : ℝ))
  have hg_meas : Measurable g := measurable_const.indicator hA_meas
  let Y : ℕ → Ω → ℝ := fun i ω => g (X i ω)
  have hY_indep : Pairwise fun i j => IndepFun (Y i) (Y j) P :=
    fun i j hij => (hindep.indepFun hij).comp hg_meas hg_meas
  have hY_ident : ∀ i, IdentDistrib (Y i) (Y 0) P P := fun i => (hident i).comp hg_meas
  have hY0_aem : AEMeasurable (Y 0) P := hg_meas.comp_aemeasurable (hident 0).aemeasurable_fst
  have hY0_int : Integrable (Y 0) P :=
    Integrable.of_bound hY0_aem.aestronglyMeasurable 1 (ae_of_all P fun ω => by
      dsimp [Y, g]
      by_cases hmem : X 0 ω ∈ A
      · simp [Set.indicator_of_mem hmem]
      · simp [Set.indicator_of_notMem hmem])
  have hmean : P[Y 0] = orthantCDF X P x := by
    have hmap := integral_map (hident 0).aemeasurable_fst hg_meas.aestronglyMeasurable
    have hmap_val : ∫ u, g u ∂(P.map (X 0)) = (P.map (X 0)).real A := by
      dsimp [g]
      rw [integral_indicator_const _ hA_meas, smul_eq_mul, mul_one]
    have hmap_prob : (P.map (X 0)).real A = orthantCDF X P x := by
      dsimp [orthantCDF, measureReal_def]
      rw [Measure.map_apply_of_aemeasurable (hident 0).aemeasurable_fst hA_meas]
      rfl
    exact hmap.symm.trans (hmap_val.trans hmap_prob)
  have hslln := ProbabilityTheory.strong_law_ae_real Y hY0_int hY_indep hY_ident
  have hae : ∀ᵐ ω ∂P, Tendsto (fun n => orthantEDF X n ω x) atTop (𝓝 (orthantCDF X P x)) := by
    rw [← hmean]
    refine hslln.mono fun ω hω => ?_
    simpa only [orthantEDF, Y, g, A, div_eq_inv_mul] using hω
  have haesm : ∀ n : ℕ, AEStronglyMeasurable (fun ω => orthantEDF X n ω x) P := fun n =>
    ((Finset.aemeasurable_fun_sum _ fun i _ =>
      hg_meas.comp_aemeasurable (hident i).aemeasurable_fst).const_mul _).aestronglyMeasurable
  exact ⟨hae, tendstoInMeasure_of_tendsto_ae haesm hae⟩

/-- PSE Result (11.12 pointwise EDF consistency).
Univariate (`m = 1`) specialization connecting `AsymptoticStatistics.EmpiricalProcess.empiricalCDF`
to `cdf (P.map (X 0))`. -/
theorem result_11_12_pointwise_edf_consistency_1d
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (x : ℝ) :
    (∀ᵐ ω ∂P, Tendsto
      (fun n => AsymptoticStatistics.EmpiricalProcess.empiricalCDF n (fun i : Fin n => X i.val ω) x)
      atTop (𝓝 (cdf (P.map (X 0)) x))) ∧
    TendstoInMeasure P
      (fun n ω => AsymptoticStatistics.EmpiricalProcess.empiricalCDF n (fun i : Fin n => X i.val ω) x)
      atTop (fun _ => cdf (P.map (X 0)) x) := by
  let X1 : ℕ → Ω → (Fin 1 → ℝ) := fun i ω _ => X i ω
  have h1_meas : Measurable (fun u : ℝ => (fun _ : Fin 1 => u)) :=
    measurable_pi_iff.mpr fun _ => measurable_id
  have hX1_indep : iIndepFun X1 P := hindep.comp _ (fun _ => h1_meas)
  have hX1_ident : ∀ i, IdentDistrib (X1 i) (X1 0) P P := fun i => (hident i).comp h1_meas
  obtain ⟨hae, hinm⟩ := result_11_12_pointwise_edf_consistency hX1_indep hX1_ident (fun _ => x)
  have : IsProbabilityMeasure (P.map (X 0)) :=
    isProbabilityMeasure_map_of_aemeasurable (hident 0).aemeasurable_fst
  have hcdf_eq : orthantCDF X1 P (fun _ => x) = cdf (P.map (X 0)) x := by
    rw [cdf_eq_real, measureReal_def,
      Measure.map_apply_of_aemeasurable (hident 0).aemeasurable_fst measurableSet_Iic]
    dsimp [orthantCDF, X1, measureReal_def]
    congr 2
    ext ω
    simp [Pi.le_def]
  have hedf_eq : ∀ (n : ℕ) (ω : Ω),
      orthantEDF X1 n ω (fun _ => x) =
        AsymptoticStatistics.EmpiricalProcess.empiricalCDF n (fun i : Fin n => X i.val ω) x := by
    intro n ω
    simp only [orthantEDF, AsymptoticStatistics.EmpiricalProcess.empiricalCDF,
      AsymptoticStatistics.EmpiricalProcess.empiricalAvg,
      AsymptoticStatistics.EmpiricalProcess.halfLineIndicator, X1]
    rw [← Fin.sum_univ_eq_sum_range
      (fun i => (Set.pi Set.univ fun _ : Fin 1 => Set.Iic x).indicator (fun _ => (1 : ℝ))
        (fun _ => X i ω)) n]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hle : X i.val ω ≤ x <;> simp [Pi.le_def, hle]
  rw [hcdf_eq] at hae hinm
  simp_rw [hedf_eq] at hae hinm
  exact ⟨hae, hinm⟩

lemma orthantCDF_nonneg {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (X : ℕ → Ω → (Fin m → ℝ)) (P : Measure Ω) (x : Fin m → ℝ) :
    0 ≤ orthantCDF X P x :=
  measureReal_nonneg

lemma orthantCDF_le_one {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (X : ℕ → Ω → (Fin m → ℝ)) (P : Measure Ω) [IsProbabilityMeasure P] (x : Fin m → ℝ) :
    orthantCDF X P x ≤ 1 := by
  dsimp [orthantCDF, measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

/-- PSE Theorem 11.5.
Pointwise asymptotic normality of the multivariate EDF: for i.i.d. `X_i ∈ ℝ^m` and fixed `x`,
with `p = orthantCDF X P x ∈ [0, 1]`, `√n * (F_n(x) - p) ⇝ gaussianReal 0 ⟨p * (1 - p), _⟩`
(including the degenerate boundary cases `p ∈ {0, 1}`). -/
theorem theorem_11_5
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {m : ℕ} {X : ℕ → Ω → (Fin m → ℝ)}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (x : Fin m → ℝ)
    {Y : Ω' → ℝ}
    (hY : HasLaw Y (gaussianReal 0
      ⟨orthantCDF X P x * (1 - orthantCDF X P x),
        mul_nonneg (orthantCDF_nonneg X P x) (sub_nonneg.mpr (orthantCDF_le_one X P x))⟩) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt (n : ℝ) * (orthantEDF X n ω x - orthantCDF X P x))
      atTop Y (fun _ => P) P' := by
  let A : Set (Fin m → ℝ) := Set.pi Set.univ fun j => Set.Iic (x j)
  have hA_meas : MeasurableSet A := MeasurableSet.univ_pi fun _ => measurableSet_Iic
  let g : (Fin m → ℝ) → ℝ := A.indicator (fun _ => (1 : ℝ))
  have hg_meas : Measurable g := measurable_const.indicator hA_meas
  let Z : ℕ → Ω → ℝ := fun i ω => g (X i ω)
  have hZ_indep : iIndepFun Z P := hindep.comp _ (fun _ => hg_meas)
  have hZ_ident : ∀ i, IdentDistrib (Z i) (Z 0) P P := fun i => (hident i).comp hg_meas
  have hZ0_aem : AEMeasurable (Z 0) P := hg_meas.comp_aemeasurable (hident 0).aemeasurable_fst
  have hZ0_L2 : MemLp (Z 0) 2 P :=
    MemLp.of_bound hZ0_aem.aestronglyMeasurable 1 (ae_of_all P fun ω => by
      dsimp [Z, g]
      by_cases hmem : X 0 ω ∈ A <;> simp [hmem])
  have hmean : P[Z 0] = orthantCDF X P x := by
    have hmap := integral_map (hident 0).aemeasurable_fst hg_meas.aestronglyMeasurable
    have hmap_val : ∫ u, g u ∂(P.map (X 0)) = (P.map (X 0)).real A := by
      dsimp [g]
      rw [integral_indicator_const _ hA_meas, smul_eq_mul, mul_one]
    have hmap_prob : (P.map (X 0)).real A = orthantCDF X P x := by
      dsimp [orthantCDF, measureReal_def]
      rw [Measure.map_apply_of_aemeasurable (hident 0).aemeasurable_fst hA_meas]
      rfl
    exact hmap.symm.trans (hmap_val.trans hmap_prob)
  have hsq_eq : (Z 0 ^ 2 : Ω → ℝ) = Z 0 := by
    ext ω
    change (Z 0 ω) ^ 2 = Z 0 ω
    dsimp [Z, g]
    by_cases hmem : X 0 ω ∈ A <;> simp [hmem]
  have hvar : Var[Z 0; P] = orthantCDF X P x * (1 - orthantCDF X P x) := by
    rw [variance_eq_sub hZ0_L2, hsq_eq, hmean]
    ring
  have hnn : (Var[Z 0; P]).toNNReal =
      ⟨orthantCDF X P x * (1 - orthantCDF X P x),
        mul_nonneg (orthantCDF_nonneg X P x) (sub_nonneg.mpr (orthantCDF_le_one X P x))⟩ := by
    apply NNReal.eq
    rw [hvar, Real.coe_toNNReal _
      (mul_nonneg (orthantCDF_nonneg X P x) (sub_nonneg.mpr (orthantCDF_le_one X P x)))]
    rfl
  have hY' : HasLaw Y (gaussianReal 0 (Var[Z 0; P]).toNNReal) P' := by rwa [hnn]
  have hclt := Hansen_PSE.Ch08.theorem_8_3 hZ_indep hZ_ident hZ0_L2 hY'
  refine hclt.congr (fun n => ae_of_all P fun ω => ?_) (EventuallyEq.refl _ _)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [orthantEDF]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsn_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
    dsimp [orthantEDF, Z, g, A]
    rw [hmean]
    field_simp [hn_pos.ne', hsn_ne]
    rw [hsq]

/-! ### Section 11.13: Sample Quantiles, Equivariance, Consistency, and Asymptotic Normality -/

/-- PSE Theorem 11.6.
Bounds `1 ≤ ⌈n α⌉ ≤ n` for `n ≥ 1` and `α ∈ (0, 1]`. -/
lemma ceil_mul_mem_Icc {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    1 ≤ Nat.ceil ((n : ℝ) * α) ∧ Nat.ceil ((n : ℝ) * α) ≤ n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨Nat.ceil_pos.mpr (mul_pos hn_pos hα.1), Nat.ceil_le.mpr ?_⟩
  calc (n : ℝ) * α ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left hα.2 hn_pos.le
    _ = (n : ℝ) := mul_one _

/-- PSE Theorem 11.6.
Cardinality invariance of level filters under `orderStat` sorting. -/
lemma card_filter_eq_card_filter_orderStat {n : ℕ} (x : Fin n → ℝ) (p : ℝ → Prop)
    [DecidablePred p] :
    (Finset.univ.filter fun i : Fin n => p (x i)).card =
      (Finset.univ.filter fun k : Fin n => p (StatLean.MultipleTesting.orderStat x k)).card := by
  let σ : Equiv.Perm (Fin n) := Tuple.sort x
  have hmap : (Finset.univ.filter fun k : Fin n => p (StatLean.MultipleTesting.orderStat x k)).map
      σ.toEmbedding = Finset.univ.filter fun i : Fin n => p (x i) := by
    ext i
    rw [Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨k, hk, hσk⟩
      rw [Finset.mem_filter] at hk
      rw [Equiv.toEmbedding_apply] at hσk
      exact ⟨Finset.mem_univ i, hσk ▸ hk.2⟩
    · rintro ⟨_, hi⟩
      refine ⟨σ.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, σ.apply_symm_apply i⟩
      dsimp [StatLean.MultipleTesting.orderStat]
      change p (x (σ (σ.symm i)))
      rwa [σ.apply_symm_apply i]
  rw [← hmap, Finset.card_map]

/-- PSE Theorem 11.6.
Exact Galois characterization of `orderStat` via the empirical CDF:
for `1 ≤ n`, `r : Fin n`, and `t : ℝ`, `orderStat x r ≤ t ↔ (r + 1) / n ≤ empiricalCDF n x t`. -/
lemma orderStat_le_iff_le_empiricalCDF {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) (r : Fin n) (t : ℝ) :
    StatLean.MultipleTesting.orderStat x r ≤ t ↔
      ((r.val + 1 : ℕ) : ℝ) / (n : ℝ) ≤
        AsymptoticStatistics.EmpiricalProcess.empiricalCDF n x t := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [AsymptoticStatistics.EmpiricalProcess.empiricalCDF_eq_count,
    card_filter_eq_card_filter_orderStat x (· ≤ t),
    ← Tuple.lt_card_le_iff_apply_le_of_monotone (StatLean.MultipleTesting.orderStat_monotone x)]
  have hnat : (r : ℕ) < (Finset.univ.filter fun k : Fin n =>
      StatLean.MultipleTesting.orderStat x k ≤ t).card ↔
      r.val + 1 ≤ (Finset.univ.filter fun k : Fin n =>
        StatLean.MultipleTesting.orderStat x k ≤ t).card := Nat.lt_iff_add_one_le
  rw [hnat, ← Nat.cast_le (α := ℝ), div_le_iff₀ hn_pos]
  constructor
  · intro h
    calc ((r.val + 1 : ℕ) : ℝ) ≤ _ := h
      _ = ((n : ℝ)⁻¹ * _) * (n : ℝ) := by field_simp [hn_pos.ne']
  · intro h
    calc _ = ((n : ℝ)⁻¹ * _) * (n : ℝ) := by field_simp [hn_pos.ne']
      _ ≥ ((r.val + 1 : ℕ) : ℝ) := h

/-- PSE Theorem 11.6.
Exact order-statistic representation of the Type-1 empirical quantile: for `n ≥ 1`, `α ∈ (0, 1]`,
`x : Fin n → ℝ`, and `j = ⌈n α⌉`,
`sInf {t | α ≤ empiricalCDF n x t} = orderStat x ⟨j - 1, _⟩`. -/
theorem theorem_11_6 {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (x : Fin n → ℝ) :
    sInf {t : ℝ | α ≤ AsymptoticStatistics.EmpiricalProcess.empiricalCDF n x t} =
      StatLean.MultipleTesting.orderStat x
        ⟨Nat.ceil ((n : ℝ) * α) - 1,
          (Nat.sub_lt (ceil_mul_mem_Icc hn hα).1 one_pos).trans_le
            (ceil_mul_mem_Icc hn hα).2⟩ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨hj1, hjn⟩ := ceil_mul_mem_Icc hn hα
  set j := Nat.ceil ((n : ℝ) * α)
  let idx : Fin n := ⟨j - 1, (Nat.sub_lt hj1 one_pos).trans_le hjn⟩
  have hidx_succ : idx.val + 1 = j := Nat.sub_add_cancel hj1
  apply IsLeast.csInf_eq
  refine ⟨?_, fun t ht => ?_⟩
  · -- Membership: `α ≤ (j : ℝ) / n ≤ empiricalCDF n x (orderStat x idx)`
    change α ≤ AsymptoticStatistics.EmpiricalProcess.empiricalCDF n x
      (StatLean.MultipleTesting.orderStat x idx)
    have h1 : ((idx.val + 1 : ℕ) : ℝ) / (n : ℝ) ≤
        AsymptoticStatistics.EmpiricalProcess.empiricalCDF n x
          (StatLean.MultipleTesting.orderStat x idx) :=
      (orderStat_le_iff_le_empiricalCDF hn x idx _).mp le_rfl
    rw [hidx_succ] at h1
    have h2 : α ≤ (j : ℝ) / (n : ℝ) := (le_div_iff₀' hn_pos).mpr (Nat.le_ceil _)
    exact h2.trans h1
  · -- Lower bound: if `t < orderStat x idx`, then `empiricalCDF n x t ≤ (j - 1) / n < α`
    by_contra hnot
    have hnot_le : ¬ (((idx.val + 1 : ℕ) : ℝ) / (n : ℝ) ≤
        AsymptoticStatistics.EmpiricalProcess.empiricalCDF n x t) :=
      mt (orderStat_le_iff_le_empiricalCDF hn x idx t).mpr hnot
    rw [hidx_succ, AsymptoticStatistics.EmpiricalProcess.empiricalCDF_eq_count] at hnot_le
    set C := (Finset.univ.filter fun i : Fin n => x i ≤ t).card
    have hC_lt_j : C < j := by
      by_contra hjC
      have hjC' : (j : ℝ) ≤ (C : ℝ) := by exact_mod_cast not_lt.mp hjC
      have hle : (j : ℝ) / (n : ℝ) ≤ (n : ℝ)⁻¹ * (C : ℝ) := by
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left hjC' (inv_nonneg.mpr hn_pos.le)
      exact hnot_le hle
    have hC_le : C ≤ j - 1 := Nat.le_sub_one_of_lt hC_lt_j
    have hjm1_lt : ((j - 1 : ℕ) : ℝ) < (n : ℝ) * α :=
      Nat.lt_ceil.mp (Nat.sub_lt hj1 one_pos)
    have hedf_lt : AsymptoticStatistics.EmpiricalProcess.empiricalCDF n x t < α := by
      rw [AsymptoticStatistics.EmpiricalProcess.empiricalCDF_eq_count]
      calc (n : ℝ)⁻¹ * (C : ℝ) ≤ (n : ℝ)⁻¹ * ((j - 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hC_le) (inv_nonneg.mpr hn_pos.le)
        _ < (n : ℝ)⁻¹ * ((n : ℝ) * α) :=
            mul_lt_mul_of_pos_left hjm1_lt (inv_pos.mpr hn_pos)
        _ = α := inv_mul_cancel_left₀ hn_pos.ne' α
    exact not_lt_of_ge ht hedf_lt

/-- PSE Result (11.13 quantile equivariance).
Nonemptiness and bounded-below property of `{x | α ≤ cdf μ x}` for `α ∈ (0, 1)`. -/
lemma cdf_quantile_nonempty_bddBelow (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    {x : ℝ | α ≤ cdf μ x}.Nonempty ∧ BddBelow {x : ℝ | α ≤ cdf μ x} := by
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx⟩ := ((tendsto_cdf_atTop μ).eventually (Ioi_mem_nhds hα.2)).exists
    exact ⟨x, hx.le⟩
  · obtain ⟨a, ha⟩ := eventually_atBot.mp ((tendsto_cdf_atBot μ).eventually (Iio_mem_nhds hα.1))
    refine ⟨a, fun x hx => ?_⟩
    by_contra hlt
    exact not_lt_of_ge hx ((monotone_cdf μ (not_le.mp hlt).le).trans_lt (ha a le_rfl))

/-- PSE Result (11.13 quantile equivariance).
Part (a): Population quantile equivariance under monotone left-continuous transformations:
for `α ∈ (0, 1)`, `Y` a.e.-measurable, and `h : ℝ → ℝ` `Monotone` and left-continuous
(`∀ y, ContinuousWithinAt h (Iic y) y`),
`quantile (cdf (P.map (h ∘ Y))) α = h (quantile (cdf (P.map Y)) α)`. -/
theorem result_11_13_quantile_equivariance_part1
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : AEMeasurable Y P)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {h : ℝ → ℝ} (hh_mono : Monotone h)
    (hh_lc : ∀ y : ℝ, ContinuousWithinAt h (Set.Iic y) y) :
    StatLean.HypothesisTesting.quantile (cdf (P.map (h ∘ Y))) α =
      h (StatLean.HypothesisTesting.quantile (cdf (P.map Y)) α) := by
  have hh_meas : Measurable h := hh_mono.measurable
  have hhY_aem : AEMeasurable (h ∘ Y) P := hh_meas.comp_aemeasurable hY
  have : IsProbabilityMeasure (P.map Y) := isProbabilityMeasure_map_of_aemeasurable hY
  have : IsProbabilityMeasure (P.map (h ∘ Y)) := isProbabilityMeasure_map_of_aemeasurable hhY_aem
  set F_Y := cdf (P.map Y)
  set F_W := cdf (P.map (h ∘ Y))
  obtain ⟨hne_Y, hbdd_Y⟩ := cdf_quantile_nonempty_bddBelow (P.map Y) hα
  obtain ⟨hne_W, hbdd_W⟩ := cdf_quantile_nonempty_bddBelow (P.map (h ∘ Y)) hα
  set qY := StatLean.HypothesisTesting.quantile F_Y α
  set qW := StatLean.HypothesisTesting.quantile F_W α
  have hgal_Y : ∀ x, qY ≤ x ↔ α ≤ F_Y x := fun x =>
    StatLean.HypothesisTesting.quantile_le_iff (monotone_cdf _)
      (fun y => (cdf (P.map Y)).right_continuous y) hne_Y hbdd_Y
  have hgal_W : ∀ w, qW ≤ w ↔ α ≤ F_W w := fun w =>
    StatLean.HypothesisTesting.quantile_le_iff (monotone_cdf _)
      (fun y => (cdf (P.map (h ∘ Y))).right_continuous y) hne_W hbdd_W
  refine le_antisymm ?_ ?_
  · -- `qW ≤ h qY`:
    rw [hgal_W]
    have hα_le : α ≤ F_Y qY := (hgal_Y qY).mp le_rfl
    refine hα_le.trans ?_
    dsimp [F_Y, F_W]
    rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def,
      Measure.map_apply_of_aemeasurable hY measurableSet_Iic,
      Measure.map_apply_of_aemeasurable hhY_aem measurableSet_Iic]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω (hω : Y ω ≤ qY) => hh_mono hω)
  · -- `h qY ≤ qW`: show `h qY ≤ w` for every `w` with `α ≤ F_W w`:
    refine le_csInf hne_W fun w hw => ?_
    let A : Set ℝ := {y : ℝ | h y ≤ w}
    have hA_meas : MeasurableSet A := measurableSet_Iic.preimage hh_meas
    have hFW_eq : F_W w = P.real (Y ⁻¹' A) := by
      dsimp [F_W]
      rw [cdf_eq_real, measureReal_def, Measure.map_apply_of_aemeasurable hhY_aem measurableSet_Iic]
      rfl
    have hA_ne : A.Nonempty := by
      by_contra hA_empty
      rw [Set.not_nonempty_iff_eq_empty] at hA_empty
      have h0 : F_W w = 0 := by rw [hFW_eq, hA_empty, Set.preimage_empty, measureReal_empty]
      have hw' : α ≤ F_W w := hw
      linarith [hα.1, hw', h0]
    by_cases hA_bdd : BddAbove A
    · set y_star := sSup A
      have hsub : A ⊆ Set.Iic y_star := fun y hy => le_csSup hA_bdd hy
      have hα_ystar : α ≤ F_Y y_star := by
        calc α ≤ F_W w := hw
          _ = P.real (Y ⁻¹' A) := hFW_eq
          _ ≤ P.real (Y ⁻¹' Set.Iic y_star) := measureReal_mono (Set.preimage_mono hsub)
          _ = F_Y y_star := by
            symm
            dsimp [F_Y]
            rw [cdf_eq_real, measureReal_def, Measure.map_apply_of_aemeasurable hY measurableSet_Iic]
            rfl
      have hqY_le : qY ≤ y_star := (hgal_Y y_star).mpr hα_ystar
      -- Left-continuity of `h` at `y_star` gives `h y_star ≤ w`:
      have hlub : IsLUB A y_star := Real.isLUB_sSup hA_ne hA_bdd
      have : (𝓝[A] y_star).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (hlub.mem_closure hA_ne)
      have htend : Tendsto h (𝓝[A] y_star) (𝓝 (h y_star)) :=
        (hh_lc y_star).mono_left (nhdsWithin_mono y_star hsub)
      have hh_ystar : h y_star ≤ w := by
        refine le_of_tendsto htend ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact hy
      exact (hh_mono hqY_le).trans hh_ystar
    · obtain ⟨y, hyA, hlt⟩ := not_bddAbove_iff.mp hA_bdd qY
      exact (hh_mono hlt.le).trans hyA

/-- PSE Result (11.13 quantile equivariance).
Part (b): Sample Type-1 quantile equivariance for ANY `Monotone` transformation `h : ℝ → ℝ`
(without requiring left-continuity): for `n ≥ 1`, `α ∈ (0, 1]`, and `y : Fin n → ℝ`,
`quantile (empiricalCDF n (h ∘ y)) α = h (quantile (empiricalCDF n y) α)`. -/
theorem result_11_13_quantile_equivariance_part2
    {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    {h : ℝ → ℝ} (hh_mono : Monotone h) (y : Fin n → ℝ) :
    StatLean.HypothesisTesting.quantile
        (AsymptoticStatistics.EmpiricalProcess.empiricalCDF n (h ∘ y)) α =
      h (StatLean.HypothesisTesting.quantile
        (AsymptoticStatistics.EmpiricalProcess.empiricalCDF n y) α) := by
  change sInf {t | α ≤ AsymptoticStatistics.EmpiricalProcess.empiricalCDF n (h ∘ y) t} =
    h (sInf {t | α ≤ AsymptoticStatistics.EmpiricalProcess.empiricalCDF n y t})
  rw [theorem_11_6 hn hα (h ∘ y), theorem_11_6 hn hα y]
  have hsort_eq : (h ∘ y) ∘ Tuple.sort (h ∘ y) = (h ∘ y) ∘ Tuple.sort y :=
    Tuple.unique_monotone (Tuple.monotone_sort (h ∘ y)) (hh_mono.comp (Tuple.monotone_sort y))
  exact congrFun hsort_eq _

/-- PSE Result (11.13 quantile equivariance).
Combined population (under `Monotone` + left-continuity) and Type-1 sample (under `Monotone` alone)
quantile equivariance. -/
theorem result_11_13_quantile_equivariance
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : AEMeasurable Y P) {h : ℝ → ℝ} (hh_mono : Monotone h) :
    (∀ {α : ℝ}, α ∈ Set.Ioo (0 : ℝ) 1 → (∀ y : ℝ, ContinuousWithinAt h (Set.Iic y) y) →
      StatLean.HypothesisTesting.quantile (cdf (P.map (h ∘ Y))) α =
        h (StatLean.HypothesisTesting.quantile (cdf (P.map Y)) α)) ∧
    (∀ {n : ℕ}, 1 ≤ n → ∀ {α : ℝ}, α ∈ Set.Ioc (0 : ℝ) 1 → ∀ y : Fin n → ℝ,
      StatLean.HypothesisTesting.quantile
          (AsymptoticStatistics.EmpiricalProcess.empiricalCDF n (h ∘ y)) α =
        h (StatLean.HypothesisTesting.quantile
          (AsymptoticStatistics.EmpiricalProcess.empiricalCDF n y) α)) := by
  refine ⟨fun hα hlc => result_11_13_quantile_equivariance_part1 hY hα hh_mono hlc, ?_⟩
  intro n hn α hα y
  exact result_11_13_quantile_equivariance_part2 hn hα hh_mono y

/-- PSE Result (11.13 quantile equivariance).
Population equivariance characterizes left-continuity (both directions of the iff): for
`α ∈ (0, 1)` and `Monotone h`, `q^{h(Y)}(α) = h(q^Y(α))` for every probability law of `Y` on `ℝ`
iff `h` is left-continuous. Necessity: at a left jump `y₀`, the law `Uniform(y₀ - α, y₀ + 1 - α]`
has `q^Y(α) = y₀` while `q^{h(Y)}(α) ≤ leftLim h y₀ < h y₀`. -/
theorem result_11_13_quantile_equivariance_iff
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {h : ℝ → ℝ} (hh_mono : Monotone h) :
    (∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      StatLean.HypothesisTesting.quantile (cdf (μ.map h)) α =
        h (StatLean.HypothesisTesting.quantile (cdf μ) α)) ↔
    (∀ y : ℝ, ContinuousWithinAt h (Set.Iic y) y) := by
  constructor
  · intro hall y₀
    by_contra hlc
    have hlc' : ¬ ContinuousWithinAt h (Set.Iio y₀) y₀ := by
      rwa [continuousWithinAt_Iio_iff_Iic]
    have hL_ne : Function.leftLim h y₀ ≠ h y₀ :=
      fun heq => hlc' (hh_mono.continuousWithinAt_Iio_iff_leftLim_eq.mpr heq)
    have hL_lt : Function.leftLim h y₀ < h y₀ :=
      lt_of_le_of_ne (hh_mono.leftLim_le le_rfl) hL_ne
    set L := Function.leftLim h y₀ with hL_def
    set a : ℝ := y₀ - α with ha
    set μ : Measure ℝ := volume.restrict (Set.Ioc a (a + 1)) with hμ_def
    have hμ_prob : IsProbabilityMeasure μ := ⟨by
      rw [hμ_def, Measure.restrict_apply_univ, Real.volume_Ioc]
      simp⟩
    have hh_meas : Measurable h := hh_mono.measurable
    have : IsProbabilityMeasure (μ.map h) :=
      isProbabilityMeasure_map_of_aemeasurable hh_meas.aemeasurable
    have hcdf_lt : ∀ t, t < y₀ → cdf μ t < α := by
      intro t ht
      have h1 : μ (Set.Iic t) ≤ ENNReal.ofReal (t - a) := by
        rw [hμ_def, Measure.restrict_apply measurableSet_Iic, ← Real.volume_Ioc]
        exact measure_mono fun x hx => ⟨hx.2.1, hx.1⟩
      have h2 : (μ (Set.Iic t)).toReal ≤ max (t - a) 0 :=
        (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans_eq ENNReal.toReal_ofReal'
      have h3 : t - a < α := by rw [ha]; linarith
      rw [cdf_eq_real, measureReal_def]
      exact h2.trans_lt (max_lt h3 hα.1)
    have hcdf_y₀ : α ≤ cdf μ y₀ := by
      have h1 : ENNReal.ofReal α ≤ μ (Set.Iic y₀) := by
        rw [hμ_def, Measure.restrict_apply measurableSet_Iic]
        have hvol : ENNReal.ofReal α = volume (Set.Ioc a y₀) := by
          rw [Real.volume_Ioc, ha]; congr 1; ring
        rw [hvol]
        refine measure_mono fun x hx => ⟨hx.2, hx.1, ?_⟩
        have := hx.2
        rw [ha]; linarith [hα.2]
      rw [cdf_eq_real, measureReal_def]
      calc α = (ENNReal.ofReal α).toReal := (ENNReal.toReal_ofReal hα.1.le).symm
        _ ≤ (μ (Set.Iic y₀)).toReal := ENNReal.toReal_mono (measure_ne_top _ _) h1
    have hcdf_W : α ≤ cdf (μ.map h) L := by
      have h1 : ENNReal.ofReal α ≤ (μ.map h) (Set.Iic L) := by
        rw [Measure.map_apply hh_meas measurableSet_Iic, hμ_def,
          Measure.restrict_apply (hh_meas measurableSet_Iic)]
        have hvol : ENNReal.ofReal α = volume (Set.Ioo a y₀) := by
          rw [Real.volume_Ioo, ha]; congr 1; ring
        rw [hvol]
        refine measure_mono fun x hx => ⟨?_, hx.1, ?_⟩
        · exact hh_mono.le_leftLim hx.2
        · have := hx.2
          rw [ha]; linarith [hα.2]
      rw [cdf_eq_real, measureReal_def]
      calc α = (ENNReal.ofReal α).toReal := (ENNReal.toReal_ofReal hα.1.le).symm
        _ ≤ ((μ.map h) (Set.Iic L)).toReal := ENNReal.toReal_mono (measure_ne_top _ _) h1
    obtain ⟨hne_Y, hbdd_Y⟩ := cdf_quantile_nonempty_bddBelow μ hα
    obtain ⟨hne_W, hbdd_W⟩ := cdf_quantile_nonempty_bddBelow (μ.map h) hα
    have hgal_Y : ∀ x, StatLean.HypothesisTesting.quantile (cdf μ) α ≤ x ↔ α ≤ cdf μ x :=
      fun x => StatLean.HypothesisTesting.quantile_le_iff (monotone_cdf _)
        (fun y => (cdf μ).right_continuous y) hne_Y hbdd_Y
    have hgal_W : ∀ x, StatLean.HypothesisTesting.quantile (cdf (μ.map h)) α ≤ x ↔
        α ≤ cdf (μ.map h) x :=
      fun x => StatLean.HypothesisTesting.quantile_le_iff (monotone_cdf _)
        (fun y => (cdf (μ.map h)).right_continuous y) hne_W hbdd_W
    have hqY : StatLean.HypothesisTesting.quantile (cdf μ) α = y₀ := by
      refine le_antisymm ((hgal_Y y₀).mpr hcdf_y₀) ?_
      by_contra hlt
      exact absurd ((hgal_Y _).mp le_rfl) (not_le.mpr (hcdf_lt _ (not_le.mp hlt)))
    have hqW : StatLean.HypothesisTesting.quantile (cdf (μ.map h)) α ≤ L := (hgal_W L).mpr hcdf_W
    have heq := hall μ
    rw [hqY] at heq
    linarith
  · intro hlc μ _
    simpa using result_11_13_quantile_equivariance_part1 (P := μ) (Y := id) aemeasurable_id hα
      hh_mono hlc

end Hansen_PSE.Ch11
