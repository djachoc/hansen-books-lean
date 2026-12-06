import Hansen_PSE.Ch07.ConvergenceAndWeakLaws
import Hansen_PSE.Ch11.EDFAndSampleQuantiles
import StatLean.AsymptoticStatistics.EmpiricalProcess.HalfLineQuantile
import StatLean.AsymptoticStatistics.EmpiricalProcess.TriangularLindeberg
import StatLean.HypothesisTesting.Bootstrap.Consistency
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
Chapter 11, Section 11.13: Sample Quantile Consistency and Asymptotic Normality.

Formalizes `Theorem 11.7`, `Theorem 11.8` (including `upperQuantile` and `TendstoInProbInterval`),
and `Theorem 11.9` (both general order-statistic sandwich and Type-1 empirical quantile) of
Hansen (2022), *Probability and Statistics for Economists*.
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal Topology

namespace Hansen_PSE.Ch11

open Hansen_PSE.Common

/-- PSE Theorem 11.7.
Consistency in probability of the empirical quantile `q̂_n(α)` under local strict increase across `α`
(`∀ ε > 0, F(q - ε) < α < F(q + ε)`): `q̂_n(α) →_p q(α)`. -/
theorem theorem_11_7
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {α : ℝ} (_hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hstrict : ∀ ε > 0,
      cdf (P.map (X 0)) (StatLean.HypothesisTesting.quantile (cdf (P.map (X 0))) α - ε) < α ∧
        α < cdf (P.map (X 0)) (StatLean.HypothesisTesting.quantile (cdf (P.map (X 0))) α + ε)) :
    TendstoInMeasure P
      (fun (n : ℕ) ω => StatLean.HypothesisTesting.quantile
        (AsymptoticStatistics.EmpiricalProcess.empiricalCDF n (fun i : Fin n => X i.val ω)) α)
      atTop (fun _ => StatLean.HypothesisTesting.quantile (cdf (P.map (X 0))) α) := by
  set F := cdf (P.map (X 0))
  set q := StatLean.HypothesisTesting.quantile F α
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  set e := ε / 2
  have he : 0 < e := half_pos hε
  obtain ⟨hlow, hhigh⟩ := hstrict e he
  have h1_inm := (result_11_12_pointwise_edf_consistency_1d hindep hident (q - e)).2
  have h2_inm := (result_11_12_pointwise_edf_consistency_1d hindep hident (q + e)).2
  have h1_tail := (tendstoInMeasure_iff_norm.mp h1_inm) (α - F (q - e)) (sub_pos.mpr hlow)
  have h2_tail := (tendstoInMeasure_iff_norm.mp h2_inm) (F (q + e) - α) (sub_pos.mpr hhigh)
  have hsum : Tendsto
      (fun n =>
        P {ω | α - F (q - e) ≤
            ‖AsymptoticStatistics.EmpiricalProcess.empiricalCDF n
              (fun i : Fin n => X i.val ω) (q - e) - F (q - e)‖} +
        P {ω | F (q + e) - α ≤
            ‖AsymptoticStatistics.EmpiricalProcess.empiricalCDF n
              (fun i : Fin n => X i.val ω) (q + e) - F (q + e)‖})
      atTop (𝓝 0) := by
    simpa using h1_tail.add h2_tail
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) fun n => ?_
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  simp only [Set.mem_union, Set.mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
  set Fn := AsymptoticStatistics.EmpiricalProcess.empiricalCDF n (fun i : Fin n => X i.val ω)
  have hFn_mono : Monotone Fn := by
    intro u v huv
    simp only [Fn, AsymptoticStatistics.EmpiricalProcess.empiricalCDF_eq_count]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
    have hcard : (Finset.univ.filter fun i : Fin n => X i.val ω ≤ u).card ≤
        (Finset.univ.filter fun i : Fin n => X i.val ω ≤ v).card := by
      refine Finset.card_le_card fun i hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi.trans huv
    exact_mod_cast hcard
  by_contra hnot
  rcases not_or.mp hnot with ⟨hnot1, hnot2⟩
  have hFn_left : Fn (q - e) < α := by
    have hlt := not_le.mp hnot1
    linarith [(abs_lt.mp hlt).2]
  have hFn_right : α < Fn (q + e) := by
    have hlt := not_le.mp hnot2
    linarith [(abs_lt.mp hlt).1]
  have hlb : q - e ∈ lowerBounds {x : ℝ | α ≤ Fn x} := by
    intro x hx
    by_contra hlt
    exact not_lt_of_ge hx ((hFn_mono (not_le.mp hlt).le).trans_lt hFn_left)
  have hmem_up : q + e ∈ {x : ℝ | α ≤ Fn x} := hFn_right.le
  have hge : q - e ≤ StatLean.HypothesisTesting.quantile Fn α := le_csInf ⟨q + e, hmem_up⟩ hlb
  have hle : StatLean.HypothesisTesting.quantile Fn α ≤ q + e := csInf_le ⟨q - e, hlb⟩ hmem_up
  have habs : |StatLean.HypothesisTesting.quantile Fn α - q| ≤ e :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  dsimp [e] at habs
  linarith

/-- PSE Theorem 11.8.
Upper population quantile `q⁺(α) = sup {x : ℝ | μ.real (Iio x) ≤ α}` (Definition 11.13). -/
def upperQuantile (μ : Measure ℝ) (α : ℝ) : ℝ :=
  sSup {x : ℝ | μ.real (Set.Iio x) ≤ α}

/-- PSE Theorem 11.8.
Convergence in probability to an interval `[a, b]` (Definition 11.3):
`∀ ε > 0, P {ω | a - ε ≤ Z_n ω ∧ Z_n ω ≤ b + ε} → 1`. -/
def TendstoInProbInterval {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : ℕ → Ω → ℝ) (a b : ℝ) : Prop :=
  ∀ ε > 0, Tendsto (fun n => P {ω | a - ε ≤ Z n ω ∧ Z n ω ≤ b + ε}) atTop (𝓝 1)

/-- PSE Theorem 11.8.
Sanity properties of `upperQuantile μ α` for `α ∈ (0, 1)`:
`q(α) ≤ q⁺(α)`, `μ.real (Iio (q⁺(α))) ≤ α`, `x ≤ q⁺(α) ↔ μ.real (Iio x) ≤ α`, and
`∀ ε > 0, α < μ.real (Iio (q⁺(α) + ε))`. -/
theorem upperQuantile_spec (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    StatLean.HypothesisTesting.quantile (cdf μ) α ≤ upperQuantile μ α ∧
      μ.real (Set.Iio (upperQuantile μ α)) ≤ α ∧
      (∀ x : ℝ, x ≤ upperQuantile μ α ↔ μ.real (Set.Iio x) ≤ α) ∧
      (∀ ε > 0, α < μ.real (Set.Iio (upperQuantile μ α + ε))) := by
  let S : Set ℝ := {x : ℝ | μ.real (Set.Iio x) ≤ α}
  have hS_ne : S.Nonempty := by
    obtain ⟨x, hx⟩ := ((tendsto_cdf_atBot μ).eventually (Iio_mem_nhds hα.1)).exists
    refine ⟨x, ?_⟩
    calc μ.real (Set.Iio x) ≤ μ.real (Set.Iic x) := measureReal_mono Set.Iio_subset_Iic_self
      _ = cdf μ x := (cdf_eq_real μ x).symm
      _ ≤ α := hx.le
  have hS_bdd : BddAbove S := by
    obtain ⟨b, hb⟩ := eventually_atTop.mp ((tendsto_cdf_atTop μ).eventually (Ioi_mem_nhds hα.2))
    refine ⟨b + 1, fun x hx => ?_⟩
    by_contra hgt
    have hbx : b + 1 < x := not_le.mp hgt
    have hcb : α < cdf μ b := hb b le_rfl
    have hle : cdf μ b ≤ μ.real (Set.Iio x) := by
      rw [cdf_eq_real]
      exact measureReal_mono (Set.Iic_subset_Iio.mpr (by linarith))
    exact not_lt_of_ge hx (hcb.trans_le hle)
  set qp := upperQuantile μ α
  have hqp_mem : μ.real (Set.Iio qp) ≤ α := by
    have hlim_left : Tendsto (cdf μ) (𝓝[<] qp) (𝓝 (μ.real (Set.Iio qp))) := by
      have h1 := (monotone_cdf μ).tendsto_leftLim qp
      have hmeas : μ (Set.Iio qp) = ENNReal.ofReal (Function.leftLim (cdf μ) qp) := by
        conv_lhs => rw [← measure_cdf μ]
        rw [(cdf μ).measure_Iio (tendsto_cdf_atBot μ), sub_zero]
      have hnn : 0 ≤ Function.leftLim (cdf μ) qp :=
        (cdf_nonneg μ (qp - 1)).trans ((monotone_cdf μ).le_leftLim (sub_lt_self qp one_pos))
      have hval : Function.leftLim (cdf μ) qp = μ.real (Set.Iio qp) := by
        rw [measureReal_def, hmeas, ENNReal.toReal_ofReal hnn]
      rwa [hval] at h1
    refine le_of_tendsto hlim_left ?_
    filter_upwards [self_mem_nhdsWithin] with z (hz : z < qp)
    obtain ⟨x, hxS, hzx⟩ := (lt_csSup_iff hS_bdd hS_ne).mp hz
    calc cdf μ z = μ.real (Set.Iic z) := cdf_eq_real μ z
      _ ≤ μ.real (Set.Iio x) := measureReal_mono (Set.Iic_subset_Iio.mpr hzx)
      _ ≤ α := hxS
  have hgal_up : ∀ x : ℝ, x ≤ qp ↔ μ.real (Set.Iio x) ≤ α := by
    intro x
    refine ⟨fun hx => (measureReal_mono (Set.Iio_subset_Iio hx)).trans hqp_mem,
      fun hx => le_csSup hS_bdd hx⟩
  have hq_le_qp : StatLean.HypothesisTesting.quantile (cdf μ) α ≤ qp := by
    have hspec := AsymptoticStatistics.EmpiricalProcess.cdfQuantile_spec μ hα.1 hα.2
    exact (hgal_up _).mpr hspec.2
  have hstrict_up : ∀ ε > 0, α < μ.real (Set.Iio (qp + ε)) := by
    intro ε hε
    by_contra hle
    have h1 : qp + ε ≤ qp := (hgal_up (qp + ε)).mpr (not_lt.mp hle)
    linarith
  exact ⟨hq_le_qp, hqp_mem, hgal_up, hstrict_up⟩

/-- PSE Theorem 11.8.
Index bounds `2 ≤ j ≤ n - 1` (and hence `j - 2 < n` and `j < n`) for `j = ⌈n α⌉` whenever
`α ∈ (0, 1)` and `max (1 / α) (1 / (1 - α)) < n`. -/
lemma sandwich_ceil_bounds {n : ℕ} {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hn : max (1 / α) (1 / (1 - α)) < (n : ℝ)) :
    2 ≤ Nat.ceil ((n : ℝ) * α) ∧
      Nat.ceil ((n : ℝ) * α) ≤ n - 1 ∧
      Nat.ceil ((n : ℝ) * α) - 2 < n ∧
      Nat.ceil ((n : ℝ) * α) < n := by
  have h1α : 1 / α < (n : ℝ) := (le_max_left _ _).trans_lt hn
  have h1mα : 1 / (1 - α) < (n : ℝ) := (le_max_right _ _).trans_lt hn
  have h1_lt_nα : 1 < (n : ℝ) * α := by
    have h := mul_lt_mul_of_pos_right h1α hα.1
    rwa [one_div_mul_cancel hα.1.ne'] at h
  have h1_lt_nmα : 1 < (n : ℝ) * (1 - α) := by
    have hpos : 0 < 1 - α := sub_pos.mpr hα.2
    have h := mul_lt_mul_of_pos_right h1mα hpos
    rwa [one_div_mul_cancel hpos.ne'] at h
  have hn2 : 2 ≤ n := by
    have hn_gt1 : (1 : ℝ) < (n : ℝ) := by
      have h1_lt_inv : 1 < 1 / α := one_lt_one_div hα.1 hα.2
      exact h1_lt_inv.trans h1α
    have hnat : 1 < n := by exact_mod_cast hn_gt1
    omega
  set j := Nat.ceil ((n : ℝ) * α)
  have hj2 : 2 ≤ j := by
    have hlt : (1 : ℝ) < (j : ℝ) := h1_lt_nα.trans_le (Nat.le_ceil _)
    have hnat : 1 < j := by exact_mod_cast hlt
    omega
  have hj_le : j ≤ n - 1 := by
    refine Nat.ceil_le.mpr ?_
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    linarith [h1_lt_nmα]
  exact ⟨hj2, hj_le, by omega, by omega⟩

/-- PSE Theorem 11.8.
Consistency in probability to the population quantile interval `[q(α), q⁺(α)]` (valid for arbitrary
discrete or continuous laws `P`, including atoms straddling `α`): if `X` is i.i.d. real,
`α ∈ (0, 1)`, and `q̃_n` satisfies `X_{(j-1)} ≤ q̃_n ≤ X_{(j+1)}` (`j = ⌈n α⌉`, i.e. 0-based
`orderStat ⟨j - 2, _⟩ ≤ q̃_n ≤ orderStat ⟨j, _⟩`) for `n > max (1 / α) (1 / (1 - α))`, then
`TendstoInProbInterval P q̃_n (q(α)) (q⁺(α))`. -/
theorem theorem_11_8
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {q_tilde : ℕ → Ω → ℝ}
    (h_sandwich : ∀ (n : ℕ) (hn : max (1 / α) (1 / (1 - α)) < (n : ℝ)) (ω : Ω),
      StatLean.MultipleTesting.orderStat (fun i : Fin n => X i.val ω)
        ⟨Nat.ceil ((n : ℝ) * α) - 2, (sandwich_ceil_bounds hα hn).2.2.1⟩ ≤ q_tilde n ω ∧
      q_tilde n ω ≤
        StatLean.MultipleTesting.orderStat (fun i : Fin n => X i.val ω)
          ⟨Nat.ceil ((n : ℝ) * α), (sandwich_ceil_bounds hα hn).2.2.2⟩) :
    TendstoInProbInterval P q_tilde
      (StatLean.HypothesisTesting.quantile (cdf (P.map (X 0))) α)
      (upperQuantile (P.map (X 0)) α) := by
  intro ε hε
  let P_X : Measure ℝ := P.map (X 0)
  have : IsProbabilityMeasure P_X :=
    isProbabilityMeasure_map_of_aemeasurable (hident 0).aemeasurable_fst
  set F := cdf P_X
  set q := StatLean.HypothesisTesting.quantile F α
  set qp := upperQuantile P_X α
  -- Strictly positive probability gaps `δ₁ > 0` and `δ₂ > 0`:
  obtain ⟨hne_F, hbdd_F⟩ := cdf_quantile_nonempty_bddBelow P_X hα
  have hgal_F : ∀ x, q ≤ x ↔ α ≤ F x := fun x =>
    StatLean.HypothesisTesting.quantile_le_iff (monotone_cdf _)
      (fun y => F.right_continuous y) hne_F hbdd_F
  have hF_low : F (q - ε) < α := by
    by_contra hge
    have hle := (hgal_F (q - ε)).mpr (not_lt.mp hge)
    linarith
  have hFp_high : α < P_X.real (Set.Iio (qp + ε)) :=
    (upperQuantile_spec P_X hα).2.2.2 ε hε
  set δ₁ := α - F (q - ε)
  set δ₂ := P_X.real (Set.Iio (qp + ε)) - α
  have hδ₁ : 0 < δ₁ := sub_pos.mpr hF_low
  have hδ₂ : 0 < δ₂ := sub_pos.mpr hFp_high
  -- Measurable modifications `X'` of `X` and measurable null superset `N_eq` of `{∃ i, X_i ≠ X'_i}`:
  let X' : ℕ → Ω → ℝ := fun i => (hident i).aemeasurable_fst.mk (X i)
  have hX'_meas : ∀ i, Measurable (X' i) := fun i => (hident i).aemeasurable_fst.measurable_mk
  have hX'_ae : ∀ i, X i =ᵐ[P] X' i := fun i => (hident i).aemeasurable_fst.ae_eq_mk
  have hnull_neq : P {ω | ¬ ∀ i : ℕ, X i ω = X' i ω} = 0 :=
    mem_ae_iff.mp (ae_all_iff.mpr hX'_ae)
  obtain ⟨N_eq, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hnull_neq
  -- WLLN for `1{X'_i ≤ q - ε}` and `1{X'_i < qp + ε}`:
  have hX'_indep : iIndepFun X' P := hindep.congr hX'_ae
  have hX'_ident : ∀ i, IdentDistrib (X' i) (X' 0) P P := fun i =>
    ⟨(hX'_meas i).aemeasurable, (hX'_meas 0).aemeasurable, by
      rw [← Measure.map_congr (hX'_ae i), ← Measure.map_congr (hX'_ae 0), (hident i).map_eq]⟩
  have hX'0_map : P.map (X' 0) = P_X := (Measure.map_congr (hX'_ae 0)).symm
  let Fn_low : ℕ → Ω → ℝ := fun n ω =>
    AsymptoticStatistics.EmpiricalProcess.empiricalCDF n (fun i : Fin n => X' i.val ω) (q - ε)
  have hFn_low_meas : ∀ n, Measurable (Fn_low n) := by
    intro n
    simp only [Fn_low, AsymptoticStatistics.EmpiricalProcess.empiricalCDF,
      AsymptoticStatistics.EmpiricalProcess.empiricalAvg]
    exact (Finset.measurable_sum _ fun (i : Fin n) _ =>
      (AsymptoticStatistics.EmpiricalProcess.measurable_halfLineIndicator (q - ε)).comp
        (hX'_meas i.val)).const_mul _
  have hFn_low_inm : TendstoInMeasure P Fn_low atTop (fun _ => F (q - ε)) := by
    have h := (result_11_12_pointwise_edf_consistency_1d hX'_indep hX'_ident (q - ε)).2
    rwa [hX'0_map] at h
  let g_open : ℝ → ℝ := (Set.Iio (qp + ε)).indicator (fun _ => (1 : ℝ))
  have hg_open_meas : Measurable g_open := measurable_const.indicator measurableSet_Iio
  let Fn_up : ℕ → Ω → ℝ := fun n ω =>
    (n : ℝ)⁻¹ * ∑ i : Fin n, g_open (X' i.val ω)
  have hFn_up_meas : ∀ n, Measurable (Fn_up n) := fun n =>
    (Finset.measurable_sum _ fun (i : Fin n) _ => hg_open_meas.comp (hX'_meas i.val)).const_mul _
  have hFn_up_inm : TendstoInMeasure P Fn_up atTop (fun _ => P_X.real (Set.Iio (qp + ε))) := by
    let Z_up : ℕ → Ω → ℝ := fun i ω => g_open (X' i ω)
    have hZ_indep : iIndepFun Z_up P := hX'_indep.comp _ (fun _ => hg_open_meas)
    have hZ_ident : ∀ i, IdentDistrib (Z_up i) (Z_up 0) P P := fun i => (hX'_ident i).comp hg_open_meas
    have hZ_int : Integrable (Z_up 0) P :=
      Integrable.of_bound (hg_open_meas.comp (hX'_meas 0)).aestronglyMeasurable 1
        (ae_of_all P fun ω => by
          dsimp [Z_up, g_open]
          by_cases hm : X' 0 ω < qp + ε <;> simp [hm])
    have hmean_up : P[Z_up 0] = P_X.real (Set.Iio (qp + ε)) := by
      have hmap : ∫ u, g_open u ∂(P.map (X' 0)) = P[Z_up 0] :=
        integral_map ((hX'_meas 0).aemeasurable : AEMeasurable (X' 0) P)
          (hg_open_meas.aestronglyMeasurable : AEStronglyMeasurable g_open (P.map (X' 0)))
      rw [hX'0_map] at hmap
      have hval : ∫ u, g_open u ∂P_X = P_X.real (Set.Iio (qp + ε)) := by
        dsimp [g_open]
        rw [integral_indicator_const _ measurableSet_Iio, smul_eq_mul, mul_one]
      exact hmap.symm.trans hval
    have hw := Hansen_PSE.Ch07.theorem_7_4 hZ_indep hZ_ident hZ_int
    rw [hmean_up] at hw
    refine hw.congr (fun n => ae_of_all P fun ω => ?_) (Eventually.of_forall fun _ => rfl)
    dsimp [Fn_up, Z_up]
    rw [Fin.sum_univ_eq_sum_range (fun i => g_open (X' i ω)) n]
  -- Define measurable bad event `B_bad n`:
  let B_bad : ℕ → Set Ω := fun n =>
    (N_eq ∪ {ω | δ₁ / 2 ≤ ‖Fn_low n ω - F (q - ε)‖}) ∪
      {ω | δ₂ / 2 ≤ ‖Fn_up n ω - P_X.real (Set.Iio (qp + ε))‖}
  have hB_meas : ∀ n, MeasurableSet (B_bad n) := fun n =>
    (hN_meas.union (measurableSet_le measurable_const ((hFn_low_meas n).sub_const _).norm)).union
      (measurableSet_le measurable_const ((hFn_up_meas n).sub_const _).norm)
  have hB_zero : Tendsto (fun n => P (B_bad n)) atTop (𝓝 0) := by
    have h1 := (tendstoInMeasure_iff_norm.mp hFn_low_inm) (δ₁ / 2) (half_pos hδ₁)
    have h2 := (tendstoInMeasure_iff_norm.mp hFn_up_inm) (δ₂ / 2) (half_pos hδ₂)
    have hsum : Tendsto
        (fun (n : ℕ) => (P N_eq + P {ω | δ₁ / 2 ≤ ‖Fn_low n ω - F (q - ε)‖}) +
          P {ω | δ₂ / 2 ≤ ‖Fn_up n ω - P_X.real (Set.Iio (qp + ε))‖})
        atTop (𝓝 0) := by
      simp_rw [hN_zero, zero_add]
      simpa using h1.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => zero_le) fun n =>
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
  have hB_compl_one : Tendsto (fun n => P (B_bad n)ᶜ) atTop (𝓝 1) := by
    rw [← ENNReal.tendsto_toReal_iff (fun n => measure_ne_top P (B_bad n)ᶜ) ENNReal.one_ne_top]
    have hreal0 : Tendsto (fun n => P.real (B_bad n)) atTop (𝓝 0) :=
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hB_zero
    have hcompl_eq : ∀ n, (P (B_bad n)ᶜ).toReal = 1 - P.real (B_bad n) := fun n =>
      probReal_compl_eq_one_sub (hB_meas n)
    simp_rw [hcompl_eq, ENNReal.toReal_one]
    simpa using hreal0.const_sub (1 : ℝ)
  -- Show `(B_bad n)ᶜ ⊆ {q - ε ≤ q_tilde n ≤ qp + ε}` for all sufficiently large `n`:
  set N₀ := max (Nat.ceil (max (1 / α) (1 / (1 - α))) + 1)
    (max (Nat.ceil (2 / δ₁) + 1) (Nat.ceil (2 / δ₂) + 1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hB_compl_one tendsto_const_nhds ?_
    (Eventually.of_forall fun _ => prob_le_one)
  filter_upwards [eventually_ge_atTop N₀] with n hn_N₀
  refine measure_mono fun ω hω_good => ?_
  have hn_sand : max (1 / α) (1 / (1 - α)) < (n : ℝ) := by
    have h1 : Nat.ceil (max (1 / α) (1 / (1 - α))) + 1 ≤ n :=
      (le_max_left _ _).trans hn_N₀
    calc max (1 / α) (1 / (1 - α)) ≤ Nat.ceil (max (1 / α) (1 / (1 - α))) := Nat.le_ceil _
      _ < (n : ℝ) := by exact_mod_cast (show Nat.ceil _ < n by omega)
  have hn_δ₁ : 2 / δ₁ < (n : ℝ) := by
    have h1 : Nat.ceil (2 / δ₁) + 1 ≤ n :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hn_N₀)
    exact (Nat.le_ceil _).trans_lt (by exact_mod_cast (show Nat.ceil _ < n by omega))
  have hn_δ₂ : 2 / δ₂ < (n : ℝ) := by
    have h1 : Nat.ceil (2 / δ₂) + 1 ≤ n :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hn_N₀)
    exact (Nat.le_ceil _).trans_lt (by exact_mod_cast (show Nat.ceil _ < n by omega))
  obtain ⟨hj2, _, hj_lt1, hj_lt2⟩ := sandwich_ceil_bounds hα hn_sand
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hinv_lt1 : (n : ℝ)⁻¹ < δ₁ / 2 := by
    rw [inv_lt_comm₀ hn_pos (half_pos hδ₁), inv_div]
    exact hn_δ₁
  have hinv_lt2 : (n : ℝ)⁻¹ < δ₂ / 2 := by
    rw [inv_lt_comm₀ hn_pos (half_pos hδ₂), inv_div]
    exact hn_δ₂
  -- Unpack `ω ∉ B_bad n`:
  simp only [Set.mem_compl_iff, B_bad, Set.mem_union, Set.mem_ofPred_eq, Real.norm_eq_abs] at hω_good
  rcases not_or.mp hω_good with ⟨hnot12, hnot3⟩
  rcases not_or.mp hnot12 with ⟨hnotN, hnot2⟩
  have hX_eq_X' : ∀ i : ℕ, X i ω = X' i ω := by
    by_contra hneq
    exact hnotN (hN_sub hneq)
  have htup_eq : (fun i : Fin n => X i.val ω) = fun i : Fin n => X' i.val ω :=
    funext fun i => hX_eq_X' i.val
  obtain ⟨hsand_low, hsand_up⟩ := h_sandwich n hn_sand ω
  set j := Nat.ceil ((n : ℝ) * α)
  refine ⟨?_, ?_⟩
  · -- Prove `q - ε ≤ q_tilde n ω`:
    by_contra hlt_low
    have hos_le : StatLean.MultipleTesting.orderStat (fun i : Fin n => X' i.val ω)
        ⟨j - 2, hj_lt1⟩ ≤ q - ε := by
      rw [← htup_eq]
      exact hsand_low.trans (not_le.mp hlt_low).le
    have hedf_ge := (orderStat_le_iff_le_empiricalCDF hn1 (fun i : Fin n => X' i.val ω)
      ⟨j - 2, hj_lt1⟩ (q - ε)).mp hos_le
    have hidx_eq : ((⟨j - 2, hj_lt1⟩ : Fin n).val + 1 : ℕ) = j - 1 := by simp; omega
    rw [hidx_eq] at hedf_ge
    have hj_ge : (n : ℝ) * α ≤ (j : ℝ) := Nat.le_ceil _
    have hjm1_div : α - (n : ℝ)⁻¹ ≤ ((j - 1 : ℕ) : ℝ) / (n : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one, sub_div, one_div]
      have hα_le : α ≤ (j : ℝ) / (n : ℝ) := (le_div_iff₀' hn_pos).mpr hj_ge
      linarith
    have hFn_ge : α - (n : ℝ)⁻¹ ≤ Fn_low n ω := hjm1_div.trans hedf_ge
    have hdiff_gt : δ₁ / 2 < Fn_low n ω - F (q - ε) := by dsimp [δ₁] at *; linarith
    exact hnot2 (hdiff_gt.le.trans (le_abs_self _))
  · -- Prove `q_tilde n ω ≤ qp + ε`:
    by_contra hgt_up
    have hos_gt : qp + ε < StatLean.MultipleTesting.orderStat (fun i : Fin n => X' i.val ω)
        ⟨j, hj_lt2⟩ := by
      rw [← htup_eq]
      exact (not_le.mp hgt_up).trans_le hsand_up
    have hcard_le : (Finset.univ.filter fun i : Fin n => X' i.val ω < qp + ε).card ≤ j := by
      rw [card_filter_eq_card_filter_orderStat (fun i : Fin n => X' i.val ω) (· < qp + ε)]
      by_contra hcard_gt
      have hlt_j : (⟨j, hj_lt2⟩ : Fin n).val <
          (Finset.univ.filter fun k : Fin n =>
            StatLean.MultipleTesting.orderStat (fun i : Fin n => X' i.val ω) k < qp + ε).card :=
        not_le.mp hcard_gt
      have hos_lt := (Tuple.lt_card_lt_iff_apply_lt_of_monotone
        (StatLean.MultipleTesting.orderStat_monotone (fun i : Fin n => X' i.val ω))).mp hlt_j
      linarith
    have hFn_up_eq : Fn_up n ω =
        (n : ℝ)⁻¹ * ((Finset.univ.filter fun i : Fin n => X' i.val ω < qp + ε).card : ℝ) := by
      dsimp [Fn_up, g_open]
      congr 1
      simp [Set.indicator_apply, Finset.sum_boole]
    have hj_lt_add : (j : ℝ) < (n : ℝ) * α + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg n) hα.1.le)
    have hFn_up_lt : Fn_up n ω < α + (n : ℝ)⁻¹ := by
      rw [hFn_up_eq]
      calc (n : ℝ)⁻¹ * ((Finset.univ.filter fun i : Fin n => X' i.val ω < qp + ε).card : ℝ)
          ≤ (n : ℝ)⁻¹ * (j : ℝ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hcard_le) (inv_nonneg.mpr hn_pos.le)
        _ < (n : ℝ)⁻¹ * ((n : ℝ) * α + 1) :=
            mul_lt_mul_of_pos_left hj_lt_add (inv_pos.mpr hn_pos)
        _ = α + (n : ℝ)⁻¹ := by field_simp [hn_pos.ne']
    have hdiff_gt : δ₂ / 2 < P_X.real (Set.Iio (qp + ε)) - Fn_up n ω := by
      dsimp [δ₂] at *; linarith
    have habs_ge : δ₂ / 2 ≤ |Fn_up n ω - P_X.real (Set.Iio (qp + ε))| := by
      rw [abs_sub_comm]
      exact hdiff_gt.le.trans (le_abs_self _)
    exact hnot3 habs_ge

/-- PSE Theorem 11.9.
Asymptotic normality of any quantile estimator `q̃_n` satisfying the Theorem 11.8 order-statistic
sandwich `X_{(j-1)} ≤ q̃_n ≤ X_{(j+1)}` (`j = ⌈n α⌉`): under `α ∈ (0, 1)` and
`HasDerivAt (cdf (P.map (X 0))) f₀ (q(α))` with `0 < f₀` (which forces `F(q(α)) = α`),
`√n * (q̃_n - q(α)) ⇝ gaussianReal 0 (α * (1 - α) / f₀²)`. -/
theorem theorem_11_9_sandwich
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {f₀ : ℝ} (hf₀ : 0 < f₀)
    (hderiv : HasDerivAt (cdf (P.map (X 0))) f₀
      (StatLean.HypothesisTesting.quantile (cdf (P.map (X 0))) α))
    {q_tilde : ℕ → Ω → ℝ} (hq_aem : ∀ n, AEMeasurable (q_tilde n) P)
    (h_sandwich : ∀ (n : ℕ) (hn : max (1 / α) (1 / (1 - α)) < (n : ℝ)) (ω : Ω),
      StatLean.MultipleTesting.orderStat (fun i : Fin n => X i.val ω)
        ⟨Nat.ceil ((n : ℝ) * α) - 2, (sandwich_ceil_bounds hα hn).2.2.1⟩ ≤ q_tilde n ω ∧
      q_tilde n ω ≤
        StatLean.MultipleTesting.orderStat (fun i : Fin n => X i.val ω)
          ⟨Nat.ceil ((n : ℝ) * α), (sandwich_ceil_bounds hα hn).2.2.2⟩)
    {Y : Ω' → ℝ}
    (hY : HasLaw Y (gaussianReal 0
      ⟨α * (1 - α) / f₀ ^ 2,
        div_nonneg (mul_nonneg hα.1.le (sub_nonneg.mpr hα.2.le)) (sq_nonneg f₀)⟩) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω =>
        Real.sqrt (n : ℝ) *
          (q_tilde n ω - StatLean.HypothesisTesting.quantile (cdf (P.map (X 0))) α))
      atTop Y (fun _ => P) P' := by
  let P_X : Measure ℝ := P.map (X 0)
  have : IsProbabilityMeasure P_X :=
    isProbabilityMeasure_map_of_aemeasurable (hident 0).aemeasurable_fst
  set F := cdf P_X
  set q := StatLean.HypothesisTesting.quantile F α
  -- Continuity of `F` at `q` from `hderiv` forces `F q = α`:
  obtain ⟨hne_F, hbdd_F⟩ := cdf_quantile_nonempty_bddBelow P_X hα
  have hgal_F : ∀ t, q ≤ t ↔ α ≤ F t := fun t =>
    StatLean.HypothesisTesting.quantile_le_iff (monotone_cdf _)
      (fun y => F.right_continuous y) hne_F hbdd_F
  have hFq_eq : F q = α := by
    refine le_antisymm ?_ ((hgal_F q).mp le_rfl)
    have htend_left : Tendsto F (𝓝[<] q) (𝓝 (F q)) :=
      hderiv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto htend_left ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < q)
    by_contra hge
    exact not_le_of_gt ht ((hgal_F t).mpr (not_le.mp hge).le)
  -- Measurable modifications `X'` of `X`:
  let X' : ℕ → Ω → ℝ := fun i => (hident i).aemeasurable_fst.mk (X i)
  have hX'_meas : ∀ i, Measurable (X' i) := fun i => (hident i).aemeasurable_fst.measurable_mk
  have hX'_ae : ∀ i, X i =ᵐ[P] X' i := fun i => (hident i).aemeasurable_fst.ae_eq_mk
  have hX'_all_ae : ∀ᵐ ω ∂P, ∀ i : ℕ, X i ω = X' i ω := ae_all_iff.mpr hX'_ae
  have hX'_indep : iIndepFun X' P := hindep.congr hX'_ae
  have hX'_ident : ∀ i, IdentDistrib (X' i) (X' 0) P P := fun i =>
    ⟨(hX'_meas i).aemeasurable, (hX'_meas 0).aemeasurable, by
      rw [← Measure.map_congr (hX'_ae i), ← Measure.map_congr (hX'_ae 0), (hident i).map_eq]⟩
  have hX'0_law : P.map (X' 0) = P_X := (Measure.map_congr (hX'_ae 0)).symm
  -- Target Gaussian measure `Q_lim`:
  set v_lim : ℝ≥0 := ⟨α * (1 - α) / f₀ ^ 2,
    div_nonneg (mul_nonneg hα.1.le (sub_nonneg.mpr hα.2.le)) (sq_nonneg f₀)⟩
  let Q_lim : Measure ℝ := gaussianReal 0 v_lim
  let T_seq : ℕ → Ω → ℝ := fun n ω => Real.sqrt (n : ℝ) * (q_tilde n ω - q)
  have hT_aem : ∀ n, AEMeasurable (T_seq n) P :=
    fun n => ((hq_aem n).sub_const q).const_mul (Real.sqrt (n : ℝ))
  have hFp_prob : ∀ n, IsProbabilityMeasure (P.map (T_seq n)) :=
    fun n => isProbabilityMeasure_map_of_aemeasurable (hT_aem n)
  -- Convert pointwise CDF convergence at every `x : ℝ` to `TendstoInDistribution` via
  -- `StatLean.HypothesisTesting.tendsto_integral_of_tendsto_cdf`:
  suffices hcdf_all : ∀ x : ℝ,
      Tendsto (fun n => ((P.map (T_seq n)) (Set.Iic x)).toReal)
        atTop (𝓝 ((Q_lim (Set.Iic x)).toReal)) by
    have hwc_Q : AsymptoticStatistics.WeakConverges (fun n => P.map (T_seq n)) Q_lim := fun f =>
      StatLean.HypothesisTesting.tendsto_integral_of_tendsto_cdf hFp_prob
        (fun x _ => hcdf_all x) f
    dsimp only [Q_lim] at hwc_Q
    rw [← hY.map_eq] at hwc_Q
    exact (tendstoInDistribution_iff_weakConverges hT_aem hY.aemeasurable).mpr hwc_Q
  -- Fix `x : ℝ` and prove `((P.map (T_seq n)) (Iic x)).toReal → (Q_lim (Iic x)).toReal`:
  intro x
  let u : ℕ → ℝ := fun n => q + x / Real.sqrt (n : ℝ)
  have hu_tendsto : Tendsto u atTop (𝓝 q) := by
    have hsqrt_top : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      refine ⟨Nat.ceil (max b 0 ^ 2), fun n hn => ?_⟩
      calc b ≤ max b 0 := le_max_left b 0
        _ = Real.sqrt (max b 0 ^ 2) := (Real.sqrt_sq (le_max_right b 0)).symm
        _ ≤ Real.sqrt n := Real.sqrt_le_sqrt ((Nat.le_ceil _).trans (by exact_mod_cast hn))
    have hdiv0 : Tendsto (fun n : ℕ => x / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsqrt_top
    simpa [u] using tendsto_const_nhds.add hdiv0
  -- Triangular-array Lindeberg CLT on `g_row n y := 1{y ≤ u n}`:
  let g_row : ℕ → ℝ → ℝ := fun n => (Set.Iic (u n)).indicator (fun _ => (1 : ℝ))
  have hg_meas : ∀ n, Measurable (g_row n) := fun _ => measurable_const.indicator measurableSet_Iic
  have hg_L2 : ∀ n, MemLp (g_row n) 2 P_X := fun n =>
    MemLp.of_bound (hg_meas n).aestronglyMeasurable 1 (ae_of_all P_X fun y => by
      dsimp [g_row]
      by_cases hy : y ≤ u n <;> simp [hy])
  have hg_mean : ∀ n, ∫ y, g_row n y ∂P_X = F (u n) := fun n => by
    dsimp [g_row, F]
    rw [integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_one, cdf_eq_real]
  have hrow_var : ∀ n,
      (∫ y, (AsymptoticStatistics.EmpiricalProcess.centeredScalarRow P_X g_row n y) ^ 2 ∂P_X) =
        F (u n) * (1 - F (u n)) := by
    intro n
    have hveq : (∫ y, (AsymptoticStatistics.EmpiricalProcess.centeredScalarRow P_X g_row n y) ^ 2 ∂P_X) =
        Var[g_row n; P_X] := by
      rw [variance_eq_integral (hg_meas n).aemeasurable]
      rfl
    rw [hveq, variance_eq_sub (hg_L2 n)]
    have hsq : (g_row n ^ 2 : ℝ → ℝ) = g_row n := by
      ext y; change (g_row n y) ^ 2 = g_row n y
      dsimp [g_row]; by_cases hy : y ≤ u n <;> simp [hy]
    rw [hsq, hg_mean n]
    ring
  have hvar_lim : Tendsto
      (fun n => ∫ y, (AsymptoticStatistics.EmpiricalProcess.centeredScalarRow P_X g_row n y) ^ 2 ∂P_X)
      atTop (𝓝 (α * (1 - α))) := by
    simp_rw [hrow_var]
    have hFu : Tendsto (fun n => F (u n)) atTop (𝓝 α) := by
      rw [← hFq_eq]
      exact hderiv.continuousAt.tendsto.comp hu_tendsto
    exact hFu.mul (tendsto_const_nhds.sub hFu)
  have hLin : ∀ η : ℝ, 0 < η →
      Tendsto
        (fun n : ℕ => ∫⁻ y in
          {y | η * Real.sqrt n < |AsymptoticStatistics.EmpiricalProcess.centeredScalarRow P_X g_row n y|},
          ENNReal.ofReal ((AsymptoticStatistics.EmpiricalProcess.centeredScalarRow P_X g_row n y) ^ 2) ∂P_X)
        atTop (𝓝 0) := by
    intro η hη
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (Nat.ceil (η⁻¹ ^ 2) + 1)] with n hn
    have h1_le : 1 ≤ η * Real.sqrt (n : ℝ) := by
      have hsq : η⁻¹ ^ 2 ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_of_succ_le hn))
      have hinv_le : η⁻¹ ≤ Real.sqrt (n : ℝ) := by
        rw [← Real.sqrt_sq (inv_nonneg.mpr hη.le)]
        exact Real.sqrt_le_sqrt hsq
      have hm := mul_le_mul_of_nonneg_left hinv_le hη.le
      rwa [mul_inv_cancel₀ hη.ne'] at hm
    have hempty : {y : ℝ | η * Real.sqrt n <
        |AsymptoticStatistics.EmpiricalProcess.centeredScalarRow P_X g_row n y|} = ∅ := by
      ext y
      simp only [Set.mem_empty_iff_false, iff_false, Set.mem_ofPred_eq, not_lt]
      have hFu0 : 0 ≤ F (u n) := cdf_nonneg P_X (u n)
      have hFu1 : F (u n) ≤ 1 := cdf_le_one P_X (u n)
      have hbd1 : |AsymptoticStatistics.EmpiricalProcess.centeredScalarRow P_X g_row n y| ≤ 1 := by
        dsimp [AsymptoticStatistics.EmpiricalProcess.centeredScalarRow]
        rw [hg_mean n]
        dsimp [g_row]
        by_cases hy : y ≤ u n
        · rw [Set.indicator_of_mem (show y ∈ Set.Iic (u n) from hy), abs_le]
          exact ⟨by linarith, by linarith⟩
        · rw [Set.indicator_of_notMem (show y ∉ Set.Iic (u n) from hy),
            zero_sub, abs_neg, abs_of_nonneg hFu0]
          exact hFu1
      exact hbd1.trans h1_le
    rw [hempty, setLIntegral_empty]
  have htri_clt := AsymptoticStatistics.EmpiricalProcess.tendstoInDistribution_triangular_iid_lindeberg_real
    P_X P X' hX'_meas hX'_indep hX'_ident hX'0_law g_row hg_meas hg_L2 hvar_lim hLin
  -- Helper: for ANY sequence `r : ℕ → ℕ` with `|(r n : ℝ) - (n : ℝ) * α| ≤ 2`,
  -- `P {ω | ((r n : ℝ) / n) ≤ empiricalCDF n (X' · ω) (u n)} → Q_lim (Iic x)`:
  let v_α : ℝ≥0 := ⟨α * (1 - α), mul_nonneg hα.1.le (sub_nonneg.mpr hα.2.le)⟩
  have hv_lim_ne : v_lim ≠ 0 := by
    intro h0
    have hval : (v_lim : ℝ) = 0 := congrArg NNReal.toReal h0
    change α * (1 - α) / f₀ ^ 2 = 0 at hval
    have hpos : 0 < α * (1 - α) / f₀ ^ 2 :=
      div_pos (mul_pos hα.1 (sub_pos.mpr hα.2)) (sq_pos_of_pos hf₀)
    linarith
  let Z_clt : ℕ → Ω → ℝ := fun n ω =>
    (Real.sqrt n)⁻¹ • ∑ i : Fin n, (g_row n (X' i.val ω) - ∫ y, g_row n y ∂P_X)
  have h_bound_seq : ∀ (r : ℕ → ℕ), (∀ᶠ n in atTop, |(r n : ℝ) - (n : ℝ) * α| ≤ 2) →
      Tendsto (fun n =>
        (P {ω | (r n : ℝ) / (n : ℝ) ≤
          AsymptoticStatistics.EmpiricalProcess.empiricalCDF n (fun i : Fin n => X' i.val ω) (u n)}).toReal)
        atTop (𝓝 ((Q_lim (Set.Iic x)).toReal)) := by
    intro r hr_bd
    -- Deterministic threshold `c n := √n * ((r n : ℝ) / n - F (u n)) → -f₀ * x`:
    let c : ℕ → ℝ := fun n => Real.sqrt (n : ℝ) * ((r n : ℝ) / (n : ℝ) - F (u n))
    have hc_lim : Tendsto c atTop (𝓝 (-f₀ * x)) := by
      have hc1 : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * ((r n : ℝ) / (n : ℝ) - α))
          atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have h2_div : Tendsto (fun n : ℕ => (2 : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
          have hsqrt_top : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop := by
            rw [Filter.tendsto_atTop_atTop]
            intro b
            refine ⟨Nat.ceil (max b 0 ^ 2), fun n hn => ?_⟩
            calc b ≤ max b 0 := le_max_left b 0
              _ = Real.sqrt (max b 0 ^ 2) := (Real.sqrt_sq (le_max_right b 0)).symm
              _ ≤ Real.sqrt n := Real.sqrt_le_sqrt ((Nat.le_ceil _).trans (by exact_mod_cast hn))
          exact tendsto_const_nhds.div_atTop hsqrt_top
        refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h2_div
        filter_upwards [hr_bd, eventually_ge_atTop 1] with n hrb hn1
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
        have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hsn_pos]
        have hdiff_eq : (r n : ℝ) / (n : ℝ) - α = ((r n : ℝ) - (n : ℝ) * α) / (n : ℝ) := by
          field_simp [hn_pos.ne']
        rw [hdiff_eq, abs_div, abs_of_pos hn_pos]
        calc Real.sqrt (n : ℝ) * (|(r n : ℝ) - (n : ℝ) * α| / (n : ℝ))
            ≤ Real.sqrt (n : ℝ) * (2 / (n : ℝ)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hrb hn_pos.le) hsn_pos.le
          _ = 2 / Real.sqrt (n : ℝ) := by
              have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
              field_simp [hn_pos.ne', hsn_pos.ne']
              rw [hsq]
      have hc2 : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * (F (u n) - α)) atTop (𝓝 (f₀ * x)) := by
        rw [← hFq_eq]
        by_cases hx0 : x = 0
        · subst hx0
          simp [u]
        · have hslope : Tendsto (fun t : ℝ => (F (q + t) - F q) / t) (𝓝[≠] 0) (𝓝 f₀) := by
            have hd := hderiv.tendsto_slope_zero
            simpa [slope_def_field, div_eq_inv_mul] using hd
          let t_seq : ℕ → ℝ := fun n => x / Real.sqrt (n : ℝ)
          have ht_nhds : Tendsto t_seq atTop (𝓝[≠] 0) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨?_, ?_⟩
            · have h0 : Tendsto u atTop (𝓝 (q + 0)) := by simpa using hu_tendsto
              have hsub := h0.sub_const q
              simpa [u, t_seq] using hsub
            · filter_upwards [eventually_ge_atTop 1] with n hn1
              have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
              exact div_ne_zero hx0 (Real.sqrt_pos.mpr hn_pos).ne'
          have hcomp := (hslope.comp ht_nhds).mul_const x
          refine hcomp.congr' ?_
          filter_upwards [eventually_ge_atTop 1] with n hn1
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
          have hsn_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
          dsimp [t_seq, u]
          field_simp [hx0, hsn_ne]
      have hsub := hc1.sub hc2
      have heq_c : (fun (n : ℕ) => Real.sqrt (n : ℝ) * ((r n : ℝ) / (n : ℝ) - α) -
          Real.sqrt (n : ℝ) * (F (u n) - α)) = c := by
        ext (n : ℕ); dsimp [c]; ring
      rw [heq_c, zero_sub, ← neg_mul] at hsub
      exact hsub
    -- Slutsky on `W_n ω := (-Z_clt n ω) / f₀ + (c n + f₀ * x) / f₀`:
    have hneg_Z : TendstoInDistribution (fun n ω => -Z_clt n ω) atTop
        (fun w : ℝ => -w) (fun _ => P) (gaussianReal 0 (α * (1 - α)).toNNReal) :=
      htri_clt.continuous_comp continuous_neg
    have hscaled : TendstoInDistribution
        (fun n ω => (-Z_clt n ω) / f₀) atTop (fun w : ℝ => (-w) / f₀)
        (fun _ => P) (gaussianReal 0 (α * (1 - α)).toNNReal) :=
      hneg_Z.continuous_comp (continuous_id.div_const f₀)
    -- `(r n / n ≤ F_n(u n)) ↔ c n ≤ Z_clt n ω ↔ (-Z_clt n ω + c n + f₀ * x) / f₀ ≤ x`:
    let d_seq : ℕ → ℝ := fun n => (c n + f₀ * x) / f₀
    have hd_lim : Tendsto d_seq atTop (𝓝 0) := by
      have h1 := (hc_lim.add_const (f₀ * x)).div_const f₀
      simpa [d_seq] using h1
    have hd_inm : TendstoInMeasure P (fun n (_ : Ω) => d_seq n) atTop (fun _ => (0 : ℝ)) :=
      tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
        (ae_of_all P fun _ => hd_lim)
    have hW_clt := Hansen_PSE.Ch08.theorem_8_7_part1 hscaled hd_inm (fun _ => aemeasurable_const)
    -- Law of `w ↦ (-w) / f₀ + 0` under `gaussianReal 0 (α*(1-α)).toNNReal` is `Q_lim`:
    have hv_eq_vα : (α * (1 - α)).toNNReal = v_α := by
      apply NNReal.eq
      exact Real.coe_toNNReal _ (mul_nonneg hα.1.le (sub_nonneg.mpr hα.2.le))
    have hlim_law : (gaussianReal 0 (α * (1 - α)).toNNReal).map (fun w : ℝ => (-w) / f₀ + 0) = Q_lim := by
      rw [hv_eq_vα]
      have hid_law : HasLaw (id : ℝ → ℝ) (gaussianReal 0 v_α) (gaussianReal 0 v_α) :=
        ⟨aemeasurable_id, Measure.map_id⟩
      have hmul_law := gaussianReal_const_mul hid_law (-f₀⁻¹)
      have hfn_eq : (fun w : ℝ => (-w) / f₀ + 0) = fun w : ℝ => (-f₀⁻¹) * id w := by
        ext w; dsimp; ring
      rw [hfn_eq]
      have hm0 : (-f₀⁻¹) * (0 : ℝ) = 0 := mul_zero _
      have hv_prod : NNReal.mk ((-f₀⁻¹) ^ 2) (sq_nonneg _) * v_α = v_lim := by
        apply NNReal.eq
        push_cast
        change ((-f₀⁻¹) ^ 2) * (α * (1 - α)) = α * (1 - α) / f₀ ^ 2
        field_simp [hf₀.ne']
      rw [hm0, hv_prod] at hmul_law
      exact hmul_law.map_eq
    -- Portmanteau at `Set.Iic x`, whose frontier `{x}` has `Q_lim`-measure `0`:
    let μW : ℕ → ProbabilityMeasure ℝ := fun n =>
      ⟨P.map (fun ω => (-Z_clt n ω) / f₀ + d_seq n),
        isProbabilityMeasure_map_of_aemeasurable (hW_clt.forall_aemeasurable n)⟩
    let νQ : ProbabilityMeasure ℝ := ⟨Q_lim, inferInstance⟩
    have hμW_tendsto : Tendsto μW atTop (𝓝 νQ) := by
      have hpt : (⟨(gaussianReal 0 (α * (1 - α)).toNNReal).map (fun w : ℝ => (-w) / f₀ + 0),
          isProbabilityMeasure_map_of_aemeasurable hW_clt.aemeasurable_limit⟩ : ProbabilityMeasure ℝ) =
          νQ := Subtype.ext hlim_law
      rw [← hpt]
      exact hW_clt.tendsto
    have hbdry_zero : Q_lim (frontier (Set.Iic x)) = 0 := by
      rw [frontier_Iic]
      have : NullSingletonClass Q_lim := nullSingletonClass_gaussianReal hv_lim_ne
      exact measure_singleton x
    have hport := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
      hμW_tendsto hbdry_zero
    have hport_real : Tendsto (fun n => ((μW n : Measure ℝ) (Set.Iic x)).toReal)
        atTop (𝓝 ((Q_lim (Set.Iic x)).toReal)) :=
      (ENNReal.tendsto_toReal (measure_ne_top Q_lim _)).comp hport
    refine hport_real.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hW_meas : Measurable (fun ω => (-Z_clt n ω) / f₀ + d_seq n) := by
      have hZ_m : Measurable (Z_clt n) :=
        (continuous_const_smul (Real.sqrt (n : ℝ))⁻¹).measurable.comp
          (Finset.measurable_sum _ fun (i : Fin n) _ =>
            ((hg_meas n).comp (hX'_meas i.val)).sub_const _)
      exact (hZ_m.neg.div_const f₀).add_const _
    change ((P.map (fun ω => (-Z_clt n ω) / f₀ + d_seq n)) (Set.Iic x)).toReal = _
    rw [Measure.map_apply hW_meas measurableSet_Iic]
    congr 2
    ext ω
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, d_seq, c, Z_clt,
      AsymptoticStatistics.EmpiricalProcess.empiricalCDF,
      AsymptoticStatistics.EmpiricalProcess.empiricalAvg, smul_eq_mul]
    have hsum_Z : (∑ i : Fin n, (g_row n (X' i.val ω) - ∫ y, g_row n y ∂P_X)) =
        (∑ i : Fin n, AsymptoticStatistics.EmpiricalProcess.halfLineIndicator (u n) (X' i.val ω)) -
          (n : ℝ) * F (u n) := by
      simp_rw [hg_mean n]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      rfl
    rw [hsum_Z]
    set S := ∑ i : Fin n,
      AsymptoticStatistics.EmpiricalProcess.halfLineIndicator (u n) (X' i.val ω)
    -- Pure linear equivalence over `0 < f₀` and `0 < √n`:
    rw [← add_div, div_le_iff₀ hf₀]
    have hZ_simp : -((Real.sqrt (n : ℝ))⁻¹ * (S - (n : ℝ) * F (u n))) +
        (Real.sqrt (n : ℝ) * ((r n : ℝ) / (n : ℝ) - F (u n)) + f₀ * x) =
        Real.sqrt (n : ℝ) * ((r n : ℝ) / (n : ℝ) - (n : ℝ)⁻¹ * S) + x * f₀ := by
      field_simp [hn_pos.ne', hsn_pos.ne']
      ring_nf
      rw [Real.sq_sqrt hn_pos.le]
      ring
    rw [hZ_simp]
    constructor <;> intro hle
    · have h1 : Real.sqrt (n : ℝ) * ((r n : ℝ) / (n : ℝ) - (n : ℝ)⁻¹ * S) ≤ 0 := by linarith
      have h2 : (r n : ℝ) / (n : ℝ) - (n : ℝ)⁻¹ * S ≤ 0 :=
        nonpos_of_mul_nonpos_right h1 hsn_pos
      linarith
    · have h1 : (r n : ℝ) / (n : ℝ) - (n : ℝ)⁻¹ * S ≤ 0 := by linarith
      have h2 : Real.sqrt (n : ℝ) * ((r n : ℝ) / (n : ℝ) - (n : ℝ)⁻¹ * S) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hsn_pos.le h1
      linarith
  -- Apply `h_bound_seq` to `r_low n := ⌈n α⌉ + 1` and `r_high n := ⌈n α⌉ - 1` and squeeze!
  let r_low : ℕ → ℕ := fun n => Nat.ceil ((n : ℝ) * α) + 1
  let r_high : ℕ → ℕ := fun n => Nat.ceil ((n : ℝ) * α) - 1
  have hr_low_bd : ∀ᶠ n : ℕ in atTop, |(r_low n : ℝ) - (n : ℝ) * α| ≤ 2 := by
    filter_upwards [eventually_ge_atTop 1] with n _hn
    dsimp [r_low]
    rw [Nat.cast_add, Nat.cast_one, abs_le]
    have h1 : (n : ℝ) * α ≤ Nat.ceil ((n : ℝ) * α) := Nat.le_ceil _
    have h2 : (Nat.ceil ((n : ℝ) * α) : ℝ) < (n : ℝ) * α + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg n) hα.1.le)
    exact ⟨by linarith, by linarith⟩
  have hr_high_bd : ∀ᶠ n : ℕ in atTop, |(r_high n : ℝ) - (n : ℝ) * α| ≤ 2 := by
    filter_upwards [eventually_ge_atTop (Nat.ceil (max (1 / α) (1 / (1 - α))) + 1)] with n hn
    have hn_sand : max (1 / α) (1 / (1 - α)) < (n : ℝ) :=
      (Nat.le_ceil _).trans_lt (by exact_mod_cast (show Nat.ceil _ < n by omega))
    have hj2 := (sandwich_ceil_bounds hα hn_sand).1
    dsimp [r_high]
    rw [Nat.cast_sub (by omega : 1 ≤ Nat.ceil ((n : ℝ) * α)), Nat.cast_one, abs_le]
    have h1 : (n : ℝ) * α ≤ Nat.ceil ((n : ℝ) * α) := Nat.le_ceil _
    have h2 : (Nat.ceil ((n : ℝ) * α) : ℝ) < (n : ℝ) * α + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg n) hα.1.le)
    exact ⟨by linarith, by linarith⟩
  have hlim_low := h_bound_seq r_low hr_low_bd
  have hlim_high := h_bound_seq r_high hr_high_bd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_low hlim_high ?_ ?_
  · filter_upwards [eventually_ge_atTop (Nat.ceil (max (1 / α) (1 / (1 - α))) + 1)] with n hn
    have hn_sand : max (1 / α) (1 / (1 - α)) < (n : ℝ) :=
      (Nat.le_ceil _).trans_lt (by exact_mod_cast (show Nat.ceil _ < n by omega))
    obtain ⟨hj2, _, _, hj_lt2⟩ := sandwich_ceil_bounds hα hn_sand
    have hn1 : 1 ≤ n := by omega
    have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)
    rw [Measure.map_apply_of_aemeasurable (hT_aem n) measurableSet_Iic]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hX'_all_ae] with ω hω hmem
    simp only [Set.mem_preimage, Set.mem_Iic, T_seq, r_low] at hmem ⊢
    have htup_eq : (fun i : Fin n => X i.val ω) = fun i : Fin n => X' i.val ω :=
      funext fun i => hω i.val
    have hos_le : StatLean.MultipleTesting.orderStat (fun i : Fin n => X i.val ω)
        ⟨Nat.ceil ((n : ℝ) * α), hj_lt2⟩ ≤ u n := by
      rw [htup_eq]
      exact (orderStat_le_iff_le_empiricalCDF hn1 (fun i : Fin n => X' i.val ω)
        ⟨Nat.ceil ((n : ℝ) * α), hj_lt2⟩ (u n)).mpr hmem
    have hqt_le : q_tilde n ω ≤ u n := (h_sandwich n hn_sand ω).2.trans hos_le
    dsimp [u] at hqt_le
    have hsub_le : q_tilde n ω - q ≤ x / Real.sqrt (n : ℝ) := by linarith
    have hm := mul_le_mul_of_nonneg_left hsub_le hsn_pos.le
    rwa [mul_div_cancel₀ x hsn_pos.ne'] at hm
  · filter_upwards [eventually_ge_atTop (Nat.ceil (max (1 / α) (1 / (1 - α))) + 1)] with n hn
    have hn_sand : max (1 / α) (1 / (1 - α)) < (n : ℝ) :=
      (Nat.le_ceil _).trans_lt (by exact_mod_cast (show Nat.ceil _ < n by omega))
    obtain ⟨hj2, _, hj_lt1, _⟩ := sandwich_ceil_bounds hα hn_sand
    have hn1 : 1 ≤ n := by omega
    have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)
    rw [Measure.map_apply_of_aemeasurable (hT_aem n) measurableSet_Iic]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hX'_all_ae] with ω hω hmem
    simp only [Set.mem_preimage, Set.mem_Iic, T_seq, r_high] at hmem ⊢
    have hqt_le : q_tilde n ω ≤ u n := by
      dsimp [u]
      have hdiv : q_tilde n ω - q ≤ x / Real.sqrt (n : ℝ) :=
        (le_div_iff₀' hsn_pos).mpr hmem
      linarith
    have htup_eq : (fun i : Fin n => X i.val ω) = fun i : Fin n => X' i.val ω :=
      funext fun i => hω i.val
    have hos_le : StatLean.MultipleTesting.orderStat (fun i : Fin n => X' i.val ω)
        ⟨Nat.ceil ((n : ℝ) * α) - 2, hj_lt1⟩ ≤ u n := by
      rw [← htup_eq]
      exact (h_sandwich n hn_sand ω).1.trans hqt_le
    have hedf := (orderStat_le_iff_le_empiricalCDF hn1 (fun i : Fin n => X' i.val ω)
      ⟨Nat.ceil ((n : ℝ) * α) - 2, hj_lt1⟩ (u n)).mp hos_le
    have hidx : ((⟨Nat.ceil ((n : ℝ) * α) - 2, hj_lt1⟩ : Fin n).val + 1 : ℕ) =
        Nat.ceil ((n : ℝ) * α) - 1 := by simp; omega
    rwa [hidx] at hedf

/-- PSE Theorem 11.9.
Asymptotic normality of the Type-1 empirical quantile `q̂_n(α)`: under i.i.d. real `X`,
`α ∈ (0, 1)`, and `HasDerivAt (cdf (P.map (X 0))) f₀ (q(α))` with `0 < f₀`,
`√n * (q̂_n(α) - q(α)) ⇝ gaussianReal 0 (α * (1 - α) / f₀²)`. -/
theorem theorem_11_9
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {f₀ : ℝ} (hf₀ : 0 < f₀)
    (hderiv : HasDerivAt (cdf (P.map (X 0))) f₀
      (StatLean.HypothesisTesting.quantile (cdf (P.map (X 0))) α))
    {Y : Ω' → ℝ}
    (hY : HasLaw Y (gaussianReal 0
      ⟨α * (1 - α) / f₀ ^ 2,
        div_nonneg (mul_nonneg hα.1.le (sub_nonneg.mpr hα.2.le)) (sq_nonneg f₀)⟩) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω =>
        Real.sqrt (n : ℝ) *
          (StatLean.HypothesisTesting.quantile
            (AsymptoticStatistics.EmpiricalProcess.empiricalCDF n (fun i : Fin n => X i.val ω)) α -
            StatLean.HypothesisTesting.quantile (cdf (P.map (X 0))) α))
      atTop Y (fun _ => P) P' := by
  -- Measurability of `q̂_n(α)`: for `n = 0` it is constant `0`, and for `n ≥ 1` it equals `orderStat`,
  -- which is continuous (`min_{|I|=j} max_{i∈I}` or via countable rational characterization `{q̂_n ≤ r}`):
  have hqhat_aem : ∀ n : ℕ, AEMeasurable
      (fun ω => StatLean.HypothesisTesting.quantile
        (AsymptoticStatistics.EmpiricalProcess.empiricalCDF n (fun i : Fin n => X i.val ω)) α) P := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn1
    · have h0 : (fun ω : Ω => StatLean.HypothesisTesting.quantile
          (AsymptoticStatistics.EmpiricalProcess.empiricalCDF 0 (fun i : Fin 0 => X i.val ω)) α) =
          fun _ => 0 := by
        ext ω
        simp only [StatLean.HypothesisTesting.quantile,
          AsymptoticStatistics.EmpiricalProcess.empiricalCDF,
          AsymptoticStatistics.EmpiricalProcess.empiricalAvg, Nat.cast_zero, inv_zero, zero_mul]
        have hemp : {t : ℝ | α ≤ 0} = ∅ := by
          ext t; simp [not_le.mpr hα.1]
        rw [hemp, Real.sInf_empty]
      rw [h0]
      exact aemeasurable_const
    · let X' : ℕ → Ω → ℝ := fun i => (hident i).aemeasurable_fst.mk (X i)
      have hX'_meas : ∀ i, Measurable (X' i) := fun i => (hident i).aemeasurable_fst.measurable_mk
      have hX'_ae : ∀ i, X i =ᵐ[P] X' i := fun i => (hident i).aemeasurable_fst.ae_eq_mk
      let q_mk : Ω → ℝ := fun ω => StatLean.HypothesisTesting.quantile
        (AsymptoticStatistics.EmpiricalProcess.empiricalCDF n (fun i : Fin n => X' i.val ω)) α
      have hq_mk_meas : Measurable q_mk := by
        -- `q_mk ω ≤ t ↔ ((⌈n α⌉ : ℝ) / n ≤ empiricalCDF n (X' · ω) t)` for every `t : ℝ`!
        apply measurable_of_Iic
        intro t
        obtain ⟨hj1, hjn⟩ := ceil_mul_mem_Icc hn1 ⟨hα.1, hα.2.le⟩
        let idx : Fin n := ⟨Nat.ceil ((n : ℝ) * α) - 1, (Nat.sub_lt hj1 one_pos).trans_le hjn⟩
        have hset : q_mk ⁻¹' Set.Iic t =
            {ω | ((idx.val + 1 : ℕ) : ℝ) / (n : ℝ) ≤
              AsymptoticStatistics.EmpiricalProcess.empiricalCDF n (fun i : Fin n => X' i.val ω) t} := by
          ext ω
          simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, q_mk]
          change sInf {u | α ≤ AsymptoticStatistics.EmpiricalProcess.empiricalCDF n _ u} ≤ t ↔ _
          rw [theorem_11_6 hn1 ⟨hα.1, hα.2.le⟩]
          exact orderStat_le_iff_le_empiricalCDF hn1 _ idx t
        rw [hset]
        have hedf_m : Measurable (fun ω =>
            AsymptoticStatistics.EmpiricalProcess.empiricalCDF n (fun i : Fin n => X' i.val ω) t) := by
          simp only [AsymptoticStatistics.EmpiricalProcess.empiricalCDF,
            AsymptoticStatistics.EmpiricalProcess.empiricalAvg]
          exact (Finset.measurable_sum _ fun (i : Fin n) _ =>
            (AsymptoticStatistics.EmpiricalProcess.measurable_halfLineIndicator t).comp
              (hX'_meas i.val)).const_mul _
        exact measurableSet_le measurable_const hedf_m
      refine ⟨q_mk, hq_mk_meas, ?_⟩
      filter_upwards [ae_all_iff.mpr hX'_ae] with ω hω
      dsimp [q_mk]
      have htup : (fun i : Fin n => X i.val ω) = fun i : Fin n => X' i.val ω :=
        funext fun i => hω i.val
      rw [htup]
  refine theorem_11_9_sandwich hindep hident hα hf₀ hderiv hqhat_aem ?_ hY
  intro n hn ω
  obtain ⟨hj2, _, hj_lt1, hj_lt2⟩ := sandwich_ceil_bounds hα hn
  have hn1 : 1 ≤ n := by omega
  change _ ≤ sInf {t | α ≤ AsymptoticStatistics.EmpiricalProcess.empiricalCDF n _ t} ∧
    sInf {t | α ≤ AsymptoticStatistics.EmpiricalProcess.empiricalCDF n _ t} ≤ _
  rw [theorem_11_6 hn1 ⟨hα.1, hα.2.le⟩]
  refine ⟨StatLean.MultipleTesting.orderStat_monotone _ ?_,
    StatLean.MultipleTesting.orderStat_monotone _ ?_⟩
  · change Nat.ceil ((n : ℝ) * α) - 2 ≤ Nat.ceil ((n : ℝ) * α) - 1
    omega
  · change Nat.ceil ((n : ℝ) * α) - 1 ≤ Nat.ceil ((n : ℝ) * α)
    omega

end Hansen_PSE.Ch11
