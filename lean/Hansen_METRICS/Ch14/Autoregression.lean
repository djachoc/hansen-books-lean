import Hansen_METRICS.Ch14.Stationarity
import Hansen_METRICS.Ch14.GeometricSeries
import Mathlib.MeasureTheory.Measure.Continuity

/-! # ECON Chapter 14: Stationary Autoregressions -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

noncomputable section

namespace Hansen_METRICS.Ch14

/-- The scalar first-order autoregressive recursion with intercept. -/
def SatisfiesAR1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (c a : ℝ) (Y e : ℤ → Ω → ℝ) : Prop :=
  ∀ t, Y t =ᵐ[P] fun ω => c + a * Y (t - 1) ω + e t ω

private lemma stationary_tail_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → ℝ} (hf : Measurable f) :
    Tendsto (fun m : ℕ => P {ω | (m : ℝ) ≤ |f ω|}) atTop (𝓝 0) := by
  let A (m : ℕ) := {ω | (m : ℝ) ≤ |f ω|}
  have hA (m : ℕ) : MeasurableSet (A m) :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp hf)
  have hDec : Antitone A := by
    intro i j hij ω hw
    change (i : ℝ) ≤ |f ω|
    exact (Nat.cast_le.mpr hij).trans hw
  have hEmpty : (⋂ m, A m) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro ω hω
    obtain ⟨m, hm⟩ := exists_nat_gt |f ω|
    exact hm.not_ge (mem_iInter.mp hω m)
  have h := tendsto_measure_iInter_atTop (μ := P) (fun m => (hA m).nullMeasurableSet)
    hDec ⟨0, measure_ne_top _ _⟩
  change Tendsto (fun m => P (A m)) atTop (𝓝 (P (⋂ m, A m))) at h
  simpa only [hEmpty, measure_empty, A] using h

private lemma ar1_unique_of_stationary {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {e Y Z : ℤ → Ω → ℝ} {c a : ℝ}
    (ha : |a| < 1) (hYm : ∀ t, Measurable (Y t)) (hZm : ∀ t, Measurable (Z t))
    (hYs : StrictlyStationary P Y) (hZs : StrictlyStationary P Z)
    (hY : SatisfiesAR1 P c a Y e) (hZ : SatisfiesAR1 P c a Z e) (t : ℤ) :
    Z t =ᵐ[P] Y t := by
  have hAll : ∀ᵐ ω ∂P, ∀ s : ℤ, Z s ω - Y s ω = a * (Z (s - 1) ω - Y (s - 1) ω) :=
    ae_all_iff.mpr fun s => by
      filter_upwards [hZ s, hY s] with ω hZω hYω
      rw [hZω, hYω]
      ring
  have hIter (j : ℕ) : ∀ᵐ ω ∂P, Z t ω - Y t ω = a ^ j * (Z (t - j) ω - Y (t - j) ω) := by
    filter_upwards [hAll] with ω hω
    induction j with
    | zero => simp
    | succ j ih =>
      rw [ih, hω (t - j), pow_succ, Nat.cast_succ, sub_add_eq_sub_sub, mul_assoc]
  have hZero (ε : ℝ) (hε : 0 < ε) : P {ω | ε ≤ |Z t ω - Y t ω|} = 0 := by
    let B (m : ℕ) := P {ω | (m : ℝ) ≤ |Z 0 ω|} + P {ω | (m : ℝ) ≤ |Y 0 ω|}
    have hB : Tendsto B atTop (𝓝 0) := by
      simpa using (stationary_tail_tendsto_zero (P := P) (hZm 0)).add
        (stationary_tail_tendsto_zero (P := P) (hYm 0))
    apply nonpos_iff_eq_zero.mp
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds hB fun m => ?_
    have hPow := (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg a) ha).mul_const (2 * (m : ℝ))
    have hEvent := hPow.eventually (gt_mem_nhds (show (0 : ℝ) * (2 * (m : ℝ)) < ε by simpa))
    obtain ⟨j, hj⟩ := hEvent.exists
    have hj' : |a| ^ j * (2 * (m : ℝ)) < ε := hj
    let A := {ω | (m : ℝ) ≤ |Z (t - j) ω|}
    let C := {ω | (m : ℝ) ≤ |Y (t - j) ω|}
    have hSub : ∀ᵐ ω ∂P, ε ≤ |Z t ω - Y t ω| → ω ∈ A ∪ C := by
      filter_upwards [hIter j] with ω hω
      intro hεω
      by_contra hOutside
      have hZω : |Z (t - j) ω| ≤ (m : ℝ) := le_of_lt (lt_of_not_ge fun h => hOutside (Or.inl h))
      have hYω : |Y (t - j) ω| ≤ (m : ℝ) := le_of_lt (lt_of_not_ge fun h => hOutside (Or.inr h))
      have h := (abs_sub (Z (t - j) ω) (Y (t - j) ω)).trans
        (show |Z (t - j) ω| + |Y (t - j) ω| ≤ 2 * (m : ℝ) by linarith)
      rw [hω, abs_mul, abs_pow] at hεω
      exact (not_le_of_gt hj') (hεω.trans (mul_le_mul_of_nonneg_left h (by positivity)))
    have hAM : P A = P {ω | (m : ℝ) ≤ |Z 0 ω|} :=
      ((strictlyStationary_identDistrib hZm hZs (t - j)).comp continuous_abs.measurable).measure_mem_eq
        measurableSet_Ici
    have hCM : P C = P {ω | (m : ℝ) ≤ |Y 0 ω|} :=
      ((strictlyStationary_identDistrib hYm hYs (t - j)).comp continuous_abs.measurable).measure_mem_eq
        measurableSet_Ici
    calc
      _ ≤ P (A ∪ C) := measure_mono_ae hSub
      _ ≤ P A + P C := measure_union_le _ _
      _ = B m := by rw [hAM, hCM]
  have hAE : ∀ᵐ ω ∂P, ∀ j : ℕ, ¬ 1 / ((j : ℝ) + 1) ≤ |Z t ω - Y t ω| := by
    refine ae_all_iff.mpr fun j => ?_
    rw [ae_iff]
    simpa only [not_not] using hZero (1 / ((j : ℝ) + 1)) (by positivity)
  filter_upwards [hAE] with ω hω
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  refine le_antisymm (le_of_not_gt fun hPos => ?_) (abs_nonneg _)
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hPos
  exact hω j hj.le

/-- ECON Theorem 14.21.
An AR(1) with a stable coefficient and integrable strictly stationary
ergodic innovations has the unique strictly stationary causal solution. -/
theorem theorem_14_21 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ}
    (hMeas : ∀ t, Measurable (e t)) (hErg : ErgodicProcess P e)
    (hInt : Integrable (e 0) P) (c a : ℝ) (ha : |a| < 1) :
    let Y := fun t ω => c / (1 - a) + linearFilter (fun j : ℕ => a ^ j) e t ω
    (∀ᵐ ω ∂P, ∀ t : ℤ, Summable (fun j : ℕ => a ^ j * e (t - j) ω)) ∧
    StrictlyStationary P Y ∧ ErgodicProcess P Y ∧ SatisfiesAR1 P c a Y e ∧
    (∀ Z : ℤ → Ω → ℝ, (∀ t, Measurable (Z t)) → StrictlyStationary P Z →
      SatisfiesAR1 P c a Z e → ∀ t, Z t =ᵐ[P] Y t) := by
  intro Y
  have hAbs : Summable (fun j : ℕ => |a ^ j|) := by
    simp_rw [abs_pow]
    exact (theorem_14_20 a ha).2
  obtain ⟨hSum, _, _⟩ := theorem_14_6 hMeas hErg hInt hAbs
  let ψ := fun z : ℕ → ℝ => c / (1 - a) + ∑' j : ℕ, a ^ j * z j
  have hψ : Measurable ψ :=
    measurable_const.add (Measurable.tsum fun j => measurable_const.mul (measurable_pi_apply j))
  have hStat : StrictlyStationary P Y := theorem_14_2 hMeas hErg.toMeasurePreserving hψ
  have hEY : ErgodicProcess P Y := theorem_14_5 hMeas hErg hψ
  have hY (t : ℤ) : Measurable (Y t) := hψ.comp
    (measurable_pi_iff.mpr fun j => hMeas (t - j))
  have hA1 : a ≠ 1 := by
    intro h
    subst a
    norm_num at ha
  have hEq : SatisfiesAR1 P c a Y e := by
    intro t
    filter_upwards [hSum] with ω hω
    have hSeries : linearFilter (fun j : ℕ => a ^ j) e t ω =
        e t ω + a * linearFilter (fun j : ℕ => a ^ j) e (t - 1) ω := by
      unfold linearFilter
      rw [(hω t).tsum_eq_zero_add]
      simp only [pow_zero, Nat.cast_zero, sub_zero, one_mul]
      congr 1
      rw [← tsum_mul_left]
      exact tsum_congr fun j => by
        rw [pow_succ', Nat.cast_succ, sub_add_eq_sub_sub, mul_assoc]
        rw [show t - (j : ℤ) - 1 = t - 1 - j by ring]
    change c / (1 - a) + linearFilter (fun j : ℕ => a ^ j) e t ω =
      c + a * (c / (1 - a) + linearFilter (fun j : ℕ => a ^ j) e (t - 1) ω) + e t ω
    rw [hSeries]
    field_simp [sub_ne_zero.mpr hA1.symm]
    ring
  exact ⟨hSum, hStat, hEY, hEq,
    fun Z hZmeas hZstat hZsolve t => ar1_unique_of_stationary ha hY hZmeas hStat hZstat hEq hZsolve t⟩

end Hansen_METRICS.Ch14
