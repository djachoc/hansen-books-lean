import Hansen_METRICS.Ch16.ADFLevelCorrection
import Hansen_METRICS.Ch16.TimeSeriesModels

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal ENNReal

namespace Hansen_METRICS.Ch16

theorem adf_fixed_div_sqrt_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : Ω → ℝ} (hT : Measurable T) :
    TendstoInMeasure P (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ * T ω) atTop 0 := by
  apply tendstoInMeasure_of_tendsto_ae
  · exact fun n => (measurable_const.mul hT).aestronglyMeasurable
  · apply Eventually.of_forall
    intro ω
    have h : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa only [Pi.zero_apply, zero_mul] using h.mul_const (T ω)

private theorem adf_tendstoInMeasure_add_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f g : ℕ → Ω → ℝ}
    (hf : TendstoInMeasure P f atTop 0) (hg : TendstoInMeasure P g atTop 0) :
    TendstoInMeasure P (fun n ω => f n ω + g n ω) atTop 0 := by
  intro ε hε
  have hp : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
  have hlim := (hf (ε / 2) hp).add (hg (ε / 2) hp)
  simp only [zero_add] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) fun n => ?_
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  by_contra hn
  simp only [Pi.zero_apply, edist_zero_right, Set.mem_union, Set.mem_ofPred_eq, not_or,
    not_le] at hω hn
  exact hω.not_gt ((enorm_add_le _ _).trans_lt
    ((ENNReal.add_lt_add hn.1 hn.2).trans_le (ENNReal.add_halves ε).le))

/-- ECON Theorem 16.13. For a square-integrable stationary transitory component, the maximum
of its first n observations is negligible at the square-root-n scale. -/
theorem adf_correction_max_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (T : ℤ → Ω → ℝ)
    (hT : ∀ t, Measurable (T t) ∧ MemLp (T t) 2 P ∧ IdentDistrib (T t) (T 0) P P)
    (s : ℤ) :
    TendstoInMeasure P (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ *
      (((Finset.range n).sup (fun j => ‖T (s + j + 1) ω‖₊) : ℝ≥0) : ℝ)) atTop 0 := by
  let V (i : ℕ) := T (s + i + 1)
  have hLp : MemLp (fun ω => |V 0 ω| ^ (2 : ℝ)) 1 P := by
    simpa only [V, Nat.cast_zero, Real.norm_eq_abs, show (2 : ℝ≥0∞).toReal = (2 : ℝ) by norm_num] using ((hT (s + 0 + 1)).2.1.norm_rpow
      (by norm_num : (2 : ENNReal) ≠ 0) (by norm_num : (2 : ENNReal) ≠ ∞))
  have hUI : UniformIntegrable (fun (i : ℕ) ω => |V i ω| ^ (2 : ℝ)) 1 P := by
    refine MemLp.uniformIntegrable_of_identDistrib (j := 0) le_rfl ENNReal.one_ne_top hLp ?_
    intro i
    exact ((hT (s + i + 1)).2.2.trans ((hT (s + 0 + 1)).2.2.symm)).comp
      (measurable_id.abs.pow_const (2 : ℝ))
  have hn (n : ℕ) : (Real.sqrt n)⁻¹ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg (Nat.cast_nonneg n)]
  change TendstoInMeasure P _ atTop (fun _ => (0 : ℝ))
  simpa only [V, hn] using (Ch06.theorem_6_15_uniformIntegrable
    (by norm_num : (0 : ℝ) < 2) hUI)

/-- ECON Theorem 16.13. The shifted sum of innovations is the change in the corrected level. -/
theorem adf_corrected_partialSum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {q : ℕ} {β : Fin q → ℝ} {Y e : ℤ → Ω → ℝ}
    (hD : stableDifferenceAR P β Y e) (s : ℤ) :
    let a := 1 - ∑ j, β j
    let J := fun t ω => a * Y t ω + adfLevelCorrection β Y t ω
    let e' := scalarAsVector (fun t => e (t + s))
    ∀ᵐ ω ∂P, ∀ n : ℕ, (vectorPartialSum e' n ω).ofLp 0 = J (n+s) ω - J s ω := by
  intro a J e'
  filter_upwards [ae_all_iff.mpr (adfLevelCorrection_increment hD)] with ω hω
  intro n
  induction n with
  | zero => simp [vectorPartialSum]
  | succ n ih =>
    have hstep := hω (↑(n+1) + s)
    have hEq : (↑(n+1) : ℤ) + s - 1 = ↑n + s := by omega
    change J (↑(n+1)+s) ω - J ((↑(n+1) : ℤ)+s-1) ω = e (↑(n+1)+s) ω at hstep
    rw [hEq] at hstep
    simp only [Nat.cast_add, Nat.cast_one] at hstep
    simp only [vectorPartialSum, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last,
      Nat.cast_add, Nat.cast_one, PiLp.add_apply] at ih ⊢
    change (∑ i : Fin n, e' (↑i.val+1) ω).ofLp 0 + e (↑n+1+s) ω =
      J (↑n+1+s) ω - J s ω
    rw [ih]
    linarith

/-- ECON Theorem 16.13. The normalized lagged level and the partial sum of the innovations
are uniformly close after correcting the level for the short-run polynomial. -/
theorem adf_normalized_level_paths_close {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {q : ℕ} {β : Fin q → ℝ}
    {Y e : ℤ → Ω → ℝ} (hD : stableDifferenceAR P β Y e) (hY : ∀ t, Measurable (Y t))
    (hT : ∀ t, Measurable (adfLevelCorrection β Y t) ∧ MemLp (adfLevelCorrection β Y t) 2 P ∧
      IdentDistrib (adfLevelCorrection β Y t) (adfLevelCorrection β Y 0) P P)
    (s : ℤ) :
    let a := 1 - ∑ j, β j
    ∀ ε > 0, Tendsto (fun n => P.real {ω | ε ≤
      dist (normalizedPartialSumPath (scalarAsVector fun t => e (t + s)) n ω)
        (normalizedLevelPath (scalarAsVector fun t ω => a * Y (t+s) ω) n ω)}) atTop (𝓝 0) := by
  intro a ε hε
  let T := adfLevelCorrection β Y
  let J (t : ℤ) (ω : Ω) := a * Y t ω + T t ω
  have hJ (t : ℤ) : Measurable (J t) := (measurable_const.mul (hY t)).add (hT t).1
  let e' := scalarAsVector (fun t => e (t + s))
  have hWalk := adf_corrected_partialSum hD s
  let M (n : ℕ) ω := (((Finset.range n).sup (fun j => ‖T (s+j+1) ω‖₊) : ℝ≥0) : ℝ)
  let C (n : ℕ) ω := (Real.sqrt n)⁻¹ * |T s ω| + (Real.sqrt n)⁻¹ * M n ω +
    (Real.sqrt n)⁻¹ * |J s ω|
  have hC : TendstoInMeasure P C atTop 0 := by
    exact adf_tendstoInMeasure_add_zero
      (adf_tendstoInMeasure_add_zero (adf_fixed_div_sqrt_tendstoInMeasure (hT s).1.abs)
        (adf_correction_max_tendstoInMeasure T hT s))
      (adf_fixed_div_sqrt_tendstoInMeasure (hJ s).abs)
  have hNonneg (n : ℕ) (ω : Ω) : 0 ≤ C n ω := by
    have hq : 0 ≤ (Real.sqrt n)⁻¹ := by positivity
    exact add_nonneg (add_nonneg (mul_nonneg hq (abs_nonneg _))
      (mul_nonneg hq (NNReal.coe_nonneg _))) (mul_nonneg hq (abs_nonneg _))
  have hbd (n : ℕ) : ∀ᵐ ω ∂P,
      dist (normalizedPartialSumPath e' n ω)
        (normalizedLevelPath (scalarAsVector fun t ω => a * Y (t+s) ω) n ω) ≤ C n ω := by
    filter_upwards [hWalk] with ω hω
    rw [dist_eq_norm]
    apply lp.norm_le_of_forall_le (hNonneg n ω)
    rintro ⟨t, i⟩
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    let j := (seriesGridIndex n t).val
    change ‖(Real.sqrt n)⁻¹ * (vectorPartialSum e' j ω).ofLp 0 -
      (Real.sqrt n)⁻¹ * (a * Y (j+s) ω)‖ ≤ C n ω
    rw [hω, ← mul_sub]
    have hJ' : J (j+s) ω - J s ω - a * Y (j+s) ω = T (j+s) ω - J s ω := by
      dsimp [J]
      ring
    rw [hJ', norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (Real.sqrt n)⁻¹)]
    have hb : |T (j+s) ω| ≤ |T s ω| + M n ω := by
      have hj : j ≤ n := Nat.le_of_lt_succ (seriesGridIndex n t).isLt
      rcases j with _ | k
      · simp only [Nat.cast_zero, zero_add, le_add_iff_nonneg_right]
        exact NNReal.coe_nonneg _
      · have hk : k ∈ Finset.range n := by
          exact Finset.mem_range.mpr (by omega)
        have hh : ‖T (s+k+1) ω‖₊ ≤ (Finset.range n).sup (fun z => ‖T (s+z+1) ω‖₊) :=
          Finset.le_sup (f := fun z : ℕ => ‖T (s+(z : ℤ)+1) ω‖₊) hk
        have h := NNReal.coe_le_coe.mpr hh
        rw [coe_nnnorm, Real.norm_eq_abs] at h
        rw [show (↑(k+1) : ℤ) + s = s + k + 1 by omega]
        exact h.trans (le_add_of_nonneg_left (abs_nonneg _))
    calc
      _ ≤ (Real.sqrt n)⁻¹ * (|T (j+s) ω| + |J s ω|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)
      _ ≤ C n ω := by
        unfold C
        rw [← mul_add, ← mul_add]
        exact mul_le_mul_of_nonneg_left (add_le_add_left hb _) (by positivity)
  have ht := (tendstoInMeasure_iff_measureReal_norm.mp hC) ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => ENNReal.toReal_nonneg) fun n => ?_
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hbd n] with ω hω hmem
  change ε ≤ ‖C n ω - (0 : Ω → ℝ) ω‖
  rw [Pi.zero_apply, sub_zero, Real.norm_of_nonneg (hNonneg n ω)]
  exact (show ε ≤ _ from hmem).trans hω

end Hansen_METRICS.Ch16



