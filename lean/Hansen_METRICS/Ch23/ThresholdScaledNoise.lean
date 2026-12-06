import Hansen_METRICS.Ch23.ThresholdScoreUnbounded
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set AsymptoticStatistics.EmpiricalProcess
open scoped BigOperators ENNReal Topology

namespace Hansen_METRICS.Ch23

private theorem threshold_measure_le_outerMeasureStar {Ξ : Type*} [MeasurableSpace Ξ]
    (μ : Measure Ξ) (E : Set Ξ) : μ E ≤ μ.outerMeasureStar E := by
  unfold Measure.outerMeasureStar outerExpectation
  refine le_iInf fun U => ?_
  have hLe : E ⊆ {ξ | (1 : ℝ≥0∞) ≤ U.val ξ} := by
    intro x hx
    have h := U.property.2 x
    simpa only [mem_ofPred_eq, indicator_of_mem hx, Pi.one_apply] using h
  exact (measure_mono hLe).trans (by
    simpa using meas_ge_le_lintegral_div U.property.1.aemeasurable
      (by simp : (1 : ℝ≥0∞) ≠ 0) (by simp))

private theorem threshold_sqrt_mul_inv_succ_le_one (n : ℕ) :
    Real.sqrt n * ((n : ℝ)+1)⁻¹ ≤ 1 := by
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]
  have hle := sq_nonneg (Real.sqrt (n : ℝ) - 1)
  nlinarith only [hle, Real.sq_sqrt (Nat.cast_nonneg n)]

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). A rescaling growing more slowly than the sample square root preserves
uniform convergence of centered upper-threshold sample marks to zero. -/
theorem threshold_scaled_centered_upper_mark_uniform {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Ξ} [IsProbabilityMeasure μ]
    (X : ℕ → Ξ → Ω) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hLaw : μ.map (X 0) = P) {q w : Ω → ℝ} (hq : Measurable q) (hw : Measurable w)
    (hw₂ : MemLp w 2 P) {a b : ℝ} (hab : a ≤ b) (s : ℕ → ℝ)
    (hs : Tendsto (fun n : ℕ => |s n| / Real.sqrt n) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n => μ.real {ξ | ∃ t ∈ Icc a b, ε ≤ |s n *
      (empiricalAvg ((q ⁻¹' Ici t).indicator w) n (fun i : Fin n => X i.val ξ) -
        ∫ x in q ⁻¹' Ici t, w x ∂P)|}) atTop (𝓝 0) := by
  intro ε hε
  let q' (x : Ω) := max (a-1) (min (q x) (b+1))
  let lo := a-1
  let hi := b+2
  let S := Icc lo hi
  let A (t : S) := thresholdLocalBin q' 0 1 lo t.val
  let F := range fun t : S => (A t).indicator w
  let obs (n : ℕ) (ξ : Ξ) (i : Fin n) := X i.val ξ
  let Pn (n : ℕ) (ξ : Ξ) := empiricalProcess P n (obs n ξ)
  let Z (n : ℕ) (ξ : Ξ) := supNormOver F (Pn n ξ)
  have hRange : lo ≤ hi := by dsimp [lo, hi]; linarith
  let R : S := ⟨hi, right_mem_Icc.2 hRange⟩
  have hql (x : Ω) : lo ≤ q' x := le_max_left _ _
  have hqu (x : Ω) : q' x < hi := by
    dsimp [q', hi]
    exact max_lt (by linarith) ((min_le_right _ _).trans_lt (by linarith))
  have hFull : A R = univ := by
    ext x
    simp [A, R, thresholdLocalBin, hql, hqu]
  have hA (t : ℝ) (ht : t ∈ Icc a b) : t ∈ S := by
    unfold S lo hi
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hHalf (t : ℝ) (ht : t ∈ Icc a b) : A ⟨t,hA t ht⟩ = q ⁻¹' Iio t := by
    ext x
    simp only [A, thresholdLocalBin, sub_zero, div_one, mem_Ico, mem_preimage, mem_Iio, hql, true_and]
    unfold q'
    rw [max_lt_iff, min_lt_iff]
    constructor
    · rintro ⟨_, ht' | ht'⟩
      · exact ht'
      · linarith [ht.2]
    · intro hx
      exact ⟨by linarith [ht.1], Or.inl hx⟩
  obtain ⟨K, hK, hM⟩ := threshold_unbounded_score_maximal_bound
  let C := K * eLpNorm (fun x => |w x|) 2 P + ENNReal.ofReal (2 * ∫ x, (w x)^2 ∂P)
  have hWabs : MemLp (fun x => |w x|) 2 P := by simpa only [Real.norm_eq_abs] using hw₂.norm
  have hC : C < ∞ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top hK hWabs.eLpNorm_lt_top, ENNReal.ofReal_lt_top⟩
  have hZ (n : ℕ) : outerExpectation μ (Z n) ≤ C := by
    have hq' : Measurable q' := measurable_const.max (hq.min measurable_const)
    have hb := hM P μ X hX hind hid hLaw hq' hw hw₂ 0 1 hRange n
    change outerExpectation μ (Z n) ≤ K * eLpNorm ((A R).indicator (fun x => |w x|)) 2 P +
      ENNReal.ofReal (2 * (Real.sqrt n * ((n : ℝ)+1)⁻¹) * ∫ x in A R, (w x)^2 ∂P) at hb
    rw [hFull, indicator_univ, Measure.restrict_univ] at hb
    refine hb.trans (add_le_add_right (ENNReal.ofReal_le_ofReal ?_) _)
    simpa only [mul_one] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (threshold_sqrt_mul_inv_succ_le_one n) (by norm_num : (0 : ℝ) ≤ 2))
      (integral_nonneg fun x => sq_nonneg (w x))
  let κ (n : ℕ) := ENNReal.ofReal (2 * (|s n| / Real.sqrt n))
  let E (n : ℕ) := {ξ | ∃ t ∈ Icc a b, ε ≤ |s n *
      (empiricalAvg ((q ⁻¹' Ici t).indicator w) n (obs n ξ) -
        ∫ x in q ⁻¹' Ici t, w x ∂P)|}
  have hκ : Tendsto κ atTop (𝓝 0) := by
    have h' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hs.const_mul 2)
    simpa only [Function.comp_def, mul_zero, ENNReal.ofReal_zero, κ] using h'
  have hLim : Tendsto (fun n => (κ n * C / ENNReal.ofReal ε).toReal) atTop (𝓝 0) := by
    have h' := ENNReal.Tendsto.div_const (ENNReal.Tendsto.mul_const hκ (Or.inr hC.ne))
      (Or.inr (ENNReal.ofReal_ne_zero_iff.mpr hε))
    simp only [zero_mul, ENNReal.zero_div] at h'
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).tendsto.comp h'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hSquare : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn'
  have hSub : E n ⊆ {ξ | ENNReal.ofReal ε ≤ κ n * Z n ξ} := by
    rintro ξ ⟨t, ht, hξ⟩
    let L := (q ⁻¹' Iio t).indicator w
    let U := (q ⁻¹' Ici t).indicator w
    have hEq : U = w - L := by
      funext x
      by_cases hx : t ≤ q x <;> simp [U, L, hx, not_lt.mpr, not_le.mp]
    have hInt := hw₂.integrable (by norm_num)
    have hLin : Pn n ξ U = Pn n ξ w - Pn n ξ L := by
      rw [hEq]
      exact empiricalProcess_sub _ _ _ _ _ hInt (hInt.indicator (hq measurableSet_Iio))
    have hLmem : L ∈ F := by
      refine ⟨⟨t,hA t ht⟩, ?_⟩
      change (A ⟨t,hA t ht⟩).indicator w = L
      rw [hHalf t ht]
    have hwmem : w ∈ F := by
      refine ⟨R, ?_⟩
      change (A R).indicator w = w
      rw [hFull, indicator_univ]
    have hZL := le_supNormOver (z := Pn n ξ) hLmem
    have hZw := le_supNormOver (z := Pn n ξ) hwmem
    have hNormBound : ENNReal.ofReal |Pn n ξ U| ≤ 2 * Z n ξ := by
      rw [hLin]
      calc
        _ ≤ ENNReal.ofReal (|Pn n ξ w| + |Pn n ξ L|) :=
          ENNReal.ofReal_le_ofReal (abs_sub _ _)
        _ = _ := ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
        _ ≤ Z n ξ + Z n ξ := add_le_add hZw hZL
        _ = 2 * Z n ξ := (two_mul _).symm
    have hScale : ENNReal.ofReal |s n * (empiricalAvg U n (obs n ξ) -
        ∫ x in q ⁻¹' Ici t, w x ∂P)| =
        ENNReal.ofReal (|s n| / Real.sqrt n) * ENNReal.ofReal |Pn n ξ U| := by
      have heq : Pn n ξ U = Real.sqrt n * (empiricalAvg U n (obs n ξ) -
          ∫ x in q ⁻¹' Ici t, w x ∂P) := by
        unfold Pn empiricalProcess U
        rw [integral_indicator (hq measurableSet_Ici)]
      rw [heq, abs_mul, abs_mul, abs_of_nonneg hSquare.le,
        ← ENNReal.ofReal_mul (div_nonneg (abs_nonneg _) hSquare.le)]
      congr 1
      rw [← mul_assoc, div_mul_cancel₀ _ hSquare.ne']
    refine (ENNReal.ofReal_le_ofReal hξ).trans ?_
    rw [hScale]
    calc
      _ ≤ ENNReal.ofReal (|s n| / Real.sqrt n) * (2 * Z n ξ) := mul_le_mul_right hNormBound _
      _ = κ n * Z n ξ := by
        dsimp only [κ]
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
        ac_rfl
  have hm : μ (E n) ≤ κ n * C / ENNReal.ofReal ε := by
    refine (measure_mono hSub).trans ((threshold_measure_le_outerMeasureStar μ _).trans ?_)
    refine (outerExpectation_markov _ (ENNReal.ofReal_ne_zero_iff.mpr hε) ENNReal.ofReal_ne_top).trans ?_
    refine ENNReal.div_le_div_right ?_ _
    rw [show (fun ξ => κ n * Z n ξ) = κ n • Z n from rfl,
      outerExpectation_const_smul _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_right (hZ n) _
  exact ENNReal.toReal_mono
    (ENNReal.div_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC.ne)
      (ENNReal.ofReal_ne_zero_iff.mpr hε)) hm

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). The scale n to the alpha grows more slowly than the sample square root
for alpha strictly below one half. -/
theorem threshold_rpow_div_sqrt_tendsto {α : ℝ} (hα : α < 1/2) :
    Tendsto (fun n : ℕ => |(n : ℝ)^α| / Real.sqrt n) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hα)).comp tendsto_natCast_atTop_atTop
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [abs_of_nonneg (Real.rpow_nonneg hn'.le _), Real.sqrt_eq_rpow,
    ← Real.rpow_sub hn', neg_sub]
  rfl

end Hansen_METRICS.Ch23
