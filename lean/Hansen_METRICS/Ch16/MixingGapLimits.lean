import Hansen_METRICS.Ch16.MixingBlockLimits
import Hansen_METRICS.Ch16.MixingMaximalTail
import Hansen_PSE.Common.TendstoInMeasure

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Hansen_PSE.Common
open scoped ENNReal Topology

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.4. The short gaps discarded between consecutive blocks. -/
def mixingGap : ℕ → ℕ := fun n => ⌊Real.sqrt (n : ℝ)⌋₊

theorem mixingGap_tendsto_atTop : Tendsto mixingGap atTop atTop :=
  tendsto_nat_floor_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

theorem mixingGap_ratio_tendsto_zero :
    Tendsto (fun n => (mixingGap n : ℝ)/(n : ℝ)) atTop (𝓝 0) := by
  have hs : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
    (.of_forall fun _ => by positivity) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hs0 := Real.sqrt_pos.mpr hnR
  calc
    _ ≤ Real.sqrt (n : ℝ)/(n : ℝ) :=
      div_le_div_of_nonneg_right (Nat.floor_le (Real.sqrt_nonneg _)) hnR.le
    _ = _ := by
      apply (div_eq_iff hnR.ne').mpr
      calc
        Real.sqrt (n : ℝ) = (Real.sqrt (n : ℝ))⁻¹ * ((Real.sqrt (n : ℝ))^2) := by
          rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hs0.ne', one_mul]
        _ = _ := by rw [Real.sq_sqrt hnR.le]

private theorem seriesGridIndex_ratio_tendsto (t : UnitTime) :
    Tendsto (fun n : ℕ => ((seriesGridIndex n t).val : ℝ)/(n : ℝ)) atTop (𝓝 (t : ℝ)) := by
  have hh := (tendsto_nat_floor_mul_div_atTop t.property.1).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [Function.comp_def, seriesGridIndex_val, mul_comm (t : ℝ)] using hh

/-- ECON Theorem 16.4. Removing a square-root-size gap preserves every
nondegenerate grid interval's asymptotic sample fraction. -/
theorem mixing_trimmed_window {a b : UnitTime} (h : a < b) :
    let L (n : ℕ) := (seriesGridIndex n a).val
    let R (n : ℕ) := (seriesGridIndex n b).val
    let len (n : ℕ) := R n - (L n + mixingGap n)
    (∀ᶠ n in atTop, L n+mixingGap n ≤ R n) ∧ Tendsto len atTop atTop ∧
      Tendsto (fun n : ℕ => (len n : ℝ)/(n : ℝ)) atTop (𝓝 ((b : ℝ)-(a : ℝ))) := by
  intro L R len
  let c := (b : ℝ)-(a : ℝ)
  have hc : 0 < c := sub_pos.mpr h
  let f (n : ℕ) := (R n : ℝ)/(n : ℝ) - (L n : ℝ)/(n : ℝ) - (mixingGap n : ℝ)/(n : ℝ)
  have hf : Tendsto f atTop (𝓝 c) := by
    simpa only [sub_zero, c, f, L, R] using
      ((seriesGridIndex_ratio_tendsto b).sub (seriesGridIndex_ratio_tendsto a)).sub
        mixingGap_ratio_tendsto_zero
  have hEv : ∀ᶠ n in atTop, L n + mixingGap n ≤ R n := by
    filter_upwards [hf.eventually (Ioi_mem_nhds hc), eventually_gt_atTop (0 : ℕ)] with n hn npos
    have hd : 0 < (n : ℝ) := Nat.cast_pos.mpr npos
    change 0 < f n at hn
    have hh : f n = ((R n : ℝ)-((L n : ℝ)+(mixingGap n : ℝ)))/(n : ℝ) := by
      unfold f
      ring
    rw [hh] at hn
    have hh' := (lt_div_iff₀ hd).mp hn
    have hc' : (L n : ℝ)+(mixingGap n : ℝ) ≤ (R n : ℝ) := by linarith
    exact_mod_cast hc'
  have hlen : Tendsto (fun n => (len n : ℝ)/(n : ℝ)) atTop (𝓝 c) := by
    refine hf.congr' ?_
    filter_upwards [hEv] with n hn
    change f n = ((R n - (L n + mixingGap n) : ℕ) : ℝ)/(n : ℝ)
    rw [Nat.cast_sub hn, Nat.cast_add]
    unfold f
    ring
  refine ⟨hEv, tendsto_atTop.mpr (fun M => ?_), hlen⟩
  have hHalf : c/2 < c := by linarith
  filter_upwards [hlen.eventually (Ioi_mem_nhds hHalf),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop ((M : ℝ)/(c/2)),
    eventually_gt_atTop (0 : ℕ)] with n hn hM hn₀
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn₀
  have hc2 : 0 < c/2 := by positivity
  have hlow := (div_le_iff₀ hc2).mp hM
  have hlarge := (lt_div_iff₀ hnR).mp (show c/2 < (len n : ℝ)/(n : ℝ) from hn)
  have hM' : (M : ℝ) ≤ (len n : ℝ) := by nlinarith only [hlow,hlarge]
  exact_mod_cast hM'

set_option maxHeartbeats 1500000 in
/-- ECON Theorem 16.4. A translated block with length negligible relative to
the sample size has a negligible square-root-sample normalized sum. -/
theorem mixing_negligible_block {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {u : VectorSeries Ω m} {r : ℝ}
    (h : StationaryMixingIncrements P u r) (s : ℕ → ℤ) (G : ℕ → ℕ)
    (hG : Tendsto (fun n => (G n : ℝ)/(n : ℝ)) atTop (𝓝 0)) :
    TendstoInMeasure P (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ • mixingVectorSum u (s n) (G n) ω)
      atTop (fun _ => 0) := by
  rw [tendstoInMeasure_euclideanSpace_iff_coord]
  intro j
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  obtain ⟨L,hL,hB⟩ := mixing_scalar_block_tail h j (by norm_num : 0 < (1 : ℝ))
  have hRatio : Tendsto (fun n => Real.sqrt ((G n : ℝ)/(n : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp hG
  have hεL : 0 < ε/(2*L) := by positivity
  have hSmall : ∀ᶠ n in atTop, Real.sqrt ((G n : ℝ)/(n : ℝ)) < ε/(2*L) :=
    hRatio.eventually (Iio_mem_nhds hεL)
  have hUp := hG.const_mul (8/(ε^2))
  rw [mul_zero] at hUp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUp
    (.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hSmall,eventually_gt_atTop (0 : ℕ)] with n hn hpos
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hpos
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR
  let a := ε * Real.sqrt (n : ℝ)
  have ha : 0 < a := mul_pos hε hsqrt
  have hh : L * Real.sqrt (G n) ≤ a/2 := by
    have ht : Real.sqrt (G n) / Real.sqrt (n : ℝ) < ε/(2*L) := by
      simpa only [Real.sqrt_div (Nat.cast_nonneg (G n))] using hn
    have he := (div_lt_iff₀ hsqrt).mp ht
    apply le_of_lt
    calc
      L * Real.sqrt (G n) < L * (ε/(2*L)*Real.sqrt (n : ℝ)) :=
        mul_lt_mul_of_pos_left he hL
      _ = _ := by unfold a; field_simp [hL.ne']
  let A := {ω | ∃ k ≤ G n, a ≤ |mixingScalarSum (mixingCoordinate u j) (s n) k ω|}
  have hSub : {ω | ε ≤ ‖((Real.sqrt n)⁻¹ • mixingVectorSum u (s n) (G n) ω).ofLp j -
      (0 : EuclideanSpace ℝ (Fin m)).ofLp j‖} ⊆ A := by
    intro ω hω
    refine ⟨G n,le_rfl,?_⟩
    change ε ≤ ‖(Real.sqrt n)⁻¹ * (mixingVectorSum u (s n) (G n) ω).ofLp j - 0‖ at hω
    rw [sub_zero, Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr hsqrt.le),
      ← div_eq_inv_mul] at hω
    exact (le_div_iff₀ hsqrt).mp (by simpa only [mixingVectorSum_coord,
      mixingScalarSum, mixingCoordinate] using hω)
  change P.real _ ≤ _
  apply le_trans (ENNReal.toReal_mono (measure_ne_top P A) (measure_mono hSub))
  have hg := hB (s n) (G n) a ha hh
  have hgr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hg
  rw [ENNReal.toReal_ofReal (by positivity)] at hgr
  refine hgr.trans_eq ?_
  have ha2 : (a/2)^2 = ε^2*(n : ℝ)/4 := by
    dsimp [a]
    rw [div_pow, mul_pow, Real.sq_sqrt hnR.le]
    ring
  rw [ha2]
  field_simp [hε.ne',hnR.ne']; ring

end Hansen_METRICS.Ch16
