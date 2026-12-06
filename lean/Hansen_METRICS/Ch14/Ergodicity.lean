import Hansen_METRICS.Ch14.Stationarity
import StatLean.TimeSeries.ForMathlib.Ergodic.Birkhoff
import Mathlib.MeasureTheory.Measure.MeasuredSets

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set StatLean.TimeSeries
open scoped ENNReal Topology symmDiff

namespace Hansen_METRICS.Ch14

private theorem ae_empty_or_univ_of_square {E : Type*} [MeasurableSpace E] {Q : Measure E}
    [IsProbabilityMeasure Q] {A : Set E} (hm : MeasurableSet A)
    (h : Q.real A = Q.real A * Q.real A) : EventuallyEmptyOrUniv A (ae Q) := by
  have hP : Q.real A * (Q.real A - 1) = 0 := by linarith
  have hq : ENNReal.ofReal (Q.real A) = Q A := ENNReal.ofReal_toReal (measure_ne_top _ _)
  rw [eventuallyEmptyOrUniv_iff']
  rcases mul_eq_zero.mp hP with h₀ | h₁
  · left
    apply ae_eq_empty.mpr
    rw [← hq, h₀, ENNReal.ofReal_zero]
  · right
    apply (ae_eq_univ_iff_measure_eq hm.nullMeasurableSet).mpr
    rw [← hq, sub_eq_zero.mp h₁, ENNReal.ofReal_one, measure_univ]

private theorem indicator_expectation {S : Type*} [MeasurableSpace S] {Q : Measure S}
    (A : Set S) (hm : MeasurableSet A) : (∫ y, A.indicator (fun _ => (1 : ℝ)) y ∂Q) = Q.real A := by
  rw [integral_indicator hm]
  simp [measureReal_def]

private theorem ergodic_iff_cesaro_events {S : Type*} [MeasurableSpace S]
    {Q : Measure S} [IsProbabilityMeasure Q] {T : S → S} (hT : MeasurePreserving T Q Q) :
    Ergodic T Q ↔ ∀ A B : Set S, MeasurableSet A → MeasurableSet B →
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, Q.real ((T^[k] ⁻¹' A) ∩ B))
        atTop (𝓝 (Q.real A * Q.real B)) := by
  constructor
  · intro he A B hA hB
    let g := A.indicator (fun _ => (1 : ℝ))
    let w := B.indicator (fun _ => (1 : ℝ))
    have hg : Measurable g := measurable_const.indicator hA
    have hw : Measurable w := measurable_const.indicator hB
    have hi : Integrable g Q := (integrable_const _).indicator hA
    have hg₀ (y : S) : 0 ≤ g y ∧ g y ≤ 1 := by
      by_cases h : y ∈ A <;> simp [g, h]
    have hw₀ (y : S) : 0 ≤ w y ∧ w y ≤ 1 := by
      by_cases h : y ∈ B <;> simp [w, h]
    have hMean : (∫ y, g y ∂Q) = Q.real A := indicator_expectation A hA
    have hAE := birkhoffAverage_ae_tendsto_integral he hT.measurable hi
    rw [hMean] at hAE
    have h₀ : Tendsto (fun n => ∫ y, birkhoffAverage ℝ T g n y * w y ∂Q) atTop
        (𝓝 (∫ y, Q.real A * w y ∂Q)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ : S => 1)
        (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => Eventually.of_forall fun y => ?_)
        (integrable_const _) (hAE.mono fun y hy => hy.mul_const _)
      · have hg' (i : ℕ) : Measurable (fun y => g ((T^[i]) y)) := hg.comp (hT.measurable.iterate i)
        exact (((Finset.measurable_fun_sum _ fun i _ => hg' i).const_mul _).mul hw).aestronglyMeasurable
      · have hs₀ : 0 ≤ ∑ k ∈ Finset.range n, g ((T^[k]) y) := Finset.sum_nonneg fun k _ => (hg₀ _).1
        have hs₁ : (∑ k ∈ Finset.range n, g ((T^[k]) y)) ≤ n := by
          simpa using Finset.sum_le_sum (s := Finset.range n) (fun k _ => (hg₀ ((T^[k]) y)).2)
        have hAvg0 : 0 ≤ birkhoffAverage ℝ T g n y :=
          mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) hs₀
        have hAvg1 : birkhoffAverage ℝ T g n y ≤ 1 := by
          change (n : ℝ)⁻¹ * (∑ k ∈ Finset.range n, g ((T^[k]) y)) ≤ 1
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · simp
          · rw [← div_eq_inv_mul, div_le_one (Nat.cast_pos.mpr hn)]
            exact hs₁
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hAvg0 (hw₀ y).1)]
        calc
          _ ≤ (1 : ℝ) * w y := mul_le_mul_of_nonneg_right hAvg1 (hw₀ y).1
          _ ≤ 1 := by simpa only [one_mul] using (hw₀ y).2
    have hW : (∫ y, Q.real A * w y ∂Q) = Q.real A * Q.real B := by
      rw [integral_const_mul]
      exact congrArg (Q.real A * ·) (indicator_expectation B hB)
    rw [hW] at h₀
    have hcell (k : ℕ) :
        (fun y => g ((T^[k]) y) * w y) = ((T^[k] ⁻¹' A) ∩ B).indicator (fun _ => (1 : ℝ)) := by
      funext y
      by_cases hk : (T^[k]) y ∈ A <;> by_cases hby : y ∈ B <;> simp [g, w, hk, hby]
    have hN (n : ℕ) : (∫ y, birkhoffAverage ℝ T g n y * w y ∂Q) =
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, Q.real ((T^[k] ⁻¹' A) ∩ B) := by
      simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, mul_assoc, Finset.sum_mul, integral_const_mul]
      rw [integral_finsetSum]
      · congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hcell]
        exact indicator_expectation _ ((hT.measurable.iterate k hA).inter hB)
      · intro k _
        rw [hcell]
        exact (integrable_const _).indicator ((hT.measurable.iterate k hA).inter hB)
    exact h₀.congr (fun n => hN n)
  · intro h
    refine ⟨hT, ⟨fun A hA hInv => ?_⟩⟩
    have hlim := h A A hA hA
    have hA' (k : ℕ) : T^[k] ⁻¹' A = A := IsFixedPt.preimage_iterate hInv k
    have hConst : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, Q.real ((T^[k] ⁻¹' A) ∩ A))
        atTop (𝓝 (Q.real A)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      simp only [hA', inter_self, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]
    exact ae_empty_or_univ_of_square hA (tendsto_nhds_unique hConst hlim)

/-- ECON Theorem 14.8. A stationary path law is ergodic exactly when its
averaged lagged event intersections converge to the product of event probabilities. -/
theorem theorem_14_8 {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℤ → Ω → E}
    (hs : StrictlyStationary P Y) :
    let Q := processLaw P Y
    ErgodicProcess P Y ↔ ∀ A B : Set (ℤ → E), MeasurableSet A → MeasurableSet B →
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
        Q.real ((timeShift^[k] ⁻¹' A) ∩ B)) atTop (𝓝 (Q.real A * Q.real B)) := by
  have hQ : IsProbabilityMeasure (processLaw P Y) := inferInstanceAs
    (IsProbabilityMeasure (P.map (fun ω t => Y t ω)))
  exact ergodic_iff_cesaro_events hs

private theorem cylinder_independent_of_shift {E : Type*} [MeasurableSpace E]
    {Q : Measure (ℤ → E)} {C : Set (ℤ → E)}
    (hId : iIndepFun (fun (i : ℤ) (y : ℤ → E) => y i) Q)
    (hC : C ∈ measurableCylinders (fun _ : ℤ => E)) :
    ∃ n : ℕ, Q (C ∩ (timeShift^[n] ⁻¹' C)) = Q C * Q (timeShift^[n] ⁻¹' C) := by
  classical
  obtain ⟨I, V, hm, hEq⟩ := (mem_measurableCylinders C).mp hC
  let M := ∑ i ∈ I, Int.natAbs i
  let n := 2 * M + 1
  let J := I.image (fun i => i + (n : ℤ))
  have hM (i : ℤ) (hi : i ∈ I) : i.natAbs ≤ M := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
  have hDisj : Disjoint I J := by
    rw [Finset.disjoint_left]
    intro i hi hj
    obtain ⟨j, hjI, hji⟩ := Finset.mem_image.mp hj
    have hiM := hM i hi
    have hjM := hM j hjI
    dsimp [n] at hji
    omega
  let R := fun (y : J → E) (i : I) => y ⟨i.1 + (n : ℤ), Finset.mem_image_of_mem _ i.2⟩
  have hR : Measurable R := measurable_pi_iff.mpr fun i => measurable_pi_apply _
  have hInd := hId.indepFun_finset I J hDisj (fun i => measurable_pi_apply i)
  have hmap : timeShift^[n] ⁻¹' C = (fun y (j : J) => y j.1) ⁻¹' (R ⁻¹' V) := by
    rw [hEq, show timeShift^[n] = timeShiftBy (n : ℤ) from by
      change (timeShiftBy (E := E) 1)^[n] = _
      simpa only [mul_one] using iterate_timeShiftBy (E := E) 1 n]
    rfl
  refine ⟨n, ?_⟩
  rw [hmap, hEq]
  exact hInd.measure_inter_preimage_eq_mul V (R ⁻¹' V) hm (hR hm)

private theorem measureReal_diff_le_symmDiff {S : Type*} [MeasurableSpace S]
    {Q : Measure S} [IsFiniteMeasure Q] {A B : Set S} (ha : MeasurableSet A) (hb : MeasurableSet B) :
    |Q.real A - Q.real B| ≤ Q.real (A ∆ B) := by
  let a : MeasuredSets Q := ⟨A, ha⟩
  let b : MeasuredSets Q := ⟨B, hb⟩
  have ha' : Q.real A - Q.real B ≤ Q.real (A ∆ B) := MeasuredSets.real_sub_real_le_dist a b
  have hb' : Q.real B - Q.real A ≤ Q.real (B ∆ A) := MeasuredSets.real_sub_real_le_dist b a
  rw [symmDiff_comm B A] at hb'
  exact abs_le.mpr ⟨by linarith, ha'⟩

set_option maxHeartbeats 2000000 in
/-- ECON Theorem 14.4. An iid two-sided process is ergodic. Approximate an
invariant event by a finite cylinder, whose distant shift is independent. -/
theorem theorem_14_4 {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℤ → Ω → E} (hY : ∀ t, Measurable (Y t))
    (hi : iIndepFun Y P) (hid : ∀ t, IdentDistrib (Y t) (Y 0) P P) : ErgodicProcess P Y := by
  let Q := processLaw P Y
  have hQ : IsProbabilityMeasure Q := inferInstanceAs (IsProbabilityMeasure (P.map (fun ω t => Y t ω)))
  have hT := theorem_14_1 hY hi hid
  have hQId : iIndepFun (fun (i : ℤ) (y : ℤ → E) => y i) Q := by
    change iIndepFun (fun (i : ℤ) (y : ℤ → E) => y i) (processLaw P Y)
    rw [iid_processLaw hY hi hid]
    exact iIndepFun_infinitePi (X := fun _ (x : E) => x) (fun _ => measurable_id)
  refine ⟨hT, ⟨fun A hA hInv => ae_empty_or_univ_of_square hA ?_⟩⟩
  change Q.real A = Q.real A * Q.real A
  let p := Q.real A
  change p = p * p
  by_contra hp
  let δ := |p - p * p| / 5
  have hδ : 0 < δ := div_pos (abs_pos.mpr (sub_ne_zero.mpr hp)) (by norm_num)
  obtain ⟨C, hC, hClose⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := Q)
    (isSetRing_measurableCylinders (α := fun _ : ℤ => E))
    ⟨{univ}, countable_singleton _, singleton_subset_iff.mpr (univ_mem_measurableCylinders _), by simp⟩
    generateFrom_measurableCylinders.symm hA (ENNReal.ofReal_pos.mpr hδ)
  have hc : MeasurableSet C := MeasurableSet.of_mem_measurableCylinders hC
  have hClose' : Q.real (C ∆ A) < δ := by
    have hh := (ENNReal.toReal_lt_toReal (measure_ne_top Q _) ENNReal.ofReal_ne_top).2 hClose
    simpa only [measureReal_def, ENNReal.toReal_ofReal hδ.le] using hh
  obtain ⟨n, hInd⟩ := cylinder_independent_of_shift hQId hC
  let T := timeShift (E := E)^[n]
  have ht : MeasurePreserving T Q Q := hT.iterate n
  have hFix : T ⁻¹' A = A := IsFixedPt.preimage_iterate hInv n
  have hInter : ((C ∩ T ⁻¹' C) ∆ A) ⊆ (C ∆ A) ∪ (T ⁻¹' (C ∆ A)) := by
    rw [preimage_symmDiff, hFix]
    intro x hx
    simp only [Set.symmDiff_def, mem_inter_iff, mem_union, Set.mem_sdiff] at hx ⊢
    tauto
  have hDiff : Q.real ((C ∩ T ⁻¹' C) ∆ A) ≤ 2 * Q.real (C ∆ A) := by
    calc
      _ ≤ Q.real ((C ∆ A) ∪ (T ⁻¹' (C ∆ A))) := measureReal_mono hInter
      _ ≤ Q.real (C ∆ A) + Q.real (T ⁻¹' (C ∆ A)) := measureReal_union_le _ _
      _ = _ := by rw [ht.measureReal_preimage (hc.symmDiff hA).nullMeasurableSet]; ring
  let q := Q.real C
  have hSq : Q.real (C ∩ T ⁻¹' C) = q * q := by
    change Q.real (C ∩ (timeShift^[n] ⁻¹' C)) = _
    rw [measureReal_def, hInd, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    rw [show (timeShift^[n] ⁻¹' C) = T ⁻¹' C from rfl, ht.measureReal_preimage hc.nullMeasurableSet]
  have hqa : |q - p| ≤ Q.real (C ∆ A) := measureReal_diff_le_symmDiff hc hA
  have hSqApprox : |q * q - p| ≤ 2 * Q.real (C ∆ A) := by
    have h := measureReal_diff_le_symmDiff (Q := Q) (hc.inter (ht.measurable hc)) hA
    rw [hSq] at h
    exact h.trans hDiff
  have hpq : 0 ≤ p + q ∧ p + q ≤ 2 := by
    exact ⟨add_nonneg measureReal_nonneg measureReal_nonneg, by
      have h₀ : p ≤ 1 := measureReal_le_one
      have h₁ : q ≤ 1 := measureReal_le_one
      linarith⟩
  have hSq' : |q * q - p * p| ≤ 2 * Q.real (C ∆ A) := by
    rw [show q * q - p * p = (q - p) * (p + q) by ring, abs_mul, abs_of_nonneg hpq.1]
    exact (mul_le_mul hqa hpq.2 hpq.1 measureReal_nonneg).trans_eq (mul_comm _ _)
  have hTot : |p - p * p| ≤ 4 * Q.real (C ∆ A) := by
    rw [show p - p * p = -(q * q - p) + (q * q - p * p) by ring]
    have h := abs_add_le (-(q * q - p)) (q * q - p * p)
    rw [abs_neg] at h
    linarith
  dsimp [δ] at hClose'
  linarith [abs_nonneg (p - p * p)]

end Hansen_METRICS.Ch14
