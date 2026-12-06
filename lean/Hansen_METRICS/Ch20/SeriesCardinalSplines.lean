import Hansen_METRICS.Ch20.SeriesPolynomialPrimitives

noncomputable section

open Set Filter MeasureTheory Finset
open scoped Topology Interval Polynomial ContDiff

namespace Hansen_METRICS.Ch20

/-- ECON Theorem 20.1. The degree-zero cardinal spline is the indicator of
the unit half-open cell. Each successive spline is its unit moving integral. -/
def seriesCardinalSpline : ℕ → ℝ → ℝ
  | 0 => (Ico (0 : ℝ) 1).indicator (fun _ => 1)
  | s + 1 => fun x => ∫ t in (x - 1)..x, seriesCardinalSpline s t

private theorem intervalIntegrable_of_unit_bound {f : ℝ → ℝ} (hf : Measurable f)
    (hBound : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  have hOne : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume a b := intervalIntegrable_const
  apply intervalIntegrable_iff.mpr
  exact hOne.def'.mono' hf.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hBound x).1]
    exact (hBound x).2)

private theorem movingIntegral_continuous {f : ℝ → ℝ}
    (hf : ∀ a b : ℝ, IntervalIntegrable f volume a b) :
    Continuous (fun x : ℝ => ∫ t in (x - 1)..x, f t) := by
  let F (x : ℝ) := ∫ t in (0 : ℝ)..x, f t
  have hF : Continuous F := intervalIntegral.continuous_primitive hf 0
  have hEq (x : ℝ) : (∫ t in (x - 1)..x, f t) = F x - F (x - 1) :=
    (intervalIntegral.integral_interval_sub_left (hf 0 x) (hf 0 (x - 1))).symm
  simp only [hEq]
  exact hF.sub (hF.comp (continuous_id.sub continuous_const))

private theorem cardinalSpline_measurable_bounds (s : ℕ) :
    Measurable (seriesCardinalSpline s) ∧ ∀ x, 0 ≤ seriesCardinalSpline s x ∧ seriesCardinalSpline s x ≤ 1 := by
  induction s with
  | zero =>
    refine ⟨measurable_const.indicator measurableSet_Ico, fun x => ?_⟩
    by_cases hx : x ∈ Ico (0 : ℝ) 1 <;> simp [seriesCardinalSpline, hx]
  | succ s ih =>
    have hi := intervalIntegrable_of_unit_bound ih.1 ih.2
    refine ⟨(movingIntegral_continuous hi).measurable, fun x => ?_⟩
    have hx : x - 1 ≤ x := sub_le_self _ zero_le_one
    constructor
    · exact intervalIntegral.integral_nonneg_of_forall hx fun t => (ih.2 t).1
    · change (∫ t in (x - 1)..x, seriesCardinalSpline s t) ≤ 1
      calc
        _ ≤ ∫ _ in (x - 1)..x, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hx (hi _ _) intervalIntegrable_const fun t _ => (ih.2 t).2
        _ = 1 := by simp

private theorem cardinalSpline_outside (s : ℕ) (x : ℝ) (hx : x < 0 ∨ (s : ℝ) + 1 ≤ x) :
    seriesCardinalSpline s x = 0 := by
  induction s generalizing x with
  | zero =>
    apply indicator_of_notMem
    rcases hx with h | h
    · exact fun hmem => h.not_ge hmem.1
    · exact fun hmem => (by simpa using h : 1 ≤ x).not_gt hmem.2
  | succ s ih =>
    change (∫ t in (x - 1)..x, seriesCardinalSpline s t) = 0
    rw [← intervalIntegral.integral_zero]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (sub_le_self _ zero_le_one)] at ht
    apply ih
    rcases hx with h | h
    · exact Or.inl (ht.2.trans_lt h)
    · push_cast at h
      exact Or.inr (by linarith [ht.1])

/-- ECON Theorem 20.1. Cardinal spline translates are nonnegative, bounded by
one, and vanish outside their finite interval of support. -/
theorem seriesCardinalSpline_weight (s : ℕ) (x : ℝ) :
    0 ≤ seriesCardinalSpline s x ∧ seriesCardinalSpline s x ≤ 1 ∧
      (seriesCardinalSpline s x ≠ 0 → 0 ≤ x ∧ x < (s : ℝ) + 1) := by
  have hb := (cardinalSpline_measurable_bounds s).2 x
  refine ⟨hb.1, hb.2, fun hn => ?_⟩
  have ho : ¬(x < 0 ∨ (s : ℝ) + 1 ≤ x) := fun h => hn (cardinalSpline_outside s x h)
  exact ⟨le_of_not_gt fun h => ho (Or.inl h), lt_of_not_ge fun h => ho (Or.inr h)⟩

/-- ECON Theorem 20.1. Any finite range of integer shifts containing the
local support of the cardinal splines gives a partition of unity. -/
theorem seriesCardinalSpline_partition (s : ℕ) (l u : ℤ) (x : ℝ)
    (hl : (l : ℝ) + (s : ℝ) ≤ x) (hu : x < (u : ℝ) + 1) :
    ∑ j ∈ Finset.Icc l u, seriesCardinalSpline s (x - (j : ℝ)) = 1 := by
  induction s generalizing x with
  | zero =>
    let k := ⌊x⌋
    have hk₀ : (k : ℝ) ≤ x := Int.floor_le x
    have hk₁ : x < (k : ℝ) + 1 := Int.lt_floor_add_one x
    have hk : k ∈ Finset.Icc l u := by
      apply Finset.mem_Icc.mpr
      refine ⟨Int.le_floor.mpr (by simpa using hl), ?_⟩
      have h : k < u + 1 := Int.floor_lt.mpr (by exact_mod_cast hu)
      omega
    rw [Finset.sum_eq_single_of_mem k hk]
    · apply indicator_of_mem
      exact ⟨sub_nonneg.mpr hk₀, by linarith⟩
    · intro j _ hj
      apply indicator_of_notMem
      intro hJ
      apply hj
      apply le_antisymm
      · exact Int.le_floor.mpr (sub_nonneg.mp hJ.1)
      · have h : k < j + 1 := Int.floor_lt.mpr (by push_cast; linarith [hJ.2])
        omega
  | succ s ih =>
    have hm := (cardinalSpline_measurable_bounds s).1
    have hBound := (cardinalSpline_measurable_bounds s).2
    have hInt (j : ℤ) : IntervalIntegrable (fun t => seriesCardinalSpline s (t - (j : ℝ))) volume (x - 1) x :=
      intervalIntegrable_of_unit_bound (hm.comp (measurable_id.sub_const _)) (fun t => hBound _) _ _
    have hMove (j : ℤ) : seriesCardinalSpline (s+1) (x - (j : ℝ)) =
        ∫ t in (x - 1)..x, seriesCardinalSpline s (t - (j : ℝ)) := by
      rw [intervalIntegral.integral_comp_sub_right]
      change (∫ t in x - (j : ℝ) - 1..x - (j : ℝ), seriesCardinalSpline s t) = _
      rw [show x - (j : ℝ) - 1 = x - 1 - (j : ℝ) by ring]
    simp_rw [hMove]
    rw [← intervalIntegral.integral_finsetSum fun j _ => hInt j]
    calc
      _ = ∫ _ in (x - 1)..x, (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (sub_le_self _ zero_le_one)] at ht
        apply ih t _ (ht.2.trans_lt hu)
        push_cast at hl
        linarith [ht.1]
      _ = 1 := by simp

private theorem movingIntegral_hasDerivAt {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (fun y : ℝ => ∫ t in (y - 1)..y, f t) (f x - f (x - 1)) x := by
  let F (y : ℝ) := ∫ t in (0 : ℝ)..y, f t
  let G (y : ℝ) := ∫ t in (1 : ℝ)..y, f (t-1)
  have hfShift : Continuous (fun y : ℝ => f (y-1)) := hf.comp (continuous_id.sub continuous_const)
  have hF (y : ℝ) : HasDerivAt F (f y) y :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hG : HasDerivAt G (f (x-1)) x :=
    intervalIntegral.integral_hasDerivAt_right (hfShift.intervalIntegrable _ _)
      hfShift.aestronglyMeasurable.stronglyMeasurableAtFilter hfShift.continuousAt
  have hEq (y : ℝ) : (∫ t in (y - 1)..y, f t) = F y - G y := by
    have hTrans : G y = F (y-1) := by
      simp [G, F, intervalIntegral.integral_comp_sub_right]
    rw [hTrans]
    exact (intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable 0 y)
      (hf.intervalIntegrable 0 (y - 1))).symm
  simp only [hEq]
  exact (hF x).sub hG

/-- ECON Theorem 20.1. A cardinal spline of positive degree has the
required continuous derivatives across integer knots. -/
theorem seriesCardinalSpline_contDiff (s : ℕ) :
    ContDiff ℝ s (seriesCardinalSpline (s+1)) := by
  induction s with
  | zero =>
    exact contDiff_zero.mpr (movingIntegral_continuous
      (intervalIntegrable_of_unit_bound (cardinalSpline_measurable_bounds 0).1
        (cardinalSpline_measurable_bounds 0).2))
  | succ s ih =>
    have hD (x : ℝ) : HasDerivAt (seriesCardinalSpline (s+1+1))
        (seriesCardinalSpline (s+1) x - seriesCardinalSpline (s+1) (x - 1)) x :=
      movingIntegral_hasDerivAt ih.continuous x
    have hDiff : Differentiable ℝ (seriesCardinalSpline (s+1+1)) := fun x => (hD x).differentiableAt
    change ContDiff ℝ ((s : ℕ∞ω) + 1) (seriesCardinalSpline (s+1+1))
    rw [contDiff_succ_iff_deriv]
    refine ⟨hDiff, by simp, ?_⟩
    have hDeriv : deriv (seriesCardinalSpline (s+1+1)) =
        fun x => seriesCardinalSpline (s+1) x - seriesCardinalSpline (s+1) (x - 1) :=
      funext fun x => (hD x).deriv
    rw [hDeriv]
    exact ih.sub (ih.comp (contDiff_id.sub contDiff_const))

/-- ECON Theorem 20.1. On each unit integer cell a cardinal spline agrees
with a polynomial of its degree. Positive degree permits both endpoints. -/
theorem seriesCardinalSpline_piece (s : ℕ) (j : ℤ) :
    ∃ p : ℝ[X], p.natDegree ≤ s ∧ ∀ x : ℝ, (j : ℝ) ≤ x →
      (x < (j : ℝ) + 1 ∨ (0 < s ∧ x = (j : ℝ) + 1)) →
      seriesCardinalSpline s x = p.eval x := by
  induction s generalizing j with
  | zero =>
    by_cases hj : j = 0
    · subst j
      refine ⟨1, by simp, fun x hLo hHi => ?_⟩
      have hxHi : x < 1 := by simpa using hHi
      have hx : x ∈ Ico (0 : ℝ) 1 := ⟨by simpa using hLo, hxHi⟩
      simp [seriesCardinalSpline, hx]
    · refine ⟨0, by simp, fun x hLo hHi => ?_⟩
      have hxHi : x < (j : ℝ) + 1 := by simpa using hHi
      have hx : x ∉ Ico (0 : ℝ) 1 := by
        intro hx
        by_cases hneg : j < 0
        · have hj' : (j : ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
          linarith [hx.1]
        · have hj' : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
          linarith [hx.2]
      simp [seriesCardinalSpline, hx]
  | succ s ih =>
    obtain ⟨p, hp, hpEq⟩ := ih (j - 1)
    obtain ⟨q, hq, hqEq⟩ := ih j
    let P := seriesPolynomialPrimitive p
    let Q := seriesPolynomialPrimitive q
    let R : ℝ[X] := Polynomial.C (P.eval (j : ℝ) - Q.eval (j : ℝ)) + Q -
      P.comp (Polynomial.X - Polynomial.C 1)
    have hP : P.natDegree ≤ s+1 := (seriesPolynomialPrimitive_spec p).2.trans (Nat.succ_le_succ hp)
    have hQ : Q.natDegree ≤ s+1 := (seriesPolynomialPrimitive_spec q).2.trans (Nat.succ_le_succ hq)
    refine ⟨R, ?_, fun x hLo hHi => ?_⟩
    · dsimp only [R]
      apply (Polynomial.natDegree_sub_le _ _).trans
      apply max_le
      · apply Polynomial.natDegree_add_le_of_degree_le _ hQ
        simp
      · apply Polynomial.natDegree_comp_le.trans
        exact (Nat.mul_le_mul hP (Polynomial.natDegree_X_sub_C_le 1)).trans (by simp)
    · have hHi' : x ≤ (j : ℝ) + 1 := hHi.elim le_of_lt (fun h => h.2.le)
      have hi := intervalIntegrable_of_unit_bound (cardinalSpline_measurable_bounds s).1
        (cardinalSpline_measurable_bounds s).2
      have hL : (∫ t in (x - 1)..(j : ℝ), seriesCardinalSpline s t) = ∫ t in (x - 1)..(j : ℝ), p.eval t := by
        apply intervalIntegral.integral_congr_uIoo
        intro t ht
        rw [Set.uIoo_of_le (by linarith)] at ht
        apply hpEq t
        · push_cast
          linarith [ht.1]
        · left
          push_cast
          linarith [ht.2]
      have hR : (∫ t in (j : ℝ)..x, seriesCardinalSpline s t) = ∫ t in (j : ℝ)..x, q.eval t := by
        apply intervalIntegral.integral_congr_uIoo
        intro t ht
        rw [Set.uIoo_of_le hLo] at ht
        exact hqEq t ht.1.le (Or.inl (ht.2.trans_le hHi'))
      change (∫ t in (x - 1)..x, seriesCardinalSpline s t) = _
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi (x-1) (j : ℝ)) (hi (j : ℝ) x),
        hL, hR, seriesPolynomialPrimitive_interval, seriesPolynomialPrimitive_interval]
      simp only [R, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X]
      change P.eval (j : ℝ) - P.eval (x - 1) + (Q.eval x - Q.eval (j : ℝ)) = _
      ring

end Hansen_METRICS.Ch20
