import Hansen_METRICS.Ch20.SeriesPolynomialPrimitives

noncomputable section

open Set Filter MeasureTheory Polynomial
open scoped Topology Polynomial Interval ContDiff

namespace Hansen_METRICS.Ch20

private theorem series_knots_endpoints {a b : ℝ} {N : ℕ} (hN : 0 < N) :
    seriesUniformKnots a b N 0 = a ∧ seriesUniformKnots a b N (Fin.last N) = b := by
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  refine ⟨by simp [seriesUniformKnots], ?_⟩
  simp only [seriesUniformKnots, Fin.val_last, mul_div_cancel_right₀ _ hn]
  ring

private theorem series_knots_monotone {a b : ℝ} (hab : a ≤ b) (N : ℕ) :
    Monotone (seriesUniformKnots a b N) := by
  intro i j hij
  unfold seriesUniformKnots
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) (sub_nonneg.mpr hab)

/-- ECON Theorem 20.1. Piecewise polynomials on a uniform mesh are interval
integrable across any subinterval of the support, including degree zero. -/
theorem series_spline_intervalIntegrable {a b : ℝ} (hab : a < b) {N s : ℕ} (hN : 0 < N)
    {g : ℝ → ℝ} (hg : SeriesSplineOn (seriesUniformKnots a b N) s g) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, IntervalIntegrable g volume x y := by
  let knot (i : ℕ) := a + (b-a) * (i : ℝ)/N
  have hStep (i : ℕ) (hi : i < N) : IntervalIntegrable g volume (knot i) (knot (i+1)) := by
    let j : Fin N := ⟨i,hi⟩
    obtain ⟨p,_,hp⟩ := hg.2 j
    have hj : j.castSucc ≤ j.succ := by
      change j.val ≤ j.val+1
      omega
    have hle : knot i ≤ knot (i+1) := series_knots_monotone hab.le N hj
    apply (p.continuous.intervalIntegrable _ _).congr_uIoo
    intro x hx
    rw [Set.uIoo_of_le hle] at hx
    exact (hp x hx.1.le (Or.inl hx.2)).symm
  have hMain := IntervalIntegrable.trans_iterate hStep
  have hStarts : knot 0 = a := (series_knots_endpoints hN).1
  have hEnds : knot N = b := (series_knots_endpoints hN).2
  rw [hStarts, hEnds] at hMain
  intro x hx y hy
  exact hMain.mono_set ((Set.uIcc_subset_Icc hx hy).trans (Set.Icc_subset_uIcc))

/-- ECON Theorem 20.1. Adding splines on the same mesh preserves their degree
bound and smoothness at the knots. -/
theorem series_spline_add {N s : ℕ} {τ : Fin (N+1) → ℝ} {g f : ℝ → ℝ}
    (hg : SeriesSplineOn τ s g) (hf : SeriesSplineOn τ s f) :
    SeriesSplineOn τ s (fun x => g x + f x) := by
  constructor
  · by_cases h : s = 0
    · exact Or.inl h
    · exact Or.inr ((hg.1.resolve_left h).add (hf.1.resolve_left h))
  · intro i
    obtain ⟨p,hp,hpe⟩ := hg.2 i
    obtain ⟨q,hq,hqe⟩ := hf.2 i
    refine ⟨p+q, (Polynomial.degree_add_le _ _).trans (max_le hp hq), ?_⟩
    intro x hl hu
    change g x + f x = _
    rw [hpe x hl hu, hqe x hl hu, Polynomial.eval_add]

/-- ECON Theorem 20.1. An integral from the left endpoint raises the spline
degree by one while keeping the same uniform knots. -/
theorem series_spline_primitive {a b : ℝ} (hab : a < b) {N s : ℕ} (hN : 0 < N)
    {g : ℝ → ℝ} (hg : SeriesSplineOn (seriesUniformKnots a b N) s g) :
    SeriesSplineOn (seriesUniformKnots a b N) (s+1) (fun x => ∫ t in a..x, g t) := by
  let τ := seriesUniformKnots a b N
  let G (x : ℝ) := ∫ t in a..x, g t
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab.le
  have hτ₀ : τ 0 = a := (series_knots_endpoints hN).1
  have hτ₁ : τ (Fin.last N) = b := (series_knots_endpoints hN).2
  have hI := series_spline_intervalIntegrable hab hN hg
  have hRange (i : Fin (N+1)) : τ i ∈ Icc a b := by
    rw [← hτ₀, ← hτ₁]
    exact ⟨series_knots_monotone hab.le N (Fin.zero_le _),
      series_knots_monotone hab.le N (Fin.le_last _)⟩
  constructor
  · right
    change ContDiffOn ℝ ((s+1-1 : ℕ) : ℕ∞ω) G (Icc (τ 0) (τ (Fin.last N)))
    rw [hτ₀,hτ₁, Nat.add_sub_cancel]
    cases s with
    | zero =>
      apply contDiffOn_zero.mpr
      simpa only [Set.uIcc_of_le hab.le] using
        (intervalIntegral.continuousOn_primitive_interval' (hI a ha b hb) left_mem_uIcc)
    | succ s =>
      have hSmooth := hg.1.resolve_left (Nat.succ_ne_zero _)
      change ContDiffOn ℝ ((s+1-1 : ℕ) : ℕ∞ω) g (Icc (τ 0) (τ (Fin.last N))) at hSmooth
      rw [hτ₀,hτ₁, Nat.add_sub_cancel] at hSmooth
      have hD (x : ℝ) (hx : x ∈ Icc a b) : HasDerivWithinAt G (g x) (Icc a b) x := by
        have : Fact (x ∈ Icc a b) := ⟨hx⟩
        exact intervalIntegral.integral_hasDerivWithinAt_right (hI a ha x hx)
          (hSmooth.continuousOn.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x)
          (hSmooth.continuousOn.continuousWithinAt hx)
      change ContDiffOn ℝ ((s : ℕ∞ω)+1) G (Icc a b)
      rw [contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hab)]
      refine ⟨fun x hx => (hD x hx).differentiableWithinAt, by simp, ?_⟩
      exact hSmooth.congr fun x hx => (hD x hx).derivWithin (uniqueDiffOn_Icc hab x hx)
  · intro i
    obtain ⟨p,hp,hpEq⟩ := hg.2 i
    let l := τ i.castSucc
    let r := τ i.succ
    let P := seriesPolynomialPrimitive p
    let Q := C (G l - P.eval l) + P
    have hP : P.natDegree ≤ s+1 := (seriesPolynomialPrimitive_spec p).2.trans
      (Nat.succ_le_succ (Polynomial.natDegree_le_of_degree_le hp))
    have hQ : Q.natDegree ≤ s+1 := Polynomial.natDegree_add_le_of_degree_le (by simp) hP
    refine ⟨Q, Q.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hQ), ?_⟩
    intro x hLo hHi
    have hl : l ≤ x := hLo
    have hr : x ≤ r := hHi.elim le_of_lt (fun h => h.2.le)
    have hlAB := hRange i.castSucc
    have hxAB : x ∈ Icc a b := ⟨hlAB.1.trans hl, hr.trans (hRange i.succ).2⟩
    have hLocal : (∫ t in l..x, g t) = ∫ t in l..x, p.eval t := by
      apply intervalIntegral.integral_congr_uIoo
      intro t ht
      rw [Set.uIoo_of_le hl] at ht
      exact hpEq t ht.1.le (Or.inl (ht.2.trans_le hr))
    calc
      _ = G l + (∫ t in l..x, g t) :=
        (intervalIntegral.integral_add_adjacent_intervals (hI a ha l hlAB) (hI l hlAB x hxAB)).symm
      _ = Q.eval x := by
        rw [hLocal, seriesPolynomialPrimitive_interval]
        simp only [Q, Polynomial.eval_add, Polynomial.eval_C]
        change G l + (P.eval x - P.eval l) = _
        ring

/-- ECON Theorem 20.1. A uniform bound on the derivative approximation gives
a Lipschitz bound on the residual after integrating the approximation. -/
theorem series_primitive_residual_bound {a b : ℝ} (hab : a < b) {m g : ℝ → ℝ}
    (hm : ContDiffOn ℝ 1 m (Icc a b))
    (hg : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, IntervalIntegrable g volume x y) {L : ℝ}
    (hErr : ∀ x ∈ Icc a b, |derivWithin m (Icc a b) x - g x| ≤ L) :
    let r (x : ℝ) := m x - (∫ t in a..x, g t)
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |r x - r y| ≤ L * |x-y| := by
  intro r
  let D := derivWithin m (Icc a b)
  have hSmooth := (contDiffOn_succ_iff_derivWithin (n := 0) (uniqueDiffOn_Icc hab)).mp hm
  have hD : ContinuousOn D (Icc a b) := hSmooth.2.2.continuousOn
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hOrdered (x : ℝ) (hx : x ∈ Icc a b) (y : ℝ) (hy : y ∈ Icc a b) (hyx : y ≤ x) :
      |r x - r y| ≤ L * |x-y| := by
    have hSub : Icc y x ⊆ Icc a b := Icc_subset_Icc hy.1 hx.2
    have hiD : IntervalIntegrable D volume y x := (hD.mono hSub).intervalIntegrable_of_Icc hyx
    have hFund : (∫ t in y..x, D t) = m x - m y := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hyx (hm.continuousOn.mono hSub) _ hiD
      intro t ht
      have hmem : t ∈ Icc a b := hSub ⟨ht.1.le,ht.2.le⟩
      exact ((hSmooth.1 t hmem).hasDerivWithinAt).hasDerivAt
        (Icc_mem_nhds (hy.1.trans_lt ht.1) (ht.2.trans_le hx.2))
    have hAdd := intervalIntegral.integral_add_adjacent_intervals (hg a ha y hy) (hg y hy x hx)
    have hSplit : r x - r y = ∫ t in y..x, D t - g t := by
      rw [intervalIntegral.integral_sub hiD (hg y hy x hx), hFund]
      dsimp only [r]
      linarith
    rw [hSplit]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := x)
      (f := fun t => D t - g t) (C := L) fun t ht => by
        rw [Real.norm_eq_abs]
        exact hErr t ((Set.uIcc_subset_Icc hy hx) (Set.uIoc_subset_uIcc ht))
    simpa only [Real.norm_eq_abs, abs_sub_comm] using h
  intro x hx y hy
  rcases le_total y x with h | h
  · exact hOrdered x hx y hy h
  · simpa only [abs_sub_comm] using hOrdered y hy x hx h

end Hansen_METRICS.Ch20
