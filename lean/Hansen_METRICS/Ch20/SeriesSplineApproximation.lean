import Hansen_METRICS.Ch20.SeriesCardinalSplines

noncomputable section

open Set Filter MeasureTheory Polynomial
open scoped Topology Polynomial ContDiff

namespace Hansen_METRICS.Ch20

/-- ECON Theorem 20.1. A positive-degree spline formed from nonnegative
cardinal weights preserves a local oscillation bound on the uniform mesh. -/
theorem series_spline_positive_oscillation {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (s : ℕ) (m : ℝ → ℝ) {E : ℝ}
    (hOsc : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      |x-y| ≤ (((s+1 : ℕ) : ℝ)+1) * ((b-a)/N) → |m x - m y| ≤ E) :
    ∃ g : ℝ → ℝ, SeriesSplineOn (seriesUniformKnots a b N) (s+1) g ∧
      ∀ x ∈ Icc a b, |m x - g x| ≤ E := by
  let h := (b-a) / (N : ℝ)
  have hNp : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hh : 0 < h := div_pos (sub_pos.mpr hab) hNp
  have hhN : h * (N : ℝ) = b-a := div_mul_cancel₀ _ hNp.ne'
  let S := Finset.Icc (-((s+1 : ℕ) : ℤ)) (N : ℤ)
  let node (k : ℤ) := max a (a + h * (k : ℝ))
  let coord (x : ℝ) := (x-a)/h
  let g (x : ℝ) := ∑ k ∈ S, m (node k) * seriesCardinalSpline (s+1) (coord x - (k : ℝ))
  have hKnots (j : Fin (N+1)) : seriesUniformKnots a b N j = a + h * (j.val : ℝ) := by
    simp only [seriesUniformKnots, h, div_eq_mul_inv]
    ring
  have hCoord (x : ℝ) (hx : x ∈ Icc a b) : 0 ≤ coord x ∧ coord x ≤ N := by
    exact ⟨div_nonneg (sub_nonneg.mpr hx.1) hh.le,
      (div_le_iff₀ hh).mpr (by rw [mul_comm, hhN]; linarith [hx.2])⟩
  have hG : ContDiff ℝ s g := by
    unfold g
    apply ContDiff.sum
    intro k _
    have hAffine : ContDiff ℝ s (fun x : ℝ => coord x - (k : ℝ)) := by
      dsimp only [coord]
      fun_prop
    exact contDiff_const.mul ((seriesCardinalSpline_contDiff s).comp hAffine)
  refine ⟨g, ⟨Or.inr ?_, ?_⟩, ?_⟩
  · simpa only [Nat.add_sub_cancel] using hG.contDiffOn
  · intro i
    choose p hp hpEq using fun (k : ℤ) => seriesCardinalSpline_piece (s+1) ((i.val : ℤ)-k)
    let aff (k : ℤ) : ℝ[X] := (X - C a) * C h⁻¹ - C (k : ℝ)
    have hAff (k : ℤ) : (aff k).natDegree ≤ 1 := by
      dsimp only [aff]
      apply (Polynomial.natDegree_sub_le _ _).trans
      apply max_le _ (by simp)
      apply Polynomial.natDegree_mul_le.trans
      simpa only [Polynomial.natDegree_C, add_zero] using Polynomial.natDegree_X_sub_C_le a
    have hEval (k : ℤ) (x : ℝ) : (aff k).eval x = coord x - (k : ℝ) := by
      simp [aff, coord, div_eq_mul_inv]
    let P : ℝ[X] := ∑ k ∈ S, C (m (node k)) * (p k).comp (aff k)
    have hDeg : P.natDegree ≤ s+1 := by
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro k _
      apply Polynomial.natDegree_mul_le.trans
      simp only [Polynomial.natDegree_C, zero_add]
      apply Polynomial.natDegree_comp_le.trans
      exact (Nat.mul_le_mul (hp k) (hAff k)).trans (by simp)
    refine ⟨P, P.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hDeg), ?_⟩
    intro x hLo hHi
    have hHi' := hHi.elim le_of_lt (fun hx => hx.2.le)
    rw [hKnots] at hLo hHi'
    have hiLo : (i.val : ℝ) ≤ coord x := (le_div_iff₀ hh).mpr (by
      change a + h * (i.val : ℝ) ≤ x at hLo
      linarith)
    have hiHi : coord x ≤ (i.val : ℝ)+1 := by
      apply (div_le_iff₀ hh).mpr
      change x ≤ a + h * ((i.val + 1 : ℕ) : ℝ) at hHi'
      push_cast at hHi'
      linarith
    dsimp only [g, P]
    rw [Polynomial.eval_finsetSum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, hEval]
    congr 1
    exact hpEq k _ (by push_cast; linarith)
      ((lt_or_eq_of_le (show coord x - (k : ℝ) ≤ (((i.val : ℤ)-k : ℤ) : ℝ)+1 by
        push_cast; linarith)).imp id (fun he => ⟨Nat.succ_pos s,he⟩))
  · intro x hx
    have hY := hCoord x hx
    have hp : ∑ k ∈ S, seriesCardinalSpline (s+1) (coord x - (k : ℝ)) = 1 := by
      apply seriesCardinalSpline_partition
      · push_cast
        linarith [hY.1]
      · push_cast
        linarith [hY.2]
    let w (k : ℤ) := seriesCardinalSpline (s+1) (coord x - (k : ℝ))
    have hErr : m x - g x = ∑ k ∈ S, (m x - m (node k)) * w k := by
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, g, w, hp, mul_one]
    rw [hErr]
    calc
      _ ≤ ∑ k ∈ S, |(m x - m (node k)) * w k| := by
        simpa only [Real.norm_eq_abs] using norm_sum_le S (fun k => (m x - m (node k)) * w k)
      _ ≤ ∑ k ∈ S, E * w k := by
        apply Finset.sum_le_sum
        intro k _
        by_cases hw : w k = 0
        · simp [hw]
        have hW := seriesCardinalSpline_weight (s+1) (coord x - (k : ℝ))
        obtain ⟨hWlo, hWhi⟩ := hW.2.2 hw
        have hk : a + h * (k : ℝ) ≤ x := by
          have hk' : (k : ℝ) ≤ coord x := sub_nonneg.mp hWlo
          have := (le_div_iff₀ hh).mp hk'
          linarith
        have hNode : node k ≤ x := max_le hx.1 hk
        have hNodeMem : node k ∈ Icc a b := ⟨le_max_left _ _,hNode.trans hx.2⟩
        have hDist : |x - node k| ≤ (((s+1 : ℕ) : ℝ)+1) * h := by
          rw [abs_of_nonneg (sub_nonneg.mpr hNode)]
          calc
            _ ≤ x - (a + h * (k : ℝ)) := sub_le_sub_left (le_max_right _ _) _
            _ = (coord x - (k : ℝ)) * h := by
              simp only [sub_mul, coord, div_mul_cancel₀ _ hh.ne']
              ring
            _ ≤ _ := mul_le_mul_of_nonneg_right hWhi.le hh.le
        rw [abs_mul, abs_of_nonneg hW.1]
        exact mul_le_mul_of_nonneg_right (hOsc x hx (node k) hNodeMem hDist) hW.1
      _ = E := by rw [← Finset.mul_sum, hp, mul_one]

private theorem series_spline_step_oscillation {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (m : ℝ → ℝ) {E : ℝ}
    (hOsc : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |x-y| ≤ (b-a)/N → |m x - m y| ≤ E) :
    ∃ g : ℝ → ℝ, SeriesSplineOn (seriesUniformKnots a b N) 0 g ∧
      ∀ x ∈ Icc a b, |m x - g x| ≤ E := by
  let h := (b-a) / (N : ℝ)
  have hNp : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hh : 0 < h := div_pos (sub_pos.mpr hab) hNp
  have hhN : h * (N : ℝ) = b-a := div_mul_cancel₀ _ hNp.ne'
  let coord (x : ℝ) := (x-a)/h
  let k (x : ℝ) := min ⌊coord x⌋₊ (N-1)
  let node (i : ℕ) := a + h * (i : ℝ)
  let g (x : ℝ) := m (node (k x))
  have hKnots (j : Fin (N+1)) : seriesUniformKnots a b N j = node j.val := by
    simp only [seriesUniformKnots, node, h, div_eq_mul_inv]
    ring
  have hCoord (x : ℝ) (hx : x ∈ Icc a b) : 0 ≤ coord x ∧ coord x ≤ N :=
    ⟨div_nonneg (sub_nonneg.mpr hx.1) hh.le, (div_le_iff₀ hh).mpr (by rw [mul_comm, hhN]; linarith [hx.2])⟩
  refine ⟨g, ⟨Or.inl rfl, ?_⟩, ?_⟩
  · intro i
    refine ⟨C (m (node i.val)), Polynomial.degree_le_natDegree.trans (by simp), ?_⟩
    have hi : i.val ≤ N-1 := by have := i.isLt; omega
    intro x hLo hHi
    rw [hKnots] at hLo
    have hlo : (i.val : ℝ) ≤ coord x := (le_div_iff₀ hh).mpr (by
      change a + h * (i.val : ℝ) ≤ x at hLo
      linarith)
    have hk : k x = i.val := by
      rcases hHi with hx | ⟨hEnd,hx⟩
      · rw [hKnots] at hx
        have hhi : coord x < (i.val : ℝ)+1 := (div_lt_iff₀ hh).mpr (by
          change x < a + h * ((i.val+1 : ℕ) : ℝ) at hx
          push_cast at hx
          linarith)
        have hFloor : ⌊coord x⌋₊ = i.val :=
          (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans hlo)).mpr ⟨hlo,hhi⟩
        simp only [k, hFloor, min_eq_left hi]
      · rw [hKnots] at hx
        have hx' : x = b := by
          change x = a + h * ((i.val+1 : ℕ) : ℝ) at hx
          rw [hEnd, hhN] at hx
          linarith
        have hC : coord x = (N : ℝ) := by
          rw [hx']
          apply (div_eq_iff hh.ne').mpr
          rw [mul_comm, hhN]
        dsimp only [k]
        rw [hC, Nat.floor_natCast, min_eq_right (Nat.sub_le _ _)]
        omega
    simp only [g, hk, Polynomial.eval_C]
  · intro x hx
    have hY := hCoord x hx
    have hl : (k x : ℝ) ≤ coord x := (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le hY.1)
    have hu : coord x ≤ (k x : ℝ) + 1 := by
      by_cases hm : ⌊coord x⌋₊ ≤ N-1
      · simpa only [k, min_eq_left hm] using (Nat.lt_floor_add_one (coord x)).le
      · dsimp only [k]
        rw [min_eq_right (by omega)]
        have hn : ((N-1 : ℕ) : ℝ)+1 = N := by exact_mod_cast (show N-1+1=N by omega)
        rw [hn]
        exact hY.2
    have hNode : node (k x) ≤ x := by
      have := (le_div_iff₀ hh).mp hl
      dsimp only [node]
      linarith
    have hMem : node (k x) ∈ Icc a b :=
      ⟨le_add_of_nonneg_right (mul_nonneg hh.le (Nat.cast_nonneg _)), hNode.trans hx.2⟩
    have hDist : |x - node (k x)| ≤ h := by
      rw [abs_of_nonneg (sub_nonneg.mpr hNode)]
      have := (div_le_iff₀ hh).mp hu
      dsimp only [node]
      linarith
    exact hOsc x hx (node (k x)) hMem hDist

/-- ECON Theorem 20.1. Approximating with degree-s uniform splines costs at
most the oscillation of the target over s plus one mesh widths. -/
theorem series_spline_oscillation {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (s : ℕ) (m : ℝ → ℝ) {E : ℝ}
    (hOsc : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      |x-y| ≤ ((s : ℝ)+1) * ((b-a)/N) → |m x - m y| ≤ E) :
    ∃ g : ℝ → ℝ, SeriesSplineOn (seriesUniformKnots a b N) s g ∧
      ∀ x ∈ Icc a b, |m x - g x| ≤ E := by
  cases s with
  | zero => exact series_spline_step_oscillation hab hN m (by simpa only [Nat.cast_zero, zero_add, one_mul] using hOsc)
  | succ s => exact series_spline_positive_oscillation hab hN s m hOsc

end Hansen_METRICS.Ch20
