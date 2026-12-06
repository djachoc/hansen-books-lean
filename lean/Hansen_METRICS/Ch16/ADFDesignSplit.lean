import Hansen_METRICS.Ch16.ADFPartialOut

/-! # ECON Theorem 16.14: the ADF regression as a split design

The augmented Dickey-Fuller t-ratio equals the t-ratio on the corrected level in the
regression of the corrected-level increments on the Dickey-Fuller design of the shifted
corrected level, augmented by the block of lagged differences. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Matrix
open scoped Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.14. The corrected level `J = (1 - ∑ β) Y + adfLevelCorrection β Y`
of a scalar path, shifted forward by `q`. -/
def adfShiftedLevel {q : ℕ} (beta : Fin q → ℝ) (Y : ℤ → ℝ) (s : ℤ) : ℝ :=
  (1 - ∑ l, beta l) * Y (s + q) + adfLevelCorrection beta (fun r (_ : Unit) => Y r) (s + q) ()

/-- ECON Theorem 16.14. The block of lagged differences of the ADF regression. -/
def adfLagMatrix (q n : ℕ) (Y : ℤ → ℝ) : Matrix (Fin n) (Fin q) ℝ :=
  fun i j => Y ((i.val : ℤ) + q + 1 - ((j.val + 1 : ℕ) : ℤ)) -
    Y ((i.val : ℤ) + q + 1 - ((j.val + 1 : ℕ) : ℤ) - 1)

/-- ECON Theorem 16.14. The increments of the corrected level remove the stable
autoregression from the increments of the level, as an identity of paths. -/
theorem adfLevel_increment_identity {q : ℕ} (beta : Fin q → ℝ) (Y : ℤ → ℝ) (t : ℤ) :
    ((1 - ∑ l, beta l) * Y t + adfLevelCorrection beta (fun r (_ : Unit) => Y r) t ()) -
      ((1 - ∑ l, beta l) * Y (t-1) + adfLevelCorrection beta (fun r (_ : Unit) => Y r) (t-1) ()) =
      (Y t - Y (t-1)) - ∑ j, beta j * (Y (t-(j.val : ℤ)-1) - Y (t-(j.val : ℤ)-2)) := by
  let d (s : ℤ) := Y s - Y (s-1)
  have hsum (k : ℕ) :
      (∑ i ∈ Finset.range k, d (t-(i : ℤ))) -
          (∑ i ∈ Finset.range k, d (t-1-(i : ℤ))) = d t - d (t-(k : ℤ)) := by
    have hstep (i : ℕ) : d (t-1-(i : ℤ)) = d (t-((i+1 : ℕ) : ℤ)) := by
      congr 1
      omega
    simp_rw [hstep]
    rw [← neg_sub, ← Finset.sum_sub_distrib, Finset.sum_range_sub (fun i : ℕ => d (t-(i : ℤ))) k]
    simp
  have hT : adfLevelCorrection beta (fun r (_ : Unit) => Y r) t () -
      adfLevelCorrection beta (fun r (_ : Unit) => Y r) (t-1) () =
      ∑ j, beta j * (d t - d (t-(j.val : ℤ)-1)) := by
    unfold adfLevelCorrection
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    change beta j * (∑ i ∈ Finset.range (j.val+1), d (t-(i : ℤ))) -
      beta j * (∑ i ∈ Finset.range (j.val+1), d (t-1-(i : ℤ))) = _
    rw [← mul_sub, hsum]
    congr 3
    omega
  have hd (j : Fin q) : d (t-(j.val : ℤ)-1) = Y (t-(j.val : ℤ)-1) - Y (t-(j.val : ℤ)-2) := by
    simp only [d]
    congr 2
    omega
  calc
    _ = (1 - ∑ l, beta l) * d t + (adfLevelCorrection beta (fun r (_ : Unit) => Y r) t () -
        adfLevelCorrection beta (fun r (_ : Unit) => Y r) (t-1) ()) := by
      simp only [d]
      ring
    _ = d t - ∑ j, beta j * d (t-(j.val : ℤ)-1) := by
      rw [hT]
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      ring
    _ = _ := by simp only [hd, d]

/-- ECON Theorem 16.14. The column split of the ADF design: the level column and the
deterministic columns go to the first block, the lagged differences to the second. -/
def adfColumnSplit (q : ℕ) (d : DFDeterministic) :
    Fin (1+q+d.columns) ≃ Fin (1+0+d.columns) ⊕ Fin q where
  toFun k := if h0 : k.val = 0 then Sum.inl ⟨0, by omega⟩ else
    if hq : k.val ≤ q then Sum.inr ⟨k.val - 1, by omega⟩ else
    Sum.inl ⟨k.val - q, by omega⟩
  invFun m := match m with
    | Sum.inl m => if h0 : m.val = 0 then ⟨0, by omega⟩ else ⟨m.val + q, by omega⟩
    | Sum.inr j => ⟨j.val + 1, by omega⟩
  left_inv k := by
    by_cases h0 : k.val = 0
    · simp only [h0, ↓reduceDIte]
      exact Fin.ext h0.symm
    · by_cases hq : k.val ≤ q
      · simp only [h0, hq, ↓reduceDIte]
        exact Fin.ext (by simp; omega)
      · simp only [h0, hq, ↓reduceDIte]
        have : k.val - q ≠ 0 := by omega
        simp only [this, ↓reduceDIte]
        exact Fin.ext (by simp; omega)
  right_inv m := by
    rcases m with m | j
    · by_cases h0 : m.val = 0
      · simp only [h0, ↓reduceDIte]
        exact congrArg Sum.inl (Fin.ext h0.symm)
      · simp only [h0, ↓reduceDIte]
        have h1 : ¬ (m.val + q = 0) := by omega
        have h2 : ¬ (m.val + q ≤ q) := by omega
        simp only [h1, h2, ↓reduceDIte]
        exact congrArg Sum.inl (Fin.ext (by simp))
    · have h1 : ¬ (j.val + 1 = 0) := by omega
      have h2 : j.val + 1 ≤ q := by omega
      simp only [h1, h2, ↓reduceDIte]
      exact congrArg Sum.inr (Fin.ext (by simp))

/-- ECON Theorem 16.14. The unipotent shift turning the trend `i+1` into `i+q+1`. -/
def adfTrendShift (q : ℕ) (d : DFDeterministic) :
    Matrix (Fin (1+q+d.columns)) (Fin (1+q+d.columns)) ℝ :=
  fun i j => if i = j then 1 else if i.val = q+1 ∧ j.val = q+2 then (q : ℝ) else 0

private theorem adfColumns_le (d : DFDeterministic) : d.columns ≤ 2 := by
  cases d <;> simp [DFDeterministic.columns]

/-- ECON Theorem 16.14. The trend shift is unipotent with first row `e₀`. -/
theorem adfTrendShift_props (q : ℕ) (d : DFDeterministic) :
    IsUnit (adfTrendShift q d).det ∧ (∀ j, j ≠ 0 → adfTrendShift q d 0 j = 0) ∧
      0 < adfTrendShift q d 0 0 := by
  have h0 : ((0 : Fin (1+q+d.columns)) : ℕ) = 0 := by simp
  refine ⟨?_, fun j hj => ?_, ?_⟩
  · have htri : (adfTrendShift q d).BlockTriangular id := by
      intro i j hij
      have hij' : j.val < i.val := hij
      have hne : i ≠ j := fun h => by rw [h] at hij'; omega
      simp only [adfTrendShift, ite_eq_right hne]
      rw [ite_eq_right (by omega)]
    rw [Matrix.det_of_isUpperTriangular htri]
    have : ∀ i, adfTrendShift q d i i = 1 := fun i => by simp [adfTrendShift]
    simp [this]
  · simp only [adfTrendShift, ite_eq_right (Ne.symm hj)]
    rw [ite_eq_right (by omega)]
  · simp [adfTrendShift]

private theorem mul_adfTrendShift_apply {n q : ℕ} {d : DFDeterministic}
    (A : Matrix (Fin n) (Fin (1+q+d.columns)) ℝ) (i : Fin n) (k : Fin (1+q+d.columns)) :
    (A * adfTrendShift q d) i k =
      A i k + if h : k.val = q+2 then (q : ℝ) * A i ⟨q+1, by omega⟩ else 0 := by
  rw [Matrix.mul_apply]
  have hsplit : ∀ l, A i l * adfTrendShift q d l k =
      (if l = k then A i l else 0) +
        (if l.val = q+1 ∧ k.val = q+2 then (q : ℝ) * A i l else 0) := by
    intro l
    simp only [adfTrendShift]
    by_cases hlk : l = k
    · subst hlk
      have : ¬ (l.val = q+1 ∧ l.val = q+2) := by omega
      simp [this]
    · simp only [hlk, ↓reduceIte]
      split_ifs <;> ring
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  congr 1
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨q+1, by omega⟩]
    · simp [hk]
    · intro l _ hl
      have : l.val ≠ q+1 := fun h => hl (Fin.ext h)
      simp [this]
    · simp
  · refine Finset.sum_eq_zero fun l _ => ?_
    simp [hk]

/-- ECON Theorem 16.14. With a positive long-run coefficient, the ADF statistic is the
t-ratio on the shifted corrected level in the regression of its increments on its
Dickey-Fuller design augmented by the lagged differences. -/
theorem adfStatistic_eq_split {q n : ℕ} (d : DFDeterministic) (beta : Fin q → ℝ)
    (Y : ℤ → ℝ) (hpos : 0 < 1 - ∑ l, beta l) :
    adfStatistic q n d Y = olsTRatioAt
      (fromCols (adfDesign 0 n d (adfShiftedLevel beta Y)) (adfLagMatrix q n Y))
      (adfResponse 0 n (adfShiftedLevel beta Y)) (Sum.inl 0) := by
  set J := adfShiftedLevel beta Y
  set B := fromCols (adfDesign 0 n d J) (adfLagMatrix q n Y)
  set σ := adfColumnSplit q d
  have hc := adfColumns_le d
  have hB : ∀ (i : Fin n) (k : Fin (1+q+d.columns)), B.submatrix id σ i k =
      if k.val = 0 then J i.val else
      if k.val ≤ q then Y ((i.val : ℤ) + q + 1 - k.val) - Y ((i.val : ℤ) + q + 1 - k.val - 1) else
      if k.val = q+1 then 1 else ((i.val : ℝ) + 1) := by
    intro i k
    simp only [Matrix.submatrix_apply, id, σ, adfColumnSplit, Equiv.coe_fn_mk]
    by_cases h0 : k.val = 0
    · simp only [h0, ↓reduceDIte, ↓reduceIte, B, Matrix.fromCols_apply_inl, adfDesign]
      simp
    · by_cases hq : k.val ≤ q
      · simp only [h0, hq, ↓reduceDIte, ↓reduceIte, B, Matrix.fromCols_apply_inr, adfLagMatrix]
        have hk : ((k.val - 1 + 1 : ℕ) : ℤ) = (k.val : ℤ) := by omega
        rw [hk]
      · simp only [h0, hq, ↓reduceDIte, ↓reduceIte, B, Matrix.fromCols_apply_inl, adfDesign]
        have h1 : ¬ (k.val - q = 0) := by omega
        have h2 : ¬ (k.val - q ≤ 0) := by omega
        simp only [h1, h2, ↓reduceIte]
        by_cases h3 : k.val = q+1
        · have h4 : k.val - q = 0+1 := by omega
          simp [h3]
        · have h4 : ¬ (k.val - q = 0+1) := by omega
          simp only [h3, h4, ↓reduceIte]
          push_cast
          ring
  have hA : adfLevelDesign q n d (fun t => (1 - ∑ l, beta l) * Y t +
      adfLevelCorrection beta (fun s (_ : Unit) => Y s) t ()) Y =
      B.submatrix id σ * adfTrendShift q d := by
    ext i k
    rw [mul_adfTrendShift_apply, hB i k]
    simp only [adfLevelDesign, adfDesign]
    rcases (show k.val = 0 ∨ (k.val ≠ 0 ∧ k.val ≤ q) ∨ k.val = q+1 ∨ k.val = q+2 by omega) with
      h | ⟨h0, hq⟩ | h | h
    · have h2 : ¬ (k.val = q+2) := by omega
      have h2' : ¬ (0 = q+2) := by omega
      simp only [h, h2', ↓reduceIte, ↓reduceDIte, add_zero, J, adfShiftedLevel]
    · have h2 : ¬ (k.val = q+2) := by omega
      simp only [h0, hq, h2, ↓reduceIte, ↓reduceDIte, add_zero]
    · have f1 : ¬ (q+1 = 0) := by omega
      have f2 : ¬ (q+1 ≤ q) := by omega
      have f3 : ¬ (q+1 = q+2) := by omega
      simp only [h, f1, f2, f3, ↓reduceIte, ↓reduceDIte, add_zero]
    · have f1 : ¬ (q+2 = 0) := by omega
      have f2 : ¬ (q+2 ≤ q) := by omega
      have f3 : ¬ (q+2 = q+1) := by omega
      have g1 : ¬ (q+1 = 0) := by omega
      have g2 : ¬ (q+1 ≤ q) := by omega
      simp only [h, f1, f2, f3, ↓reduceIte, ↓reduceDIte]
      rw [hB]
      simp only [g1, g2, ↓reduceIte, mul_one]
      push_cast
      ring
  obtain ⟨hM1, hM2, hM3⟩ := adfTrendShift_props q d
  have hσ0 : σ 0 = Sum.inl 0 := by
    simp [σ, adfColumnSplit]
  have hy : adfResponse q n Y = adfResponse 0 n J + B *ᵥ Sum.elim 0 beta := by
    ext i
    rw [Matrix.fromCols_mulVec_sumElim, Matrix.mulVec_zero, zero_add, Pi.add_apply]
    have hid := adfLevel_increment_identity beta Y ((i.val : ℤ) + q + 1)
    simp only [adfResponse, J, adfShiftedLevel, adfLagMatrix, Matrix.mulVec, dotProduct]
    have e1 : (i.val : ℤ) + (0 : ℕ) + 1 + q = (i.val : ℤ) + q + 1 := by push_cast; ring
    have e2 : (i.val : ℤ) + (0 : ℕ) + q = (i.val : ℤ) + q + 1 - 1 := by push_cast; ring
    have e3 : (i.val : ℤ) + q + 1 - 1 = (i.val : ℤ) + q := by ring
    rw [e1, e2, hid, e3]
    have e4 : ∀ j : Fin q, beta j * (Y ((i.val : ℤ) + q + 1 - (j.val : ℤ) - 1) -
        Y ((i.val : ℤ) + q + 1 - (j.val : ℤ) - 2)) =
        (Y ((i.val : ℤ) + q + 1 - ((j.val + 1 : ℕ) : ℤ)) -
          Y ((i.val : ℤ) + q + 1 - ((j.val + 1 : ℕ) : ℤ) - 1)) * beta j := by
      intro j
      push_cast
      ring_nf
    simp_rw [e4]
    ring
  rw [adfStatistic_eq_levelDesign d beta Y hpos, hA, olsFirstTRatio_mul_right _ _ _ hM1 hM2 hM3,
    olsFirstTRatio_eq_olsTRatioAt, olsTRatioAt_submatrix, hσ0, hy]
  exact olsTRatioAt_add_mulVec B _ (Sum.elim 0 beta) (Sum.inl 0) rfl
end Hansen_METRICS.Ch16
