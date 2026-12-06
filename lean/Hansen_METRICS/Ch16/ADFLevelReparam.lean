import Hansen_METRICS.Ch16.ADFLevelCorrection
import Hansen_METRICS.Ch16.DickeyFuller

/-! # ECON Theorem 16.14: reparametrising the level column of the ADF regression

The ordinary t-ratio on the first regressor does not change when the design is
multiplied on the right by an invertible matrix whose first row is a positive
multiple of the first unit vector. In the augmented Dickey-Fuller regression this
replaces the lagged level `Y (t-1)` by the corrected level
`J (t-1) = (1 - ∑ β) Y (t-1) + adfLevelCorrection β Y (t-1)`, which is a random walk
driven by the innovations. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.14. The ordinary least-squares t-ratio on the first regressor,
with the same residual variance and inverse-Gram diagonal as `adfStatistic`. -/
def olsFirstTRatio {n k : ℕ} [NeZero k] (A : Matrix (Fin n) (Fin k) ℝ) (y : Fin n → ℝ) : ℝ :=
  let coef := (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ y)
  let e := y - A *ᵥ coef
  let s2 := (n : ℝ)⁻¹ * ∑ i, (e i)^2
  coef 0 / Real.sqrt (s2 * ((Aᵀ * A)⁻¹) 0 0)

/-- ECON Theorem 16.14. The ADF statistic is the first t-ratio of its design. -/
theorem adfStatistic_eq_olsFirstTRatio (q n : ℕ) (d : DFDeterministic) (Y : ℤ → ℝ) :
    adfStatistic q n d Y = olsFirstTRatio (adfDesign q n d Y) (adfResponse q n Y) := rfl

/-- ECON Theorem 16.14. The first t-ratio is invariant under an invertible right
reparametrisation whose first row is a positive multiple of the first unit vector. -/
theorem olsFirstTRatio_mul_right {n k : ℕ} [NeZero k] (A : Matrix (Fin n) (Fin k) ℝ)
    (y : Fin n → ℝ) (M : Matrix (Fin k) (Fin k) ℝ) (hM : IsUnit M.det)
    (hrow : ∀ j, j ≠ 0 → M 0 j = 0) (hpos : 0 < M 0 0) :
    olsFirstTRatio (A * M) y = olsFirstTRatio A y := by
  set G := Aᵀ * A with hGdef
  have hG : (A * M)ᵀ * (A * M) = Mᵀ * G * M := by
    rw [Matrix.transpose_mul, hGdef]
    simp only [Matrix.mul_assoc]
  have hGinv : ((A * M)ᵀ * (A * M))⁻¹ = M⁻¹ * G⁻¹ * (M⁻¹)ᵀ := by
    rw [hG, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv]
    simp only [Matrix.mul_assoc]
  have hinvrow : ∀ j, M⁻¹ 0 j = if j = 0 then (M 0 0)⁻¹ else 0 := by
    intro j
    have h := congrFun (congrFun (Matrix.mul_nonsing_inv M hM) 0) j
    rw [Matrix.mul_apply, Finset.sum_eq_single 0 (fun l _ hl => by rw [hrow l hl, zero_mul])
      (by simp), Matrix.one_apply] at h
    by_cases hj : j = 0
    · subst hj
      rw [ite_eq_left rfl] at h
      rw [ite_eq_left rfl]
      exact eq_inv_of_mul_eq_one_right h
    · rw [ite_eq_right (Ne.symm hj)] at h
      rw [ite_eq_right hj]
      exact (mul_eq_zero.mp h).resolve_left hpos.ne'
  have hTT : (M⁻¹)ᵀ * Mᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv M hM, Matrix.transpose_one]
  have hcoef : ((A * M)ᵀ * (A * M))⁻¹ *ᵥ ((A * M)ᵀ *ᵥ y) =
      M⁻¹ *ᵥ (G⁻¹ *ᵥ (Aᵀ *ᵥ y)) := by
    have hcancel : (M⁻¹)ᵀ *ᵥ (Mᵀ *ᵥ (Aᵀ *ᵥ y)) = Aᵀ *ᵥ y := by
      rw [Matrix.mulVec_mulVec, hTT, Matrix.one_mulVec]
    rw [hGinv, Matrix.transpose_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hcancel]
  have hres : (A * M) *ᵥ (M⁻¹ *ᵥ (G⁻¹ *ᵥ (Aᵀ *ᵥ y))) = A *ᵥ (G⁻¹ *ᵥ (Aᵀ *ᵥ y)) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv M hM, Matrix.mul_one]
  have hfirst : ∀ v : Fin k → ℝ, (M⁻¹ *ᵥ v) 0 = (M 0 0)⁻¹ * v 0 := by
    intro v
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single 0
      (fun l _ hl => by rw [hinvrow l, ite_eq_right hl, zero_mul]) (by simp), hinvrow, ite_eq_left rfl]
  have hdiag : (M⁻¹ * G⁻¹ * (M⁻¹)ᵀ) 0 0 = ((M 0 0)⁻¹)^2 * G⁻¹ 0 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single 0
      (fun l _ hl => by rw [Matrix.transpose_apply, hinvrow l, ite_eq_right hl, mul_zero]) (by simp),
      Matrix.mul_apply, Finset.sum_eq_single 0
      (fun l _ hl => by rw [hinvrow l, ite_eq_right hl, zero_mul]) (by simp),
      Matrix.transpose_apply, hinvrow, ite_eq_left rfl]
    ring
  have hr : 0 < (M 0 0)⁻¹ := inv_pos.mpr hpos
  simp only [olsFirstTRatio]
  rw [hcoef, hres, hGinv, hdiag, hfirst, ← hGdef]
  set r := (M 0 0)⁻¹
  set c := (G⁻¹ *ᵥ (Aᵀ *ᵥ y)) 0
  set s := (n : ℝ)⁻¹ * ∑ i, ((y - A *ᵥ (G⁻¹ *ᵥ (Aᵀ *ᵥ y))) i)^2
  have hsq : s * (r^2 * G⁻¹ 0 0) = (s * G⁻¹ 0 0) * r^2 := by ring
  rw [hsq, Real.sqrt_mul' _ (sq_nonneg r), Real.sqrt_sq hr.le, mul_comm _ r,
    mul_div_mul_left _ _ hr.ne']

/-- ECON Theorem 16.14. The ADF design with its level column replaced by a
supplied level series `L`. -/
def adfLevelDesign (q n : ℕ) (d : DFDeterministic) (L Y : ℤ → ℝ) :
    Matrix (Fin n) (Fin (1+q+d.columns)) ℝ :=
  fun i j => if j.val = 0 then L ((i.val : ℤ) + (q : ℤ)) else adfDesign q n d Y i j

/-- ECON Theorem 16.14. The weight of the `k`-th lagged difference in the level
correction: the sum of the autoregressive coefficients from lag `k` onwards. -/
def adfLagWeight {q : ℕ} (beta : Fin q → ℝ) (k : ℕ) : ℝ :=
  ∑ j : Fin q, if k ≤ j.val then beta j else 0

/-- ECON Theorem 16.14. The reparametrisation sending the ADF design to the
corrected-level design. -/
def adfLevelReparam {q : ℕ} (d : DFDeterministic) (beta : Fin q → ℝ) :
    Matrix (Fin (1+q+d.columns)) (Fin (1+q+d.columns)) ℝ :=
  fun i j => if j.val = 0 then
      (if i.val = 0 then 1 - ∑ l, beta l else if i.val ≤ q then adfLagWeight beta (i.val - 1) else 0)
    else if i = j then 1 else 0

/-- ECON Theorem 16.14. The level correction at `t-1` is a weighted sum of the
lagged differences. -/
theorem adfLevelCorrection_lag_sum {q : ℕ} (beta : Fin q → ℝ) (Y : ℤ → ℝ) (t : ℤ) :
    adfLevelCorrection beta (fun s (_ : Unit) => Y s) (t-1) () =
      ∑ k : Fin q, adfLagWeight beta k.val * (Y (t-(k.val : ℤ)-1) - Y (t-(k.val : ℤ)-2)) := by
  unfold adfLevelCorrection adfLagWeight
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  let v (i : ℕ) := Y (t - i - 1) - Y (t - i - 2)
  have hV (i : ℕ) : Y (t - 1 - (i : ℤ)) - Y (t - 1 - (i : ℤ) - 1) = v i := by
    dsimp [v]
    rw [show t-1-(i : ℤ) = t-i-1 by omega, show t-i-1-1 = t-i-2 by omega]
  simp_rw [hV]
  change (∑ i ∈ Finset.range (j.val+1), beta j * v i) =
    ∑ i : Fin q, if i.val ≤ j.val then beta j * v i.val else 0
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => if i ≤ j.val then beta j * v i else 0)]
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_range, Finset.mem_filter]
  omega

/-- ECON Theorem 16.14. Right multiplication by the reparametrisation replaces the
lagged level by the corrected level. -/
theorem adfDesign_mul_levelReparam {q n : ℕ} (d : DFDeterministic) (beta : Fin q → ℝ)
    (Y : ℤ → ℝ) :
    adfDesign q n d Y * adfLevelReparam d beta =
      adfLevelDesign q n d (fun t => (1 - ∑ l, beta l) * Y t +
        adfLevelCorrection beta (fun s (_ : Unit) => Y s) t ()) Y := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hj : j.val = 0
  · simp only [adfLevelDesign, ite_eq_left hj]
    have hcorr := adfLevelCorrection_lag_sum beta Y ((i.val : ℤ) + q + 1)
    have ht : (i.val : ℤ) + (q : ℤ) + 1 - 1 = (i.val : ℤ) + q := by ring
    rw [ht] at hcorr
    rw [hcorr]
    let F : ℕ → ℝ := fun l =>
      if l = 0 then Y ((i.val : ℤ) + q + 1 - 1) * (1 - ∑ l, beta l) else
      if l ≤ q then (Y ((i.val : ℤ) + q + 1 - (l : ℤ)) - Y ((i.val : ℤ) + q + 1 - (l : ℤ) - 1)) *
        adfLagWeight beta (l - 1) else 0
    have hL : ∀ l : Fin (1+q+d.columns),
        adfDesign q n d Y i l * adfLevelReparam d beta l j = F l.val := by
      intro l
      simp only [adfDesign, adfLevelReparam, ite_eq_left hj, F]
      split_ifs <;> first | rfl | ring
    rw [Finset.sum_congr rfl (fun l _ => hL l), Fin.sum_univ_eq_sum_range F,
      show 1+q+d.columns = q + d.columns + 1 by omega, Finset.sum_range_succ',
      Finset.sum_range_add (fun x => F (x+1)) q d.columns]
    have h2 : ∑ x ∈ Finset.range d.columns, F (q + x + 1) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      simp only [F]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have h1 : ∑ x ∈ Finset.range q, F (x + 1) =
        ∑ k : Fin q, adfLagWeight beta k.val *
          (Y ((i.val : ℤ) + q + 1 - (k.val : ℤ) - 1) - Y ((i.val : ℤ) + q + 1 - (k.val : ℤ) - 2)) := by
      rw [← Fin.sum_univ_eq_sum_range (fun x => F (x+1)) q]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [F]
      rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel]
      push_cast
      ring_nf
    have h0 : F 0 = Y ((i.val : ℤ) + q + 1 - 1) * (1 - ∑ l, beta l) := by
      simp only [F, ite_eq_left rfl]
    rw [h1, h2, h0, ht]
    ring
  · simp only [adfLevelDesign, ite_eq_right hj]
    rw [Finset.sum_eq_single j (fun l _ hl => by
      simp only [adfLevelReparam, ite_eq_right hj, ite_eq_right hl, mul_zero]) (by simp)]
    simp only [adfLevelReparam, ite_eq_right hj, ↓reduceIte, mul_one]

/-- ECON Theorem 16.14. The reparametrisation is invertible and its first row is
`(1 - ∑ β) e₀`. -/
theorem adfLevelReparam_props {q : ℕ} (d : DFDeterministic) (beta : Fin q → ℝ)
    (hpos : 0 < 1 - ∑ l, beta l) :
    IsUnit (adfLevelReparam d beta).det ∧
      (∀ j, j ≠ 0 → adfLevelReparam d beta 0 j = 0) ∧ 0 < adfLevelReparam d beta 0 0 := by
  have h0 : ((0 : Fin (1+q+d.columns)) : ℕ) = 0 := by simp
  have hval : ∀ j : Fin (1+q+d.columns), j ≠ 0 → j.val ≠ 0 := fun j hj h =>
    hj (Fin.ext (h.trans h0.symm))
  have hdiag0 : adfLevelReparam d beta 0 0 = 1 - ∑ l, beta l := by
    simp only [adfLevelReparam, h0, ite_eq_left]
  refine ⟨?_, fun j hj => ?_, hdiag0 ▸ hpos⟩
  · have htri : (adfLevelReparam d beta).BlockTriangular OrderDual.toDual := by
      intro i j hij
      rw [OrderDual.toDual_lt_toDual] at hij
      have hj : j.val ≠ 0 := by
        have : i.val < j.val := hij
        omega
      simp only [adfLevelReparam, ite_eq_right hj, ite_eq_right (ne_of_lt hij)]
    rw [Matrix.det_of_isLowerTriangular _ htri, Finset.prod_eq_single 0 (fun i _ hi => by
      simp only [adfLevelReparam, ite_eq_right (hval i hi), ↓reduceIte]) (by simp), hdiag0]
    exact isUnit_iff_ne_zero.mpr hpos.ne'
  · simp only [adfLevelReparam, ite_eq_right (hval j hj), ite_eq_right (Ne.symm hj)]

/-- ECON Theorem 16.14. With a positive long-run coefficient, the ADF statistic is
the first t-ratio of the regression of the differences on the corrected level, the
lagged differences and the deterministic columns. -/
theorem adfStatistic_eq_levelDesign {q n : ℕ} (d : DFDeterministic) (beta : Fin q → ℝ)
    (Y : ℤ → ℝ) (hpos : 0 < 1 - ∑ l, beta l) :
    adfStatistic q n d Y = olsFirstTRatio
      (adfLevelDesign q n d (fun t => (1 - ∑ l, beta l) * Y t +
        adfLevelCorrection beta (fun s (_ : Unit) => Y s) t ()) Y) (adfResponse q n Y) := by
  obtain ⟨h1, h2, h3⟩ := adfLevelReparam_props d beta hpos
  rw [adfStatistic_eq_olsFirstTRatio, ← adfDesign_mul_levelReparam,
    olsFirstTRatio_mul_right _ _ _ h1 h2 h3]

/-- ECON Theorem 16.14. Under the stable difference autoregression, every sample
ADF statistic is the first t-ratio with the corrected level
`J = (1 - ∑ β) Y + adfLevelCorrection β Y`, whose increments are the innovations
(`adfLevelCorrection_increment`). -/
theorem adfStatistic_eq_correctedLevel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {q : ℕ} {beta : Fin q → ℝ} {Y e : ℤ → Ω → ℝ} (hD : stableDifferenceAR P beta Y e)
    (n : ℕ) (d : DFDeterministic) (ω : Ω) :
    adfStatistic q n d (fun t => Y t ω) = olsFirstTRatio
      (adfLevelDesign q n d (fun t => (1 - ∑ l, beta l) * Y t ω + adfLevelCorrection beta Y t ω)
        (fun t => Y t ω)) (adfResponse q n (fun t => Y t ω)) :=
  adfStatistic_eq_levelDesign d beta (fun t => Y t ω) (adf_long_run_denominator_pos hD)

end Hansen_METRICS.Ch16
