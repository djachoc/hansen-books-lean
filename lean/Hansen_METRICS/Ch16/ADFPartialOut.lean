import Hansen_METRICS.Ch16.ADFLevelReparam
import Hansen_METRICS.Ch16.DickeyFullerAffineFit

/-! # ECON Theorem 16.14: partialling the lag block out of a t-ratio

The ordinary t-ratio at a chosen coefficient, its invariance under admissible
reparametrisations, reindexing and response shifts within the other columns, and the
normalized readout of the t-ratio after the lag block `X` is partialled out of the
remaining columns `Z`. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Matrix
open scoped Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.14. The ordinary least-squares t-ratio at the coefficient `i0`. -/
def olsTRatioAt {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix (Fin n) ι ℝ)
    (y : Fin n → ℝ) (i0 : ι) : ℝ :=
  let coef := (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ y)
  let e := y - A *ᵥ coef
  let s2 := (n : ℝ)⁻¹ * ∑ i, (e i)^2
  coef i0 / Real.sqrt (s2 * ((Aᵀ * A)⁻¹) i0 i0)

/-- ECON Theorem 16.14. The first t-ratio is the t-ratio at `0`. -/
theorem olsFirstTRatio_eq_olsTRatioAt {n k : ℕ} [NeZero k] (A : Matrix (Fin n) (Fin k) ℝ)
    (y : Fin n → ℝ) : olsFirstTRatio A y = olsTRatioAt A y 0 := rfl

/-- ECON Theorem 16.14. The t-ratio at `i0` is invariant under an invertible right
reparametrisation whose row `i0` is a positive multiple of the unit vector at `i0`. -/
theorem olsTRatioAt_mul_right {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix (Fin n) ι ℝ) (y : Fin n → ℝ) (i0 : ι) (M : Matrix ι ι ℝ) (hM : IsUnit M.det)
    (hrow : ∀ j, j ≠ i0 → M i0 j = 0) (hpos : 0 < M i0 i0) :
    olsTRatioAt (A * M) y i0 = olsTRatioAt A y i0 := by
  set G := Aᵀ * A with hGdef
  have hG : (A * M)ᵀ * (A * M) = Mᵀ * G * M := by
    rw [Matrix.transpose_mul, hGdef]
    simp only [Matrix.mul_assoc]
  have hGinv : ((A * M)ᵀ * (A * M))⁻¹ = M⁻¹ * G⁻¹ * (M⁻¹)ᵀ := by
    rw [hG, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv]
    simp only [Matrix.mul_assoc]
  have hinvrow : ∀ j, M⁻¹ i0 j = if j = i0 then (M i0 i0)⁻¹ else 0 := by
    intro j
    have h := congrFun (congrFun (Matrix.mul_nonsing_inv M hM) i0) j
    rw [Matrix.mul_apply, Finset.sum_eq_single i0 (fun l _ hl => by rw [hrow l hl, zero_mul])
      (by simp), Matrix.one_apply] at h
    by_cases hj : j = i0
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
  have hfirst : ∀ v : ι → ℝ, (M⁻¹ *ᵥ v) i0 = (M i0 i0)⁻¹ * v i0 := by
    intro v
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i0
      (fun l _ hl => by rw [hinvrow l, ite_eq_right hl, zero_mul]) (by simp), hinvrow, ite_eq_left rfl]
  have hdiag : (M⁻¹ * G⁻¹ * (M⁻¹)ᵀ) i0 i0 = ((M i0 i0)⁻¹)^2 * G⁻¹ i0 i0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i0
      (fun l _ hl => by rw [Matrix.transpose_apply, hinvrow l, ite_eq_right hl, mul_zero]) (by simp),
      Matrix.mul_apply, Finset.sum_eq_single i0
      (fun l _ hl => by rw [hinvrow l, ite_eq_right hl, zero_mul]) (by simp),
      Matrix.transpose_apply, hinvrow, ite_eq_left rfl]
    ring
  have hr : 0 < (M i0 i0)⁻¹ := inv_pos.mpr hpos
  simp only [olsTRatioAt]
  rw [hcoef, hres, hGinv, hdiag, hfirst, ← hGdef]
  set r := (M i0 i0)⁻¹
  set c := (G⁻¹ *ᵥ (Aᵀ *ᵥ y)) i0
  set s := (n : ℝ)⁻¹ * ∑ i, ((y - A *ᵥ (G⁻¹ *ᵥ (Aᵀ *ᵥ y))) i)^2
  have hsq : s * (r^2 * G⁻¹ i0 i0) = (s * G⁻¹ i0 i0) * r^2 := by ring
  rw [hsq, Real.sqrt_mul' _ (sq_nonneg r), Real.sqrt_sq hr.le, mul_comm _ r,
    mul_div_mul_left _ _ hr.ne']

/-- ECON Theorem 16.14. Reindexing the columns moves the selected coefficient. -/
theorem olsTRatioAt_submatrix {n : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix (Fin n) ι ℝ) (σ : κ ≃ ι) (y : Fin n → ℝ)
    (k0 : κ) : olsTRatioAt (A.submatrix id σ) y k0 = olsTRatioAt A y (σ k0) := by
  have hG : (A.submatrix id σ)ᵀ * A.submatrix id σ = (Aᵀ * A).submatrix σ σ := by
    ext i j
    simp [Matrix.mul_apply]
  have hS : (A.submatrix id σ)ᵀ *ᵥ y = (Aᵀ *ᵥ y) ∘ σ := by
    ext i
    simp [Matrix.mulVec, dotProduct]
  have hC : ((A.submatrix id σ)ᵀ * A.submatrix id σ)⁻¹ *ᵥ ((A.submatrix id σ)ᵀ *ᵥ y) =
      ((Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ y)) ∘ σ := by
    rw [hG, hS, Matrix.inv_submatrix_equiv, Matrix.submatrix_mulVec_equiv]
    congr 2
    ext i
    simp
  have hF : A.submatrix id σ *ᵥ (((Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ y)) ∘ σ) =
      A *ᵥ ((Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ y)) := by
    set c := (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ y)
    have hcc : (c ∘ σ) ∘ σ.symm = c := by
      ext i
      simp
    rw [Matrix.submatrix_mulVec_equiv, hcc]
    rfl
  simp only [olsTRatioAt]
  rw [hC, hF, hG, Matrix.inv_submatrix_equiv]
  simp

/-- ECON Theorem 16.14. Adding to the response a combination of the columns other than
`i0` leaves the t-ratio at `i0` unchanged. -/
theorem olsTRatioAt_add_mulVec {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix (Fin n) ι ℝ) (y : Fin n → ℝ) (w : ι → ℝ) (i0 : ι) (hw : w i0 = 0) :
    olsTRatioAt A (y + A *ᵥ w) i0 = olsTRatioAt A y i0 := by
  by_cases hG : IsUnit (Aᵀ * A).det
  · have hc : (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ (y + A *ᵥ w)) = (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ y) + w := by
      have h1 : Aᵀ *ᵥ (A *ᵥ w) = (Aᵀ * A) *ᵥ w := Matrix.mulVec_mulVec _ _ _
      have h2 : (Aᵀ * A)⁻¹ *ᵥ ((Aᵀ * A) *ᵥ w) = w := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hG, Matrix.one_mulVec]
      rw [Matrix.mulVec_add, h1, Matrix.mulVec_add, h2]
    have hr : y + A *ᵥ w - A *ᵥ ((Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ y) + w) =
        y - A *ᵥ ((Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ y)) := by
      rw [Matrix.mulVec_add]
      abel
    simp only [olsTRatioAt]
    rw [hc, hr, Pi.add_apply, hw, add_zero]
  · have hinv : (Aᵀ * A)⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit _ hG
    simp only [olsTRatioAt, hinv, Matrix.zero_mulVec, Pi.zero_apply, zero_div]

private theorem mulVec_dotProduct_eq {n : ℕ} {κ : Type*} [Fintype κ]
    (M : Matrix (Fin n) κ ℝ) (u : κ → ℝ) (v : Fin n → ℝ) :
    (M *ᵥ u) ⬝ᵥ v = (Mᵀ *ᵥ v) ⬝ᵥ u := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- ECON Theorem 16.14. With orthogonal column blocks, the t-ratio at a coefficient of
the first block uses that block's fit and the total residual sum of squares. -/
theorem olsTRatioAt_fromCols_orth {n : ℕ} {κ μ : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype μ] [DecidableEq μ] (Z : Matrix (Fin n) κ ℝ) (X : Matrix (Fin n) μ ℝ)
    (y : Fin n → ℝ) (i0 : κ) (hZX : Zᵀ * X = 0) (hX : IsUnit (Xᵀ * X).det) :
    olsTRatioAt (fromCols Z X) y (Sum.inl i0) =
      ((Zᵀ * Z)⁻¹ *ᵥ (Zᵀ *ᵥ y)) i0 / Real.sqrt ((n : ℝ)⁻¹ *
        (y ⬝ᵥ y - (Zᵀ *ᵥ y) ⬝ᵥ ((Zᵀ * Z)⁻¹ *ᵥ (Zᵀ *ᵥ y)) -
          (Xᵀ *ᵥ y) ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y))) * (Zᵀ * Z)⁻¹ i0 i0) := by
  have hXZ : Xᵀ * Z = 0 := by
    rw [← Matrix.transpose_transpose (Xᵀ * Z), Matrix.transpose_mul, Matrix.transpose_transpose,
      hZX, Matrix.transpose_zero]
  have hG : (fromCols Z X)ᵀ * fromCols Z X = fromBlocks (Zᵀ * Z) 0 0 (Xᵀ * X) := by
    rw [Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols, hZX, hXZ]
  have hS : (fromCols Z X)ᵀ *ᵥ y = Sum.elim (Zᵀ *ᵥ y) (Xᵀ *ᵥ y) := by
    rw [Matrix.transpose_fromCols, Matrix.fromRows_mulVec]
  by_cases hZ : IsUnit (Zᵀ * Z).det
  · have hinv : ((fromCols Z X)ᵀ * fromCols Z X)⁻¹ =
        fromBlocks (Zᵀ * Z)⁻¹ 0 0 (Xᵀ * X)⁻¹ := by
      rw [hG, Matrix.inv_fromBlocks_zero₂₁_of_isUnit_iff _ _ _
        ⟨fun _ => (Matrix.isUnit_iff_isUnit_det _).mpr hX,
          fun _ => (Matrix.isUnit_iff_isUnit_det _).mpr hZ⟩]
      simp
    set cZ := (Zᵀ * Z)⁻¹ *ᵥ (Zᵀ *ᵥ y) with hcZ
    set cX := (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y) with hcX
    have hc : ((fromCols Z X)ᵀ * fromCols Z X)⁻¹ *ᵥ ((fromCols Z X)ᵀ *ᵥ y) =
        Sum.elim cZ cX := by
      rw [hinv, hS, Matrix.fromBlocks_mulVec]
      ext (i | i) <;> simp [cZ, cX]
    have hZc : (Zᵀ * Z) *ᵥ cZ = Zᵀ *ᵥ y := by
      rw [hcZ, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hZ, Matrix.one_mulVec]
    have hXc : (Xᵀ * X) *ᵥ cX = Xᵀ *ᵥ y := by
      rw [hcX, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hX, Matrix.one_mulVec]
    have hZZ : (Z *ᵥ cZ) ⬝ᵥ (Z *ᵥ cZ) = (Zᵀ *ᵥ y) ⬝ᵥ cZ := by
      rw [mulVec_dotProduct_eq, Matrix.mulVec_mulVec, hZc]
    have hXX : (X *ᵥ cX) ⬝ᵥ (X *ᵥ cX) = (Xᵀ *ᵥ y) ⬝ᵥ cX := by
      rw [mulVec_dotProduct_eq, Matrix.mulVec_mulVec, hXc]
    have hZX' : (Z *ᵥ cZ) ⬝ᵥ (X *ᵥ cX) = 0 := by
      rw [mulVec_dotProduct_eq, Matrix.mulVec_mulVec, hZX, Matrix.zero_mulVec, zero_dotProduct]
    have hZy : (Z *ᵥ cZ) ⬝ᵥ y = (Zᵀ *ᵥ y) ⬝ᵥ cZ := mulVec_dotProduct_eq _ _ _
    have hXy : (X *ᵥ cX) ⬝ᵥ y = (Xᵀ *ᵥ y) ⬝ᵥ cX := mulVec_dotProduct_eq _ _ _
    have hres : ∑ i, ((y - fromCols Z X *ᵥ Sum.elim cZ cX) i)^2 =
        y ⬝ᵥ y - (Zᵀ *ᵥ y) ⬝ᵥ cZ - (Xᵀ *ᵥ y) ⬝ᵥ cX := by
      rw [Matrix.fromCols_mulVec_sumElim]
      have hsq : ∑ i, ((y - (Z *ᵥ cZ + X *ᵥ cX)) i)^2 =
          (y - (Z *ᵥ cZ + X *ᵥ cX)) ⬝ᵥ (y - (Z *ᵥ cZ + X *ᵥ cX)) := by
        simp only [dotProduct, pow_two]
      rw [hsq]
      simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add]
      rw [dotProduct_comm y (Z *ᵥ cZ), dotProduct_comm y (X *ᵥ cX),
        dotProduct_comm (X *ᵥ cX) (Z *ᵥ cZ), hZZ, hXX, hZX', hZy, hXy]
      ring
    simp only [olsTRatioAt]
    rw [hc, hres, hinv]
    simp
  · have hGs : ¬ IsUnit ((fromCols Z X)ᵀ * fromCols Z X).det := by
      rw [hG, Matrix.det_fromBlocks_zero₂₁]
      intro h
      exact hZ (isUnit_of_mul_isUnit_left h)
    simp only [olsTRatioAt, Matrix.nonsing_inv_apply_not_isUnit _ hGs,
      Matrix.nonsing_inv_apply_not_isUnit _ hZ, Matrix.zero_mulVec, Pi.zero_apply, zero_div]

/-- ECON Theorem 16.14. Partialling `X` out of the first block leaves the t-ratio at a
first-block coefficient unchanged. -/
theorem olsTRatioAt_partialOut {n : ℕ} {κ μ : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype μ] [DecidableEq μ] (Z : Matrix (Fin n) κ ℝ) (X : Matrix (Fin n) μ ℝ)
    (y : Fin n → ℝ) (i0 : κ) :
    olsTRatioAt (fromCols Z X) y (Sum.inl i0) =
      olsTRatioAt (fromCols (Z - X * ((Xᵀ * X)⁻¹ * (Xᵀ * Z))) X) y (Sum.inl i0) := by
  let B := (Xᵀ * X)⁻¹ * (Xᵀ * Z)
  let M : Matrix (κ ⊕ μ) (κ ⊕ μ) ℝ := fromBlocks 1 0 (-B) 1
  have hAM : fromCols Z X * M = fromCols (Z - X * B) X := by
    simp only [M, Matrix.fromCols_mul_fromBlocks, Matrix.mul_one, Matrix.mul_zero, zero_add,
      Matrix.mul_neg, ← sub_eq_add_neg]
  have hdet : IsUnit M.det := by
    simp [M]
  rw [← hAM, olsTRatioAt_mul_right _ _ _ M hdet]
  · rintro (j | j) hj
    · have hj' : i0 ≠ j := fun h => hj (by rw [h])
      simp [M, Matrix.one_apply_ne hj']
    · simp [M]
  · simp [M]

private theorem olsTRatio_scaled_readout {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Zt : Matrix (Fin n) κ ℝ) (y : Fin n → ℝ) (i0 : κ) (w : κ → ℝ) (hw : ∀ j, w j ≠ 0)
    (u : ℝ) (hu : 0 < u / w i0) (E : ℝ) :
    ((Ztᵀ * Zt)⁻¹ *ᵥ (Ztᵀ *ᵥ y)) i0 / Real.sqrt ((n : ℝ)⁻¹ *
        (y ⬝ᵥ y - (Ztᵀ *ᵥ y) ⬝ᵥ ((Ztᵀ * Zt)⁻¹ *ᵥ (Ztᵀ *ᵥ y)) - E) * (Ztᵀ * Zt)⁻¹ i0 i0) =
      (dickeyFullerFitReadout ((Zt * diagonal w)ᵀ * (Zt * diagonal w))
        ((Zt * diagonal w)ᵀ *ᵥ (u • y))
        ((n : ℝ)⁻¹ * ((u • y) ⬝ᵥ (u • y)) - (n : ℝ)⁻¹ * (u^2 * E)) (n : ℝ)⁻¹ i0).2 := by
  set G := Ztᵀ * Zt
  set c := G⁻¹ *ᵥ (Ztᵀ *ᵥ y)
  set Dg : Matrix κ κ ℝ := diagonal w
  set Di : Matrix κ κ ℝ := diagonal (fun j => (w j)⁻¹)
  have hDi : Di * Dg = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext j
    exact inv_mul_cancel₀ (hw j)
  have hDinv : Dg⁻¹ = Di := Matrix.inv_eq_left_inv hDi
  have hWW : (Zt * Dg)ᵀ * (Zt * Dg) = Dg * G * Dg := by
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
    simp only [Matrix.mul_assoc, G, Dg]
  have hinv : ((Zt * Dg)ᵀ * (Zt * Dg))⁻¹ = Di * G⁻¹ * Di := by
    rw [hWW, Matrix.mul_inv_rev, Matrix.mul_inv_rev, hDinv, Matrix.mul_assoc]
  have hs : (Zt * Dg)ᵀ *ᵥ (u • y) = u • (Dg *ᵥ (Ztᵀ *ᵥ y)) := by
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_smul, Matrix.mulVec_smul]
  have hb : ((Zt * Dg)ᵀ * (Zt * Dg))⁻¹ *ᵥ ((Zt * Dg)ᵀ *ᵥ (u • y)) = u • (Di *ᵥ c) := by
    rw [hinv, hs, Matrix.mulVec_smul]
    congr 1
    have hDD : ∀ v : κ → ℝ, Di *ᵥ (Dg *ᵥ v) = v := by
      intro v
      rw [Matrix.mulVec_mulVec, hDi, Matrix.one_mulVec]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hDD]
  have hb0 : (u • (Di *ᵥ c)) i0 = u * ((w i0)⁻¹ * c i0) := by
    simp [Di, Matrix.mulVec_diagonal]
  have hG0 : (Di * G⁻¹ * Di) i0 i0 = (w i0)⁻¹ * G⁻¹ i0 i0 * (w i0)⁻¹ := by
    simp [Di, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hsb : (u • (Dg *ᵥ (Ztᵀ *ᵥ y))) ⬝ᵥ (u • (Di *ᵥ c)) = u^2 * ((Ztᵀ *ᵥ y) ⬝ᵥ c) := by
    simp only [Dg, Di, Matrix.mulVec_diagonal, dotProduct, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp [hw j]
  have hvv : (u • y) ⬝ᵥ (u • y) = u^2 * (y ⬝ᵥ y) := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  simp only [dickeyFullerFitReadout]
  rw [hb, hs, hsb, hvv, hb0, hinv, hG0]
  set k := u / w i0
  have hk : u * ((w i0)⁻¹ * c i0) = k * c i0 := by
    simp only [k]
    ring
  have hrad : ((n : ℝ)⁻¹ * (u^2 * (y ⬝ᵥ y)) - (n : ℝ)⁻¹ * (u^2 * E) -
        (n : ℝ)⁻¹ * (u^2 * ((Ztᵀ *ᵥ y) ⬝ᵥ c))) * ((w i0)⁻¹ * G⁻¹ i0 i0 * (w i0)⁻¹) =
      ((n : ℝ)⁻¹ * (y ⬝ᵥ y - (Ztᵀ *ᵥ y) ⬝ᵥ c - E) * G⁻¹ i0 i0) * k^2 := by
    simp only [k]
    field_simp
    ring
  rw [hk, hrad, Real.sqrt_mul' _ (sq_nonneg k), Real.sqrt_sq hu.le, mul_comm _ k,
    mul_div_mul_left _ _ hu.ne']

/-- ECON Theorem 16.14. After the invertible lag block `X` is partialled out, the t-ratio
at a first-block coefficient is the normalized Dickey-Fuller readout of the first block,
with explicit Gram, score and response-energy corrections. -/
theorem olsTRatioAt_fromCols_readout {n : ℕ} {κ μ : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype μ] [DecidableEq μ] (Z : Matrix (Fin n) κ ℝ) (X : Matrix (Fin n) μ ℝ)
    (y : Fin n → ℝ) (i0 : κ) (hX : IsUnit (Xᵀ * X).det) (w : κ → ℝ) (hw : ∀ j, w j ≠ 0)
    (u : ℝ) (hu : 0 < u / w i0) :
    olsTRatioAt (fromCols Z X) y (Sum.inl i0) =
      (dickeyFullerFitReadout
        ((Z * diagonal w)ᵀ * (Z * diagonal w) -
          (Z * diagonal w)ᵀ * X * (Xᵀ * X)⁻¹ * (Xᵀ * (Z * diagonal w)))
        ((Z * diagonal w)ᵀ *ᵥ (u • y) -
          ((Z * diagonal w)ᵀ * X * (Xᵀ * X)⁻¹) *ᵥ (Xᵀ *ᵥ (u • y)))
        ((n : ℝ)⁻¹ * ((u • y) ⬝ᵥ (u • y)) -
          (n : ℝ)⁻¹ * ((Xᵀ *ᵥ (u • y)) ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ (u • y)))))
        (n : ℝ)⁻¹ i0).2 := by
  set H := (Xᵀ * X)⁻¹ with hHdef
  set W := Z * diagonal w
  have hHsymm : Hᵀ = H := by
    rw [hHdef, Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hHX : H * (Xᵀ * X) = 1 := Matrix.nonsing_inv_mul _ hX
  have hcancel : ∀ Y : Matrix μ κ ℝ, H * (Xᵀ * (X * Y)) = Y := by
    intro Y
    rw [← Matrix.mul_assoc Xᵀ, ← Matrix.mul_assoc, hHX, Matrix.one_mul]
  set Zt := Z - X * (H * (Xᵀ * Z))
  have hZtX : Ztᵀ * X = 0 := by
    simp only [Zt, Matrix.transpose_sub, Matrix.transpose_mul, hHsymm, Matrix.transpose_transpose,
      Matrix.sub_mul, Matrix.mul_assoc]
    rw [hHX, Matrix.mul_one, sub_self]
  rw [olsTRatioAt_partialOut, ← hHdef, olsTRatioAt_fromCols_orth Zt X y i0 hZtX hX, ← hHdef,
    olsTRatio_scaled_readout Zt y i0 w hw u hu]
  have hWt : Zt * diagonal w = W - X * (H * (Xᵀ * W)) := by
    simp only [Zt, W, Matrix.sub_mul, Matrix.mul_assoc]
  have hWtT : (Zt * diagonal w)ᵀ = Wᵀ - Wᵀ * X * H * Xᵀ := by
    rw [hWt]
    simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose, hHsymm,
      Matrix.mul_assoc]
  have hGram : (Zt * diagonal w)ᵀ * (Zt * diagonal w) = Wᵀ * W - Wᵀ * X * H * (Xᵀ * W) := by
    rw [hWtT, hWt, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    simp only [Matrix.mul_assoc, hcancel]
    abel
  have hScore : (Zt * diagonal w)ᵀ *ᵥ (u • y) = Wᵀ *ᵥ (u • y) - (Wᵀ * X * H) *ᵥ (Xᵀ *ᵥ (u • y)) := by
    rw [hWtT, Matrix.sub_mulVec, Matrix.mulVec_mulVec]
  have hE : (n : ℝ)⁻¹ * (u^2 * ((Xᵀ *ᵥ y) ⬝ᵥ (H *ᵥ (Xᵀ *ᵥ y)))) =
      (n : ℝ)⁻¹ * ((Xᵀ *ᵥ (u • y)) ⬝ᵥ (H *ᵥ (Xᵀ *ᵥ (u • y)))) := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      smul_eq_mul]
    ring
  rw [hGram, hScore, hE]
end Hansen_METRICS.Ch16
