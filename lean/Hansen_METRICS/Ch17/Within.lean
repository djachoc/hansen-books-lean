import Hansen_METRICS.Ch03.LeastSquaresAlgebra
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

noncomputable section

open Matrix
open scoped MatrixOrder

namespace Hansen_METRICS.Ch17

/-- ECON Result (17.8 elimination of individual effect by within transformation).
The projection onto the constant time direction in a balanced panel. -/
def meanProjection (T : ℕ) : Matrix (Fin T) (Fin T) ℝ :=
  (T : ℝ)⁻¹ • vecMulVec (fun _ => 1) (fun _ => 1)

/-- ECON Result (17.8 elimination of individual effect by within transformation).
The within transformation subtracts the unit-specific time average. -/
def withinOp (T : ℕ) : Matrix (Fin T) (Fin T) ℝ :=
  1 - meanProjection T

private theorem meanProjection_symm (T : ℕ) : (meanProjection T)ᵀ = meanProjection T := by
  ext i j
  simp [meanProjection, vecMulVec]

private theorem meanProjection_idem (T : ℕ) : meanProjection T * meanProjection T =
    meanProjection T := by
  ext i j
  have hT : (T : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) i.isLt))
  simp only [mul_apply, meanProjection, Matrix.smul_apply, vecMulVec_apply, mul_one, smul_eq_mul]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- ECON Result (17.8 elimination of individual effect by within transformation).
The residualizing matrix is a symmetric idempotent. -/
theorem withinOp_projection (T : ℕ) :
    (withinOp T)ᵀ = withinOp T ∧ withinOp T * withinOp T = withinOp T := by
  constructor
  · rw [withinOp, transpose_sub, transpose_one, meanProjection_symm]
  · unfold withinOp
    rw [sub_mul, one_mul, mul_sub, mul_one, meanProjection_idem, sub_self, sub_zero]

theorem withinOp_mulVec_one (T : ℕ) :
    withinOp T *ᵥ (fun _ => 1) = 0 := by
  rw [withinOp, sub_mulVec, one_mulVec]
  ext i
  have hT : (T : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) i.isLt))
  simp only [meanProjection, smul_mulVec, vecMulVec_mulVec, dotProduct, mul_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Pi.sub_apply, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, one_mul]
  field_simp
  exact sub_self 1

/-- ECON Result (17.8 elimination of individual effect by within transformation).
The within-transformed outcome is the transformed regression plus transformed
idiosyncratic error for every value of the unit effect. -/
theorem result_17_8_elimination_individual_effect_within {T k : ℕ}
    (X : Matrix (Fin T) (Fin k) ℝ) (β : Fin k → ℝ) (u : ℝ) (e : Fin T → ℝ) :
    withinOp T *ᵥ (X *ᵥ β + u • (fun _ => (1 : ℝ)) + e) =
      (withinOp T * X) *ᵥ β + withinOp T *ᵥ e := by
  simp only [mulVec_add, mulVec_smul, withinOp_mulVec_one, smul_zero,
    add_zero, mulVec_mulVec]

/-- ECON Result (17.8 elimination of individual effect by within transformation).
The selection-within transformation averages over observed periods only. -/
def selectionWithin {T : ℕ} (s : Fin T → Bool) : Matrix (Fin T) (Fin T) ℝ :=
  let u : Fin T → ℝ := fun t => if s t then 1 else 0
  diagonal u - (∑ t, u t)⁻¹ • vecMulVec u u

private theorem selectionWithin_apply {T : ℕ} (s : Fin T → Bool) (i j : Fin T) :
    selectionWithin s i j =
      (if i = j then (if s i then 1 else 0) else 0) -
        (∑ t, (if s t then (1 : ℝ) else 0))⁻¹ *
          (if s i then 1 else 0) * (if s j then 1 else 0) := by
  unfold selectionWithin
  simp only [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  ring

/-- ECON Result (17.8 elimination of individual effect by within transformation).
The selection-within matrix annihilates the individual effect even for units
with different observed periods. -/
theorem selectionWithin_mulVec_one {T : ℕ} (s : Fin T → Bool) :
    selectionWithin s *ᵥ (fun _ => 1) = 0 := by
  let u : Fin T → ℝ := fun t => if s t then 1 else 0
  change (diagonal u - (∑ t, u t)⁻¹ • vecMulVec u u) *ᵥ (fun _ => 1) = 0
  rw [sub_mulVec, smul_mulVec, vecMulVec_mulVec]
  ext i
  simp only [Pi.sub_apply, Matrix.mulVec_diagonal, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  by_cases h : s i = true
  · have hi : u i = 1 := by simp [u, h]
    have hu : 0 < ∑ t, u t := by
      have hle : u i ≤ ∑ t, u t :=
        Finset.single_le_sum (fun j _ => by dsimp [u]; split <;> norm_num) (Finset.mem_univ i)
      linarith
    rw [hi]
    field_simp
    exact sub_self 1
  · have hi : u i = 0 := by simp [u, h]
    simp only [hi, zero_mul, mul_zero, sub_self]

/-- ECON Result (17.8 elimination of individual effect by within transformation).
Selection and within demeaning preserve the panel regression without the
individual effect and with idiosyncratic errors transformed in the same way. -/
theorem selectionWithin_elimination {T k : ℕ} (s : Fin T → Bool)
    (X : Matrix (Fin T) (Fin k) ℝ) (β : Fin k → ℝ) (u : ℝ) (e : Fin T → ℝ) :
    selectionWithin s *ᵥ (X *ᵥ β + u • (fun _ => (1 : ℝ)) + e) =
      (selectionWithin s * X) *ᵥ β + selectionWithin s *ᵥ e := by
  simp only [mulVec_add, mulVec_smul, selectionWithin_mulVec_one, smul_zero,
    add_zero, mulVec_mulVec]

private theorem mean_add_within (T : ℕ) : withinOp T + meanProjection T = 1 := by
  simp [withinOp]

private theorem within_mul_mean (T : ℕ) : withinOp T * meanProjection T = 0 := by
  rw [withinOp, sub_mul, one_mul, meanProjection_idem, sub_self]

private theorem mean_mul_within (T : ℕ) : meanProjection T * withinOp T = 0 := by
  rw [withinOp, mul_sub, mul_one, meanProjection_idem, sub_self]

private theorem within_plus_scaled_mean_mul (T : ℕ) (a b : ℝ) :
    (withinOp T + a • meanProjection T) * (withinOp T + b • meanProjection T) =
      withinOp T + (a * b) • meanProjection T := by
  rw [add_mul, mul_add, mul_add, (withinOp_projection T).2,
    Matrix.mul_smul, within_mul_mean, smul_zero, add_zero,
    smul_mul, mean_mul_within, smul_zero, zero_add,
    smul_mul, Matrix.mul_smul, meanProjection_idem, smul_smul]

private theorem symmetricIdempotent_posSemidef {T : ℕ} {P : Matrix (Fin T) (Fin T) ℝ}
    (hsym : Pᵀ = P) (hproj : P * P = P) : P.PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self P
  simpa only [conjTranspose_eq_transpose_of_trivial, hsym, hproj] using h

/-- ECON Result (17.15 partial within transformation of random effects GLS).
The error covariance relative to the idiosyncratic variance, its inverse,
and its positive semidefinite inverse square root split along the within-
and between-unit time directions. -/
theorem result_17_15_partial_within_transformation_random (T : ℕ)
    (v η : ℝ) (hv : 0 < v) (hη : 0 ≤ η) :
    let Ω := (1 : Matrix (Fin T) (Fin T) ℝ) + (η / v) •
      vecMulVec (fun _ => (1 : ℝ)) (fun _ => 1)
    let a := 1 + (T : ℝ) * η / v
    let ρ := (Real.sqrt a)⁻¹
    Ω = withinOp T + a • meanProjection T ∧
    Ω⁻¹ = withinOp T + ρ ^ 2 • meanProjection T ∧
    CFC.sqrt Ω⁻¹ = withinOp T + ρ • meanProjection T := by
  intro Ω a ρ
  have ha : 0 < a := by dsimp [a]; positivity
  have hρ : 0 ≤ ρ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hρsq : ρ ^ 2 = a⁻¹ := by
    dsimp [ρ]
    rw [inv_pow, Real.sq_sqrt ha.le]
  have hDecomp : Ω = withinOp T + a • meanProjection T := by
    ext i j
    have hT : (T : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) i.isLt))
    simp only [Ω, a, withinOp, meanProjection, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, vecMulVec_apply, mul_one, smul_eq_mul]
    field_simp
    ring
  have hInv : Ω⁻¹ = withinOp T + ρ ^ 2 • meanProjection T := by
    refine (Matrix.inv_eq_left_inv ?_)
    rw [hDecomp, within_plus_scaled_mean_mul, hρsq, inv_mul_cancel₀ ha.ne', one_smul,
      mean_add_within]
  have hPsd := symmetricIdempotent_posSemidef (meanProjection_symm T) (meanProjection_idem T)
  have hWsd := symmetricIdempotent_posSemidef (withinOp_projection T).1 (withinOp_projection T).2
  have hPos : 0 ≤ withinOp T + ρ • meanProjection T :=
    (hWsd.add (hPsd.smul hρ)).nonneg
  have hPosInv : 0 ≤ Ω⁻¹ := by
    rw [hInv]
    exact (hWsd.add (hPsd.smul (sq_nonneg ρ))).nonneg
  refine ⟨hDecomp, hInv, (CFC.sqrt_eq_iff _ _ hPosInv hPos).mpr ?_⟩
  rw [within_plus_scaled_mean_mul, ← sq, hInv]

/-- ECON Result (17.15 partial within transformation of random effects GLS).
Equation (17.45): random-effects GLS is least squares on the partially
within-transformed data, and the transformation is I minus (1 - ρ_i) P_i. -/
theorem result_17_15_partial_within_transformation_random_gls {N k : ℕ}
    (T : Fin N → ℕ) (v η : ℝ) (hv : 0 < v) (hη : 0 ≤ η)
    (X : ∀ i, Matrix (Fin (T i)) (Fin k) ℝ) (Y : ∀ i, Fin (T i) → ℝ) :
    let Ω := fun i => (1 : Matrix (Fin (T i)) (Fin (T i)) ℝ) + (η / v) •
      vecMulVec (fun _ => (1 : ℝ)) (fun _ => 1)
    let R := fun i => CFC.sqrt (Ω i)⁻¹
    (∀ i, R i = 1 - (1 - (Real.sqrt (1 + (T i : ℝ) * η / v))⁻¹) • meanProjection (T i)) ∧
    (∑ i, (R i * X i)ᵀ * (R i * X i))⁻¹ *ᵥ (∑ i, (R i * X i)ᵀ *ᵥ (R i *ᵥ Y i)) =
      (∑ i, (X i)ᵀ * (Ω i)⁻¹ * X i)⁻¹ *ᵥ (∑ i, ((X i)ᵀ * (Ω i)⁻¹) *ᵥ Y i) := by
  intro Ω R
  have hPW : ∀ m : ℕ, meanProjection m = 1 - withinOp m := by
    intro m
    simp [withinOp]
  have key : ∀ (m : ℕ) (c d : ℝ),
      (withinOp m + c • meanProjection m) * (withinOp m + d • meanProjection m) =
        withinOp m + (c * d) • meanProjection m := by
    intro m c d
    have hW := (withinOp_projection m).2
    rw [hPW]
    simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul,
      Matrix.mul_smul, hW, sub_self, add_zero, smul_sub, smul_smul]
    module
  have hR : ∀ i, R i = withinOp (T i) +
      (Real.sqrt (1 + (T i : ℝ) * η / v))⁻¹ • meanProjection (T i) :=
    fun i => (result_17_15_partial_within_transformation_random (T i) v η hv hη).2.2
  have hInv : ∀ i, (Ω i)⁻¹ = withinOp (T i) +
      ((Real.sqrt (1 + (T i : ℝ) * η / v))⁻¹) ^ 2 • meanProjection (T i) :=
    fun i => (result_17_15_partial_within_transformation_random (T i) v η hv hη).2.1
  have hRR : ∀ i, R i * R i = (Ω i)⁻¹ := by
    intro i
    rw [hR i, key, hInv i, sq]
  have hRt : ∀ i, (R i)ᵀ = R i := by
    intro i
    rw [hR i, transpose_add, transpose_smul, (withinOp_projection (T i)).1, hPW,
      transpose_sub, transpose_one, (withinOp_projection (T i)).1]
  have h1 : ∀ i, (R i * X i)ᵀ * (R i * X i) = (X i)ᵀ * (Ω i)⁻¹ * X i := by
    intro i
    rw [transpose_mul, hRt i, Matrix.mul_assoc, ← Matrix.mul_assoc (R i) (R i), hRR i,
      ← Matrix.mul_assoc]
  have h2 : ∀ i, (R i * X i)ᵀ *ᵥ (R i *ᵥ Y i) = ((X i)ᵀ * (Ω i)⁻¹) *ᵥ Y i := by
    intro i
    rw [Matrix.mulVec_mulVec, transpose_mul, hRt i, Matrix.mul_assoc, hRR i]
  refine ⟨fun i => ?_, ?_⟩
  · rw [hR i, withinOp, sub_smul, one_smul]
    abel
  · simp only [h1, h2]

/-- ECON Result (17.12 unbiasedness of fixed effects error variance estimator).
Demeaning one complete unit removes one degree of freedom. -/
theorem trace_withinOp {T : ℕ} (hT : 0 < T) : (withinOp T).trace = (T : ℝ) - 1 := by
  rw [withinOp, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin,
    meanProjection, Matrix.trace_smul, Matrix.trace_vecMulVec]
  have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  simp only [dotProduct, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, smul_eq_mul]
  field_simp


end Hansen_METRICS.Ch17
