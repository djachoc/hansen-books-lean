import Hansen_METRICS.Ch16.DickeyFuller
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! ECON Chapter 16: The ADF Sample Normal Equation. -/

noncomputable section

open MeasureTheory Filter
open scoped Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.13. The ADF short-run lag columns follow the lagged level. -/
def adfShortRunColumn (q : ℕ) (j : Fin q) : Fin (1+q+DFDeterministic.none.columns) :=
  ⟨j.val+1, by simp [DFDeterministic.columns]; omega⟩

private def adfNullColumnEquiv (q : ℕ) : Fin (q+1) ≃ Fin (1+q+DFDeterministic.none.columns) :=
  (Fin.castOrderIso (by simp [DFDeterministic.columns]; omega)).toEquiv

/-- ECON Theorem 16.13. The true differenced-regression coefficient has a
zero level coordinate followed by the stable difference autoregression. -/
def adfNullCoefficient {q : ℕ} (beta : Fin q → ℝ) :
    Fin (1+q+DFDeterministic.none.columns) → ℝ :=
  Fin.cons 0 beta ∘ (adfNullColumnEquiv q).symm

/-- ECON Theorem 16.13. The level coefficient at the unit-root null is zero. -/
theorem adfNullCoefficient_level {q : ℕ} (beta : Fin q → ℝ) :
    adfNullCoefficient beta 0 = 0 := by
  have h : (adfNullColumnEquiv q).symm 0 = 0 := Fin.ext rfl
  simp only [adfNullCoefficient, Function.comp_apply, h, Fin.cons_zero]

/-- ECON Theorem 16.13. The true coefficients in the short-run columns are
the coefficients of the stable difference autoregression. -/
theorem adfNullCoefficient_short_run {q : ℕ} (beta : Fin q → ℝ) (j : Fin q) :
    adfNullCoefficient beta (adfShortRunColumn q j) = beta j := by
  have h : adfShortRunColumn q j = adfNullColumnEquiv q j.succ := Fin.ext rfl
  rw [h]
  simp only [adfNullCoefficient, Function.comp_apply, Equiv.symm_apply_apply, Fin.cons_succ]

/-- ECON Theorem 16.13. An ADF short-run column evaluates the corresponding
difference lag at the public ADF sample date. -/
theorem adfDesign_short_run {Ω : Type*} (Y : ℤ → Ω → ℝ) {q n : ℕ} (ω : Ω)
    (i : Fin n) (j : Fin q) :
    adfDesign q n .none (fun s => Y s ω) i (adfShortRunColumn q j) =
      differenceLags q Y ((i.val : ℤ)+q+1) ω j := by
  have hj : j.val + 1 ≤ q := j.isLt
  simp only [adfDesign, adfShortRunColumn, Nat.succ_ne_zero, ite_eq_left hj,
    differenceLags, Nat.cast_add, Nat.cast_one]
  let t := (i.val : ℤ) + (q : ℤ) + 1
  change Y (t - ((j.val : ℤ)+1)) ω - Y (t - ((j.val : ℤ)+1) - 1) ω =
    Y (t - (j.val : ℤ) - 1) ω - Y (t - (j.val : ℤ) - 2) ω
  rw [show t - ((j.val : ℤ)+1) = t - (j.val : ℤ) - 1 by omega,
    show t - (j.val : ℤ) - 1 - 1 = t - (j.val : ℤ) - 2 by omega]

set_option maxHeartbeats 720000 in
/-- ECON Theorem 16.13. The sample response is the ADF design at the true
coefficient plus the corresponding innovation vector. -/
theorem adf_response_at_null {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {q : ℕ} {Y e : ℤ → Ω → ℝ} {beta : Fin q → ℝ} (hD : stableDifferenceAR P beta Y e) :
    ∀ᵐ ω ∂P, ∀ n : ℕ,
      adfResponse q n (fun t => Y t ω) =
        adfDesign q n .none (fun t => Y t ω) *ᵥ adfNullCoefficient beta +
          (fun i : Fin n => e ((i.val : ℤ)+q+1) ω) := by
  filter_upwards [ae_all_iff.mpr hD.2] with ω hω
  intro n
  let A := adfDesign q n .none (fun t => Y t ω)
  let B := adfNullCoefficient beta
  let f := adfNullColumnEquiv q
  have hf0 : f 0 = 0 := Fin.ext rfl
  have hfS (j : Fin q) : f j.succ = adfShortRunColumn q j := Fin.ext rfl
  ext i
  change adfResponse q n (fun t => Y t ω) i =
    (A *ᵥ B) i + e ((i.val : ℤ)+q+1) ω
  have hEq : (A *ᵥ B) i =
      ∑ j : Fin q, beta j * differenceLags q Y ((i.val : ℤ)+q+1) ω j := by
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp f (fun j => A i j * B j), Fin.sum_univ_succ]
    simp only [hf0,hfS,B,adfNullCoefficient_level,adfNullCoefficient_short_run,mul_zero,zero_add]
    exact Finset.sum_congr rfl fun j _ => by
      change adfDesign q n .none (fun t => Y t ω) i (adfShortRunColumn q j) * beta j = _
      rw [adfDesign_short_run, mul_comm]
  rw [hEq]
  have h := hω ((i.val : ℤ)+q+1)
  simpa only [adfResponse,differenceLags,show (i.val : ℤ)+q+1-1 = (i.val : ℤ)+q by omega] using h

/-- ECON Theorem 16.13. On a nonsingular sample Gram, the ADF coefficient
error is the inverse sample Gram applied to the innovation score. -/
theorem adf_null_coefficient_error {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {q : ℕ} {Y e : ℤ → Ω → ℝ} {beta : Fin q → ℝ} (hD : stableDifferenceAR P beta Y e) :
    ∀ᵐ ω ∂P, ∀ n : ℕ,
      let A := adfDesign q n .none (fun t => Y t ω)
      IsUnit (Aᵀ * A).det →
        adfCoefficient q n .none (fun t => Y t ω) - adfNullCoefficient beta =
          (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ fun i : Fin n => e ((i.val : ℤ)+q+1) ω) := by
  filter_upwards [adf_response_at_null hD] with ω hω
  intro n A hUnit
  let u : Fin n → ℝ := fun i => e ((i.val : ℤ)+q+1) ω
  let B := adfNullCoefficient beta
  have hResp : adfResponse q n (fun t => Y t ω) = A *ᵥ B + u := hω n
  change (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ adfResponse q n (fun t => Y t ω)) - B =
    (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ u)
  rw [hResp, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hUnit, Matrix.one_mulVec, add_sub_cancel_left]


set_option maxHeartbeats 900000 in
/-- ECON Theorem 16.13. An invertible change of design coordinates gives
the exact rescaled coefficient error and innovation score. -/
theorem adf_rescaled_null_coefficient_error {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {q : ℕ} {Y e : ℤ → Ω → ℝ} {beta : Fin q → ℝ} (hD : stableDifferenceAR P beta Y e)
    (S : ℕ → Matrix (Fin (1+q+DFDeterministic.none.columns)) (Fin (1+q+DFDeterministic.none.columns)) ℝ) :
    ∀ᵐ ω ∂P, ∀ n : ℕ,
      let A := adfDesign q n .none (fun t => Y t ω) * S n
      IsUnit (S n).det → IsUnit (Aᵀ * A).det →
      (S n)⁻¹ *ᵥ (adfCoefficient q n .none (fun t => Y t ω) - adfNullCoefficient beta) =
        (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ fun i : Fin n => e ((i.val : ℤ)+q+1) ω) := by
  filter_upwards [adf_null_coefficient_error hD] with ω hω
  intro n A hS hQ
  let B := adfDesign q n .none (fun t => Y t ω)
  let G := Bᵀ * B
  let Q := Aᵀ * A
  let T := S n
  let u : Fin n → ℝ := fun i => e ((i.val : ℤ)+q+1) ω
  let v := adfCoefficient q n .none (fun t => Y t ω) - adfNullCoefficient beta
  have hSt : IsUnit Tᵀ.det := by
    rw [Matrix.det_transpose]
    exact hS
  have hForm : Q = Tᵀ * G * T := by
    change (B * T)ᵀ * (B * T) = Tᵀ * (Bᵀ * B) * T
    rw [Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have hGform : G = Tᵀ⁻¹ * Q * T⁻¹ := by
    rw [hForm, ← mul_assoc Tᵀ⁻¹, ← mul_assoc Tᵀ⁻¹, Matrix.nonsing_inv_mul _ hSt, one_mul,
      Matrix.mul_nonsing_inv_cancel_right _ _ hS]
  have hG : IsUnit G.det := by
    rw [hGform, Matrix.det_mul, Matrix.det_mul]
    exact ((Matrix.isUnit_nonsing_inv_det _ hSt).mul hQ).mul (Matrix.isUnit_nonsing_inv_det _ hS)
  have hv : v = G⁻¹ *ᵥ (Bᵀ *ᵥ u) := hω n hG
  have hEq : Q *ᵥ (T⁻¹ *ᵥ v) = Aᵀ *ᵥ u := by
    calc
      _ = Tᵀ *ᵥ (G *ᵥ v) := by
        rw [Matrix.mulVec_mulVec, hForm, mul_assoc (Tᵀ * G) T T⁻¹, Matrix.mul_nonsing_inv _ hS,
          mul_one, Matrix.mulVec_mulVec]
      _ = _ := by
        have hGv : G *ᵥ v = Bᵀ *ᵥ u := by
          rw [hv, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hG, Matrix.one_mulVec]
        rw [hGv]
        change Tᵀ *ᵥ (Bᵀ *ᵥ u) = (B * T)ᵀ *ᵥ u
        rw [Matrix.transpose_mul, Matrix.mulVec_mulVec]
  have h := congrArg (fun z => Q⁻¹ *ᵥ z) hEq
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hQ, Matrix.one_mulVec] at h
  exact h


end Hansen_METRICS.Ch16
