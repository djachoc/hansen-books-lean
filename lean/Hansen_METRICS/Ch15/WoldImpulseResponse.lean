import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-! # ECON Chapter 15: Wold Coefficients and Impulse Responses -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped Matrix RealInnerProductSpace
noncomputable section
namespace Hansen_METRICS.Ch15

private lemma wold_cross_impulse {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {m : ℕ} (Y e : ℤ → Fin m → H) (innovationCov : Matrix (Fin m) (Fin m) ℝ)
    (Θ : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (he : ∀ s t i j, ⟪e s i, e t j⟫ = if s = t then innovationCov i j else 0)
    (hW : ∀ t i, HasSum (fun n : ℕ => ∑ k, Θ n i k • e (t - n) k) (Y t i))
    (t : ℤ) (h : ℕ) (i j : Fin m) :
    ⟪Y (t + (h : ℤ)) i, e t j⟫ = (Θ h * innovationCov) i j := by
  let f := fun x : H => ⟪e t j, x⟫
  have hSum := (innerSL ℝ (e t j)).hasSum (hW (t + (h : ℤ)) i)
  have hTerm (n : ℕ) :
      f (∑ k, Θ n i k • e (t + (h : ℤ) - (n : ℤ)) k) =
        if n = h then (Θ h * innovationCov) i j else 0 := by
    by_cases hnh : n = h
    · subst n
      simp only [f, add_sub_cancel_right, inner_sum, real_inner_smul_right, ite_true,
        Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [real_inner_comm, he, ite_eq_left rfl]
    · have ht : t ≠ t + (h : ℤ) - (n : ℤ) := by omega
      simp only [f, hnh, ite_false, inner_sum, real_inner_smul_right, he, ht, mul_zero, Finset.sum_const_zero]
  have hS : HasSum (fun n : ℕ => if n = h then (Θ h * innovationCov) i j else 0) (f (Y (t + (h : ℤ)) i)) := by
    simpa only [← hTerm, f, innerSL_apply_apply] using hSum
  rw [real_inner_comm]
  exact hS.unique (hasSum_ite_eq h ((Θ h * innovationCov) i j))

/-- ECON Result (15.5 impulse response equals Wold coefficient).
The coefficient on the current vector innovation in the projected future
outcome equals the corresponding matrix coefficient of the Wold series. -/
theorem result_15_5_impulse_response_equals_wold {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {m : ℕ} (Y e : ℤ → Fin m → H) (innovationCov : Matrix (Fin m) (Fin m) ℝ) (hinnovationCov : innovationCov.PosDef)
    (Θ : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (he : ∀ s t i j, ⟪e s i, e t j⟫ = if s = t then innovationCov i j else 0)
    (hW : ∀ t i, HasSum (fun n : ℕ => ∑ k, Θ n i k • e (t - n) k) (Y t i))
    (t : ℤ) (h : ℕ) (K : Submodule ℝ H) [K.HasOrthogonalProjection] (hK : ∀ j, e t j ∈ K) :
    (Matrix.of (fun i j => ⟪K.starProjection (Y (t + (h : ℤ)) i), e t j⟫)) * innovationCov⁻¹ = Θ h := by
  have hCross : (Matrix.of (fun i j => ⟪K.starProjection (Y (t + (h : ℤ)) i), e t j⟫)) = Θ h * innovationCov := by
    ext i j
    change ⟪K.starProjection (Y (t + (h : ℤ)) i), e t j⟫ = _
    have hProj := K.starProjection_inner_eq_zero (Y (t + (h : ℤ)) i) (e t j) (hK j)
    rw [inner_sub_left, sub_eq_zero] at hProj
    rw [← hProj, wold_cross_impulse Y e innovationCov Θ he hW]
  have hInv : IsUnit innovationCov.det := (Matrix.isUnit_iff_isUnit_det _).mp hinnovationCov.isUnit
  rw [hCross, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hInv, Matrix.mul_one]

/-- ECON Result (15.5 impulse response equals Wold coefficient).
Projecting the (centered) Wold series on a closed subspace that contains the innovations
dated up to `t` and is orthogonal to later innovations keeps exactly the terms dated
up to `t`: `P_t[Y_{t+h}] = Σ_{n ≥ 0} Θ_{n+h} e_{t-n}`. -/
theorem result_15_5_impulse_response_equals_wold_projection {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {m : ℕ} (Y e : ℤ → Fin m → H) (Θ : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (hW : ∀ t i, HasSum (fun n : ℕ => ∑ k, Θ n i k • e (t - n) k) (Y t i))
    (t : ℤ) (K : Submodule ℝ H) [K.HasOrthogonalProjection]
    (hIn : ∀ s ≤ t, ∀ j, e s j ∈ K) (hOut : ∀ s, t < s → ∀ j, e s j ∈ Kᗮ)
    (h : ℕ) (i : Fin m) :
    HasSum (fun n : ℕ => ∑ k, Θ (n + h) i k • e (t - n) k)
      (K.starProjection (Y (t + h) i)) := by
  have hP := (K.starProjection).hasSum (hW (t + h) i)
  have hTerm (n : ℕ) : K.starProjection (∑ k, Θ n i k • e (t + h - n) k) =
      if h ≤ n then ∑ k, Θ n i k • e (t + h - n) k else 0 := by
    rw [map_sum]
    split_ifs with hn
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, Submodule.starProjection_eq_self_iff.mpr (hIn _ (by omega) k)]
    · refine Finset.sum_eq_zero fun k _ => ?_
      rw [map_smul, (K.starProjection_apply_eq_zero_iff).mpr (hOut _ (by omega) k),
        smul_zero]
  simp_rw [hTerm] at hP
  have hShift := (hasSum_nat_add_iff' h).mpr hP
  have hZero : (∑ n ∈ Finset.range h,
      (if h ≤ n then ∑ k, Θ n i k • e (t + h - n) k else 0)) = 0 :=
    Finset.sum_eq_zero fun n hn => ite_eq_right (by simpa using hn)
  rw [hZero, sub_zero] at hShift
  convert hShift using 2 with n
  rw [ite_eq_left (by omega)]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 2
  push_cast
  ring

/-- ECON Result (15.5 impulse response equals Wold coefficient).
Projection update: `P_t[Y_{t+h}] - P_{t-1}[Y_{t+h}] = Θ_h e_t`, so the impulse response
of `Y_{t+h}` to `e_t` is the Wold coefficient `Θ_h`. -/
theorem result_15_5_impulse_response_equals_wold_update {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {m : ℕ} (Y e : ℤ → Fin m → H) (Θ : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (hW : ∀ t i, HasSum (fun n : ℕ => ∑ k, Θ n i k • e (t - n) k) (Y t i))
    (t : ℤ) (K K' : Submodule ℝ H) [K.HasOrthogonalProjection] [K'.HasOrthogonalProjection]
    (hIn : ∀ s ≤ t, ∀ j, e s j ∈ K) (hOut : ∀ s, t < s → ∀ j, e s j ∈ Kᗮ)
    (hIn' : ∀ s ≤ t - 1, ∀ j, e s j ∈ K') (hOut' : ∀ s, t - 1 < s → ∀ j, e s j ∈ K'ᗮ)
    (h : ℕ) (i : Fin m) :
    K.starProjection (Y (t + h) i) - K'.starProjection (Y (t + h) i) =
      ∑ k, Θ h i k • e t k := by
  have hA := result_15_5_impulse_response_equals_wold_projection Y e Θ hW t K hIn hOut h i
  have hB := result_15_5_impulse_response_equals_wold_projection Y e Θ hW (t - 1) K' hIn' hOut'
    (h + 1) i
  have hA1 := (hasSum_nat_add_iff' 1).mpr hA
  rw [Finset.sum_range_one] at hA1
  have hY : t - 1 + ((h + 1 : ℕ) : ℤ) = t + h := by push_cast; ring
  rw [hY] at hB
  have hEq : (fun n : ℕ => ∑ k, Θ (n + 1 + h) i k • e (t - ((n + 1 : ℕ) : ℤ)) k) =
      fun n : ℕ => ∑ k, Θ (n + (h + 1)) i k • e (t - 1 - n) k := by
    funext n
    rw [show n + 1 + h = n + (h + 1) by omega]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 2
    push_cast
    ring
  rw [hEq] at hA1
  have hU := hA1.unique hB
  rw [← hU]
  simp

end Hansen_METRICS.Ch15
