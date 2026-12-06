import Hansen_METRICS.Ch14.WienerAlgebra
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-! # ECON Chapter 15: Inversion of a Vector Wold Filter -/


set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped Matrix Matrix.Norms.Frobenius
noncomputable section
namespace Hansen_METRICS.Ch15


open Finset

private lemma entry_le_frobenius {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    ‖M i j‖ ≤ ‖M‖ := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp_rw [Real.rpow_two]
  apply Real.le_sqrt_of_sq_le
  exact (Finset.single_le_sum (fun k _ => sq_nonneg ‖M i k‖) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ => sq_nonneg ‖M k l‖) (Finset.mem_univ i))

private lemma norm_le_sum_entries {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    ‖M‖ ≤ ∑ i, ∑ j, ‖M i j‖ * ‖Matrix.single i j (1 : ℝ)‖ := by
  have hSingle (i j : Fin m) : Matrix.single i j (M i j) = M i j • Matrix.single i j (1 : ℝ) := by
    ext a b
    simp [Matrix.single, Matrix.smul_apply, smul_eq_mul, mul_ite]
  have hDecomp : M = ∑ i, ∑ j, M i j • Matrix.single i j (1 : ℝ) := by
    simpa only [hSingle] using Matrix.matrix_eq_sum_single M
  calc
    _ = ‖∑ i, ∑ j, M i j • Matrix.single i j (1 : ℝ)‖ := congrArg norm hDecomp
    _ ≤ ∑ i, ‖∑ j, M i j • Matrix.single i j (1 : ℝ)‖ := norm_sum_le _ _
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      simpa only [norm_smul] using
        (norm_sum_le Finset.univ fun j => M i j • Matrix.single i j (1 : ℝ))

private def filterApply {H : Type*} [AddCommMonoid H] [Module ℝ H]
    {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (x : Fin m → H) (i : Fin m) : H :=
  ∑ j, M i j • x j

private lemma filterApply_mul {H : Type*} [AddCommMonoid H] [Module ℝ H]
    {m : ℕ} (B D : Matrix (Fin m) (Fin m) ℝ) (x : Fin m → H) (i : Fin m) :
    filterApply B (filterApply D x) i = filterApply (B * D) x i := by
  simp only [filterApply, Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul, smul_smul]
  exact Finset.sum_comm

private lemma filterApply_one {H : Type*} [AddCommMonoid H] [Module ℝ H]
    {m : ℕ} (x : Fin m → H) (i : Fin m) : filterApply (1 : Matrix (Fin m) (Fin m) ℝ) x i = x i := by
  simp [filterApply, Matrix.one_apply, ite_smul]

private lemma filterApply_sum {H : Type*} [AddCommMonoid H] [Module ℝ H]
    {m : ℕ} {ι : Type*} (s : Finset ι) (B : ι → Matrix (Fin m) (Fin m) ℝ)
    (x : Fin m → H) (i : Fin m) :
    filterApply (∑ n ∈ s, B n) x i = ∑ n ∈ s, filterApply (B n) x i := by
  simp only [filterApply, Matrix.sum_apply, Finset.sum_smul]
  exact Finset.sum_comm

private lemma filterApply_bound {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (x : Fin m → H)
    (i : Fin m) {D : ℝ} (hx : ∀ j, ‖x j‖ ≤ D) :
    ‖filterApply B x i‖ ≤ (m : ℝ) * ‖B‖ * D := by
  calc
    _ ≤ ∑ j, ‖B i j‖ * ‖x j‖ := by
      simpa only [filterApply, norm_smul] using (norm_sum_le Finset.univ fun j => B i j • x j)
    _ ≤ ∑ _j : Fin m, ‖B‖ * D := Finset.sum_le_sum fun j _ =>
      mul_le_mul (entry_le_frobenius B i j) (hx j) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [mul_assoc]

set_option maxHeartbeats 1600000 in
private theorem filter_inverse_hasSum {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] {m : ℕ} {C Θ : ℕ → Matrix (Fin m) (Fin m) ℝ}
    (hC : Summable (fun n => ‖C n‖)) (hΘ : Summable (fun n => ‖Θ n‖))
    (hCoeff : ∀ n, ∑ p ∈ antidiagonal n, C p.1 * Θ p.2 = if n = 0 then 1 else 0)
    (e : ℤ → Fin m → H) {D : ℝ} (hD : 0 ≤ D) (he : ∀ t j, ‖e t j‖ ≤ D)
    {x : ℤ → Fin m → H}
    (hWold : ∀ t i, HasSum (fun n : ℕ => filterApply (Θ n) (e (t - n)) i) (x t i))
    (t : ℤ) (i : Fin m) :
    HasSum (fun n : ℕ => filterApply (C n) (x (t - n)) i) (e t i) := by
  let f := fun p : ℕ × ℕ =>
    filterApply (C p.1 * Θ p.2) (e (t - (p.1 : ℤ) - (p.2 : ℤ))) i
  have hN : Summable (fun p => ‖f p‖) := by
    have h := (hC.mul_of_nonneg hΘ (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).mul_right
      ((m : ℝ) * D)
    refine h.of_nonneg_of_le (fun _ => norm_nonneg _) fun p => ?_
    have hBound := filterApply_bound (C p.1 * Θ p.2) (e (t - (p.1 : ℤ) - (p.2 : ℤ))) i (he _)
    have hMul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul (C p.1) (Θ p.2)) (Nat.cast_nonneg m)) hD
    exact hBound.trans (hMul.trans_eq (by ring))
  have hsum := hN.of_norm
  have hRow (k : ℕ) : HasSum (fun n => f (k,n)) (filterApply (C k) (x (t - k)) i) := by
    have h := hasSum_sum (s := Finset.univ) fun j _ =>
      (hWold (t - k) j).const_smul (C k i j)
    have hEq : (fun n => f (k, n)) = (fun n => ∑ j, C k i j •
        filterApply (Θ n) (e (t - (k : ℤ) - (n : ℤ))) j) := by
      funext n
      exact (filterApply_mul (C k) (Θ n) (e (t - (k : ℤ) - (n : ℤ))) i).symm
    rw [hEq]
    exact h
  have hOuter := hsum.hasSum.prod_fiberwise hRow
  let κ := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd :
    (Σ n : ℕ, ↥(antidiagonal n)) ≃ ℕ × ℕ)
  have hκ : Summable (fun p => f (κ p)) := κ.summable_iff.mpr hsum
  have hTotal : (∑' p, f p) = e t i := by
    rw [← κ.tsum_eq f, hκ.tsum_sigma' (fun _ => (hasSum_fintype _).summable)]
    have hInside (n : ℕ) :
        (∑' p : ↥(antidiagonal n), f (κ ⟨n,p⟩)) = if n = 0 then e t i else 0 := by
      rw [tsum_fintype]
      change (∑ p : ↥(antidiagonal n), f (p : ℕ × ℕ)) = _
      rw [Finset.sum_coe_sort]
      calc
        _ = filterApply (∑ p ∈ antidiagonal n, C p.1 * Θ p.2) (e (t - n)) i := by
          rw [filterApply_sum]
          refine Finset.sum_congr rfl fun p hp => ?_
          have hn := Finset.mem_antidiagonal.mp hp
          simp only [f, show t - (p.1 : ℤ) - (p.2 : ℤ) = t - (n : ℤ) by omega]
        _ = _ := by
          rw [hCoeff]
          by_cases hn : n = 0
          · subst n
            simp [filterApply_one]
          · simp [hn, filterApply]
    simp_rw [hInside]
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      simp [hn]
  rwa [hTotal] at hOuter

private theorem matrix_causal_inverse_coefficients {m : ℕ} (s : ℕ)
    (Θ : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (hΘ : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ s * ‖Θ n‖))
    (hInv : ∀ z : ℂ, ‖z‖ ≤ 1 →
      IsUnit (Matrix.det (∑' n : ℕ, z ^ n • (Θ n).map Complex.ofReal))) :
    ∃ C : ℕ → Matrix (Fin m) (Fin m) ℝ,
      Summable (fun n : ℕ => ((n : ℝ) + 1) ^ s * ‖C n‖) ∧
      (∀ n, ∑ p ∈ antidiagonal n, C p.1 * Θ p.2 = if n = 0 then 1 else 0) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 →
        (∑' n : ℕ, z ^ n • (C n).map Complex.ofReal) =
          (∑' n : ℕ, z ^ n • (Θ n).map Complex.ofReal)⁻¹) := by
  obtain ⟨C, hCentry, hCΘ, _, hDisk⟩ := Ch14.exists_weighted_real_matrix_causal_inverse s Θ
    (fun i j => hΘ.of_nonneg_of_le (fun _ => by positivity) fun n =>
      mul_le_mul_of_nonneg_left (entry_le_frobenius (Θ n) i j) (by positivity)) hInv
  have hC : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ s * ‖C n‖) := by
    have hSum : Summable (fun n : ℕ => ∑ i : Fin m, ∑ j : Fin m,
        (((n : ℝ) + 1) ^ s * ‖C n i j‖) * ‖Matrix.single i j (1 : ℝ)‖) :=
      summable_sum fun i _ => summable_sum fun j _ => (hCentry i j).mul_right _
    refine hSum.of_nonneg_of_le (fun _ => by positivity) fun n => ?_
    simp only [mul_assoc, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (norm_le_sum_entries (C n)) (by positivity)
  have hCoeff (n : ℕ) : ∑ p ∈ antidiagonal n, C p.1 * Θ p.2 = if n = 0 then 1 else 0 := by
    ext i j
    have h := congrArg (fun M : Matrix (Fin m) (Fin m) (PowerSeries ℝ) =>
      PowerSeries.coeff n (M i j)) hCΘ
    simp only [Matrix.mul_apply, map_sum, Matrix.of_apply, PowerSeries.coeff_mul,
      PowerSeries.coeff_mk] at h
    have hRhs : PowerSeries.coeff n ((1 : Matrix (Fin m) (Fin m) (PowerSeries ℝ)) i j) =
        (if n = 0 then (1 : Matrix (Fin m) (Fin m) ℝ) else 0) i j := by
      by_cases hn : n = 0 <;> by_cases hij : i = j <;>
        simp [Matrix.one_apply, PowerSeries.coeff_one, hn, hij]
    rw [hRhs, Finset.sum_comm] at h
    simpa only [Matrix.sum_apply, Matrix.mul_apply] using h
  exact ⟨C, hC, hCoeff, hDisk⟩

/-- A stable causal filter determines any uniformly bounded two-sided
solution by its causal inverse applied to the forcing sequence. The
normed space can be the space of square-integrable random variables. -/
theorem stable_filter_causal_solution {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] {m : ℕ} (A : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (hA : Summable (fun n => ‖A n‖))
    (hInv : ∀ z : ℂ, ‖z‖ ≤ 1 →
      IsUnit (Matrix.det (∑' n : ℕ, z ^ n • (A n).map Complex.ofReal))) :
    ∃ C : ℕ → Matrix (Fin m) (Fin m) ℝ, Summable (fun n => ‖C n‖) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 →
        (∑' n : ℕ, z ^ n • (C n).map Complex.ofReal) =
          (∑' n : ℕ, z ^ n • (A n).map Complex.ofReal)⁻¹) ∧
      ∀ x e : ℤ → Fin m → H, (∃ D : ℝ, ∀ t i, ‖x t i‖ ≤ D) →
        (∀ t i, HasSum (fun n : ℕ => ∑ j, A n i j • x (t - n) j) (e t i)) →
        ∀ t i, HasSum (fun n : ℕ => ∑ j, C n i j • e (t - n) j) (x t i) := by
  obtain ⟨C, hC, hCoeff, hDisk⟩ :=
    matrix_causal_inverse_coefficients 0 A (by simpa only [pow_zero, one_mul] using hA) hInv
  simp only [pow_zero, one_mul] at hC
  refine ⟨C, hC, hDisk, fun x e ⟨D, hD⟩ hEq t i => ?_⟩
  exact filter_inverse_hasSum hC hA hCoeff x (le_max_right D 0)
    (fun t i => (hD t i).trans (le_max_left D 0)) hEq t i

set_option maxHeartbeats 1700000 in
/-- ECON Theorem 15.3.
An invertible weighted-absolutely-summable Wold filter has a weighted-
absolutely-summable autoregressive inverse and an L² autoregressive
representation with intercept given by that inverse at frequency zero. -/
theorem theorem_15_3 {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {m : ℕ} (s : ℕ) (Θ : ℕ → Matrix (Fin m) (Fin m) ℝ) (hΘ₀ : Θ 0 = 1)
    (hΘ : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ s * ‖Θ n‖))
    (hInv : ∀ z : ℂ, ‖z‖ ≤ 1 →
      IsUnit (Matrix.det (∑' n : ℕ, z ^ n • (Θ n).map Complex.ofReal)))
    (X e : ℤ → Fin m → H) (μ : Fin m → ℝ) (one : H)
    (hWold : ∀ t i, HasSum (fun n : ℕ => ∑ j, Θ n i j • e (t - n) j)
      (X t i - μ i • one))
    (hL2 : ∃ C : ℝ, ∀ t i, ‖X t i‖ + ‖e t i‖ ≤ C) :
    ∃ A : ℕ → Matrix (Fin m) (Fin m) ℝ,
      Summable (fun n : ℕ => ((n : ℝ) + 1) ^ s * ‖A n‖) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 →
        1 - (∑' n : ℕ, z ^ (n + 1) • (A n).map Complex.ofReal) =
          (∑' n : ℕ, z ^ n • (Θ n).map Complex.ofReal)⁻¹) ∧
      (∀ t i, HasSum (fun n : ℕ => ∑ j, A n i j • X (t - ((n : ℤ) + 1)) j)
        (X t i - ((1 - (∑' n : ℕ, A n)) *ᵥ μ) i • one - e t i)) := by
  obtain ⟨C, hC, hCoeff, hDisk⟩ := matrix_causal_inverse_coefficients s Θ hΘ hInv
  have hUnweighted {B : ℕ → Matrix (Fin m) (Fin m) ℝ}
      (h : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ s * ‖B n‖)) : Summable (fun n => ‖B n‖) :=
    h.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => le_mul_of_one_le_left (norm_nonneg _)
      (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg n)))
  have hC₀ : C 0 = 1 := by simpa [hΘ₀] using hCoeff 0
  let A := fun n => -C (n + 1)
  have hA : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ s * ‖A n‖) := by
    apply ((summable_nat_add_iff 1).mpr hC).of_nonneg_of_le (fun _ => by positivity)
    intro n
    simp only [A, norm_neg, Nat.cast_add, Nat.cast_one]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by linarith) s) (norm_nonneg _)
  refine ⟨A, hA, ?_, ?_⟩
  · intro z hz
    have hSumm : Summable (fun n : ℕ => z ^ n • (C n).map Complex.ofReal) := by
      apply Summable.of_norm
      refine (hUnweighted hC).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
      rw [norm_smul, norm_pow, Matrix.frobenius_norm_map_eq _ _ Complex.norm_real]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)
    rw [← hDisk z hz, ← hSumm.sum_add_tsum_nat_add 1, Finset.sum_range_one, pow_zero, one_smul, hC₀]
    rw [Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one]
    have hNeg (n : ℕ) : (A n).map Complex.ofReal = -((C (n + 1)).map Complex.ofReal) := by
      ext i j
      simp [A, Matrix.map_apply]
    simp only [hNeg, smul_neg, tsum_neg, sub_neg_eq_add]
  · obtain ⟨D, hD⟩ := hL2
    let x := fun t i => X t i - μ i • one
    have hCentered (t : ℤ) (i : Fin m) :
        HasSum (fun n : ℕ => filterApply (C n) (x (t - n)) i) (e t i) :=
      filter_inverse_hasSum (hUnweighted hC) (hUnweighted hΘ) hCoeff e
        (le_max_right D 0) (fun u j =>
          le_trans (by linarith [hD u j, norm_nonneg (X u j)]) (le_max_left D 0)) hWold t i
    intro t i
    have hTail := (hasSum_nat_add_iff' 1).mpr (hCentered t i)
    have hTailA : HasSum (fun n : ℕ => filterApply (A n) (x (t - ((n : ℤ) + 1))) i)
        (x t i - e t i) := by
      simpa [A, filterApply, Nat.cast_add, Nat.cast_one, hC₀, Matrix.one_apply, ite_smul,
        Matrix.neg_apply, neg_smul, Finset.sum_neg_distrib, neg_sub] using hTail.neg
    have hASum := (hUnweighted hA).of_norm.hasSum
    have hμ (j : Fin m) : HasSum (fun n => A n i j * μ j) ((∑' n, A n) i j * μ j) :=
      (Pi.hasSum.mp (Pi.hasSum.mp hASum i) j).mul_right _
    have hMean := hasSum_sum (s := Finset.univ) fun j _ => (hμ j).smul_const one
    have hBoth := hTailA.add hMean
    have hPoint (n : ℕ) : filterApply (A n) (x (t - ((n : ℤ) + 1))) i +
        ∑ j, (A n i j * μ j) • one = ∑ j, A n i j • X (t - ((n : ℤ) + 1)) j := by
      simp only [filterApply, x, smul_sub, mul_smul, Finset.sum_sub_distrib]
      abel
    convert hBoth using 1
    · exact funext fun n => (hPoint n).symm
    · rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, sub_smul]
      change X t i - (μ i • one - ((∑' n, A n) *ᵥ μ) i • one) - e t i =
        X t i - μ i • one - e t i + ∑ j, ((∑' n, A n) i j * μ j) • one
      rw [← Finset.sum_smul]
      change X t i - (μ i • one - ((∑' n, A n) *ᵥ μ) i • one) - e t i =
        X t i - μ i • one - e t i + ((∑' n, A n) *ᵥ μ) i • one
      abel

end Hansen_METRICS.Ch15
