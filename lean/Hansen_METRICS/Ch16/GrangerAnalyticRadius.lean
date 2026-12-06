import Hansen_METRICS.Ch16.GrangerSeries
import Mathlib.Analysis.SpecificLimits.Normed

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Matrix Filter Set
open scoped Matrix Matrix.Norms.L2Operator Topology

namespace Hansen_METRICS.Ch16

private theorem granger_norm_le_entries {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    ‖A‖ ≤ ∑ i, ∑ j, ‖A i j‖ * ‖Matrix.single i j (1 : ℝ)‖ := by
  let E (i j : Fin m) := Matrix.single i j (1 : ℝ)
  have hD : A = ∑ i, ∑ j, A i j • E i j := by
    have he (i j : Fin m) : A i j • E i j = Matrix.single i j (A i j) := by
      ext i' j'
      simp [E, Matrix.single, Matrix.smul_apply, smul_eq_mul, mul_ite]
    simpa only [he] using Matrix.matrix_eq_sum_single A
  calc
    ‖A‖ = ‖∑ i, ∑ j, A i j • E i j‖ := congrArg norm hD
    _ ≤ ∑ i, ‖∑ j, A i j • E i j‖ := norm_sum_le _ _
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      simpa only [norm_smul] using norm_sum_le Finset.univ (fun j => A i j • E i j)

set_option maxHeartbeats 1500000 in
/-- ECON Theorem 16.17. A nonzero transfer determinant at an interior real radius supplies
geometric coefficient decay for the exact summation convention. -/
theorem granger_root_radius_bound {m : ℕ} (theta : ℕ → Matrix (Fin m) (Fin m) ℝ)
    {δ : ℝ} (hδ : 0 < δ)
    (hRoot : ∀ z : ℂ, (grangerEval theta z).det = 0 → z = 1 ∨ 1+δ ≤ ‖z‖) :
    ∃ (b C : ℝ), 1 < b ∧ b < 1+δ ∧ 0 ≤ C ∧
      ∀ n, ‖theta n‖ ≤ C * (b⁻¹)^n := by
  let b := 1 + δ/2
  have h1 : 1 < b := by dsimp [b]; linarith
  have hδb : b < 1+δ := by dsimp [b]; linarith
  have hb₀ : 0 < b := zero_lt_one.trans h1
  by_cases hm : Nonempty (Fin m)
  · let _ : Nonempty (Fin m) := hm
    let w := fun n : ℕ => (b : ℂ)^n • (theta n).map Complex.ofReal
    have hs : Summable w := by
      by_contra h
      have heq : grangerEval theta (b : ℂ) = 0 := tsum_eq_zero_of_not_summable h
      have hz : (grangerEval theta (b : ℂ)).det = 0 := by rw [heq, Matrix.det_zero]
      rcases hRoot (b : ℂ) hz with ht | ht
      · exact h1.ne' (by exact_mod_cast ht)
      · rw [Complex.norm_real, Real.norm_of_nonneg hb₀.le] at ht
        exact (not_le_of_gt hδb) ht
    have ht := hs.tendsto_atTop_zero.norm
    simp only [norm_zero] at ht
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto (fun n => ‖w n‖) ht).bddAbove
    have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC (Set.mem_range_self 0))
    let D := ∑ i : Fin m, ∑ j : Fin m, ‖Matrix.single i j (1 : ℝ)‖
    have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    refine ⟨b, C*D, h1, hδb, mul_nonneg hC₀ hD, fun n => ?_⟩
    have hEntry (i j : Fin m) : ‖theta n i j‖ ≤ C * (b⁻¹)^n := by
      have hc : ‖w n i j‖ ≤ C :=
        (granger_norm_entry_le (w n) i j).trans (hC (Set.mem_range_self n))
      have hpow : (0 : ℝ) < b^n := pow_pos hb₀ _
      have hc' : b^n * ‖theta n i j‖ ≤ C := by
        simpa only [w, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
          norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hb₀.le] using hc
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ hpow, mul_comm]
      exact hc'
    calc
      ‖theta n‖ ≤ ∑ i, ∑ j, ‖theta n i j‖ * ‖Matrix.single i j (1 : ℝ)‖ :=
        granger_norm_le_entries _
      _ ≤ ∑ i, ∑ j, (C * (b⁻¹)^n) * ‖Matrix.single i j (1 : ℝ)‖ :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right (hEntry i j) (norm_nonneg _)
      _ = _ := by simp only [← Finset.mul_sum, D]; ring
  · have hz (n : ℕ) : theta n = 0 := by
      ext i
      exact (hm ⟨i⟩).elim
    exact ⟨b, 0, h1, hδb, le_rfl, fun n => by simp [hz]⟩

theorem granger_geometric_abs {m : ℕ} {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {b C ρ : ℝ}
    (hb : 1 < b) (hρ : 0 ≤ ρ) (hρb : ρ < b)
    (hA : ∀ n, ‖A n‖ ≤ C * (b⁻¹)^n) :
    Summable (fun n : ℕ => ρ^n * ‖A n‖) := by
  have hb₀ := zero_lt_one.trans hb
  have hq : 0 ≤ ρ*b⁻¹ := mul_nonneg hρ (inv_nonneg.mpr hb₀.le)
  have hq' : ρ*b⁻¹ < 1 := by rwa [← div_eq_mul_inv, div_lt_one hb₀]
  have hs := (summable_geometric_of_lt_one hq hq').mul_left C
  refine hs.of_nonneg_of_le (fun n => mul_nonneg (pow_nonneg hρ _) (norm_nonneg _)) fun n => ?_
  calc
    _ ≤ ρ^n * (C * (b⁻¹)^n) := mul_le_mul_of_nonneg_left (hA n) (pow_nonneg hρ _)
    _ = _ := by rw [mul_pow]; ring

theorem granger_geometric_tail {m : ℕ} {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {b C : ℝ}
    (hb : 1 < b) (hA : ∀ n, ‖A n‖ ≤ C * (b⁻¹)^n) :
    ∀ n, ‖beveridgeNelsonCoefficient A n‖ ≤ (C * b⁻¹ / (1-b⁻¹)) * (b⁻¹)^n := by
  intro n
  let q := b⁻¹
  have hq₀ : 0 ≤ q := inv_nonneg.mpr (zero_lt_one.trans hb).le
  have hq : q < 1 := inv_lt_one_of_one_lt₀ hb
  have hs := (summable_geometric_of_lt_one hq₀ hq).mul_left (C * q^(n+1))
  have hg (j : ℕ) : ‖A (n+1+j)‖ ≤ (C*q^(n+1))*q^j := by
    rw [mul_assoc, ← pow_add]
    exact hA _
  have hf : Summable (fun j : ℕ => ‖A (n+1+j)‖) :=
    hs.of_nonneg_of_le (fun _ => norm_nonneg _) hg
  unfold beveridgeNelsonCoefficient woldTail
  rw [norm_neg]
  calc
    _ ≤ ∑' j : ℕ, ‖A (n+1+j)‖ := norm_tsum_le_tsum_norm hf
    _ ≤ ∑' j : ℕ, (C*q^(n+1))*q^j := hf.tsum_le_tsum hg hs
    _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hq₀ hq, pow_succ]; ring

theorem granger_power_on_radius {m : ℕ} {F : ℕ → Matrix (Fin m) (Fin m) ℝ}
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hF : Summable (fun n => ρ^n * ‖F n‖)) {z : ℂ} (hz : ‖z‖ ≤ ρ) :
    Summable (fun n => z ^ n • (F n).map Complex.ofReal) := by
  apply Summable.of_norm
  apply granger_abs_summable_of_entries
  intro i j
  refine hF.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, norm_mul, norm_pow, Complex.norm_real]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg z) hz _) (granger_norm_entry_le (F n) i j)
    (norm_nonneg _) (pow_nonneg hρ _)

theorem granger_eval_scale {m : ℕ} (F : ℕ → Matrix (Fin m) (Fin m) ℝ) (ρ : ℝ) (z : ℂ) :
    grangerEval (fun n => ρ^n • F n) z = grangerEval F ((ρ : ℂ)*z) := by
  apply tsum_congr
  intro n
  ext i j
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_pow, mul_pow]
  ring

end Hansen_METRICS.Ch16
