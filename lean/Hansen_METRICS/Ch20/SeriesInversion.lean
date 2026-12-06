import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

noncomputable section

open Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch20

/-- ECON Theorem 20.5. A matrix within operator distance one half of the
identity is invertible and its inverse is within twice that distance. -/
theorem series_inverse_perturbation {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    (A : Matrix J J ℝ) (h : ‖A - 1‖ ≤ 1 / 2) :
    IsUnit A ∧ ‖A⁻¹ - 1‖ ≤ 2 * ‖A - 1‖ := by
  have ht : ‖1 - A‖ < 1 := by rw [norm_sub_rev]; linarith
  have hA : IsUnit A := by
    simpa only [Units.val_oneSub, sub_sub_cancel] using (Units.oneSub (1 - A) ht).isUnit
  have hd := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hid : A⁻¹ - 1 = A⁻¹ * (1 - A) := by
    rw [mul_sub, mul_one, Matrix.nonsing_inv_mul _ hd]
  have hnorm : ‖A⁻¹ - 1‖ ≤ ‖A⁻¹‖ * ‖A - 1‖ := by
    rw [hid, norm_sub_rev A 1]
    exact norm_mul_le _ _
  have htriangle : ‖A⁻¹‖ ≤ ‖A⁻¹ - 1‖ + 1 := by
    simpa using norm_add_le (A⁻¹ - 1) (1 : Matrix J J ℝ)
  have htwo : ‖A⁻¹‖ ≤ 2 := by
    have hh := mul_le_mul_of_nonneg_left h (norm_nonneg A⁻¹)
    linarith
  exact ⟨hA, hnorm.trans (mul_le_mul_of_nonneg_right htwo (norm_nonneg _))⟩

/-- ECON Theorem 20.5. For changing dimensions the inverse perturbation bound
gives high-probability invertibility, convergence of inverse errors, and
convergence of the inverse operator norm. -/
theorem series_inverse_limits {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (k : ℕ → ℕ) (A : (n : ℕ) → Ω → Matrix (Fin (k n)) (Fin (k n)) ℝ)
    (hk : ∀ᶠ n in atTop, 0 < k n)
    (hA : TendstoInMeasure P (fun n ω => ‖A n ω - 1‖) atTop (fun _ => (0 : ℝ))) :
    Tendsto (fun n => P {ω | ¬ IsUnit (A n ω)}) atTop (𝓝 0) ∧
      TendstoInMeasure P (fun n ω => ‖(A n ω)⁻¹ - 1‖) atTop (fun _ => (0 : ℝ)) ∧
      TendstoInMeasure P (fun n ω => ‖(A n ω)⁻¹‖) atTop (fun _ => (1 : ℝ)) := by
  have hA' (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n => P {ω | ε ≤ ‖A n ω - 1‖}) atTop (𝓝 0) := by
    simpa only [sub_zero, Real.norm_of_nonneg (norm_nonneg _)] using
      (tendstoInMeasure_iff_norm.mp hA ε hε)
  have hlocal (ε : ℝ) (hε : 0 < ε)
      (u : ℕ → Ω → Prop)
      (hu : ∀ n, 0 < k n → ∀ ω, u n ω → min (1 / 2) (ε / 2) ≤ ‖A n ω - 1‖) :
      Tendsto (fun n => P {ω | u n ω}) atTop (𝓝 0) := by
    have hh : 0 < min (1 / 2) (ε / 2) := lt_min (by norm_num) (by linarith)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hA' _ hh)
    · exact Filter.Eventually.of_forall (fun _ => bot_le)
    · filter_upwards [hk] with n hn
      exact measure_mono (fun ω hω => hu n hn ω hω)
  refine ⟨?_, ?_, ?_⟩
  · refine hlocal 1 zero_lt_one _ (fun n hn ω hω => ?_)
    let : Nonempty (Fin (k n)) := Fin.pos_iff_nonempty.mp hn
    by_contra! ht
    exact hω (series_inverse_perturbation (A n ω) (le_of_lt (lt_of_lt_of_le ht (min_le_left _ _)))).1
  · rw [tendstoInMeasure_iff_norm]
    intro ε hε
    refine hlocal ε hε _ (fun n hn ω hω => ?_)
    let : Nonempty (Fin (k n)) := Fin.pos_iff_nonempty.mp hn
    change ε ≤ ‖‖(A n ω)⁻¹ - 1‖ - 0‖ at hω
    rw [sub_zero, Real.norm_of_nonneg (norm_nonneg _)] at hω
    by_contra! ht
    have hb := (series_inverse_perturbation (A n ω)
      (le_of_lt (lt_of_lt_of_le ht (min_le_left _ _)))).2
    have hc := lt_of_lt_of_le ht (min_le_right _ _)
    linarith
  · rw [tendstoInMeasure_iff_norm]
    intro ε hε
    refine hlocal ε hε _ (fun n hn ω hω => ?_)
    let : Nonempty (Fin (k n)) := Fin.pos_iff_nonempty.mp hn
    change ε ≤ ‖‖(A n ω)⁻¹‖ - 1‖ at hω
    have hh : ‖‖(A n ω)⁻¹‖ - 1‖ ≤ ‖(A n ω)⁻¹ - 1‖ := by
      simpa only [Real.norm_eq_abs, norm_one] using abs_norm_sub_norm_le (A n ω)⁻¹ (1 : Matrix (Fin (k n)) _ ℝ)
    have hω' := hω.trans hh
    by_contra! ht
    have hb := (series_inverse_perturbation (A n ω)
      (le_of_lt (lt_of_lt_of_le ht (min_le_left _ _)))).2
    have hc := lt_of_lt_of_le ht (min_le_right _ _)
    linarith

end Hansen_METRICS.Ch20
