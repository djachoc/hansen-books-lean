import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log

noncomputable section

open Complex
open scoped InnerProductSpace

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. The complex phase of a unit directional disk stays
in the clipped fourth-moment Taylor window with scale 1 + ‖t‖. -/
theorem edgeworth_complex_projection_phase_bounds
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x t v : E) (hv : ‖v‖ ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    let P : ℂ := ((⟪t,x⟫_ℝ : ℂ) + z * (⟪v,x⟫_ℝ : ℂ)) * I
    P.re ≤ ‖x‖ ∧ ‖P‖ ≤ (1+‖t‖)*‖x‖ := by
  intro P
  have hV : |⟪v,x⟫_ℝ| ≤ ‖x‖ := (abs_real_inner_le_norm v x).trans
    ((mul_le_mul_of_nonneg_right hv (norm_nonneg x)).trans_eq (one_mul _))
  have hZ : ‖z * (⟪v,x⟫_ℝ : ℂ) * I‖ ≤ ‖x‖ := by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_I, mul_one]
    exact (mul_le_of_le_one_left (abs_nonneg _) hz).trans hV
  have hre : P.re = (z * (⟪v,x⟫_ℝ : ℂ) * I).re := by
    simp [P, add_mul, Complex.mul_re]
  refine ⟨hre.trans_le ((Complex.re_le_norm _).trans hZ), ?_⟩
  change ‖((⟪t,x⟫_ℝ : ℂ) + z * (⟪v,x⟫_ℝ : ℂ)) * I‖ ≤ _
  rw [add_mul]
  calc
    _ ≤ ‖(⟪t,x⟫_ℝ : ℂ) * I‖ + ‖z * (⟪v,x⟫_ℝ : ℂ) * I‖ := norm_add_le _ _
    _ ≤ ‖t‖ * ‖x‖ + ‖x‖ := add_le_add
      (by simpa only [norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        using abs_real_inner_le_norm t x) hZ
    _ = _ := by ring

/-- PSE Theorem 9.11. The isotropic Gaussian leading term retains
Gaussian damping on the entire complex unit directional disk. -/
theorem edgeworth_gaussian_complex_directional_decay
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (t v : E) (hv : ‖v‖ ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    let A : ℂ := -(‖t‖^2/2 : ℝ) - z * (⟪t,v⟫_ℝ : ℂ) - z^2 * ((‖v‖^2/2 : ℝ) : ℂ)
    ‖exp A‖ ≤ Real.exp (3/2) * Real.exp (-‖t‖^2/4) := by
  intro A
  have h₁ : ‖z * (⟪t,v⟫_ℝ : ℂ)‖ ≤ ‖t‖ := by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ |⟪t,v⟫_ℝ| := mul_le_of_le_one_left (abs_nonneg _) hz
      _ ≤ ‖t‖ * ‖v‖ := abs_real_inner_le_norm t v
      _ ≤ _ := mul_le_of_le_one_right (norm_nonneg t) hv
  have h₂ : ‖z^2 * ((‖v‖^2/2 : ℝ) : ℂ)‖ ≤ 1/2 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) hz)).trans
      (div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hv) (by norm_num))
  have hR : A.re ≤ -‖t‖^2/2 + ‖t‖ + 1/2 := by
    change (-(‖t‖^2/2 : ℝ) - z * (⟪t,v⟫_ℝ : ℂ) - z^2 * ((‖v‖^2/2 : ℝ) : ℂ)).re ≤ _
    simp only [sub_re, neg_re, ofReal_re]
    have hleft := Complex.re_le_norm (-(z * (⟪t,v⟫_ℝ : ℂ)))
    have hright := Complex.re_le_norm (-(z^2 * ((‖v‖^2/2 : ℝ) : ℂ)))
    simp only [neg_re, norm_neg] at hleft hright
    linarith
  rw [norm_exp, ← Real.exp_add]
  exact Real.exp_le_exp.2 (hR.trans (by nlinarith [sq_nonneg (‖t‖ - 2)]))

end Hansen_PSE.Ch09.SmoothEdgeworth
