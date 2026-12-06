import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exp

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11.
The gap between the two Gaussian damping exponents absorbs a linear
complex perturbation divided by sample size on the intermediate band. -/
theorem edgeworth_intermediate_gaussian_absorption
    {a C R n : ℝ} (ha : 0 < a) (hC : 0 ≤ C) (hn : 0 < n) (hR : 1 ≤ R)
    (hRL : 4 * C * Real.exp 1 / a ≤ R) (hWindow : a * R^2 / n ≤ 1) :
    Real.exp (-(a*R^2/n)) + C*(R+1)/n ≤ Real.exp (-(a*R^2/(2*n))) := by
  let u := a*R^2/n
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hu₁ : u ≤ 1 := hWindow
  have hExp : Real.exp (-1) ≤ Real.exp (-u) := Real.exp_le_exp.2 (by linarith)
  have hGap : Real.exp (-1) * (u/2) ≤ Real.exp (-u/2) - Real.exp (-u) := by
    calc
      _ ≤ Real.exp (-u) * (u/2) := mul_le_mul_of_nonneg_right hExp (by positivity)
      _ ≤ Real.exp (-u) * (Real.exp (u/2) - 1) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (u/2)]) (Real.exp_nonneg _)
      _ = _ := by rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf
  have hFour : 4*C*Real.exp 1 ≤ R*a := (div_le_iff₀ ha).1 hRL
  have hcancel : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; norm_num
  have hError : C*(R+1)/n ≤ Real.exp (-1) * (u/2) := by
    calc
      _ ≤ (2*C*R)/n := (div_le_div_iff_of_pos_right hn).2 (by nlinarith)
      _ ≤ _ := by
        apply (div_le_iff₀ hn).2
        have h4 := mul_le_mul_of_nonneg_right hFour (Real.exp_nonneg (-1))
        rw [mul_assoc (4*C) (Real.exp 1), mul_comm (Real.exp 1) (Real.exp (-1)),
          hcancel, mul_one] at h4
        have h5 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ R by linarith)
        dsimp [u]
        field_simp
        nlinarith
  have h := hError.trans hGap
  have hDen : -(a*R^2/(2*n)) = -u/2 := by dsimp [u]; ring
  rw [hDen]
  linarith

/-- PSE Theorem 9.11.
Gaussian smoothing at any inverse polynomial bandwidth keeps the
exponentially damped Cramér-band envelope at order (o(n^{-1}))
in integrated frequency mass. -/
theorem edgeworth_gaussian_smoothed_cramer_envelope_rate
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {a ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1) (p k : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) * ∫ x : E, (n : ℝ)^p * ρ^n *
        Real.exp (-a*(((n : ℝ)^k)⁻¹)^2*‖x‖^2) ∂μ) atTop (𝓝 0) := by
  let I := ∫ x : E, Real.exp (-a*‖x‖^2) ∂μ
  have hI (n : ℕ) : (∫ x : E, Real.exp (-a*(((n : ℝ)^k)⁻¹)^2*‖x‖^2) ∂μ) =
      (n : ℝ)^(k*Module.finrank ℝ E) * I := by
    have hZ (x : E) : Real.exp (-a*(((n : ℝ)^k)⁻¹)^2*‖x‖^2) =
        Real.exp (-a*‖(((n : ℝ)^k)⁻¹ : ℝ) • x‖^2) := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, mul_assoc]
    simp_rw [hZ]
    rw [Measure.integral_comp_smul_of_nonneg μ (fun x : E => Real.exp (-a*‖x‖^2))
      (((n : ℝ)^k)⁻¹) (hR := by positivity)]
    simp only [inv_pow, inv_inv, ← pow_mul, smul_eq_mul, I]
  have h :=
    tendsto_pow_const_mul_const_pow_of_abs_lt_one (1+p+k*Module.finrank ℝ E) (r := ρ)
      (by simpa only [abs_of_pos hρ] using hρ₁)
  refine (show Tendsto (fun n : ℕ => ((n : ℝ)^(1+p+k*Module.finrank ℝ E)*ρ^n) * I)
      atTop (𝓝 0) from by simpa only [zero_mul] using h.mul_const I).congr fun n => ?_
  rw [integral_const_mul, hI]
  simp only [pow_add, pow_one]
  ring

end Hansen_PSE.Ch09.SmoothEdgeworth
