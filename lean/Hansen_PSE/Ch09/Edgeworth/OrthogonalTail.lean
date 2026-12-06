import Hansen_PSE.Ch09.Edgeworth.OrthogonalGaussianLaw

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. Every fixed polynomial envelope in the orthogonal coordinates
has o(n⁻¹) Gaussian mass outside the logarithmic window. -/
theorem edgeworth_orthogonal_gaussian_polynomial_tail {d : ℕ} (p : ℕ) :
    let R := fun n : ℕ => Real.sqrt (8*Real.log ((n : ℝ)+1))
    Tendsto (fun n : ℕ => (n : ℝ) *
      ∫ y in {y : Fin d → ℝ | R n ≤ ‖y‖},
        (1+‖y‖)^p ∂(edgeworthOrthogonalGaussianLaw d)) atTop (𝓝 0) := by
  intro R
  let C := ((Real.sqrt (2*Real.pi))⁻¹)^d
  let ν := edgeworthOrthogonalGaussianLaw d
  let S := fun n : ℕ => {y : Fin d → ℝ | R n ≤ ‖y‖}
  let f := fun y : Fin d → ℝ => (1+‖y‖)^p
  let g := fun y : Fin d → ℝ => f y * Real.exp (-(1/2 : ℝ)*‖y‖^2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hf₀ (y : Fin d → ℝ) : 0 ≤ f y := by dsimp [f]; positivity
  have hM := (edgeworth_orthogonal_gaussian_density_continuous d).measurable
  have hS (n : ℕ) : MeasurableSet (S n) := measurableSet_le measurable_const measurable_norm
  have hG : Integrable g := edgeworth_integrable_polynomial_gaussian_radial
    (μ := (volume : Measure (Fin d → ℝ))) (by norm_num : 0 < (1/2 : ℝ)) p
  have hTail := edgeworth_polynomial_gaussian_tail_rate (E := Fin d → ℝ)
    (μ := volume) (by norm_num : 0 < (1/2 : ℝ)) p
  dsimp only at hTail
  rw [show (4 : ℝ)/(1/2) = 8 by norm_num] at hTail
  have hGoal : Tendsto (fun n : ℕ => C*((n : ℝ)*∫ y in S n, g y)) atTop (𝓝 0) :=
    by simpa only [S,g,f,R,mul_zero] using hTail.const_mul C
  apply squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (Nat.cast_nonneg _) (integral_nonneg hf₀)) _ hGoal
  apply Eventually.of_forall
  intro n
  have hEq : (∫ y in S n, f y ∂ν) =
      ∫ y in S n, edgeworthOrthogonalGaussianDensity y * f y := by
    dsimp only [ν]
    rw [← integral_indicator (hS n),edgeworthOrthogonalGaussianLaw,
      integral_withDensity_eq_integral_toReal_smul hM.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) ((S n).indicator f),
      ← integral_indicator (hS n)]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro y
    by_cases hy : y ∈ S n <;> simp [hy,ENNReal.toReal_ofReal,smul_eq_mul,
      edgeworth_orthogonal_gaussian_density_nonneg]
  change (n : ℝ)*(∫ y in S n, f y ∂ν) ≤ _
  rw [hEq]
  have hUpper (y : Fin d → ℝ) : edgeworthOrthogonalGaussianDensity y*f y ≤ C*g y := by
    refine (mul_le_mul_of_nonneg_right (edgeworth_orthogonal_gaussian_density_bound y) (hf₀ y)).trans_eq ?_
    dsimp [C,g]
    ring
  have hF : Integrable (fun y => edgeworthOrthogonalGaussianDensity y*f y) := by
    apply (hG.const_mul C).mono' (hM.mul (by dsimp [f]; fun_prop)).aestronglyMeasurable
    apply Eventually.of_forall
    intro y
    rw [Pi.mul_apply,Real.norm_of_nonneg (mul_nonneg (edgeworth_orthogonal_gaussian_density_nonneg _) (hf₀ _))]
    exact hUpper y
  have h := setIntegral_mono_on hF.integrableOn (hG.const_mul C).integrableOn (hS n) (fun y _ => hUpper y)
  rw [integral_const_mul] at h
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)).trans_eq (by ring)

end Hansen_PSE.Ch09.SmoothEdgeworth
