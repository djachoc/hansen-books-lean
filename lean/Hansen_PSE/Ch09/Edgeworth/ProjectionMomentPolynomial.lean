import Hansen_PSE.Ch09.Edgeworth.ActualLowFrequency
import Mathlib.Analysis.Distribution.TemperateGrowth

noncomputable section

open Complex MeasureTheory
open scoped InnerProductSpace BigOperators

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. A projection moment is an explicit finite sum of coordinate monomials.
This form is used for Gaussian Fourier inversion of the Edgeworth terms. -/
theorem edgeworth_projection_moment_coordinate_expansion
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) {μ : Measure E} (j : ℕ)
    (hI : Integrable (fun x : E => ‖x‖^j) μ) (t : E) :
    (∫ x, ⟪t,x⟫_ℝ^j ∂μ) =
      ∑ u : Fin j → ι, (∏ i, ⟪t,b (u i)⟫_ℝ) *
        (∫ x, ∏ i, ⟪b (u i),x⟫_ℝ ∂μ) := by
  classical
  have hPt (x : E) : ⟪t,x⟫_ℝ^j =
      ∑ u : Fin j → ι, (∏ i, ⟪t,b (u i)⟫_ℝ) * (∏ i, ⟪b (u i),x⟫_ℝ) := calc
    _ = ∏ _ : Fin j, (∑ k : ι, ⟪t,b k⟫_ℝ * ⟪b k,x⟫_ℝ) := by
      simp [b.sum_inner_mul_inner]
    _ = ∑ u : Fin j → ι, ∏ i, ⟪t,b (u i)⟫_ℝ * ⟪b (u i),x⟫_ℝ :=
      Fintype.prod_sum (fun (_ : Fin j) k => ⟪t,b k⟫_ℝ * ⟪b k,x⟫_ℝ)
    _ = _ := Finset.sum_congr rfl (fun u _ => Finset.prod_mul_distrib)
  have hI' (u : Fin j → ι) : Integrable (fun x => ∏ i, ⟪b (u i),x⟫_ℝ) μ := by
    apply hI.mono' (by
      have hC (i : Fin j) : Continuous (fun x => ⟪b (u i),x⟫_ℝ) := continuous_const.inner continuous_id
      have hCont : Continuous (fun x => ∏ i, ⟪b (u i),x⟫_ℝ) := by fun_prop
      exact hCont.aestronglyMeasurable)
    apply Filter.Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs, Finset.abs_prod]
    calc
      _ ≤ ∏ _ : Fin j, ‖x‖ := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => by
        have h := abs_real_inner_le_norm (b (u i)) x
        simpa [b.orthonormal.1] using h
      _ = _ := by simp
  simp_rw [hPt]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
  · exact fun u _ => (hI' u).const_mul _

private theorem edgeworth_temperate_product
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}
    (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, (f i).HasTemperateGrowth) :
    (fun x => ∏ i ∈ s, f i x).HasTemperateGrowth := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

/-- PSE Theorem 9.11. The real projection moments are of temperate growth in the frequency. -/
theorem edgeworth_projection_moment_hasTemperateGrowth
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} (j : ℕ)
    (hI : Integrable (fun x : E => ‖x‖^j) μ) :
    (fun t : E => ∫ x, ⟪t,x⟫_ℝ^j ∂μ).HasTemperateGrowth := by
  classical
  let b := stdOrthonormalBasis ℝ E
  simp_rw [edgeworth_projection_moment_coordinate_expansion b j hI]
  apply Function.HasTemperateGrowth.sum
  intro u _
  have h := edgeworth_temperate_product Finset.univ (fun i t => ⟪t,b (u i)⟫_ℝ)
    (fun i _ => Function.hasTemperateGrowth_inner_left _)
  exact h.mul (Function.HasTemperateGrowth.const _)

/-- PSE Theorem 9.11. The complex normalized moments at the real center are scalar multiples
of the projection moment polynomials. -/
theorem edgeworth_complex_moment_real_center_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) (n j : ℕ) (t : E) :
    edgeworthComplexMoment μ id n t 0 0 j =
      ((((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ)*I)^j/(j.factorial : ℂ) *
        ((∫ x, ⟪t,x⟫_ℝ^j ∂μ : ℝ) : ℂ) := by
  dsimp [edgeworthComplexMoment, edgeworthComplexPhase]
  simp only [zero_mul, add_zero]
  have hEq (x : E) :
      ((((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ)*((⟪t,x⟫_ℝ : ℂ)*I))^j/(j.factorial : ℂ) =
      (((((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ)*I)^j/(j.factorial : ℂ))*(⟪t,x⟫_ℝ^j : ℝ) := by
    push_cast
    simp only [mul_pow, div_eq_mul_inv]
    ring
  simp_rw [hEq]
  rw [integral_const_mul, integral_complex_ofReal]

theorem edgeworth_complex_moment_real_center_hasTemperateGrowth
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} (n j : ℕ)
    (hI : Integrable (fun x : E => ‖x‖^j) μ) :
    (fun t : E => edgeworthComplexMoment μ id n t 0 0 j).HasTemperateGrowth := by
  simp_rw [edgeworth_complex_moment_real_center_eq]
  exact (Function.HasTemperateGrowth.const _).mul
    (Complex.hasTemperateGrowth_ofReal.comp (edgeworth_projection_moment_hasTemperateGrowth j hI))

end Hansen_PSE.Ch09.SmoothEdgeworth
