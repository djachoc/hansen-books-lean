import Hansen_PSE.Ch09.Edgeworth.ActualSectionGrowth
import Hansen_PSE.Ch09.Edgeworth.GaussianPolynomialBounds

noncomputable section

open Polynomial MeasureTheory ProbabilityTheory

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. Conditional scalar Gaussian polynomial densities are integrable
against the product of the orthogonal Gaussian law and scalar Lebesgue
measure. Their size, scalar Lipschitz constant, and absolute mass have
one polynomial envelope in the orthogonal coordinates. -/
theorem edgeworth_gaussian_polynomial_family_bounds
    {d N : ℕ} {P : (Fin d → ℝ) → Polynomial ℝ}
    (hD : ∀ y, (P y).natDegree ≤ N)
    (hGrowth : ∀ j, edgeworthCoefficientGrowth (fun y => (P y).coeff j)) :
    let ν := edgeworthOrthogonalGaussianLaw d
    let f := fun z : (Fin d → ℝ) × ℝ => (P z.1).eval z.2 * gaussianPDFReal 0 1 z.2
    Integrable f (ν.prod volume) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ y : Fin d → ℝ,
      (∀ t : ℝ, |f (y,t)| ≤ C*(1+‖y‖)^k) ∧
      (∀ t s : ℝ, |f (y,t)-f (y,s)| ≤ C*(1+‖y‖)^k*|t-s|) ∧
      (∫ t : ℝ, |f (y,t)|) ≤ C*(1+‖y‖)^k := by
  intro ν f
  constructor
  · let g := fun (j : ℕ) (x : ℝ) => x^j*gaussianPDFReal 0 1 x
    have hInt (j : ℕ) : Integrable (g j) := by
      simpa [g] using (edgeworth_polynomial_stdGaussian_envelope ((Polynomial.X : Polynomial ℝ)^j)).1
    have hCoe (j : ℕ) : Integrable (fun y => (P y).coeff j) ν := by
      obtain ⟨hM,C,hC,p,hB⟩ := hGrowth j
      exact edgeworth_integrable_orthogonal_polynomial_growth hM hC hB
    have hF : f = fun z => ∑ j ∈ Finset.range (N+1), (P z.1).coeff j*g j z.2 := by
      funext z
      dsimp [f]
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_iff.2 (hD z.1)),Finset.sum_mul]
      exact Finset.sum_congr rfl (fun _ _ => by dsimp [g]; ring)
    rw [hF]
    exact integrable_finsetSum _ (fun j _ => (hCoe j).mul_prod (hInt j))
  · obtain ⟨C,hC,p,hB⟩ := edgeworth_bounded_degree_coefficients_uniform_growth hD hGrowth
    obtain ⟨K,hK,hControl⟩ := edgeworth_gaussian_polynomial_coefficients_control N
    refine ⟨K*C,by positivity,p,fun y => ?_⟩
    have h := hControl (P y) (C*(1+‖y‖)^p) (by positivity) (hD y) (fun j _ => hB y j)
    simpa only [f,mul_assoc] using h

end Hansen_PSE.Ch09.SmoothEdgeworth
