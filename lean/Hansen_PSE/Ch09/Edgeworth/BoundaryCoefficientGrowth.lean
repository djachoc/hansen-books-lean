import Hansen_PSE.Ch09.Edgeworth.BoundaryCoefficients
import Hansen_PSE.Ch09.Edgeworth.OrthogonalGaussianLaw

noncomputable section

open Polynomial MeasureTheory

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. Polynomial growth of a measurable coefficient as a function of the
orthogonal coordinates. -/
def edgeworthCoefficientGrowth {d : ℕ} (f : (Fin d → ℝ) → ℝ) : Prop :=
  Measurable f ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ p : ℕ, ∀ y, |f y| ≤ C*(1+‖y‖)^p

theorem edgeworth_coefficient_growth_const {d : ℕ} (a : ℝ) :
    edgeworthCoefficientGrowth (fun _ : Fin d → ℝ => a) :=
  ⟨measurable_const,|a|,abs_nonneg _,0,fun _ => by simp⟩

theorem edgeworth_coefficient_growth_add {d : ℕ} {f g : (Fin d → ℝ) → ℝ}
    (hf : edgeworthCoefficientGrowth f) (hg : edgeworthCoefficientGrowth g) :
    edgeworthCoefficientGrowth (fun y => f y+g y) := by
  obtain ⟨hfM,C,hC,p,hf⟩ := hf
  obtain ⟨hgM,D,hD,q,hg⟩ := hg
  refine ⟨hfM.add hgM,C+D,by positivity,max p q,fun y => ?_⟩
  have hy : 1 ≤ 1+‖y‖ := le_add_of_nonneg_right (norm_nonneg _)
  calc
    _ ≤ |f y|+|g y| := abs_add_le _ _
    _ ≤ C*(1+‖y‖)^max p q + D*(1+‖y‖)^max p q := add_le_add
      ((hf y).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy (le_max_left _ _)) hC))
      ((hg y).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy (le_max_right _ _)) hD))
    _ = _ := (add_mul _ _ _).symm

theorem edgeworth_coefficient_growth_neg {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : edgeworthCoefficientGrowth f) : edgeworthCoefficientGrowth (fun y => -f y) := by
  obtain ⟨hM,C,hC,p,h⟩ := hf
  exact ⟨hM.neg,C,hC,p,fun y => by simpa only [abs_neg] using h y⟩

theorem edgeworth_coefficient_growth_mul {d : ℕ} {f g : (Fin d → ℝ) → ℝ}
    (hf : edgeworthCoefficientGrowth f) (hg : edgeworthCoefficientGrowth g) :
    edgeworthCoefficientGrowth (fun y => f y*g y) := by
  obtain ⟨hfM,C,hC,p,hf⟩ := hf
  obtain ⟨hgM,D,hD,q,hg⟩ := hg
  refine ⟨hfM.mul hgM,C*D,by positivity,p+q,fun y => ?_⟩
  rw [abs_mul,pow_add]
  exact (mul_le_mul (hf y) (hg y) (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem edgeworth_coefficient_growth_sum {d : ℕ} {α : Type*}
    (S : Finset α) (f : α → (Fin d → ℝ) → ℝ) (hf : ∀ a ∈ S, edgeworthCoefficientGrowth (f a)) :
    edgeworthCoefficientGrowth (fun y => ∑ a ∈ S, f a y) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using edgeworth_coefficient_growth_const (d := d) (0 : ℝ)
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact edgeworth_coefficient_growth_add (hf a (Finset.mem_insert_self _ _))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

/-- PSE Theorem 9.11. The exact curvature-polynomial coefficients are integrable, once
the measurable polynomial bounds for the three input families hold. -/
theorem edgeworth_boundary_coefficients_growth
    {d : ℕ} {A B H₃ : (Fin d → ℝ) → Polynomial ℝ}
    (hA : ∀ j, edgeworthCoefficientGrowth (fun y => (A y).coeff j))
    (hB : ∀ j, edgeworthCoefficientGrowth (fun y => (B y).coeff j))
    (hH : ∀ j, edgeworthCoefficientGrowth (fun y => (H₃ y).coeff j)) :
    (∀ j, edgeworthCoefficientGrowth (fun y => (edgeworthBoundaryFirst (A y)).coeff j)) ∧
    (∀ j, edgeworthCoefficientGrowth (fun y => (edgeworthBoundarySecond (A y) (B y) (H₃ y)).coeff j)) := by
  have hMul {P Q : (Fin d → ℝ) → Polynomial ℝ}
      (hP : ∀ i, edgeworthCoefficientGrowth (fun y => (P y).coeff i))
      (hQ : ∀ i, edgeworthCoefficientGrowth (fun y => (Q y).coeff i)) :
      ∀ i, edgeworthCoefficientGrowth (fun y => (P y*Q y).coeff i) := by
    intro i
    simp_rw [Polynomial.coeff_mul]
    exact edgeworth_coefficient_growth_sum _ _
      (fun p _ => edgeworth_coefficient_growth_mul (hP p.1) (hQ p.2))
  have hPD (i : ℕ) : edgeworthCoefficientGrowth (fun y => (A y).derivative.coeff i) := by
    simp_rw [Polynomial.coeff_derivative]
    exact edgeworth_coefficient_growth_mul (hA (i+1)) (edgeworth_coefficient_growth_const _)
  have hAdd {P Q : (Fin d → ℝ) → Polynomial ℝ}
      (hP : ∀ i, edgeworthCoefficientGrowth (fun y => (P y).coeff i))
      (hQ : ∀ i, edgeworthCoefficientGrowth (fun y => (Q y).coeff i)) :
      ∀ i, edgeworthCoefficientGrowth (fun y => (P y-Q y).coeff i) := by
    intro i
    simp only [Polynomial.coeff_sub,sub_eq_add_neg]
    exact edgeworth_coefficient_growth_add (hP i) (edgeworth_coefficient_growth_neg (hQ i))
  have hC (i : ℕ) : edgeworthCoefficientGrowth
      (fun _ : Fin d → ℝ => (Polynomial.C (1/2 : ℝ)*Polynomial.X).coeff i) :=
    edgeworth_coefficient_growth_const _
  have hSq : ∀ i, edgeworthCoefficientGrowth (fun y => ((A y)^2).coeff i) := by
    simp only [pow_two]
    exact hMul hA hA
  constructor
  · intro i
    simp only [edgeworthBoundaryFirst,Polynomial.coeff_neg]
    exact edgeworth_coefficient_growth_neg (hA i)
  · intro i
    exact hAdd (hAdd (hAdd (hMul hPD hA) hB) (hMul hC hSq)) (hMul hA hH) i

theorem edgeworth_boundary_coefficients_integrable
    {d : ℕ} {A B H₃ : (Fin d → ℝ) → Polynomial ℝ}
    (hA : ∀ j, edgeworthCoefficientGrowth (fun y => (A y).coeff j))
    (hB : ∀ j, edgeworthCoefficientGrowth (fun y => (B y).coeff j))
    (hH : ∀ j, edgeworthCoefficientGrowth (fun y => (H₃ y).coeff j)) :
    (∀ j, Integrable (fun y => (edgeworthBoundaryFirst (A y)).coeff j)
      (edgeworthOrthogonalGaussianLaw d)) ∧
    (∀ j, Integrable (fun y => (edgeworthBoundarySecond (A y) (B y) (H₃ y)).coeff j)
      (edgeworthOrthogonalGaussianLaw d)) := by
  obtain ⟨hG₁,hG₂⟩ := edgeworth_boundary_coefficients_growth hA hB hH
  have hI {f : (Fin d → ℝ) → ℝ} (hg : edgeworthCoefficientGrowth f) :
      Integrable f (edgeworthOrthogonalGaussianLaw d) := by
    obtain ⟨hM,C,hC,p,hG⟩ := hg
    exact edgeworth_integrable_orthogonal_polynomial_growth hM hC hG
  exact ⟨fun j => hI (hG₁ j),fun j => hI (hG₂ j)⟩

end Hansen_PSE.Ch09.SmoothEdgeworth
