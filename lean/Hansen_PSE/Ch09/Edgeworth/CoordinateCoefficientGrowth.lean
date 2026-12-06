import Hansen_PSE.Ch09.Edgeworth.CoordinateTaylor
import Hansen_PSE.Ch09.Edgeworth.DiagonalCoefficientBounds
import Hansen_PSE.Ch09.Edgeworth.OrthogonalGaussianLaw

noncomputable section

open Polynomial MeasureTheory

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. The Euclidean norm of the orthogonal offset is controlled by the
product norm used in the Gaussian coordinate integral. -/
theorem edgeworth_orthogonal_offset_norm_bound {d : ℕ} (y : Fin d → ℝ) :
    ‖edgeworthJoinCoordinates d (y,0)‖ ≤ ((d : ℝ)+1)*‖y‖ := by
  have h := edgeworth_join_coordinates_norm_square y (0 : ℝ)
  rw [zero_pow (by decide : (2 : ℕ) ≠ 0),zero_add] at h
  have hTerm (i : Fin d) : (y i)^2 ≤ ‖y‖^2 := by
    rw [← sq_abs (y i)]
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm y i) 2
  have hSum : (∑ i, (y i)^2) ≤ (d : ℝ)*‖y‖^2 := by
    calc
      _ ≤ ∑ _ : Fin d, ‖y‖^2 := Finset.sum_le_sum fun i _ => hTerm i
      _ = _ := by simp
  have hD : (d : ℝ) ≤ ((d : ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hSq : ‖edgeworthJoinCoordinates d (y,0)‖^2 ≤ (((d : ℝ)+1)*‖y‖)^2 := by
    rw [h,mul_pow]
    exact hSum.trans (mul_le_mul_of_nonneg_right hD (by positivity))
  have hRight : 0 ≤ ((d : ℝ)+1)*‖y‖ := by positivity
  nlinarith [norm_nonneg (edgeworthJoinCoordinates d (y,0))]

/-- PSE Theorem 9.11. The actual line Taylor coefficients are measurable polynomial-growth
functions of the orthogonal Gaussian coordinates. -/
theorem edgeworth_coordinate_line_coeff_growth
    {d m : ℕ}
    (D : ContinuousMultilinearMap ℝ (fun _ : Fin m => EuclideanSpace ℝ (Fin (d+1))) ℝ) :
    let A := fun y : Fin d → ℝ => edgeworthDiagonalLinePolynomial D
      (edgeworthJoinCoordinates d (y,0)) (edgeworthJoinCoordinates d (0,1))
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, Measurable (fun y => (A y).coeff j) ∧
      ∀ y : Fin d → ℝ, |(A y).coeff j| ≤ C*(1+‖y‖)^m := by
  intro A
  let C := (2 : ℝ)^m*‖D‖*((d : ℝ)+2)^m
  refine ⟨C,by dsimp [C]; positivity,fun j => ⟨?_,?_⟩⟩
  · have hV : Measurable (fun y : Fin d → ℝ => edgeworthJoinCoordinates d (y,0)) :=
      (edgeworthJoinCoordinates d).measurable.comp (measurable_id.prodMk measurable_const)
    exact ((edgeworth_diagonal_line_coeff_continuous D (edgeworthJoinCoordinates d (0,1)) j).measurable.comp hV)
  · intro y
    have h := edgeworth_diagonal_line_coeff_bound D
      (edgeworthJoinCoordinates d (y,0)) (edgeworthJoinCoordinates d ((0 : Fin d → ℝ),(1 : ℝ))) j
    rw [edgeworth_join_coordinates_normal_unit] at h
    have hBound : 1+‖edgeworthJoinCoordinates d (y,0)‖+1 ≤
        ((d : ℝ)+2)*(1+‖y‖) := by
      nlinarith [edgeworth_orthogonal_offset_norm_bound y,Nat.cast_nonneg (α := ℝ) d,norm_nonneg y]
    exact h.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hBound m) (by positivity)).trans_eq (by dsimp [C]; rw [mul_pow]; ring))

theorem edgeworth_coordinate_line_coeff_integrable
    {d m : ℕ}
    (D : ContinuousMultilinearMap ℝ (fun _ : Fin m => EuclideanSpace ℝ (Fin (d+1))) ℝ) (j : ℕ) :
    Integrable (fun y : Fin d → ℝ =>
      (edgeworthDiagonalLinePolynomial D (edgeworthJoinCoordinates d (y,0))
        (edgeworthJoinCoordinates d (0,1))).coeff j) (edgeworthOrthogonalGaussianLaw d) := by
  obtain ⟨C,hC,h⟩ := edgeworth_coordinate_line_coeff_growth D
  exact edgeworth_integrable_orthogonal_polynomial_growth (h j).1 hC (h j).2

end Hansen_PSE.Ch09.SmoothEdgeworth
