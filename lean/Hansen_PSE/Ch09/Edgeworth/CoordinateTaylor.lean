import Hansen_PSE.Ch09.Edgeworth.SplitCoordinates
import Hansen_PSE.Ch09.Edgeworth.DiagonalLinePolynomial
import Hansen_PSE.Ch09.Edgeworth.NormalizedStatisticTaylor
import Hansen_PSE.Ch09.Edgeworth.LocalSlope

noncomputable section

open Set Polynomial
open scoped ContDiff

namespace Hansen_PSE.Ch09.SmoothEdgeworth

theorem edgeworth_join_coordinates_affine {d : ℕ} (y : Fin d → ℝ) (x : ℝ) :
    edgeworthJoinCoordinates d (y,x) =
      edgeworthJoinCoordinates d (y,0)+x • edgeworthJoinCoordinates d (0,1) := by
  ext i
  cases i using Fin.cases <;>
    simp [PiLp.add_apply,PiLp.smul_apply]

theorem edgeworth_join_coordinates_norm_square {d : ℕ} (y : Fin d → ℝ) (x : ℝ) :
    ‖edgeworthJoinCoordinates d (y,x)‖^2 = x^2 + ∑ i, (y i)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ]
  simp

theorem edgeworth_join_coordinates_normal_unit (d : ℕ) :
    ‖edgeworthJoinCoordinates d ((0 : Fin d → ℝ),(1 : ℝ))‖ = 1 := by
  have h := edgeworth_join_coordinates_norm_square (0 : Fin d → ℝ) (1 : ℝ)
  simp only [Pi.zero_apply,zero_pow (by decide : (2 : ℕ) ≠ 0),Finset.sum_const_zero,
    one_pow,add_zero] at h
  nlinarith [norm_nonneg (edgeworthJoinCoordinates d ((0 : Fin d → ℝ),(1 : ℝ)))]

/-- PSE Theorem 9.11. In the coordinates with leading derivative equal to the first
coordinate, the actual normalized smooth statistic has even quadratic
and odd cubic conditional polynomials, with its quartic Taylor bound. -/
theorem edgeworth_actual_smooth_coordinate_taylor_explicit
    {d : ℕ} {F : EuclideanSpace ℝ (Fin (d+1)) → ℝ}
    (hF : ContDiffAt ℝ 4 F 0) (h₀ : F 0 = 0)
    (hLin : ∀ z, fderiv ℝ F 0 z = z 0) :
    let A := fun y : Fin d → ℝ => edgeworthDiagonalLinePolynomial
      ((1/2 : ℝ) • iteratedFDeriv ℝ 2 F 0)
      (edgeworthJoinCoordinates d (y,0)) (edgeworthJoinCoordinates d (0,1))
    let B := fun y : Fin d → ℝ => edgeworthDiagonalLinePolynomial
      ((1/6 : ℝ) • iteratedFDeriv ℝ 3 F 0)
      (edgeworthJoinCoordinates d (y,0)) (edgeworthJoinCoordinates d (0,1))
    ∃ r K : ℝ,
      0 < r ∧ 0 ≤ K ∧
      (∀ y, (A y).natDegree ≤ 2) ∧ (∀ y, (B y).natDegree ≤ 3) ∧
      (∀ y x, (A (-y)).eval (-x) = (A y).eval x) ∧
      (∀ y x, (B (-y)).eval (-x) = -(B y).eval x) ∧
      ∀ (h : ℝ) (y : Fin d → ℝ) (x : ℝ), 0 < h →
        h*‖edgeworthJoinCoordinates d (y,x)‖ < r →
        |F (h • edgeworthJoinCoordinates d (y,x))/h -
          (x+h*(A y).eval x+h^2*(B y).eval x)| ≤
          K*h^3*‖edgeworthJoinCoordinates d (y,x)‖^4 := by
  intro A B
  obtain ⟨r,K,hr,hK,hT⟩ := edgeworth_normalized_smooth_statistic_taylor hF h₀
  let v := fun y : Fin d → ℝ => edgeworthJoinCoordinates d (y,0)
  let w := edgeworthJoinCoordinates d ((0 : Fin d → ℝ),(1 : ℝ))
  have hNeg (y : Fin d → ℝ) : v (-y) = -v y := by
    ext i
    cases i using Fin.cases <;> simp [v,PiLp.neg_apply]
  refine ⟨r,K,hr,hK,
    fun y => edgeworth_diagonal_line_polynomial_degree _ (v y) w,
    fun y => edgeworth_diagonal_line_polynomial_degree _ (v y) w,?_,?_,?_⟩
  · intro y x
    change (edgeworthDiagonalLinePolynomial _ (v (-y)) w).eval (-x) =
      (edgeworthDiagonalLinePolynomial _ (v y) w).eval x
    rw [hNeg,edgeworth_diagonal_line_polynomial_parity]
    norm_num
  · intro y x
    change (edgeworthDiagonalLinePolynomial _ (v (-y)) w).eval (-x) =
      -(edgeworthDiagonalLinePolynomial _ (v y) w).eval x
    rw [hNeg,edgeworth_diagonal_line_polynomial_parity]
    norm_num
  · intro h y x hh hsmall
    have hT' := hT h (edgeworthJoinCoordinates d (y,x)) hh hsmall
    rw [hLin,edgeworth_join_coordinates_zero] at hT'
    have hAf : (A y).eval x = iteratedFDeriv ℝ 2 F 0
        (fun _ => edgeworthJoinCoordinates d (y,x))/2 := by
      dsimp only [A]
      rw [edgeworth_diagonal_line_polynomial_eval]
      simp only [v,w,← edgeworth_join_coordinates_affine,
        ContinuousMultilinearMap.smul_apply,smul_eq_mul]
      ring
    have hBf : (B y).eval x = iteratedFDeriv ℝ 3 F 0
        (fun _ => edgeworthJoinCoordinates d (y,x))/6 := by
      dsimp only [B]
      rw [edgeworth_diagonal_line_polynomial_eval]
      simp only [v,w,← edgeworth_join_coordinates_affine,
        ContinuousMultilinearMap.smul_apply,smul_eq_mul]
      ring
    simpa only [hAf,hBf] using hT'

theorem edgeworth_actual_smooth_coordinate_taylor
    {d : ℕ} {F : EuclideanSpace ℝ (Fin (d+1)) → ℝ}
    (hF : ContDiffAt ℝ 4 F 0) (h₀ : F 0 = 0)
    (hLin : ∀ z, fderiv ℝ F 0 z = z 0) :
    ∃ (r K : ℝ) (A B : (Fin d → ℝ) → Polynomial ℝ),
      0 < r ∧ 0 ≤ K ∧
      (∀ y, (A y).natDegree ≤ 2) ∧ (∀ y, (B y).natDegree ≤ 3) ∧
      (∀ y x, (A (-y)).eval (-x) = (A y).eval x) ∧
      (∀ y x, (B (-y)).eval (-x) = -(B y).eval x) ∧
      ∀ (h : ℝ) (y : Fin d → ℝ) (x : ℝ), 0 < h →
        h*‖edgeworthJoinCoordinates d (y,x)‖ < r →
        |F (h • edgeworthJoinCoordinates d (y,x))/h -
          (x+h*(A y).eval x+h^2*(B y).eval x)| ≤
          K*h^3*‖edgeworthJoinCoordinates d (y,x)‖^4 := by
  obtain ⟨r,K,h⟩ := edgeworth_actual_smooth_coordinate_taylor_explicit hF h₀ hLin
  exact ⟨r,K,_,_,h⟩

end Hansen_PSE.Ch09.SmoothEdgeworth
