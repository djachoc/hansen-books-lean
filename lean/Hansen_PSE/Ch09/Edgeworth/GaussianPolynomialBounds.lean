import Hansen_PSE.Ch09.Edgeworth.CDFLipschitz
import Hansen_PSE.Ch09.Edgeworth.PolynomialFamilyBounds

noncomputable section

open MeasureTheory Polynomial ProbabilityTheory
open scoped NNReal

namespace Hansen_PSE.Ch09.SmoothEdgeworth

theorem edgeworth_gaussian_polynomial_global_lipschitz (p : Polynomial ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : ℝ,
      |p.eval x*gaussianPDFReal 0 1 x-p.eval y*gaussianPDFReal 0 1 y| ≤ L*|x-y| := by
  obtain ⟨L,hL,hB⟩ := edgeworth_polynomial_gaussian_uniform_bound (p.derivative-Polynomial.X*p)
  have hf : Differentiable ℝ (fun x => p.eval x*gaussianPDFReal 0 1 x) :=
    fun x => (edgeworth_gaussian_polynomial_hasDerivAt p x).differentiableAt
  have hBd (x : ℝ) : ‖deriv (fun t => p.eval t*gaussianPDFReal 0 1 t) x‖₊ ≤ ⟨L,hL⟩ := by
    change ‖deriv (fun t => p.eval t*gaussianPDFReal 0 1 t) x‖ ≤ L
    rw [Real.norm_eq_abs,(edgeworth_gaussian_polynomial_hasDerivAt p x).deriv]
    exact hB x
  have hLip := lipschitzWith_of_nnnorm_deriv_le hf hBd
  refine ⟨L,hL,fun x y => ?_⟩
  have h := hLip.dist_le_mul x y
  change dist (p.eval x*gaussianPDFReal 0 1 x) (p.eval y*gaussianPDFReal 0 1 y) ≤ L*dist x y at h
  simpa only [dist_eq_norm,Real.norm_eq_abs] using h

/-- PSE Theorem 9.11. In a fixed scalar polynomial degree, bounded coefficients control
the size, Lipschitz constant, and absolute mass of the signed Gaussian
density uniformly over the scalar coordinate. -/
theorem edgeworth_gaussian_polynomial_coefficients_control (N : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (p : Polynomial ℝ) (C : ℝ),
      0 ≤ C → p.natDegree ≤ N → (∀ j ≤ N, |p.coeff j| ≤ C) →
        ((∀ x : ℝ, |p.eval x*gaussianPDFReal 0 1 x| ≤ K*C) ∧
         (∀ x y : ℝ, |p.eval x*gaussianPDFReal 0 1 x-p.eval y*gaussianPDFReal 0 1 y| ≤ K*C*|x-y|) ∧
         (∫ x : ℝ, |p.eval x*gaussianPDFReal 0 1 x|) ≤ K*C) := by
  let I := Finset.range (N+1)
  let g := fun j (x : ℝ) => x^j*gaussianPDFReal 0 1 x
  have hInt (j : ℕ) : Integrable (g j) := by
    simpa [g] using (edgeworth_polynomial_stdGaussian_envelope ((Polynomial.X : Polynomial ℝ)^j)).1
  choose B hB hSup using fun j : ℕ => edgeworth_polynomial_gaussian_uniform_bound ((Polynomial.X : Polynomial ℝ)^j)
  choose L hL hLip using fun j : ℕ => edgeworth_gaussian_polynomial_global_lipschitz ((Polynomial.X : Polynomial ℝ)^j)
  let T := fun j => ∫ x : ℝ, |g j x|
  have hT (j : ℕ) : 0 ≤ T j := integral_nonneg fun _ => abs_nonneg _
  let K := ∑ j ∈ I, (B j+L j+T j)
  have hK : 0 ≤ K := Finset.sum_nonneg fun j _ => by linarith [hB j,hL j,hT j]
  refine ⟨K,hK,fun p C hC hp hCoe => ?_⟩
  have he (x : ℝ) : p.eval x*gaussianPDFReal 0 1 x = ∑ j ∈ I, p.coeff j*g j x := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_iff.2 hp),Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [g]
    ring
  have hJ {j : ℕ} (hj : j ∈ I) : j ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hUB : (∑ j ∈ I, B j) ≤ K := Finset.sum_le_sum fun j _ => by linarith [hL j,hT j]
  have hUL : (∑ j ∈ I, L j) ≤ K := Finset.sum_le_sum fun j _ => by linarith [hB j,hT j]
  have hUT : (∑ j ∈ I, T j) ≤ K := Finset.sum_le_sum fun j _ => by linarith [hB j,hL j]
  refine ⟨?_,?_,?_⟩
  · intro x
    rw [he]
    calc
      _ ≤ ∑ j ∈ I, |p.coeff j*g j x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ I, B j*C := by
        apply Finset.sum_le_sum
        intro j hj
        rw [abs_mul, mul_comm]
        exact mul_le_mul (by simpa [g] using hSup j x) (hCoe j (hJ hj)) (abs_nonneg _) (hB j)
      _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hUB hC
  · intro x y
    rw [he,he,← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j ∈ I, |p.coeff j*g j x-p.coeff j*g j y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ I, (L j*C)*|x-y| := by
        apply Finset.sum_le_sum
        intro j hj
        rw [← mul_sub,abs_mul]
        have hP : |g j x-g j y| ≤ L j*|x-y| := by simpa [g] using hLip j x y
        exact (mul_le_mul (hCoe j (hJ hj)) hP (abs_nonneg _) hC).trans_eq (by ring)
      _ ≤ _ := by
        rw [← Finset.sum_mul,← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hUL hC) (abs_nonneg _)
  · have hDom : Integrable (fun x : ℝ => ∑ j ∈ I, |p.coeff j| * |g j x|) := by
      apply integrable_finsetSum
      intro j _
      exact (by simpa only [Real.norm_eq_abs] using (hInt j).norm.const_mul |p.coeff j|)
    have hJ₀ : Integrable (fun x : ℝ => |p.eval x*gaussianPDFReal 0 1 x|) := by
      simpa only [Real.norm_eq_abs] using (edgeworth_polynomial_stdGaussian_envelope p).1.norm
    calc
      _ ≤ ∫ x : ℝ, ∑ j ∈ I, |p.coeff j| * |g j x| := by
        apply integral_mono hJ₀ hDom
        intro x
        change |p.eval x*gaussianPDFReal 0 1 x| ≤ ∑ j ∈ I, |p.coeff j| * |g j x|
        rw [he]
        simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun j => p.coeff j*g j x) I
      _ = ∑ j ∈ I, |p.coeff j| * T j := by
        rw [integral_finsetSum I (fun j _ => by
          simpa only [Real.norm_eq_abs] using (hInt j).norm.const_mul |p.coeff j|)]
        simp [T,integral_const_mul]
      _ ≤ ∑ j ∈ I, T j*C := by
        apply Finset.sum_le_sum
        intro j hj
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (hCoe j (hJ hj)) (hT j)
      _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hUT hC

end Hansen_PSE.Ch09.SmoothEdgeworth
