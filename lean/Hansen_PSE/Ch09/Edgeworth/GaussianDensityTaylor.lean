import Hansen_PSE.Ch09.Edgeworth.GaussianPolynomialBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section

open Set Polynomial ProbabilityTheory

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. The scalar Gaussian density has a globally bounded quadratic
Taylor remainder. -/
theorem edgeworth_std_gaussian_density_taylor :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x z : ℝ,
      |gaussianPDFReal 0 1 z-gaussianPDFReal 0 1 x-
        (-x*gaussianPDFReal 0 1 x)*(z-x)| ≤ K*(z-x)^2 := by
  let f := gaussianPDFReal 0 1
  let D := fun x : ℝ => -x*f x
  obtain ⟨K,hK,hLip⟩ := edgeworth_gaussian_polynomial_global_lipschitz (-Polynomial.X)
  have hDer (x : ℝ) : HasDerivAt f (D x) x := by
    simpa [f,D] using edgeworth_gaussian_polynomial_hasDerivAt (1 : Polynomial ℝ) x
  have hF : Differentiable ℝ f := fun x => (hDer x).differentiableAt
  have hD (x z : ℝ) : |D x-D z| ≤ K*|x-z| := by simpa [D,f] using hLip x z
  refine ⟨K,hK,fun x z => ?_⟩
  have hM (a b : ℝ) (hab : a < b) :
      ∃ c ∈ Ioo a b, f b-f a = D c*(b-a) := by
    obtain ⟨c,hc,h⟩ := exists_deriv_eq_slope f hab hF.continuous.continuousOn hF.differentiableOn
    rw [(hDer c).deriv] at h
    exact ⟨c,hc,((eq_div_iff (sub_ne_zero.2 hab.ne')).1 h).symm⟩
  rcases lt_trichotomy x z with hxz | hxz | hzx
  · obtain ⟨c,hc,hcEq⟩ := hM x z hxz
    have hcx : |c-x| ≤ |z-x| := by
      rw [abs_of_pos (sub_pos.2 hc.1),abs_of_pos (sub_pos.2 hxz)]
      linarith [hc.2]
    change |f z-f x-D x*(z-x)| ≤ K*(z-x)^2
    rw [hcEq,← sub_mul,abs_mul,← sq_abs (z-x)]
    have h := (hD c x).trans (mul_le_mul_of_nonneg_left hcx hK)
    exact (mul_le_mul_of_nonneg_right h (abs_nonneg (z-x))).trans_eq (by ring)
  · subst z
    simp
  · obtain ⟨c,hc,hcEq⟩ := hM z x hzx
    have hcx : |c-x| ≤ |z-x| := by
      rw [abs_of_neg (sub_neg.2 hc.2),abs_of_neg (sub_neg.2 hzx)]
      linarith [hc.1]
    have hxEq : f z-f x = D c*(z-x) := by linarith
    change |f z-f x-D x*(z-x)| ≤ K*(z-x)^2
    rw [hxEq,← sub_mul,abs_mul,← sq_abs (z-x)]
    have h := (hD c x).trans (mul_le_mul_of_nonneg_left hcx hK)
    exact (mul_le_mul_of_nonneg_right h (abs_nonneg (z-x))).trans_eq (by ring)

end Hansen_PSE.Ch09.SmoothEdgeworth
