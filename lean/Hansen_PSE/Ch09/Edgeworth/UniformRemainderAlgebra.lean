import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Exp

noncomputable section

open Complex

namespace Hansen_PSE.Ch09.SmoothEdgeworth

private theorem edgeworth_quadratic_term_diff_le (a b : ℂ) :
    ‖a^2/2 - b^2/2‖ ≤ ‖a-b‖ * (‖a‖ + ‖b‖) / 2 := by
  rw [show a^2/2 - b^2/2 = (a-b)*(a+b)/2 by ring, norm_div, norm_mul]
  norm_num
  gcongr
  exact norm_add_le _ _

private theorem edgeworth_norm_log_quadratic_remainder {z : ℂ} (hz : ‖z‖ ≤ 1/2) :
    ‖log (1+z) - (z-z^2/2)‖ ≤ ‖z‖^3 := by
  have h := Complex.norm_log_sub_logTaylor_le 2 (hz.trans_lt (by norm_num))
  have hpol : logTaylor (2+1) z = z-z^2/2 := by
    simp only [Complex.logTaylor_succ, Complex.logTaylor_zero, Pi.add_apply, zero_add]
    ring
  rw [hpol] at h
  refine h.trans ?_
  norm_num
  have hinv : (1 - ‖z‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  calc
    _ ≤ ‖z‖^3 * 2 / 3 := by gcongr
    _ ≤ _ := by linarith [pow_nonneg (norm_nonneg z) 3]

private theorem edgeworth_norm_exp_quadratic_remainder {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖exp z - (1+z+z^2/2)‖ ≤ ‖z‖^3 := by
  have h := Complex.exp_bound (n := 3) hz (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  simpa [mul_comm] using h.trans (mul_le_of_le_one_right (by positivity) (by norm_num))

/-- PSE Theorem 9.11.
The second-order local logarithm bound retains the exact quartic
cumulant adjustment and separates the underlying moment error. -/
theorem edgeworth_log_sub_quartic_uniform_bound
    (a b c r : ℂ) (h : ‖a+b+c+r‖ ≤ 1/2) :
    ‖log (1+(a+b+c+r)) - (a+b+c-a^2/2)‖ ≤
      ‖r‖ + (‖b‖+‖c‖+‖r‖) * (‖a+b+c+r‖ + ‖a‖) / 2 + ‖a+b+c+r‖^3 := by
  let z := a+b+c+r
  have hz : ‖z‖ ≤ 1/2 := h
  have hdiff : ‖z-a‖ ≤ ‖b‖+‖c‖+‖r‖ := by
    rw [show z-a = b+c+r by dsimp [z]; ring]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  change ‖log (1+z) - (a+b+c-a^2/2)‖ ≤ _
  rw [show log (1+z) - (a+b+c-a^2/2) = (r - (z^2/2-a^2/2)) +
    (log (1+z) - (z-z^2/2)) by dsimp [z]; ring]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add_right (by
      apply (edgeworth_quadratic_term_diff_le z a).trans
      gcongr) _))
    (edgeworth_norm_log_quadratic_remainder hz))

/-- PSE Theorem 9.11.
The second correction from exponentiating the local logarithm has a
uniform error bound in terms of the cubic exponential remainder, the
logarithm error, and the cross-products of the correction terms. -/
theorem edgeworth_exp_sub_two_term_uniform_bound
    (a b c r : ℂ) (h : ‖b+c+r‖ ≤ 1) :
    ‖exp (a+(b+c+r)) - exp a * (1+b+c+b^2/2)‖ ≤
      Real.exp a.re * (‖r‖ + (‖c‖+‖r‖) * (‖b+c+r‖ + ‖b‖) / 2 + ‖b+c+r‖^3) := by
  let z := b+c+r
  have hz : ‖z‖ ≤ 1 := h
  have hdiff : ‖z-b‖ ≤ ‖c‖+‖r‖ := by
    rw [show z-b = c+r by dsimp [z]; ring]
    exact norm_add_le _ _
  change ‖exp (a+z) - exp a * (1+b+c+b^2/2)‖ ≤ _
  rw [exp_add, ← mul_sub, norm_mul, norm_exp]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  rw [show exp z - (1+b+c+b^2/2) = (r + (z^2/2-b^2/2)) +
    (exp z - (1+z+z^2/2)) by dsimp [z]; ring]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add_right (by
      apply (edgeworth_quadratic_term_diff_le z b).trans
      gcongr) _))
    (edgeworth_norm_exp_quadratic_remainder hz))

/-- PSE Theorem 9.11.
An explicit fourth-order expansion of one characteristic function gives
an unsubtracted two-term bound for its sample-size power. The Gaussian
factor stays outside the error bound for integration over frequency. -/
theorem edgeworth_characteristic_power_uniform_complex_residual
    (n : ℕ) (a b c r : ℂ)
    (hsmall : ‖a+b+c+r‖ ≤ 1/2)
    (hwindow : ‖(n : ℂ)*b‖ + ‖(n : ℂ)*(c-a^2/2)‖ +
      (n : ℝ) * (‖r‖ + (‖b‖+‖c‖+‖r‖)*(‖a+b+c+r‖+‖a‖)/2 + ‖a+b+c+r‖^3) ≤ 1) :
    let A := (n : ℂ)*a
    let B := (n : ℂ)*b
    let C := (n : ℂ)*(c-a^2/2)
    let E := (n : ℝ) * (‖r‖ + (‖b‖+‖c‖+‖r‖)*(‖a+b+c+r‖+‖a‖)/2 + ‖a+b+c+r‖^3)
    ‖(1+(a+b+c+r))^n - exp A * (1+B+C+B^2/2)‖ ≤
      Real.exp A.re * (E + (‖C‖+E)*(2*‖B‖+‖C‖+E)/2 + (‖B‖+‖C‖+E)^3) := by
  intro A B C E
  let z := a+b+c+r
  let w := (n : ℂ)*log (1+z) - (A+B+C)
  have hEq : w = (n : ℂ)*(log (1+z)-(a+b+c-a^2/2)) := by
    dsimp [w,A,B,C]
    ring
  have hw : ‖w‖ ≤ E := by
    rw [hEq, norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (edgeworth_log_sub_quartic_uniform_bound a b c r hsmall)
      (Nat.cast_nonneg _)
  have hZne : 1+z ≠ 0 := by
    intro hZ
    have hz : z = -1 := by linear_combination hZ
    have h : ‖z‖ ≤ 1/2 := hsmall
    rw [hz, norm_neg, norm_one] at h
    norm_num at h
  have hExp : (1+z)^n = exp (A+(B+C+w)) := by
    rw [show A+(B+C+w) = (n : ℂ)*log (1+z) by dsimp [w]; ring, exp_nat_mul, exp_log hZne]
  have hW : ‖B+C+w‖ ≤ ‖B‖+‖C‖+E := by
    exact (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) hw))
  change ‖(1+z)^n - exp A * (1+B+C+B^2/2)‖ ≤ _
  rw [hExp]
  refine (edgeworth_exp_sub_two_term_uniform_bound A B C w (hW.trans hwindow)).trans ?_
  have hTerm : ‖B+C+w‖ + ‖B‖ ≤ 2*‖B‖+‖C‖+E := by linarith [hW]
  gcongr


end Hansen_PSE.Ch09.SmoothEdgeworth
