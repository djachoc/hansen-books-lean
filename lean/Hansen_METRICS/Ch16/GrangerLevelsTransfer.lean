import Hansen_METRICS.Ch16.GrangerSeries

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Matrix Filter Finset
open scoped Matrix Matrix.Norms.L2Operator Topology

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.17. Evaluating a sum of summable series adds the evaluations. -/
theorem granger_eval_add {m : ℕ} {F G : ℕ → Matrix (Fin m) (Fin m) ℝ} {z : ℂ}
    (hF : Summable (fun n => z^n • (F n).map Complex.ofReal))
    (hG : Summable (fun n => z^n • (G n).map Complex.ofReal)) :
    grangerEval (fun n => F n+G n) z = grangerEval F z + grangerEval G z := by
  unfold grangerEval
  simp_rw [granger_complex_add, smul_add]
  exact hF.tsum_add hG

/-- ECON Theorem 16.17. A fixed left matrix factor commutes with evaluation. -/
theorem granger_eval_mul_left {m : ℕ} {F : ℕ → Matrix (Fin m) (Fin m) ℝ} {z : ℂ}
    (hF : Summable (fun n => z^n • (F n).map Complex.ofReal))
    (M : Matrix (Fin m) (Fin m) ℝ) :
    grangerEval (fun n => M * F n) z = M.map Complex.ofReal * grangerEval F z := by
  unfold grangerEval
  simp_rw [granger_complex_mul, ← Matrix.mul_smul]
  exact hF.tsum_mul_left _

/-- ECON Theorem 16.17. The single contemporaneous coefficient is summable. -/
theorem granger_eval_current_summable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (z : ℂ) :
    Summable (fun n => z ^ n • (grangerCurrent M n).map Complex.ofReal) := by
  refine (granger_sum_current (M.map Complex.ofReal)).summable.congr fun n => ?_
  by_cases h : n = 0
  · subst n
    simp [grangerCurrent]
  · simp [grangerCurrent, h]

/-- ECON Theorem 16.17. A one-period delay preserves absolute convergence
of the evaluation series. -/
theorem granger_eval_delay_summable {m : ℕ} {F : ℕ → Matrix (Fin m) (Fin m) ℝ} {z : ℂ}
    (hF : Summable (fun n => z^n • (F n).map Complex.ofReal)) :
    Summable (fun n => z^n • (grangerDelay F n).map Complex.ofReal) := by
  refine (granger_sum_delay (hF.hasSum.const_smul z)).summable.congr fun n => ?_
  cases n <;> simp [grangerDelay, pow_succ', smul_smul]

/-- ECON Theorem 16.17. The rotated coefficient at lag zero is the identity. -/
theorem granger_rotated_theta_zero {m : ℕ} (theta : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (hθ : Summable theta) (h₀ : theta 0 = 1)
    (J Q : Matrix (Fin m) (Fin m) ℝ) (hPQ : J+Q = 1) (hP : J * (∑' j, theta j) = 0) :
    J * beveridgeNelsonCoefficient theta 0 + Q * theta 0 = 1 := by
  have h := (beveridgeNelson_coefficient_identity hθ).1
  have hb : beveridgeNelsonCoefficient theta 0 = 1 - ∑' j, theta j := by
    rw [h₀] at h
    rw [h]
    abel
  rw [hb, Matrix.mul_sub, Matrix.mul_one, hP, sub_zero, h₀, Matrix.mul_one, hPQ]

/-- ECON Theorem 16.17. Evaluating the Beveridge-Nelson factorization gives
the permanent transfer plus the first difference of the transitory transfer. -/
theorem granger_eval_beveridge {m : ℕ} (theta : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (hTheta : Summable theta) {z : ℂ}
    (hBN : Summable (fun n => z^n • (beveridgeNelsonCoefficient theta n).map Complex.ofReal)) :
    grangerEval theta z =
      (∑' n, theta n).map Complex.ofReal + (1-z) • grangerEval (beveridgeNelsonCoefficient theta) z := by
  let T := ∑' n, theta n
  let B := beveridgeNelsonCoefficient theta
  have h := beveridgeNelson_coefficient_identity hTheta
  have hF : theta = fun n => grangerCurrent T n + B n - grangerDelay B n := by
    funext n
    cases n with
    | zero => simpa [T, B, grangerCurrent, grangerDelay] using h.1
    | succ n => simpa [T, B, grangerCurrent, grangerDelay] using h.2 n
  change grangerEval theta z =
    T.map Complex.ofReal + (1-z) • grangerEval B z
  rw [hF]
  have hs0 := granger_eval_current_summable T z
  have hs1 : Summable (fun n => z^n • (grangerCurrent T n + B n).map Complex.ofReal) := by
    simpa only [granger_complex_add, smul_add] using hs0.add hBN
  rw [granger_eval_sub hs1 (granger_eval_delay_summable hBN), granger_eval_add hs0 hBN,
    granger_eval_current, granger_eval_delay hBN, sub_smul, one_smul, ← add_sub_assoc]

set_option maxHeartbeats 1200000 in
/-- ECON Theorem 16.17. The complementary projections separate the common
trend's difference factor from the rotated stationary transfer. -/
theorem granger_levels_rotation_factor {m : ℕ} (theta : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (hTheta : Summable theta)
    (J Q : Matrix (Fin m) (Fin m) ℝ) (hPQ : J+Q=1)
    (hJ : J*J=J) (hQ : Q*Q=Q) (hJQ : J*Q=0) (hQJ : Q*J=0) (hP : J * (∑' j, theta j)=0)
    {z : ℂ}
    (hT : Summable (fun n => z^n • (theta n).map Complex.ofReal))
    (hB : Summable (fun n => z^n • (beveridgeNelsonCoefficient theta n).map Complex.ofReal)) :
    ((1-z) • J.map Complex.ofReal + Q.map Complex.ofReal) *
      grangerEval (fun n => J * beveridgeNelsonCoefficient theta n + Q * theta n) z =
      grangerEval theta z := by
  let j := J.map Complex.ofReal
  let q := Q.map Complex.ofReal
  let G := grangerEval (beveridgeNelsonCoefficient theta) z
  let E := grangerEval theta z
  have hj : j*j=j := by dsimp only [j]; rw [← granger_complex_mul,hJ]
  have hq : q*q=q := by dsimp only [q]; rw [← granger_complex_mul,hQ]
  have hjq : j*q=0 := by dsimp only [j,q]; rw [← granger_complex_mul,hJQ]; rfl
  have hqj : q*j=0 := by dsimp only [j,q]; rw [← granger_complex_mul,hQJ]; rfl
  have hpq : j+q=1 := by dsimp only [j,q]; rw [← granger_complex_add,hPQ,granger_complex_one]
  have he : j*E=(1-z) • (j*G) := by
    dsimp only [E,G,j]
    rw [granger_eval_beveridge theta hTheta hB, Matrix.mul_add, Matrix.mul_smul,
      ← granger_complex_mul, hP]
    simp
  have hJB : Summable (fun n => z^n • (J * beveridgeNelsonCoefficient theta n).map Complex.ofReal) := by
    simpa only [granger_complex_mul, ← Matrix.mul_smul] using hB.mul_left j
  have hQT : Summable (fun n => z^n • (Q * theta n).map Complex.ofReal) := by
    simpa only [granger_complex_mul, ← Matrix.mul_smul] using hT.mul_left q
  rw [granger_eval_add hJB hQT, granger_eval_mul_left hB, granger_eval_mul_left hT]
  change ((1-z) • j + q) * (j*G + q*E) = E
  rw [Matrix.add_mul, smul_mul_assoc]
  simp only [Matrix.mul_add, ← Matrix.mul_assoc, hj, hjq, hqj, hq, Matrix.zero_mul, add_zero,
    zero_add, ← he, ← Matrix.add_mul, hpq, Matrix.one_mul]

/-- ECON Theorem 16.17. Scaling one complementary projection by a nonzero
factor preserves invertibility of their sum. -/
theorem granger_projection_unit {m : ℕ} (J Q : Matrix (Fin m) (Fin m) ℂ)
    (hPQ : J+Q=1) (hJ : J*J=J) (hQ : Q*Q=Q) (hJQ : J*Q=0) (hQJ : Q*J=0)
    {s : ℂ} (hs : s ≠ 0) : IsUnit (J+s • Q) := by
  rw [isUnit_iff_exists_inv]
  refine ⟨J+s⁻¹ • Q, ?_⟩
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, smul_mul_assoc, smul_smul, hJ,
    hQ, hJQ, hQJ, smul_zero, add_zero, zero_add, inv_mul_cancel₀ hs, one_smul, hPQ]

end Hansen_METRICS.Ch16
