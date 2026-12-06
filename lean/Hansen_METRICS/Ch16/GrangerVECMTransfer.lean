import Hansen_METRICS.Ch16.GrangerComplements
import Hansen_METRICS.Ch16.GrangerSeries

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Matrix Filter MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator Topology

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.18. Project onto the coordinates spanned by the columns of a full-rank matrix. -/
def grangerProjection {m r : ℕ} (B : Matrix (Fin m) (Fin r) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  B * grangerDual B

theorem granger_proj_idem {m r : ℕ} (B : Matrix (Fin m) (Fin r) ℝ) (hB : B.rank = r) :
    grangerProjection B * grangerProjection B = grangerProjection B := by
  unfold grangerProjection
  rw [Matrix.mul_assoc B, ← Matrix.mul_assoc (grangerDual B), granger_dual_mul B hB, Matrix.one_mul]

theorem granger_proj_orthogonal {m r q : ℕ} (B : Matrix (Fin m) (Fin r) ℝ)
    (D : Matrix (Fin m) (Fin q) ℝ) (h : Bᵀ * D = 0) :
    grangerProjection B * grangerProjection D = 0 := by
  unfold grangerProjection
  rw [Matrix.mul_assoc B, ← Matrix.mul_assoc (grangerDual B), granger_dual_orthogonal B D h,
    Matrix.zero_mul, Matrix.mul_zero]

theorem granger_read_proj_self {m r : ℕ} (B : Matrix (Fin m) (Fin r) ℝ) (hB : B.rank = r) :
    Bᵀ * grangerProjection B = Bᵀ := by
  rw [grangerProjection, ← Matrix.mul_assoc, grangerDual, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (granger_gram_inv B hB), Matrix.one_mul]

theorem granger_read_proj_other {m r q : ℕ} (B : Matrix (Fin m) (Fin r) ℝ)
    (D : Matrix (Fin m) (Fin q) ℝ) (h : Bᵀ * D = 0) :
    Bᵀ * grangerProjection D = 0 := by
  rw [grangerProjection, ← Matrix.mul_assoc, h, Matrix.zero_mul]

/-- ECON Theorem 16.18. Coefficients of the VECM's stable difference factor. -/
def grangerDifferenceFactor {m : ℕ} (G : ℕ → Matrix (Fin m) (Fin m) ℝ) :
    ℕ → Matrix (Fin m) (Fin m) ℝ :=
  fun n => grangerCurrent 1 n - grangerDelay G n

/-- ECON Theorem 16.18. Coefficients of the original-dimensional rotated filter. -/
def grangerRotatedCoefficients {m : ℕ} (P L : Matrix (Fin m) (Fin m) ℝ)
    (G : ℕ → Matrix (Fin m) (Fin m) ℝ) : ℕ → Matrix (Fin m) (Fin m) ℝ :=
  fun n => grangerDifferenceFactor G n -
    grangerDelay (fun j => grangerDifferenceFactor G j * P) n -
    grangerDelay (grangerCurrent L) n

private theorem norm_sub_summable {V : Type*} [NormedAddCommGroup V]
    {f g : ℕ → V} (hf : Summable (fun n => ‖f n‖)) (hg : Summable (fun n => ‖g n‖)) :
    Summable (fun n => ‖f n - g n‖) :=
  (hf.add hg).of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_sub_le _ _)

private theorem norm_mul_right_summable {m : ℕ} {f : ℕ → Matrix (Fin m) (Fin m) ℝ}
    (hf : Summable (fun n => ‖f n‖)) (a : Matrix (Fin m) (Fin m) ℝ) :
    Summable (fun n => ‖f n * a‖) :=
  (hf.mul_right ‖a‖).of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_mul_le _ _)

private theorem granger_difference_abs {m : ℕ} {G : ℕ → Matrix (Fin m) (Fin m) ℝ}
    (hG : Summable (fun n => ‖G n‖)) :
    Summable (fun n => ‖grangerDifferenceFactor G n‖) :=
  norm_sub_summable (granger_summable_current_norm _) (granger_summable_delay_norm hG)

theorem granger_rotated_abs {m : ℕ} {G : ℕ → Matrix (Fin m) (Fin m) ℝ}
    (hG : Summable (fun n => ‖G n‖)) (P L : Matrix (Fin m) (Fin m) ℝ) :
    Summable (fun n => ‖grangerRotatedCoefficients P L G n‖) :=
  norm_sub_summable
    (norm_sub_summable (granger_difference_abs hG)
      (granger_summable_delay_norm (norm_mul_right_summable (granger_difference_abs hG) P)))
    (granger_summable_delay_norm (granger_summable_current_norm L))

private theorem granger_difference_eval {m : ℕ} {G : ℕ → Matrix (Fin m) (Fin m) ℝ}
    (hG : Summable (fun n => ‖G n‖)) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    grangerEval (grangerDifferenceFactor G) z = 1 -
      ∑' n : ℕ, z ^ (n+1) • (G n).map Complex.ofReal := by
  have hG' := granger_power_summable hG hz
  have hA := granger_power_summable (granger_summable_current_norm
    (1 : Matrix (Fin m) (Fin m) ℝ)) hz
  have hB := granger_power_summable (granger_summable_delay_norm hG) hz
  unfold grangerDifferenceFactor
  rw [granger_eval_sub hA hB, granger_eval_current, granger_eval_delay hG']
  rw [granger_complex_one]
  congr 1
  unfold grangerEval
  rw [← hG'.tsum_const_smul z]
  apply tsum_congr
  intro n
  rw [smul_smul, ← pow_succ']

theorem granger_rotated_eval {m : ℕ} {G : ℕ → Matrix (Fin m) (Fin m) ℝ}
    (hG : Summable (fun n => ‖G n‖)) (P L : Matrix (Fin m) (Fin m) ℝ)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    grangerEval (grangerRotatedCoefficients P L G) z =
      (grangerEval (grangerDifferenceFactor G) z) * (1 - z • P.map Complex.ofReal) -
        z • L.map Complex.ofReal := by
  have hA := granger_difference_abs hG
  have hB := norm_mul_right_summable (granger_difference_abs hG) P
  have hC := granger_summable_current_norm L
  unfold grangerRotatedCoefficients
  rw [granger_eval_sub (granger_power_summable (norm_sub_summable hA
      (granger_summable_delay_norm hB)) hz)
      (granger_power_summable (granger_summable_delay_norm hC) hz),
    granger_eval_sub (granger_power_summable hA hz)
      (granger_power_summable (granger_summable_delay_norm hB) hz),
    granger_eval_delay (granger_power_summable hB hz), granger_eval_delay (granger_power_summable hC hz),
    granger_eval_mul_right (granger_power_summable hA hz), granger_eval_current]
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]

theorem granger_rotated_sum {m : ℕ} {G : ℕ → Matrix (Fin m) (Fin m) ℝ}
    (hG : Summable (fun n => ‖G n‖)) (P Q L : Matrix (Fin m) (Fin m) ℝ)
    (hPQ : P+Q = 1) :
    (∑' n, grangerRotatedCoefficients P L G n) = (1 - ∑' n, G n) * Q - L := by
  apply Matrix.map_injective Complex.ofReal_injective
  change (∑' n, grangerRotatedCoefficients P L G n).map Complex.ofReal =
    (((1 - ∑' n, G n) * Q) - L).map Complex.ofReal
  rw [← granger_eval_one (granger_rotated_abs hG P L).of_norm, granger_rotated_eval hG P L (by simp),
    granger_difference_eval hG (by simp)]
  simp only [one_pow, one_smul]
  have h1 : 1 - P = Q := sub_eq_of_eq_add (by simpa only [add_comm] using hPQ.symm)
  rw [granger_complex_sub, granger_complex_mul, granger_complex_sub, granger_complex_one,
    ← h1, granger_complex_sub, granger_complex_one, ← granger_eval_one hG.of_norm]
  simp only [grangerEval, one_pow, one_smul]

/-- ECON Theorem 16.18. Factoring the original level transfer removes precisely the unit-root
factor attached to the complementary coordinates. -/
theorem granger_rotated_factor {m r : ℕ} (hr : r ≤ m)
    (A B : Matrix (Fin m) (Fin r) ℝ) (Bp : Matrix (Fin m) (Fin (m-r)) ℝ)
    (hB : B.rank = r) (hBp : Bp.rank = m-r) (hOrth : Bᵀ * Bp = 0)
    {G : ℕ → Matrix (Fin m) (Fin m) ℝ} (hG : Summable (fun n => ‖G n‖))
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    grangerEval (grangerRotatedCoefficients (grangerProjection B) (A*Bᵀ) G) z *
        ((grangerProjection B).map Complex.ofReal + (1-z) • (grangerProjection Bp).map Complex.ofReal) =
      vecmLevelPolynomial A B G z := by
  let P := (grangerProjection B).map Complex.ofReal
  let Q := (grangerProjection Bp).map Complex.ofReal
  let L := (A * Bᵀ).map Complex.ofReal
  have hpq : P + Q = 1 := by
    dsimp only [P, Q, grangerProjection]
    rw [← granger_complex_add, granger_complement_resolution hr B Bp hB hBp hOrth, granger_complex_one]
  have hp : P * P = P := by
    dsimp only [P]
    rw [← granger_complex_mul, granger_proj_idem B hB]
  have hPQ : P * Q = 0 := by
    dsimp only [P, Q]
    rw [← granger_complex_mul, granger_proj_orthogonal B Bp hOrth]
    rfl
  have hlP : L * P = L := by
    dsimp only [L, P]
    rw [← granger_complex_mul, Matrix.mul_assoc, granger_read_proj_self B hB]
  have hlQ : L * Q = 0 := by
    dsimp only [L, Q]
    rw [← granger_complex_mul, Matrix.mul_assoc, granger_read_proj_other B Bp hOrth,
      Matrix.mul_zero]
    rfl
  rw [granger_rotated_eval hG _ _ hz, vecmLevelPolynomial, ← granger_difference_eval hG hz]
  let K := grangerEval (grangerDifferenceFactor G) z
  change (K * (1 - z • P) - z • L) * (P+(1-z) • Q) = (1-z) • K - z • L
  have hk : (1 - z • P) * (P+(1-z) • Q) = (1-z) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
    rw [Matrix.sub_mul, Matrix.one_mul, smul_mul_assoc, Matrix.mul_add, Matrix.mul_smul,
      hp, hPQ, smul_zero, add_zero]
    conv_rhs => rw [← hpq]
    module
  have hl : L * (P+(1-z) • Q) = L := by
    rw [Matrix.mul_add, Matrix.mul_smul, hlP, hlQ, smul_zero, add_zero]
  rw [Matrix.sub_mul, Matrix.mul_assoc K, hk, Matrix.mul_smul, Matrix.mul_one, smul_mul_assoc, hl]

theorem granger_rotated_invertible {m r : ℕ} (hr : r ≤ m)
    (A B : Matrix (Fin m) (Fin r) ℝ) (Ap Bp : Matrix (Fin m) (Fin (m-r)) ℝ)
    (hA : A.rank = r) (hB : B.rank = r) (hBp : Bp.rank = m-r)
    (hOrthA : Apᵀ * A = 0) (hOrthB : Bᵀ * Bp = 0)
    {G : ℕ → Matrix (Fin m) (Fin m) ℝ} (hG : Summable (fun n => ‖G n‖))
    (hRoots : vecmRootsSeparated (vecmLevelPolynomial A B G))
    (hC : IsUnit (Apᵀ * (1 - ∑' n, G n) * Bp)) :
    ∀ z : ℂ, ‖z‖ ≤ 1 →
      IsUnit (grangerEval (grangerRotatedCoefficients (grangerProjection B) (A*Bᵀ) G) z).det := by
  obtain ⟨δ, hδ, hRoots⟩ := hRoots
  intro z hz
  by_cases h : z = 1
  · subst z
    rw [granger_eval_one (granger_rotated_abs hG (grangerProjection B) (A*Bᵀ)).of_norm,
      granger_rotated_sum hG _ (grangerProjection Bp) _
        (show grangerProjection B + grangerProjection Bp = 1 from
          granger_complement_resolution hr B Bp hB hBp hOrthB)]
    have hU := granger_rotated_at_one hr A B Ap Bp (1 - ∑' n, G n) hA hB hBp hOrthA hOrthB hC
    change IsUnit (Complex.ofRealHom.mapMatrix ((1 - ∑' n, G n) * grangerProjection Bp - A*Bᵀ)).det
    rw [← RingHom.map_det]
    exact IsUnit.map Complex.ofRealHom ((Matrix.isUnit_iff_isUnit_det _).mp hU)
  · have hA : IsUnit (vecmLevelPolynomial A B G z).det := by
      rw [isUnit_iff_ne_zero]
      intro hZero
      rcases hRoots z hZero with heq | hbound
      · exact h heq
      · linarith
    rw [← granger_rotated_factor hr A B Bp hB hBp hOrthB hG hz, Matrix.det_mul] at hA
    exact isUnit_of_mul_isUnit_left hA

end Hansen_METRICS.Ch16
