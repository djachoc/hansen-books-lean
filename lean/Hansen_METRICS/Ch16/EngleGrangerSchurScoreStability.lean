import Hansen_METRICS.Ch16.EngleGrangerNormalInputs
import Mathlib.Analysis.CStarAlgebra.Matrix

noncomputable section

open Matrix WithLp
open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. The integrated-level score is stable under a
uniform lag-score perturbation and an ℓ¹ predictor perturbation. -/
theorem engleGranger_integrated_score_predictor_transfer {q : ℕ}
    (s t : ℝ) (S T x y : Fin q → ℝ) {d M : ℝ}
    (hD : ∀ j, |S j-T j| ≤ d) (hM : ∀ j, |T j| ≤ M) :
    |(s-∑ j, x j*S j)-(t-∑ j, y j*T j)| ≤
      |s-t|+d*(∑ j, |x j|)+M*(∑ j, |x j-y j|) := by
  have he (j : Fin q) : x j*S j-y j*T j = x j*(S j-T j)+(x j-y j)*T j := by ring
  have hAt (j : Fin q) : |x j*S j-y j*T j| ≤ d*|x j|+M*|x j-y j| := calc
    _ = |x j*(S j-T j)+(x j-y j)*T j| := congrArg abs (he j)
    _ ≤ |x j*(S j-T j)|+|(x j-y j)*T j| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul,abs_mul,mul_comm d,mul_comm M]
      exact add_le_add (mul_le_mul_of_nonneg_left (hD j) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (hM j) (abs_nonneg _))
  rw [show (s-∑ j, x j*S j)-(t-∑ j, y j*T j) =
      (s-t)-(∑ j, (x j*S j-y j*T j)) by rw [Finset.sum_sub_distrib]; ring]
  calc
    _ ≤ |s-t|+|∑ j, (x j*S j-y j*T j)| := abs_sub _ _
    _ ≤ |s-t|+∑ j, |x j*S j-y j*T j| := add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _
    _ ≤ |s-t|+∑ j, (d*|x j|+M*|x j-y j|) := add_le_add_right (Finset.sum_le_sum fun j _ => hAt j) _
    _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,add_assoc]

/-- ECON Theorem 16.20. The level-Gram Schur correction is controlled by
the inverse lag Gram's operator norm and the largest level-lag score. -/
theorem engleGranger_level_schur_projection_bound {q : ℕ}
    (H : Matrix (Fin q) (Fin q) ℝ) (v : Fin q → ℝ) {M : ℝ}
    (hV : ∀ j, |v j| ≤ M) :
    |v ⬝ᵥ (H *ᵥ v)| ≤ ‖H‖*(q:ℝ)*M^2 := by
  let w : EuclideanSpace ℝ (Fin q) := toLp 2 v
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) H
  have hInner : v ⬝ᵥ (H *ᵥ v) = ⟪w,L w⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,Matrix.ofLp_toEuclideanCLM]
    simp only [w,star_trivial]
    exact dotProduct_comm _ _
  have hNorm : ‖w‖^2 ≤ (q:ℝ)*M^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [w,Real.norm_eq_abs]
    calc
      _ ≤ ∑ _j : Fin q, M^2 := Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (abs_nonneg _) (hV j) 2
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  calc
    _ = ‖⟪w,L w⟫‖ := by rw [hInner,Real.norm_eq_abs]
    _ ≤ ‖w‖*‖L w‖ := norm_inner_le_norm _ _
    _ ≤ ‖w‖*(‖L‖*‖w‖) := mul_le_mul_of_nonneg_left (L.le_opNorm w) (norm_nonneg _)
    _ = ‖H‖*‖w‖^2 := by change ‖w‖*(‖H‖*‖w‖) = _; ring
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hNorm (norm_nonneg _)

end Hansen_METRICS.Ch16
