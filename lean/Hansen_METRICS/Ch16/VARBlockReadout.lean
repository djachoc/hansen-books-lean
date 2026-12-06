import Hansen_METRICS.Ch16.VARUnitRootNormalEquation
import Hansen_METRICS.Ch16.VARInnovationLinear
import Hansen_METRICS.Ch16.VARLagGram
import Hansen_METRICS.Ch16.BrownianAffineRank
import Hansen_METRICS.Ch16.PathGramRank

noncomputable section

open Filter Function Set MeasureTheory ProbabilityTheory Matrix
open scoped Topology ENNReal Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.16. Assemble the normalized level and lag Gram blocks. -/
def vectorVARJoinGram {m p : ℕ}
    (G : Matrix (Fin m) (Fin m) ℝ) (M : Matrix (Fin m) (Fin p × Fin m) ℝ)
    (Q : Matrix (Fin p × Fin m) (Fin p × Fin m) ℝ) :
    Matrix (Fin (p+1) × Fin m) (Fin (p+1) × Fin m) ℝ :=
  fun i j => Fin.cases
    (Fin.cases (G i.2 j.2) (fun t => M i.2 (t,j.2)) j.1)
    (fun s => Fin.cases (M j.2 (s,i.2)) (fun t => Q (s,i.2) (t,j.2)) j.1) i.1

/-- ECON Theorem 16.16. Assemble the normalized level and short-run scores. -/
def vectorVARJoinScore {m p : ℕ}
    (L : Matrix (Fin m) (Fin m) ℝ) (R : EuclideanSpace ℝ (VectorVARShortIndex m p)) :
    Matrix (Fin (p+1) × Fin m) (Fin m) ℝ :=
  fun i a => Fin.cases (L i.2 a) (fun j => R.ofLp (a,(j,i.2))) i.1

private theorem vectorVAR_blockDiag_mul {m p : ℕ}
    (G G' : Matrix (Fin m) (Fin m) ℝ) (Q Q' : Matrix (Fin p × Fin m) (Fin p × Fin m) ℝ) :
    vectorVARJoinGram G 0 Q * vectorVARJoinGram G' 0 Q' =
      vectorVARJoinGram (G*G') 0 (Q*Q') := by
  ext ⟨i,a⟩ ⟨j,b⟩
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.mul_apply,vectorVARJoinGram,Fintype.sum_prod_type,Fin.sum_univ_succ]

private theorem vectorVAR_blockDiag_one (m p : ℕ) :
    vectorVARJoinGram (1 : Matrix (Fin m) (Fin m) ℝ) (0 : Matrix (Fin m) (Fin p × Fin m) ℝ) 1 = 1 := by
  have h (j : Fin p) : (0 : Fin (p+1)) ≠ j.succ := by
    intro eq
    have hz := congrArg Fin.val eq
    simp at hz
  ext ⟨i,a⟩ ⟨j,b⟩
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [vectorVARJoinGram,Matrix.one_apply,Prod.ext_iff,h]

private theorem vectorVAR_blockDiag_left_inverse {m p : ℕ}
    {G : Matrix (Fin m) (Fin m) ℝ} {Q : Matrix (Fin p × Fin m) (Fin p × Fin m) ℝ}
    (hG : IsUnit G) (hQ : IsUnit Q) :
    vectorVARJoinGram G⁻¹ 0 Q⁻¹ * vectorVARJoinGram G 0 Q = 1 := by
  rw [vectorVAR_blockDiag_mul,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hG),
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hQ),vectorVAR_blockDiag_one]

/-- ECON Theorem 16.16. Both invertible diagonal blocks give an invertible limit Gram. -/
theorem vectorVAR_blockDiag_isUnit {m p : ℕ}
    {G : Matrix (Fin m) (Fin m) ℝ} {Q : Matrix (Fin p × Fin m) (Fin p × Fin m) ℝ}
    (hG : IsUnit G) (hQ : IsUnit Q) :
    IsUnit (vectorVARJoinGram G 0 Q) := by
  exact isUnit_of_mul_isUnit_right (vectorVAR_blockDiag_left_inverse hG hQ ▸ isUnit_one)

/-- ECON Theorem 16.16. The short-run Gram for all VAR equations in stacked order. -/
def vectorVARStackedGram {m p : ℕ} (Q : Matrix (Fin p × Fin m) (Fin p × Fin m) ℝ) :
    Matrix (VectorVARShortIndex m p) (VectorVARShortIndex m p) ℝ :=
  fun i j => if i.1 = j.1 then Q i.2 j.2 else 0

private theorem vectorVAR_stackedGram_mul {m p : ℕ}
    (Q Q' : Matrix (Fin p × Fin m) (Fin p × Fin m) ℝ) :
    vectorVARStackedGram (m := m) Q * vectorVARStackedGram Q' = vectorVARStackedGram (Q*Q') := by
  ext i j
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [vectorVARStackedGram,ite_mul,zero_mul,Finset.sum_ite_irrel,Finset.sum_const_zero]
  by_cases h : i.1 = j.1
  · simp [h,Matrix.mul_apply]
  · simp [h]

private theorem vectorVAR_stackedGram_one (m p : ℕ) :
    vectorVARStackedGram (m := m) (1 : Matrix (Fin p × Fin m) (Fin p × Fin m) ℝ) = 1 := by
  ext i j
  by_cases h : i.1 = j.1 <;> simp [vectorVARStackedGram,Matrix.one_apply,Prod.ext_iff,h]

/-- ECON Theorem 16.16. Inverse stacked short-run Gram. -/
theorem vectorVAR_stackedGram_inv {m p : ℕ}
    {Q : Matrix (Fin p × Fin m) (Fin p × Fin m) ℝ} (hQ : IsUnit Q) :
    (vectorVARStackedGram (m := m) Q)⁻¹ = vectorVARStackedGram Q⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [vectorVAR_stackedGram_mul,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hQ),
    vectorVAR_stackedGram_one]

/-- ECON Theorem 16.16. The short-run estimate obtained from the raw lag score. -/
def vectorVARLagEstimate {m p : ℕ} (Q : Matrix (Fin p × Fin m) (Fin p × Fin m) ℝ)
    (R : EuclideanSpace ℝ (VectorVARShortIndex m p)) : EuclideanSpace ℝ (VectorVARShortIndex m p) :=
  WithLp.toLp 2 ((vectorVARStackedGram Q)⁻¹ *ᵥ R.ofLp)

/-- ECON Theorem 16.16. The short-run Gaussian covariance is transformed
by the inverse stacked Gram on both sides. -/
theorem vectorVAR_lag_estimate_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m p : ℕ} {Y e : VectorSeries Ω m} (hQ : (vectorVARLagGram P p Y).PosDef)
    (hV : (vectorVARLagScoreCovariance P p Y e).PosSemidef) :
    (multivariateGaussian 0 (vectorVARLagScoreCovariance P p Y e)).map
      (vectorVARLagEstimate (vectorVARLagGram P p Y)) =
        multivariateGaussian 0 (vectorShortRunCovariance P p Y e) := by
  let Q := vectorVARLagGram P p Y
  let B := vectorVARStackedGram (m := m) Q
  change (multivariateGaussian 0 (vectorVARLagScoreCovariance P p Y e)).map
    (Matrix.toEuclideanLin B⁻¹).toContinuousLinearMap = _
  rw [multivariateGaussian_zero_map_matrix hV]
  congr 1
  have hH : Bᵀ = B := by
    have he : Qᵀ = Q := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hQ.isHermitian
    ext i j
    change (if j.1 = i.1 then Q j.2 i.2 else 0) = (if i.1 = j.1 then Q i.2 j.2 else 0)
    by_cases hh : j.1 = i.1
    · rw [ite_eq_left hh,ite_eq_left hh.symm]
      exact congrFun (congrFun he i.2) j.2
    · rw [ite_eq_right hh,ite_eq_right (Ne.symm hh)]
  rw [Matrix.transpose_nonsing_inv,hH]
  have hVeq : vectorVARLagScoreCovariance P p Y e =
      (fun i j : VectorVARShortIndex m p => ∫ ω, (e 0 ω).ofLp i.1 *
        vectorDifferenceLag Y 0 ω i.2 * ((e 0 ω).ofLp j.1 * vectorDifferenceLag Y 0 ω j.2) ∂P) := by
    ext i j
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun _ => by ring
  rw [hVeq]
  rfl

/-- ECON Theorem 16.16. Solving the block diagonal normal equations gives
the transposed level score times the inverse level Gram and the inverse-Gram lag score. -/
theorem vectorVAR_solve_blockDiag {m p : ℕ}
    {G : Matrix (Fin m) (Fin m) ℝ} {Q : Matrix (Fin p × Fin m) (Fin p × Fin m) ℝ}
    (hG : IsUnit G) (hQ : IsUnit Q) (L : Matrix (Fin m) (Fin m) ℝ)
    (R : EuclideanSpace ℝ (VectorVARShortIndex m p)) :
    vectorVARReadNormalInputs (vectorVARJoinGram G 0 Q,vectorVARJoinScore L R) =
      ((G⁻¹*L)ᵀ, vectorVARLagEstimate Q R) := by
  have hInv := Matrix.inv_eq_left_inv (vectorVAR_blockDiag_left_inverse hG hQ)
  refine Prod.ext ?_ ?_
  · funext i j
    change ((vectorVARJoinGram G 0 Q)⁻¹ * vectorVARJoinScore L R) (0,j) i = _
    rw [hInv,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_succ]
    simp [vectorVARJoinGram,vectorVARJoinScore,Matrix.mul_apply]
  · apply PiLp.ext
    intro i
    change ((vectorVARJoinGram G 0 Q)⁻¹ * vectorVARJoinScore L R) (i.2.1.succ,i.2.2) i.1 = _
    rw [hInv,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_succ]
    simp only [vectorVARJoinGram,vectorVARJoinScore,Fin.cases_succ,Fin.cases_zero,Matrix.zero_apply,
      zero_mul,Finset.sum_const_zero,zero_add,vectorVARLagEstimate,WithLp.ofLp_toLp]
    rw [vectorVAR_stackedGram_inv hQ,Matrix.mulVec,dotProduct,Fintype.sum_prod_type]
    simp [vectorVARStackedGram,Fintype.sum_prod_type]

/-- ECON Theorem 16.16. The unmodified Gram of standard Brownian levels
is positive definite almost surely. -/
theorem vectorVAR_brownian_gram_posDef_ae {m : ℕ} {ν : Measure (UnitPath m)}
    (hB : IsVectorBrownianPathLaw 1 ν) :
    ∀ᵐ w ∂ν, (unitPathCrossMoment w w).PosDef := by
  filter_upwards [hB.continuous_paths,
    brownian_ae_no_nonzero_affine_combination hB (Matrix.PosDef.one : (1 : Matrix (Fin m) (Fin m) ℝ).PosDef)]
    with w hw hN
  exact unitPathCrossMoment_posDef_of_no_linear_combination hw
    (fun c hc => hN c ⟨0,0,fun t => by simpa using hc t⟩)

end Hansen_METRICS.Ch16
