import Hansen_METRICS.Ch12.WeakIVLimitAlgebra
import Hansen_METRICS.Ch12.WeakIVTwoSLS

noncomputable section

open Filter MeasureTheory Matrix ProbabilityTheory
open scoped Matrix Topology Matrix.Norms.Frobenius

namespace Hansen_METRICS.Ch12

private theorem endogMat_first {n k : ℕ} (y : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin k) ℝ) (i : Fin n) :
    endogMat y X i (Fin.castAdd k (0 : Fin 1)) = y i := rfl

private theorem endogMat_last {n k : ℕ} (y : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin k) ℝ) (i : Fin n) (j : Fin k) :
    endogMat y X i (Fin.natAdd 1 j) = X i j := by
  have hj : ¬ (Fin.natAdd 1 j).val < 1 := by simp
  simp only [endogMat, stackCols, Matrix.of_apply, hj, dite_false]
  congr 1
  apply Fin.ext
  simp

/-- ECON Theorem 12.19. The normal equation extracted from the joint
moment matrix of the outcome and the regressors. -/
def ivCoefficientFromMoments {k : ℕ} (D : Matrix (Fin (1+k)) (Fin (1+k)) ℝ) : Fin k → ℝ :=
  (D.submatrix (Fin.natAdd 1) (Fin.natAdd 1))⁻¹ *ᵥ
    (fun i => D (Fin.natAdd 1 i) (Fin.castAdd k (0 : Fin 1)))

/-- ECON Theorem 12.19. A common nonzero normalization of the two normal-equation moments cancels. -/
theorem ivCoefficientFromMoments_smul {k : ℕ}
    (D : Matrix (Fin (1+k)) (Fin (1+k)) ℝ) {c : ℝ} (hc : c ≠ 0) :
    ivCoefficientFromMoments (c • D) = ivCoefficientFromMoments D := by
  unfold ivCoefficientFromMoments
  change (c • D.submatrix (Fin.natAdd 1) (Fin.natAdd 1))⁻¹ *ᵥ
    (c • fun i => D (Fin.natAdd 1 i) (Fin.castAdd k (0 : Fin 1))) = _
  rw [Ch07.matrix_smul_inv hc, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul,
    inv_mul_cancel₀ hc, one_smul]

private theorem ivCoefficientFromMoments_gram {n k : ℕ}
    (y : Fin n → ℝ) (X : Matrix (Fin n) (Fin k) ℝ) (W : Matrix (Fin n) (Fin n) ℝ) :
    ivCoefficientFromMoments ((endogMat y X)ᵀ * W * endogMat y X) =
      (Xᵀ * W * X)⁻¹ *ᵥ ((Xᵀ * W) *ᵥ y) := by
  have hReg : ((endogMat y X)ᵀ * W * endogMat y X).submatrix (Fin.natAdd 1) (Fin.natAdd 1) =
      Xᵀ * W * X := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, endogMat_last]
  have hCross : (fun i : Fin k => ((endogMat y X)ᵀ * W * endogMat y X)
      (Fin.natAdd 1 i) (Fin.castAdd k (0 : Fin 1))) = (Xᵀ * W) *ᵥ y := by
    funext i
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      endogMat_first, endogMat_last]
  unfold ivCoefficientFromMoments
  rw [hReg, hCross]

/-- ECON Theorem 12.19. Sample 2SLS with the joint projected moments in any common nonzero scale. -/
theorem twoSLSMat_eq_joint_projection {n k ℓ : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (Z : Matrix (Fin n) (Fin ℓ) ℝ) (y : Fin n → ℝ) {c : ℝ} (hc : c ≠ 0) :
    twoSLSMat X Z y =
      ivCoefficientFromMoments (c • ((endogMat y X)ᵀ * projMat Z * endogMat y X)) := by
  rw [ivCoefficientFromMoments_smul _ hc, ivCoefficientFromMoments_gram]
  simp only [twoSLSMat, projMat, Matrix.mul_assoc]

/-- ECON Theorem 12.19. Sample k-class uses the projected joint moment
minus the shifted eigenvalue times the residual joint moment. -/
theorem kClassMat_eq_joint_moments {n k ℓ : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (Z : Matrix (Fin n) (Fin ℓ) ℝ) (y : Fin n → ℝ) (μ : ℝ) {c : ℝ} (hc : c ≠ 0) :
    kClassMat (1 + μ) X Z y =
      ivCoefficientFromMoments
        (c • ((endogMat y X)ᵀ * projMat Z * endogMat y X) -
          μ • (c • ((endogMat y X)ᵀ * annihMat Z * endogMat y X))) := by
  have h : (1 : Matrix (Fin n) (Fin n) ℝ) - (1 + μ) • annihMat Z =
      projMat Z - μ • annihMat Z := by
    simp only [add_smul, one_smul, annihMat]
    abel
  rw [smul_comm μ c _, ← smul_sub, ivCoefficientFromMoments_smul _ hc]
  rw [show (endogMat y X)ᵀ * projMat Z * endogMat y X -
      μ • ((endogMat y X)ᵀ * annihMat Z * endogMat y X) =
      (endogMat y X)ᵀ * (projMat Z - μ • annihMat Z) * endogMat y X from by
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.sub_mul, Matrix.smul_mul]]
  rw [ivCoefficientFromMoments_gram, ← h]
  rfl

private theorem projMat_stack_zero_cols {n ℓ : ℕ} (Z : Matrix (Fin n) (Fin ℓ) ℝ) :
    projMat (stackCols (0 : Matrix (Fin n) (Fin 0) ℝ) Z) = projMat Z := by
  let e : Fin (0+ℓ) ≃ Fin ℓ := finCongr (Nat.zero_add ℓ)
  let f : Fin n ≃ Fin n := Equiv.refl _
  have hStack : stackCols (0 : Matrix (Fin n) (Fin 0) ℝ) Z = Z.submatrix f e := by
    ext i j
    simp only [stackCols, Matrix.of_apply, Nat.not_lt_zero, dite_false, Matrix.submatrix_apply]
    rfl
  unfold projMat
  rw [hStack, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv _ _ _ f,
    Matrix.inv_submatrix_equiv, Matrix.submatrix_mul_equiv _ _ _ e,
    Matrix.submatrix_mul_equiv _ _ _ e]
  rfl

/-- ECON Theorem 12.19. Without included exogenous columns, the shifted
LIML eigenvalue uses the ordinary projected and residualized joint moments. -/
theorem limlMuMat_eq_joint_moments {n k ℓ : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (Z : Matrix (Fin n) (Fin ℓ) ℝ) (y : Fin n → ℝ) {c : ℝ} (hc : 0 < c) :
    limlMuMat y (0 : Matrix (Fin n) (Fin 0) ℝ) X Z =
      positiveIVRayleigh (c • ((endogMat y X)ᵀ * projMat Z * endogMat y X))
        (c • ((endogMat y X)ᵀ * annihMat Z * endogMat y X)) := by
  have h₀ : annihMat (0 : Matrix (Fin n) (Fin 0) ℝ) = 1 := by
    simp [annihMat, projMat]
  have hZ : annihMat (stackCols (0 : Matrix (Fin n) (Fin 0) ℝ) Z) = annihMat Z := by
    simp only [annihMat, projMat_stack_zero_cols]
  rw [positiveIVRayleigh_smul _ _ hc]
  unfold limlMuMat
  dsimp only
  rw [hZ, h₀, Matrix.one_mul]
  rfl

/-- ECON Theorem 12.19. The sample coefficient readout is continuous at matrices
with nonsingular trailing Gram block. -/
theorem continuousAt_ivCoefficientFromMoments {k : ℕ}
    {D : Matrix (Fin (1+k)) (Fin (1+k)) ℝ}
    (hD : IsUnit (D.submatrix (Fin.natAdd 1 : Fin k → _) (Fin.natAdd 1 : Fin k → _))) :
    ContinuousAt ivCoefficientFromMoments D := by
  let trailing (D : Matrix (Fin (1+k)) (Fin (1+k)) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
    D.submatrix (Fin.natAdd 1) (Fin.natAdd 1)
  have hSub : Continuous trailing := continuous_id.matrix_submatrix _ _
  have hCol : Continuous (fun D : Matrix (Fin (1+k)) (Fin (1+k)) ℝ =>
      fun i : Fin k => D (Fin.natAdd 1 i) (Fin.castAdd k (0 : Fin 1))) :=
    continuous_pi fun _ => continuous_id.matrix_elem _ _
  have hInv : ContinuousAt (fun M : Matrix (Fin k) (Fin k) ℝ => M⁻¹) (trailing D) :=
    continuousAt_nonsingInv _ hD
  have hEval : Continuous (fun p : Matrix (Fin k) (Fin k) ℝ × (Fin k → ℝ) => p.1 *ᵥ p.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  exact hEval.continuousAt.comp ((hInv.comp hSub.continuousAt).prodMk hCol.continuousAt)

/-- ECON Theorem 12.18. The coefficient readout is measurable on the
entire space of joint moments. -/
theorem measurable_ivCoefficientFromMoments {k : ℕ} :
    Measurable (ivCoefficientFromMoments (k := k)) := by
  have hSub : Continuous (fun D : Matrix (Fin (1+k)) (Fin (1+k)) ℝ =>
      D.submatrix (Fin.natAdd 1 : Fin k → _) (Fin.natAdd 1 : Fin k → _)) :=
    continuous_id.matrix_submatrix _ _
  have hCol : Continuous (fun D : Matrix (Fin (1+k)) (Fin (1+k)) ℝ =>
      fun i : Fin k => D (Fin.natAdd 1 i) (Fin.castAdd k (0 : Fin 1))) :=
    continuous_pi fun i => continuous_id.matrix_elem (Fin.natAdd 1 i) (Fin.castAdd k (0 : Fin 1))
  exact matrixMeasurable_mulVec (measurable_nonsingInv.comp hSub.measurable) hCol.measurable

/-- ECON Theorem 12.19. The joint endogenous matrix has the reduced form
with signal loading `[β, I]` and the original reduced-form errors. -/
theorem ivEndog_eq_reduced_form {n k : ℕ} (V : Matrix (Fin n) (Fin k) ℝ)
    (U : Matrix (Fin n) (Fin (1+k)) ℝ) (β : Fin k → ℝ) :
    let J : Fin k → Fin (1+k) := Fin.natAdd 1
    let γ : Fin (1+k) → ℝ := Fin.addCases (fun _ => 1) (fun j => -β j)
    let R : Matrix (Fin k) (Fin (1+k)) ℝ := Matrix.of fun i =>
      Fin.addCases (fun _ => β i) (fun j => if j = i then 1 else 0)
    let X := V + U.submatrix id J
    endogMat (X *ᵥ β + U *ᵥ γ) X = V * R + U := by
  intro J γ R X
  ext i j
  refine Fin.addCases (fun a => ?_) (fun a => ?_) j
  · obtain rfl : a = 0 := Subsingleton.elim _ _
    rw [endogMat_first]
    simp only [Pi.add_apply, X, J, γ, R, Matrix.mulVec, dotProduct, Matrix.add_apply,
      Matrix.submatrix_apply, id_eq, Matrix.mul_apply, Fin.sum_univ_add, Fin.sum_univ_one,
      Matrix.of_apply, Fin.addCases_left, Fin.addCases_right, mul_one, add_mul,
      Finset.sum_add_distrib, mul_neg, Finset.sum_neg_distrib]
    abel
  · rw [endogMat_last]
    simp [X, J, R, Matrix.mul_apply, mul_ite]

/-- ECON Theorem 12.19. A coefficient readout equals the structural
coefficient plus the inverse Gram applied to the residual-direction moment. -/
theorem ivCoefficientFromMoments_eq_add {k : ℕ}
    (D : Matrix (Fin (1+k)) (Fin (1+k)) ℝ) (β : Fin k → ℝ)
    (hD : IsUnit (D.submatrix (Fin.natAdd 1 : Fin k → _) (Fin.natAdd 1 : Fin k → _))) :
    let J : Fin k → Fin (1+k) := Fin.natAdd 1
    let γ : Fin (1+k) → ℝ := Fin.addCases (fun _ => 1) (fun j => -β j)
    ivCoefficientFromMoments D =
      β + (D.submatrix J J)⁻¹ *ᵥ fun i => (D *ᵥ γ) (J i) := by
  intro J γ
  let Q := D.submatrix J J
  let v := fun i => (D *ᵥ γ) (J i)
  have hcol : (fun i => D (J i) (Fin.castAdd k (0 : Fin 1))) = Q *ᵥ β + v := by
    funext i
    simp only [Q, v, γ, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
      Fin.sum_univ_add, Fin.sum_univ_one, Fin.addCases_left, Fin.addCases_right, mul_one,
      mul_neg, Finset.sum_neg_distrib, J]
    abel
  change Q⁻¹ *ᵥ (fun i => D (J i) (Fin.castAdd k (0 : Fin 1))) = β + Q⁻¹ *ᵥ v
  rw [hcol, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp hD), Matrix.one_mulVec]

private theorem measurable_stackCols_of_measurable {E : Type*} [MeasurableSpace E]
    {n j k : ℕ} {A : E → Matrix (Fin n) (Fin j) ℝ} {B : E → Matrix (Fin n) (Fin k) ℝ}
    (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun x => stackCols (A x) (B x)) := by
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun a => ?_
  by_cases h : a.val < j
  · simp only [stackCols, Matrix.of_apply, dite_eq_left h]
    exact (measurable_pi_apply _).comp ((measurable_pi_apply i).comp hA)
  · simp only [stackCols, Matrix.of_apply, dite_eq_right h]
    exact (measurable_pi_apply _).comp ((measurable_pi_apply i).comp hB)

private theorem measurable_projMat_of_measurable {E : Type*} [MeasurableSpace E]
    {n k : ℕ} {A : E → Matrix (Fin n) (Fin k) ℝ} (hA : Measurable A) :
    Measurable (fun x => projMat (A x)) := by
  have ht := continuous_id.matrix_transpose.measurable.comp hA
  exact matrixMeasurable_mul
    (matrixMeasurable_mul hA (measurable_nonsingInv.comp (matrixMeasurable_mul ht hA))) ht

private theorem measurable_annihMat_of_measurable {E : Type*} [MeasurableSpace E]
    {n k : ℕ} {A : E → Matrix (Fin n) (Fin k) ℝ} (hA : Measurable A) :
    Measurable (fun x => annihMat (A x)) :=
  Measurable.of_eval_matrix _ fun _ _ =>
    measurable_const.sub (measurable_projMat_of_measurable hA).eval_matrix

set_option maxHeartbeats 2000000 in
/-- The finite-sample LIML coefficient uses a Borel measurable generalized Rayleigh quotient. -/
theorem measurable_limlKappa_of_measurable {E : Type*} [MeasurableSpace E] {n j k ℓ : ℕ}
    {y : E → Fin n → ℝ} {Z₁ : E → Matrix (Fin n) (Fin j) ℝ}
    {Y₂ : E → Matrix (Fin n) (Fin k) ℝ} {Z₂ : E → Matrix (Fin n) (Fin ℓ) ℝ}
    (hy : Measurable y) (hZ₁ : Measurable Z₁) (hY₂ : Measurable Y₂) (hZ₂ : Measurable Z₂) :
    Measurable (fun x => limlKappaMat (y x) (Z₁ x) (Y₂ x) (Z₂ x)) := by
  have hZ := measurable_stackCols_of_measurable hZ₁ hZ₂
  have hyColumn : Measurable (fun x => Matrix.of fun (i : Fin n) (_ : Fin 1) => y x i) :=
    Measurable.of_eval_matrix _ fun i _ => (measurable_pi_apply i).comp hy
  have hY : Measurable (fun x => endogMat (y x) (Y₂ x)) :=
    measurable_stackCols_of_measurable hyColumn hY₂
  have ht := continuous_id.matrix_transpose.measurable.comp hY
  have hM₁ := measurable_annihMat_of_measurable hZ₁
  have hMZ := measurable_annihMat_of_measurable hZ
  have hP₂ := measurable_projMat_of_measurable (matrixMeasurable_mul hM₁ hZ₂)
  have hW₂ := matrixMeasurable_mul (matrixMeasurable_mul ht hP₂) hY
  have hWZ := matrixMeasurable_mul (matrixMeasurable_mul ht hMZ) hY
  have hκ : Measurable (fun x => 1 + positiveIVRayleigh _ _) :=
    measurable_const.add (measurable_positiveIVRayleigh.comp (hW₂.prodMk hWZ))
  exact hκ

private theorem measurable_kClass_of_measurable {E : Type*} [MeasurableSpace E] {n k ℓ : ℕ}
    {κ : E → ℝ} {X : E → Matrix (Fin n) (Fin k) ℝ}
    {Z : E → Matrix (Fin n) (Fin ℓ) ℝ} {y : E → Fin n → ℝ}
    (hκ : Measurable κ) (hX : Measurable X) (hZ : Measurable Z) (hy : Measurable y) :
    Measurable (fun x => kClassMat (κ x) (X x) (Z x) (y x)) := by
  have ht := continuous_id.matrix_transpose.measurable.comp hX
  have hM := measurable_annihMat_of_measurable hZ
  have hWeight : Measurable (fun x => 1 - κ x • annihMat (Z x)) :=
    Measurable.of_eval_matrix _ fun _ _ => measurable_const.sub (hκ.mul hM.eval_matrix)
  have hK := matrixMeasurable_mul ht hWeight
  exact matrixMeasurable_mulVec (measurable_nonsingInv.comp (matrixMeasurable_mul hK hX))
    (matrixMeasurable_mulVec hK hy)

/-- The LIML Gaussian limit with sample measurability derived from the observable coordinates. -/
theorem result_12_19_noMeas
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k₁ k₂ ℓ₂ : ℕ}
    {Y₁ : ℕ → Ω → ℝ}
    {Z₁ : ℕ → Ω → EuclideanSpace ℝ (Fin k₁)}
    {Y₂ : ℕ → Ω → EuclideanSpace ℝ (Fin k₂)}
    {Z₂ : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ₂)}
    {β : EuclideanSpace ℝ (Fin (k₁ + k₂))}
    (hy : ∀ i, Measurable (Y₁ i))
    (hz₁ : ∀ i, Measurable (Z₁ i))
    (hy₂ : ∀ i, Measurable (Y₂ i))
    (hz₂ : ∀ i, Measurable (Z₂ i))
    (h : Assumption12_2 P Y₁
      (fun i ω => WithLp.toLp 2 fun q : Fin (k₁ + k₂) =>
        if hq : q.1 < k₁ then Z₁ i ω ⟨q.1, hq⟩ else Y₂ i ω ⟨q.1 - k₁, by omega⟩)
      (fun i ω => WithLp.toLp 2 fun q : Fin (k₁ + ℓ₂) =>
        if hq : q.1 < k₁ then Z₁ i ω ⟨q.1, hq⟩ else Z₂ i ω ⟨q.1 - k₁, by omega⟩)
      β)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Ξ : Ω' → EuclideanSpace ℝ (Fin (k₁ + k₂))}
    (hΞ : HasLaw Ξ (multivariateGaussian 0 (asympVar2SLS P (Y₁ 0)
      ((fun i ω => WithLp.toLp 2 fun q : Fin (k₁ + k₂) =>
        if hq : q.1 < k₁ then Z₁ i ω ⟨q.1, hq⟩ else Y₂ i ω ⟨q.1 - k₁, by omega⟩) 0)
      ((fun i ω => WithLp.toLp 2 fun q : Fin (k₁ + ℓ₂) =>
        if hq : q.1 < k₁ then Z₁ i ω ⟨q.1, hq⟩ else Z₂ i ω ⟨q.1 - k₁, by omega⟩) 0) β)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt (n : ℝ) •
        (kClassEstimator
          (fun n ω => limlKappaMat (fun i : Fin n => Y₁ i.1 ω)
            (Matrix.of fun (i : Fin n) (a : Fin k₁) => Z₁ i.1 ω a)
            (Matrix.of fun (i : Fin n) (j : Fin k₂) => Y₂ i.1 ω j)
            (Matrix.of fun (i : Fin n) (m : Fin ℓ₂) => Z₂ i.1 ω m)) Y₁
          (fun i ω => WithLp.toLp 2 fun q : Fin (k₁ + k₂) =>
            if hq : q.1 < k₁ then Z₁ i ω ⟨q.1, hq⟩ else Y₂ i ω ⟨q.1 - k₁, by omega⟩)
          (fun i ω => WithLp.toLp 2 fun q : Fin (k₁ + ℓ₂) =>
            if hq : q.1 < k₁ then Z₁ i ω ⟨q.1, hq⟩ else Z₂ i ω ⟨q.1 - k₁, by omega⟩)
          n ω - β))
      atTop Ξ (fun _ => P) P' := by
  refine result_12_19_asymptotic_equivalence_liml_2sls_normal h (fun n => ?_) hΞ
  have hY := measurable_pi_iff.mpr fun i : Fin n => hy i.val
  have hZ₁ : Measurable (fun ω => Matrix.of fun (i : Fin n) (j : Fin k₁) => Z₁ i.val ω j) :=
    measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
      (PiLp.continuous_apply 2 _ j).measurable.comp (hz₁ i.val)
  have hY₂ : Measurable (fun ω => Matrix.of fun (i : Fin n) (j : Fin k₂) => Y₂ i.val ω j) :=
    measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
      (PiLp.continuous_apply 2 _ j).measurable.comp (hy₂ i.val)
  have hZ₂ : Measurable (fun ω => Matrix.of fun (i : Fin n) (j : Fin ℓ₂) => Z₂ i.val ω j) :=
    measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
      (PiLp.continuous_apply 2 _ j).measurable.comp (hz₂ i.val)
  have hκ := measurable_limlKappa_of_measurable hY hZ₁ hY₂ hZ₂
  have hfit := measurable_kClass_of_measurable hκ
    (measurable_stackCols_of_measurable hZ₁ hY₂)
    (measurable_stackCols_of_measurable hZ₁ hZ₂) hY
  exact (((PiLp.continuous_toLp 2 _).measurable.comp hfit).sub_const β).const_smul
    (Real.sqrt (n : ℝ)) |>.aemeasurable

end Hansen_METRICS.Ch12
