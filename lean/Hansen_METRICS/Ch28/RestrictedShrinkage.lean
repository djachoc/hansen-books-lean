import Hansen_PSE.Ch15.PositivePartDominance

/-! # ECON Chapter 28: James-Stein Shrinkage Towards Linear Restrictions -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory
open Hansen_PSE.Ch15
open scoped Matrix InnerProductSpace ProbabilityTheory

noncomputable section

namespace Hansen_METRICS.Ch28

private lemma rectangular_comp_apply {i j k : ℕ}
    (A : Matrix (Fin i) (Fin j) ℝ) (B : Matrix (Fin j) (Fin k) ℝ)
    (x : EuclideanSpace ℝ (Fin k)) :
    matrixToEuclideanCLMRect A (matrixToEuclideanCLMRect B x) =
      matrixToEuclideanCLMRect (A * B) x := by
  apply (WithLp.ext_iff 2).mpr
  simp only [ofLp_matrixToEuclideanCLMRect, Matrix.mulVec_mulVec]

private lemma rectangular_square_eq {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (x : EuclideanSpace ℝ (Fin k)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) A x = matrixToEuclideanCLMRect A x := rfl

/-- ECON Theorem 28.14.
The positive-part James-Stein estimator towards three or more independent
linear restrictions has strictly smaller inverse-covariance weighted risk
than the unrestricted Gaussian estimator. -/
theorem theorem_28_14 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K q : ℕ} (hq : 3 ≤ q) {V : Matrix (Fin K) (Fin K) ℝ} (hV : V.PosDef)
    (R : Matrix (Fin K) (Fin q) ℝ) (hR : (Rᵀ * V * R).PosDef)
    (r : EuclideanSpace ℝ (Fin q)) {θ : EuclideanSpace ℝ (Fin K)}
    {X : Ω → EuclideanSpace ℝ (Fin K)} (hX : HasLaw X (multivariateGaussian θ V) μ) :
    let A := matrixToEuclideanCLMRect (V * R * (Rᵀ * V * R)⁻¹)
    let B := matrixToEuclideanCLMRect Rᵀ
    let restricted := fun ω => X ω - A (B (X ω) - r)
    let J := fun ω => quadForm V (X ω - restricted ω)
    let shrink := fun ω => X ω - (if J ω = 0 then 1 else min (((q : ℝ) - 2) / J ω) 1) •
      (X ω - restricted ω)
    Integrable (fun ω => wloss V θ (shrink ω)) μ ∧
      mse μ V θ shrink < mse μ V θ X ∧ mse μ V θ X = (K : ℝ) := by
  intro A B restricted J shrink
  let S := Rᵀ * V * R
  let C := Matrix.toEuclideanCLM (𝕜 := ℝ) V⁻¹
  let D := Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹
  let ν := B θ - r
  let U := fun ω => B (X ω) - r
  have hVdet : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV.isUnit
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hR.isUnit
  have hVt : Vᵀ = V := hV.isHermitian.isSymm.eq
  have hSit : (S⁻¹)ᵀ = S⁻¹ := hR.inv.isHermitian.isSymm.eq
  have hLaw : HasLaw U (multivariateGaussian ν S) μ := by
    have h := Hansen_PSE.Ch05.theorem_5_15_hasLaw (-r) Rᵀ hV.posSemidef hX
    simpa only [Matrix.transpose_transpose, neg_add_eq_sub] using h
  have hBA (y : EuclideanSpace ℝ (Fin q)) : B (A y) = y := by
    have hProduct : Rᵀ * (V * R * S⁻¹) = 1 := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
      exact Matrix.mul_nonsing_inv S hSdet
    change matrixToEuclideanCLMRect Rᵀ (matrixToEuclideanCLMRect (V * R * S⁻¹) y) = y
    rw [rectangular_comp_apply, hProduct, ← rectangular_square_eq, map_one, one_apply_eq_self]
  have hAdj (x : EuclideanSpace ℝ (Fin K)) : A.adjoint (C x) = D (B x) := by
    have hProduct : (V * R * S⁻¹)ᵀ * V⁻¹ = S⁻¹ * Rᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, hVt, hSit,
        Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv V hVdet, Matrix.mul_one]
    change (matrixToEuclideanCLMRect (V * R * S⁻¹)).adjoint (Matrix.toEuclideanCLM (𝕜 := ℝ) V⁻¹ x) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹ (matrixToEuclideanCLMRect Rᵀ x)
    rw [matrixToEuclideanCLMRect_adjoint, rectangular_square_eq, rectangular_square_eq,
      rectangular_comp_apply, rectangular_comp_apply, hProduct]
  have hCSymm (x y : EuclideanSpace ℝ (Fin K)) : ⟪x, C y⟫_ℝ = ⟪y, C x⟫_ℝ := by
    have hC : C.adjoint = C := by
      change (matrixToEuclideanCLMRect V⁻¹).adjoint = matrixToEuclideanCLMRect V⁻¹
      rw [matrixToEuclideanCLMRect_adjoint,
        hV.inv.isHermitian.isSymm.eq]
    calc
      _ = ⟪C y, x⟫_ℝ := real_inner_comm _ _
      _ = ⟪y, C.adjoint x⟫_ℝ := (C.adjoint_inner_right y x).symm
      _ = _ := by rw [hC]
  have hDSymm (x y : EuclideanSpace ℝ (Fin q)) : ⟪x, D y⟫_ℝ = ⟪y, D x⟫_ℝ := by
    have hD : D.adjoint = D := by
      change (matrixToEuclideanCLMRect S⁻¹).adjoint = matrixToEuclideanCLMRect S⁻¹
      rw [matrixToEuclideanCLMRect_adjoint, hSit]
    calc
      _ = ⟪D y, x⟫_ℝ := real_inner_comm _ _
      _ = ⟪y, D.adjoint x⟫_ℝ := (D.adjoint_inner_right y x).symm
      _ = _ := by rw [hD]
  have hQuadratic (x : EuclideanSpace ℝ (Fin K)) (d : EuclideanSpace ℝ (Fin q)) :
      quadForm V (x + A d) - quadForm V x = quadForm S (B x + d) - quadForm S (B x) := by
    have hCross : ⟪A d, C x⟫_ℝ = ⟪d, D (B x)⟫_ℝ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hAdj]
    have hDiag : ⟪A d, C (A d)⟫_ℝ = ⟪d, D d⟫_ℝ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hAdj, hBA]
    change ⟪x + A d, C (x + A d)⟫_ℝ - ⟪x, C x⟫_ℝ =
      ⟪B x + d, D (B x + d)⟫_ℝ - ⟪B x, D (B x)⟫_ℝ
    rw [map_add, map_add]
    simp only [inner_add_left, inner_add_right]
    rw [hCSymm x (A d), hDSymm (B x) d, hCross, hDiag]
    ring
  have hLift (d : EuclideanSpace ℝ (Fin q)) : quadForm V (A d) = quadForm S d := by
    simpa [quadForm] using hQuadratic 0 d
  have hRes (ω : Ω) : X ω - restricted ω = A (U ω) := by
    change X ω - (X ω - A (U ω)) = _
    abel
  have hJ (ω : Ω) : J ω = quadForm S (U ω) := by
    change quadForm V (X ω - restricted ω) = _
    rw [hRes, hLift]
  have hShrink (ω : Ω) : shrink ω = X ω + A (jsPlus S (U ω) - U ω) := by
    change X ω - (if J ω = 0 then 1 else min (((q : ℝ) - 2) / J ω) 1) •
      (X ω - restricted ω) = _
    rw [hRes, hJ, jsPlus, map_sub A (_ • U ω) (U ω), map_smul]
    by_cases hu : U ω = 0
    · simp [hu]
    · rw [ite_eq_right (quadForm_pos hR hu).ne']
      set a := ((q : ℝ) - 2) / quadForm S (U ω)
      have hCoeff : max (1 - a) 0 = 1 - min a 1 := by
        by_cases ha : a ≤ 1
        · rw [min_eq_left ha, max_eq_left (sub_nonneg.mpr ha)]
        · rw [min_eq_right (le_of_not_ge ha), max_eq_right (sub_nonpos.mpr (le_of_not_ge ha)),
            sub_self]
      rw [hCoeff, sub_smul, one_smul]
      abel
  have hPoint (ω : Ω) : wloss V θ (shrink ω) =
      wloss V θ (X ω) + wloss S ν (jsPlus S (U ω)) - wloss S ν (U ω) := by
    let d := jsPlus S (U ω) - U ω
    have h₁ : shrink ω - θ = X ω - θ + A d := by rw [hShrink]; dsimp [d]; abel
    have h₂ : B (X ω - θ) = U ω - ν := by
      rw [map_sub]
      dsimp [U, ν]
      abel
    have h₃ : B (X ω - θ) + d = jsPlus S (U ω) - ν := by
      rw [h₂]
      dsimp [d]
      abel
    have h := hQuadratic (X ω - θ) d
    rw [h₃, h₂] at h
    unfold wloss
    rw [h₁]
    linarith
  have hInitial := Assumption15_1.of_hasLaw_multivariateGaussian hV hX
  have hUInitial := Assumption15_1.of_hasLaw_multivariateGaussian hR hLaw
  have hIntX := (result_15_2_weighted_bias_variance hV θ hInitial.memLp).1
  have hIntU := (result_15_2_weighted_bias_variance hR ν hUInitial.memLp).1
  obtain ⟨hPlusInt, _, hPlus⟩ := theorem_15_6 hq hR ν
  have hIntMap : Integrable (fun x => wloss S ν (jsPlus S x)) (μ.map U) := by
    rw [hLaw.map_eq]
    exact hPlusInt
  have hIntActual : Integrable (fun ω => wloss S ν (jsPlus S (U ω))) μ :=
    hIntMap.comp_aemeasurable hLaw.aemeasurable
  have hIntShrink : Integrable (fun ω => wloss V θ (shrink ω)) μ := by
    simp_rw [hPoint]
    exact (hIntX.add hIntActual).sub hIntU
  have hJS : (∫ x, wloss S ν (js S x) ∂multivariateGaussian ν S) < (q : ℝ) := by
    have hQ : (3 : ℝ) ≤ q := by exact_mod_cast hq
    exact (theorem_15_3 hq hR ν ((q : ℝ) - 2)).2.2.1 ⟨by linarith, by linarith⟩
  have hPlusRisk : mse μ S ν (fun ω => jsPlus S (U ω)) < (q : ℝ) := by
    unfold mse
    rw [← integral_map (f := fun x => wloss S ν (jsPlus S x))
      hLaw.aemeasurable hIntMap.aestronglyMeasurable, hLaw.map_eq]
    exact hPlus.trans hJS
  refine ⟨hIntShrink, ?_, theorem_15_1 hInitial⟩
  have hEq := integral_sub (hIntX.add hIntActual) hIntU
  simp only [Pi.add_apply] at hEq
  unfold mse
  simp_rw [hPoint]
  rw [hEq, integral_add hIntX hIntActual]
  have hUnshrunk := theorem_15_1 hUInitial
  unfold mse at hPlusRisk hUnshrunk
  linarith only [hPlusRisk, hUnshrunk]

/-- ECON Theorem 28.14.
Printed form: the positive-part restricted James-Stein estimator has strictly smaller
inverse-covariance weighted risk than the unadjusted restricted Stein-rule estimator
`θ̂ - ((q - 2)/J)(θ̂ - θ̂_R)`, which in turn is strictly below `K = wmse[θ̂]`. -/
theorem theorem_28_14_unadjusted {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {K q : ℕ} (hq : 3 ≤ q) {V : Matrix (Fin K) (Fin K) ℝ} (hV : V.PosDef)
    (R : Matrix (Fin K) (Fin q) ℝ) (hR : (Rᵀ * V * R).PosDef)
    (r : EuclideanSpace ℝ (Fin q)) {θ : EuclideanSpace ℝ (Fin K)}
    {X : Ω → EuclideanSpace ℝ (Fin K)} (hX : HasLaw X (multivariateGaussian θ V) μ) :
    let A := matrixToEuclideanCLMRect (V * R * (Rᵀ * V * R)⁻¹)
    let B := matrixToEuclideanCLMRect Rᵀ
    let restricted := fun ω => X ω - A (B (X ω) - r)
    let J := fun ω => quadForm V (X ω - restricted ω)
    let shrink := fun ω => X ω - (if J ω = 0 then 1 else min (((q : ℝ) - 2) / J ω) 1) •
      (X ω - restricted ω)
    let steinR := fun ω => X ω - (((q : ℝ) - 2) / J ω) • (X ω - restricted ω)
    Integrable (fun ω => wloss V θ (steinR ω)) μ ∧
      mse μ V θ shrink < mse μ V θ steinR ∧ mse μ V θ steinR < (K : ℝ) := by
  intro A B restricted J shrink steinR
  let S := Rᵀ * V * R
  let C := Matrix.toEuclideanCLM (𝕜 := ℝ) V⁻¹
  let D := Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹
  let ν := B θ - r
  let U := fun ω => B (X ω) - r
  have hVdet : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV.isUnit
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hR.isUnit
  have hVt : Vᵀ = V := hV.isHermitian.isSymm.eq
  have hSit : (S⁻¹)ᵀ = S⁻¹ := hR.inv.isHermitian.isSymm.eq
  have hLaw : HasLaw U (multivariateGaussian ν S) μ := by
    have h := Hansen_PSE.Ch05.theorem_5_15_hasLaw (-r) Rᵀ hV.posSemidef hX
    simpa only [Matrix.transpose_transpose, neg_add_eq_sub] using h
  have hBA (y : EuclideanSpace ℝ (Fin q)) : B (A y) = y := by
    have hProduct : Rᵀ * (V * R * S⁻¹) = 1 := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
      exact Matrix.mul_nonsing_inv S hSdet
    change matrixToEuclideanCLMRect Rᵀ (matrixToEuclideanCLMRect (V * R * S⁻¹) y) = y
    rw [rectangular_comp_apply, hProduct, ← rectangular_square_eq, map_one, one_apply_eq_self]
  have hAdj (x : EuclideanSpace ℝ (Fin K)) : A.adjoint (C x) = D (B x) := by
    have hProduct : (V * R * S⁻¹)ᵀ * V⁻¹ = S⁻¹ * Rᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, hVt, hSit,
        Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv V hVdet, Matrix.mul_one]
    change (matrixToEuclideanCLMRect (V * R * S⁻¹)).adjoint (Matrix.toEuclideanCLM (𝕜 := ℝ) V⁻¹ x) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹ (matrixToEuclideanCLMRect Rᵀ x)
    rw [matrixToEuclideanCLMRect_adjoint, rectangular_square_eq, rectangular_square_eq,
      rectangular_comp_apply, rectangular_comp_apply, hProduct]
  have hCSymm (x y : EuclideanSpace ℝ (Fin K)) : ⟪x, C y⟫_ℝ = ⟪y, C x⟫_ℝ := by
    have hC : C.adjoint = C := by
      change (matrixToEuclideanCLMRect V⁻¹).adjoint = matrixToEuclideanCLMRect V⁻¹
      rw [matrixToEuclideanCLMRect_adjoint,
        hV.inv.isHermitian.isSymm.eq]
    calc
      _ = ⟪C y, x⟫_ℝ := real_inner_comm _ _
      _ = ⟪y, C.adjoint x⟫_ℝ := (C.adjoint_inner_right y x).symm
      _ = _ := by rw [hC]
  have hDSymm (x y : EuclideanSpace ℝ (Fin q)) : ⟪x, D y⟫_ℝ = ⟪y, D x⟫_ℝ := by
    have hD : D.adjoint = D := by
      change (matrixToEuclideanCLMRect S⁻¹).adjoint = matrixToEuclideanCLMRect S⁻¹
      rw [matrixToEuclideanCLMRect_adjoint, hSit]
    calc
      _ = ⟪D y, x⟫_ℝ := real_inner_comm _ _
      _ = ⟪y, D.adjoint x⟫_ℝ := (D.adjoint_inner_right y x).symm
      _ = _ := by rw [hD]
  have hQuadratic (x : EuclideanSpace ℝ (Fin K)) (d : EuclideanSpace ℝ (Fin q)) :
      quadForm V (x + A d) - quadForm V x = quadForm S (B x + d) - quadForm S (B x) := by
    have hCross : ⟪A d, C x⟫_ℝ = ⟪d, D (B x)⟫_ℝ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hAdj]
    have hDiag : ⟪A d, C (A d)⟫_ℝ = ⟪d, D d⟫_ℝ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hAdj, hBA]
    change ⟪x + A d, C (x + A d)⟫_ℝ - ⟪x, C x⟫_ℝ =
      ⟪B x + d, D (B x + d)⟫_ℝ - ⟪B x, D (B x)⟫_ℝ
    rw [map_add, map_add]
    simp only [inner_add_left, inner_add_right]
    rw [hCSymm x (A d), hDSymm (B x) d, hCross, hDiag]
    ring
  have hLift (d : EuclideanSpace ℝ (Fin q)) : quadForm V (A d) = quadForm S d := by
    simpa [quadForm] using hQuadratic 0 d
  have hRes (ω : Ω) : X ω - restricted ω = A (U ω) := by
    change X ω - (X ω - A (U ω)) = _
    abel
  have hJ (ω : Ω) : J ω = quadForm S (U ω) := by
    change quadForm V (X ω - restricted ω) = _
    rw [hRes, hLift]
  have hShrink (ω : Ω) : shrink ω = X ω + A (jsPlus S (U ω) - U ω) := by
    change X ω - (if J ω = 0 then 1 else min (((q : ℝ) - 2) / J ω) 1) •
      (X ω - restricted ω) = _
    rw [hRes, hJ, jsPlus, map_sub A (_ • U ω) (U ω), map_smul]
    by_cases hu : U ω = 0
    · simp [hu]
    · rw [ite_eq_right (quadForm_pos hR hu).ne']
      set a := ((q : ℝ) - 2) / quadForm S (U ω)
      have hCoeff : max (1 - a) 0 = 1 - min a 1 := by
        by_cases ha : a ≤ 1
        · rw [min_eq_left ha, max_eq_left (sub_nonneg.mpr ha)]
        · rw [min_eq_right (le_of_not_ge ha), max_eq_right (sub_nonpos.mpr (le_of_not_ge ha)),
            sub_self]
      rw [hCoeff, sub_smul, one_smul]
      abel
  have hSteinR (ω : Ω) : steinR ω = X ω + A (js S (U ω) - U ω) := by
    change X ω - (((q : ℝ) - 2) / J ω) • (X ω - restricted ω) = _
    rw [hRes, hJ, js, stein, map_sub A (_ • U ω) (U ω), map_smul, sub_smul, one_smul]
    abel
  have hPointGen (ω : Ω) (y : EuclideanSpace ℝ (Fin q)) :
      wloss V θ (X ω + A (y - U ω)) =
        wloss V θ (X ω) + wloss S ν y - wloss S ν (U ω) := by
    have h₁ : X ω + A (y - U ω) - θ = X ω - θ + A (y - U ω) := by abel
    have h₂ : B (X ω - θ) = U ω - ν := by
      rw [map_sub]
      dsimp [U, ν]
      abel
    have h₃ : B (X ω - θ) + (y - U ω) = y - ν := by
      rw [h₂]
      abel
    have h := hQuadratic (X ω - θ) (y - U ω)
    rw [h₃, h₂] at h
    unfold wloss
    rw [h₁]
    linarith
  have hPoint (ω : Ω) : wloss V θ (shrink ω) =
      wloss V θ (X ω) + wloss S ν (jsPlus S (U ω)) - wloss S ν (U ω) := by
    rw [hShrink]; exact hPointGen ω _
  have hPointS (ω : Ω) : wloss V θ (steinR ω) =
      wloss V θ (X ω) + wloss S ν (js S (U ω)) - wloss S ν (U ω) := by
    rw [hSteinR]; exact hPointGen ω _
  have hInitial := Assumption15_1.of_hasLaw_multivariateGaussian hV hX
  have hUInitial := Assumption15_1.of_hasLaw_multivariateGaussian hR hLaw
  have hIntX := (result_15_2_weighted_bias_variance hV θ hInitial.memLp).1
  have hIntU := (result_15_2_weighted_bias_variance hR ν hUInitial.memLp).1
  obtain ⟨hPlusInt, hJsInt, hPlus⟩ := theorem_15_6 hq hR ν
  have hIntMap : Integrable (fun x => wloss S ν (jsPlus S x)) (μ.map U) := by
    rw [hLaw.map_eq]
    exact hPlusInt
  have hIntMapS : Integrable (fun x => wloss S ν (js S x)) (μ.map U) := by
    rw [hLaw.map_eq]
    exact hJsInt
  have hIntActual : Integrable (fun ω => wloss S ν (jsPlus S (U ω))) μ :=
    hIntMap.comp_aemeasurable hLaw.aemeasurable
  have hIntActualS : Integrable (fun ω => wloss S ν (js S (U ω))) μ :=
    hIntMapS.comp_aemeasurable hLaw.aemeasurable
  have hIntSteinR : Integrable (fun ω => wloss V θ (steinR ω)) μ := by
    simp_rw [hPointS]
    exact (hIntX.add hIntActualS).sub hIntU
  have hJS : (∫ x, wloss S ν (js S x) ∂multivariateGaussian ν S) < (q : ℝ) := by
    have hQ : (3 : ℝ) ≤ q := by exact_mod_cast hq
    exact (theorem_15_3 hq hR ν ((q : ℝ) - 2)).2.2.1 ⟨by linarith, by linarith⟩
  have hPlusE : (∫ ω, wloss S ν (jsPlus S (U ω)) ∂μ) =
      ∫ x, wloss S ν (jsPlus S x) ∂multivariateGaussian ν S := by
    rw [← integral_map (f := fun x => wloss S ν (jsPlus S x))
      hLaw.aemeasurable hIntMap.aestronglyMeasurable, hLaw.map_eq]
  have hJsE : (∫ ω, wloss S ν (js S (U ω)) ∂μ) =
      ∫ x, wloss S ν (js S x) ∂multivariateGaussian ν S := by
    rw [← integral_map (f := fun x => wloss S ν (js S x))
      hLaw.aemeasurable hIntMapS.aestronglyMeasurable, hLaw.map_eq]
  have hUnshrunk := theorem_15_1 hUInitial
  have hBase := theorem_15_1 hInitial
  unfold mse at hUnshrunk hBase
  have hMseShrink : mse μ V θ shrink = (K : ℝ) + (∫ ω, wloss S ν (jsPlus S (U ω)) ∂μ) - q := by
    have hEq := integral_sub (hIntX.add hIntActual) hIntU
    simp only [Pi.add_apply] at hEq
    unfold mse
    simp_rw [hPoint]
    rw [hEq, integral_add hIntX hIntActual, hBase, hUnshrunk]
  have hMseStein : mse μ V θ steinR = (K : ℝ) + (∫ ω, wloss S ν (js S (U ω)) ∂μ) - q := by
    have hEq := integral_sub (hIntX.add hIntActualS) hIntU
    simp only [Pi.add_apply] at hEq
    unfold mse
    simp_rw [hPointS]
    rw [hEq, integral_add hIntX hIntActualS, hBase, hUnshrunk]
  refine ⟨hIntSteinR, ?_, ?_⟩
  · rw [hMseShrink, hMseStein, hPlusE, hJsE]
    linarith only [hPlus]
  · rw [hMseStein, hJsE]
    linarith only [hJS]

end Hansen_METRICS.Ch28
