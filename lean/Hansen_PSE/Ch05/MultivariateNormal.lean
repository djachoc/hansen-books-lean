import StatLean.AsymptoticStatistics.ForMathlib.PiWithDensity
import StatLean.AsymptoticStatistics.ForMathlib.GaussianMGF
import StatLean.AsymptoticStatistics.ForMathlib.MultivariateGaussianDensity
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.HasCondDistrib
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
PSE Chapter 5, Part 2: Multivariate Normal, Affine, Conditional, and Hierarchical Laws.

Formalizes Sections 5.7-5.8 of Hansen (2022):
- `result_5_7_product_density_independent` (+ `stdGaussian_eq_withDensity_euclidean`),
- `theorem_5_10`, `theorem_5_11` (explicit (2π)^{-q/2} (det S)^{-1/2} Lebesgue density),
  `theorem_5_12`, `theorem_5_13` (+ `theorem_5_13_euclidean`), `theorem_5_14`, `theorem_5_15`,
- `theorem_5_16` (conditional multivariate normal distributions via `mvNormalKernel`),
- `theorem_5_17` (joint and posterior laws in the conjugate hierarchical normal model).
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Real Matrix
open scoped ENNReal NNReal Topology RealInnerProductSpace MatrixOrder

namespace Hansen_PSE.Ch05

/-! ### Sections 5.7-5.8: Multivariate Normal Density, Moments, MGF, Affine & Conditional Laws -/

private lemma map_withDensity_comp_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {f : α → β} (hf : Measurable f) {g : β → ℝ≥0∞} (hg : Measurable g) :
    (μ.withDensity (g ∘ f)).map f = (μ.map f).withDensity g := by
  ext s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs), withDensity_apply _ hs,
    ← lintegral_indicator (hf hs), ← lintegral_indicator hs, lintegral_map (hg.indicator hs) hf]
  refine lintegral_congr fun x => ?_
  by_cases hx : f x ∈ s <;> simp [hx]

/-- PSE Result (5.7 product density of independent standard normals).
Joint law of `m` independent standard normal coordinates has Lebesgue density
`(2π)^{-m / 2} exp(-(∑ i, x_i^2) / 2)`. -/
theorem result_5_7_product_density_independent (m : ℕ) :
    Measure.pi (fun _ : Fin m => gaussianReal 0 1) =
      (volume : Measure (Fin m → ℝ)).withDensity
        (fun x => ENNReal.ofReal
          ((2 * Real.pi) ^ (-(m : ℝ) / 2) * Real.exp (-(∑ i : Fin m, x i ^ 2) / 2))) := by
  have hv1 : (1 : ℝ≥0) ≠ 0 := by norm_num
  have h1 : (fun _ : Fin m => gaussianReal 0 1) =
      fun _ : Fin m => (volume : Measure ℝ).withDensity (gaussianPDF 0 1) := by
    funext _; exact gaussianReal_of_var_ne_zero 0 hv1
  have : SigmaFinite ((volume : Measure ℝ).withDensity (gaussianPDF 0 1)) := by
    rw [← gaussianReal_of_var_ne_zero 0 hv1]
    infer_instance
  rw [h1, ← MeasureTheory.pi_withDensity_prod (fun _ => measurable_gaussianPDF 0 1)]
  change (volume : Measure (Fin m → ℝ)).withDensity _ = _
  refine withDensity_congr_ae (ae_of_all _ fun x => ?_)
  simp only [gaussianPDF]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => gaussianPDFReal_nonneg 0 1 (x i))]
  congr 1
  have hterm : ∀ i : Fin m,
      gaussianPDFReal 0 1 (x i) = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x i ^ 2) / 2) := by
    intro i; simp [gaussianPDFReal_def]
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, ← Finset.sum_div, ← Finset.sum_neg_distrib]
  congr 1
  have h2pi : 0 < 2 * Real.pi := by positivity
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h2pi.le, ← Real.rpow_natCast _ m,
    ← Real.rpow_mul h2pi.le]
  congr 1; ring

/-- PSE Result (5.7 product density of independent standard normals).
Euclidean-space `stdGaussian (EuclideanSpace ℝ (Fin m))` form of Result 5.7 (Definition 5.4). -/
theorem stdGaussian_eq_withDensity_euclidean (m : ℕ) :
    stdGaussian (EuclideanSpace ℝ (Fin m)) =
      (volume : Measure (EuclideanSpace ℝ (Fin m))).withDensity
        (fun x => ENNReal.ofReal
          ((2 * Real.pi) ^ (-(m : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2))) := by
  have hpres : MeasurePreserving (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m))
      (volume : Measure (Fin m → ℝ)) (volume : Measure (EuclideanSpace ℝ (Fin m))) :=
    PiLp.volume_preserving_toLp (Fin m)
  set hd : EuclideanSpace ℝ (Fin m) → ℝ≥0∞ :=
    fun y => ENNReal.ofReal ((2 * Real.pi) ^ (-(m : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / 2))
  have hhd_meas : Measurable hd := by dsimp only [hd]; fun_prop
  have hcomp : hd ∘ (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) =
      fun x : Fin m → ℝ =>
        ENNReal.ofReal ((2 * Real.pi) ^ (-(m : ℝ) / 2) * Real.exp (-(∑ i : Fin m, x i ^ 2) / 2)) := by
    ext x
    simp [hd, EuclideanSpace.real_norm_sq_eq]
  rw [← map_pi_eq_stdGaussian (ι := Fin m), result_5_7_product_density_independent m,
    ← hcomp, map_withDensity_comp_eq _ hpres.measurable hhd_meas, hpres.map_eq]

/-- PSE Theorem 5.10.
Mean vector and covariance matrix of the standard multivariate normal `Z ~ N(0, I_m)`:
`∫ x, x = 0` and `cov[x_i, x_j] = if i = j then 1 else 0`. -/
theorem theorem_5_10 (m : ℕ) :
    ∫ x, x ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) 1) = 0 ∧
      ∀ i j : Fin m,
        cov[fun x => x i, fun x => x j;
          multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) 1] =
          if i = j then 1 else 0 :=
  ⟨integral_id_multivariateGaussian, fun i j => by
    rw [covariance_eval_multivariateGaussian Matrix.PosSemidef.one i j, Matrix.one_apply]⟩

/-- PSE Theorem 5.10.
Coordinate-free `stdGaussian E` form of Theorem 5.10 (`∫ x, x = 0` and `covarianceBilin = innerSL ℝ`). -/
theorem theorem_5_10_stdGaussian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    ∫ x, x ∂(stdGaussian E) = 0 ∧ covarianceBilin (stdGaussian E) = innerSL ℝ :=
  ⟨integral_id_stdGaussian, covarianceBilin_stdGaussian⟩

/-- PSE Theorem 5.11.
Lebesgue density of `multivariateGaussian μ S` on `EuclideanSpace ℝ (Fin q)` when `S.PosDef`
(with dimension-corrected prefactor `(2π)^{-q / 2} (det S)^{-1 / 2}`):
`multivariateGaussian μ S = volume.withDensity (fun x => ofReal ((2π)^{-q/2} (det S)^{-1/2} exp(-((x - μ) ⬝ᵥ S⁻¹ *ᵥ (x - μ)) / 2)))`. -/
theorem theorem_5_11 {q : ℕ} (μ : EuclideanSpace ℝ (Fin q))
    {S : Matrix (Fin q) (Fin q) ℝ} (hS : S.PosDef) :
    multivariateGaussian μ S =
      (volume : Measure (EuclideanSpace ℝ (Fin q))).withDensity
        (fun x => ENNReal.ofReal
          ((2 * Real.pi) ^ (-(q : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
            Real.exp (-((x - μ).ofLp ⬝ᵥ S⁻¹ *ᵥ (x - μ).ofLp) / 2))) := by
  classical
  set Q : Matrix (Fin q) (Fin q) ℝ := CFC.sqrt S with hQ_def
  have hQPD : Q.PosDef :=
    ((CStarAlgebra.isStrictlyPositive_iff_isStrictlyPositive_sqrt_and_eq_sqrt_mul_sqrt.mp
      hS.isStrictlyPositive).1).posDef
  have hQQ : Q * Q = S := CFC.sqrt_mul_sqrt_self _ hS.posSemidef.nonneg
  have hQ_det_pos : 0 < Q.det := hQPD.det_pos
  have hS_det_eq : S.det = Q.det ^ 2 := by rw [← hQQ, Matrix.det_mul, sq]
  have hQinv_det : (Q.det)⁻¹ = S.det ^ (-(1 : ℝ) / 2) := by
    rw [hS_det_eq, ← Real.rpow_two, ← Real.rpow_mul hQ_det_pos.le,
      show (2 : ℝ) * (-(1 : ℝ) / 2) = -1 from by ring, Real.rpow_neg_one]
  let T : EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin q) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) Q
  have hdet_T : LinearMap.det (T : EuclideanSpace ℝ (Fin q) →ₗ[ℝ] EuclideanSpace ℝ (Fin q)) =
      Q.det := by
    let e : EuclideanSpace ℝ (Fin q) ≃ₗ[ℝ] (Fin q → ℝ) :=
      WithLp.linearEquiv 2 ℝ (Fin q → ℝ)
    have hconj : Matrix.toLin' Q =
        (e : EuclideanSpace ℝ (Fin q) →ₗ[ℝ] (Fin q → ℝ)).comp
          ((T : EuclideanSpace ℝ (Fin q) →ₗ[ℝ] EuclideanSpace ℝ (Fin q)).comp
            (e.symm : (Fin q → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin q))) := by
      ext v i
      rfl
    have hd := LinearMap.det_conj
      (T : EuclideanSpace ℝ (Fin q) →ₗ[ℝ] EuclideanSpace ℝ (Fin q)) e
    rw [← hconj, LinearMap.det_toLin'] at hd
    exact hd.symm
  have hvol_T : (volume : Measure (EuclideanSpace ℝ (Fin q))).map T =
      ENNReal.ofReal (S.det ^ (-(1 : ℝ) / 2)) •
        (volume : Measure (EuclideanSpace ℝ (Fin q))) := by
    change Measure.map (T : EuclideanSpace ℝ (Fin q) →ₗ[ℝ] EuclideanSpace ℝ (Fin q)) volume = _
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume
      (by rw [hdet_T]; exact hQ_det_pos.ne'),
      hdet_T, abs_of_pos (inv_pos.mpr hQ_det_pos), hQinv_det]
  have hQdet_unit : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQ_det_pos.ne'
  have hBB : Q⁻¹ * Q⁻¹ = S⁻¹ := by rw [← Matrix.mul_inv_rev, hQQ]
  have hBQ : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul _ hQdet_unit
  have hBsa : IsSelfAdjoint Q⁻¹ := hQPD.isHermitian.inv
  set_option backward.isDefEq.respectTransparency false in
  have hTinv_sa : IsSelfAdjoint (Matrix.toEuclideanCLM (𝕜 := ℝ) Q⁻¹) :=
    hBsa.map (Matrix.toEuclideanCLM (𝕜 := ℝ))
  have hquad_T : ∀ z : EuclideanSpace ℝ (Fin q),
      (T z).ofLp ⬝ᵥ S⁻¹ *ᵥ (T z).ofLp = ‖z‖ ^ 2 := by
    intro z
    rw [← Matrix.inner_toEuclideanCLM]
    have h1 : (Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹) (T z) =
        (Matrix.toEuclideanCLM (𝕜 := ℝ) Q⁻¹)
          ((Matrix.toEuclideanCLM (𝕜 := ℝ) Q⁻¹) (T z)) := by
      rw [← hBB, map_mul]; rfl
    have h2 : (Matrix.toEuclideanCLM (𝕜 := ℝ) Q⁻¹) (T z) = z := by
      have hid : (Matrix.toEuclideanCLM (𝕜 := ℝ) Q⁻¹) * T = 1 := by
        dsimp only [T]; rw [← map_mul, hBQ, map_one]
      exact congrArg (fun L : EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin q) => L z) hid
    rw [h1, h2]
    have hswap := ContinuousLinearMap.adjoint_inner_left
      (Matrix.toEuclideanCLM (𝕜 := ℝ) Q⁻¹) z (T z)
    rw [hTinv_sa.adjoint_eq, h2] at hswap
    rw [← hswap, real_inner_self_eq_norm_sq]
  set g0 : EuclideanSpace ℝ (Fin q) → ℝ≥0∞ := fun y =>
    ENNReal.ofReal ((2 * Real.pi) ^ (-(q : ℝ) / 2) *
      Real.exp (-(y.ofLp ⬝ᵥ S⁻¹ *ᵥ y.ofLp) / 2))
  have hg0_meas : Measurable g0 := by dsimp only [g0]; fun_prop
  have hg0_comp : g0 ∘ T = fun z =>
      ENNReal.ofReal ((2 * Real.pi) ^ (-(q : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / 2)) := by
    ext z; simp only [Function.comp_apply, g0, hquad_T]
  have hmvg0 : multivariateGaussian (0 : EuclideanSpace ℝ (Fin q)) S =
      (volume : Measure (EuclideanSpace ℝ (Fin q))).withDensity
        (fun y => ENNReal.ofReal
          ((2 * Real.pi) ^ (-(q : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
            Real.exp (-(y.ofLp ⬝ᵥ S⁻¹ *ᵥ y.ofLp) / 2))) := by
    have hm : multivariateGaussian (0 : EuclideanSpace ℝ (Fin q)) S =
        (stdGaussian (EuclideanSpace ℝ (Fin q))).map T := by
      rw [multivariateGaussian]; simp [T, Q]
    rw [hm, stdGaussian_eq_withDensity_euclidean q, ← hg0_comp,
      map_withDensity_comp_eq _ T.continuous.measurable hg0_meas,
      hvol_T, withDensity_smul_measure, ← withDensity_smul _ hg0_meas]
    refine withDensity_congr_ae (ae_of_all _ fun y => ?_)
    simp only [Pi.smul_apply, smul_eq_mul, g0]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hS.det_pos.le _)]
    congr 1; ring
  rw [← AsymptoticStatistics.multivariateGaussian_map_const_add S μ, hmvg0]
  have hmap_add : Measure.map (fun y : EuclideanSpace ℝ (Fin q) => μ + y) volume = volume :=
    map_add_left_eq_self volume μ
  set gμ : EuclideanSpace ℝ (Fin q) → ℝ≥0∞ := fun x =>
    ENNReal.ofReal ((2 * Real.pi) ^ (-(q : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
      Real.exp (-((x - μ).ofLp ⬝ᵥ S⁻¹ *ᵥ (x - μ).ofLp) / 2))
  have hgμ_meas : Measurable gμ := by dsimp only [gμ]; fun_prop
  have hgμ_comp : gμ ∘ (fun y => μ + y) = fun y =>
      ENNReal.ofReal ((2 * Real.pi) ^ (-(q : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-(y.ofLp ⬝ᵥ S⁻¹ *ᵥ y.ofLp) / 2)) := by
    ext y; simp [gμ]
  rw [← hgμ_comp, map_withDensity_comp_eq _ (measurable_const_add μ) hgμ_meas, hmap_add]

/-- PSE Theorem 5.12.
Mean vector and covariance matrix of `multivariateGaussian μ S` (`S.PosSemidef`):
`∫ x, x = μ` and `cov[x_i, x_j] = S i j`. -/
theorem theorem_5_12 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    ∫ x, x ∂(multivariateGaussian μ S) = μ ∧
      ∀ i j : ι, cov[fun x => x i, fun x => x j; multivariateGaussian μ S] = S i j :=
  ⟨integral_id_multivariateGaussian, covariance_eval_multivariateGaussian hS⟩

/-- PSE Theorem 5.13.
Uncorrelated jointly Gaussian random vectors are independent (valid for general positive
semidefinite covariance matrices without any invertibility assumption). -/
theorem theorem_5_13 {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Finite ι] [Finite κ] {X : ι → Ω → ℝ} {Y : κ → Ω → ℝ}
    (hXY : HasGaussianLaw (fun ω => (fun i => X i ω, fun j => Y j ω)) P)
    (hcov : ∀ i j, cov[X i, Y j; P] = 0) :
    IndepFun (fun ω i => X i ω) (fun ω j => Y j ω) P :=
  hXY.indepFun_of_covariance_eval hcov

/-- PSE Theorem 5.13.
`EuclideanSpace`-valued version of Theorem 5.13. -/
theorem theorem_5_13_euclidean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d₁ d₂ : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d₁)} {Y : Ω → EuclideanSpace ℝ (Fin d₂)}
    (hXY : HasGaussianLaw (fun ω => (X ω, Y ω)) P)
    (hcov : ∀ (i : Fin d₁) (j : Fin d₂), cov[fun ω => X ω i, fun ω => Y ω j; P] = 0) :
    IndepFun X Y P := by
  let e₁ := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d₁ => ℝ)
  let e₂ := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d₂ => ℝ)
  have hpair : HasGaussianLaw (fun ω => (fun i => X ω i, fun j => Y ω j)) P :=
    hXY.map_equiv (.prodCongr e₁ e₂)
  have hind := hpair.indepFun_of_covariance_eval hcov
  have hX : X = (WithLp.toLp 2) ∘ (fun ω i => X ω i) := by ext ω i; rfl
  have hY : Y = (WithLp.toLp 2) ∘ (fun ω j => Y ω j) := by ext ω j; rfl
  rw [hX, hY]
  exact hind.comp (by fun_prop) (by fun_prop)

/-- PSE Theorem 5.14.
Moment generating function of `multivariateGaussian μ S` (`S.PosSemidef`):
`∫ y, exp ⟪t, y⟫ ∂N(μ, S) = exp(⟪t, μ⟫ + (t ⬝ᵥ S *ᵥ t) / 2)`. -/
theorem theorem_5_14 {m : ℕ} (μ : EuclideanSpace ℝ (Fin m))
    {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosSemidef) (t : EuclideanSpace ℝ (Fin m)) :
    ∫ y, Real.exp ⟪t, y⟫ ∂(multivariateGaussian μ S) =
      Real.exp (⟪t, μ⟫ + (t.ofLp ⬝ᵥ S.mulVec t.ofLp) / 2) :=
  ProbabilityTheory.integral_exp_inner_multivariateGaussian μ S hS t

private lemma multivariateGaussian_map_add_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    (multivariateGaussian μ S).map (fun x => a + x) = multivariateGaussian (a + μ) S := by
  unfold multivariateGaussian
  rw [Measure.map_map (measurable_const_add a) (by fun_prop)]
  congr 1; ext x; simp [add_assoc]

/-- PSE Theorem 5.15.
Affine transformation of a multivariate normal: if `S.PosSemidef`, `a : EuclideanSpace ℝ (Fin r)`,
and `B : Matrix (Fin r) (Fin m) ℝ`, then
`(N(μ, S)).map (fun x => a + B x) = N(a + B μ, B * S * Bᵀ)`. -/
theorem theorem_5_15 {r m : ℕ} (a : EuclideanSpace ℝ (Fin r))
    (B : Matrix (Fin r) (Fin m) ℝ) (μ : EuclideanSpace ℝ (Fin m))
    {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosSemidef) :
    (multivariateGaussian μ S).map (fun x => a + matrixToEuclideanCLMRect B x) =
      multivariateGaussian (a + matrixToEuclideanCLMRect B μ) (B * S * Bᵀ) := by
  have hcomp : (fun x => a + matrixToEuclideanCLMRect B x) =
      (fun y => a + y) ∘ matrixToEuclideanCLMRect B := rfl
  rw [hcomp, ← Measure.map_map (measurable_const_add a) (by fun_prop),
    ProbabilityTheory.multivariateGaussian_map_rectangular B μ hS,
    multivariateGaussian_map_add_left]

/-- PSE Theorem 5.15.
Random-vector `HasLaw` form of Theorem 5.15. -/
theorem theorem_5_15_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r m : ℕ} (a : EuclideanSpace ℝ (Fin r)) (B : Matrix (Fin r) (Fin m) ℝ)
    {μ : EuclideanSpace ℝ (Fin m)} {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosSemidef)
    {X : Ω → EuclideanSpace ℝ (Fin m)}
    (hX : HasLaw X (multivariateGaussian μ S) P) :
    HasLaw (fun ω => a + matrixToEuclideanCLMRect B (X ω))
      (multivariateGaussian (a + matrixToEuclideanCLMRect B μ) (B * S * Bᵀ)) P := by
  change HasLaw ((fun x => a + matrixToEuclideanCLMRect B x) ∘ X) _ P
  exact HasLaw.comp ⟨by fun_prop, theorem_5_15 a B μ hS⟩ hX

/-! ### Conditional and Hierarchical Multivariate Normal Distributions (Theorems 5.16 & 5.17) -/

/-- PSE Theorem 5.16.
Concatenation of two Euclidean vectors `(y, x)` into `EuclideanSpace ℝ (ι₁ ⊕ ι₂)`. -/
def blockVec {ι₁ ι₂ : Type*} (y : EuclideanSpace ℝ ι₁) (x : EuclideanSpace ℝ ι₂) :
    EuclideanSpace ℝ (ι₁ ⊕ ι₂) :=
  WithLp.toLp 2 (Sum.elim y.ofLp x.ofLp)

/-- PSE Theorem 5.16.
Continuous linear equivalence between `EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂` and
`EuclideanSpace ℝ (ι₁ ⊕ ι₂)`. -/
def blockVecCLE (ι₁ ι₂ : Type*) [Fintype ι₁] [Fintype ι₂] :
    (EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂) ≃L[ℝ] EuclideanSpace ℝ (ι₁ ⊕ ι₂) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => blockVec p.1 p.2
      invFun := fun z => (WithLp.toLp 2 (z.ofLp ∘ Sum.inl), WithLp.toLp 2 (z.ofLp ∘ Sum.inr))
      map_add' := fun p q => by ext i; cases i <;> rfl
      map_smul' := fun c p => by ext i; cases i <;> rfl
      left_inv := fun p => by ext <;> rfl
      right_inv := fun z => by ext i; cases i <;> rfl }

/-- PSE Theorem 5.16.
Markov kernel representing a conditional multivariate Gaussian distribution
`x ↦ multivariateGaussian (m x) S` for any measurable mean function `m`. -/
def mvNormalKernel {α : Type*} [MeasurableSpace α] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : α → EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    Kernel α (EuclideanSpace ℝ ι) :=
  (Kernel.id ×ₖ Kernel.const α (multivariateGaussian (0 : EuclideanSpace ℝ ι) S)).map
    (fun p => m p.1 + p.2)

/-- PSE Theorem 5.16.
For measurable `m`, `mvNormalKernel m S x = multivariateGaussian (m x) S` at every `x`. -/
theorem mvNormalKernel_apply {α : Type*} [MeasurableSpace α]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : α → EuclideanSpace ℝ ι} (hm : Measurable m) (S : Matrix ι ι ℝ) (x : α) :
    mvNormalKernel m S x = multivariateGaussian (m x) S := by
  have hg : Measurable (fun p : α × EuclideanSpace ℝ ι => m p.1 + p.2) :=
    (hm.comp measurable_fst).add measurable_snd
  rw [mvNormalKernel, Kernel.map_apply _ hg x, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply]
  have hdirac : ((Measure.dirac x).prod (multivariateGaussian (0 : EuclideanSpace ℝ ι) S)).map
      (fun p => m p.1 + p.2) =
      (multivariateGaussian (0 : EuclideanSpace ℝ ι) S).map (fun u => m x + u) := by
    ext B hB
    rw [Measure.map_apply hg hB, Measure.prod_apply (hg hB),
      lintegral_dirac' _ (measurable_measure_prodMk_left (hg hB)),
      Measure.map_apply (measurable_const_add (m x)) hB]
    rfl
  rw [hdirac, multivariateGaussian_map_add_left, add_zero]

/-- PSE Theorem 5.16.
For measurable `m`, `mvNormalKernel m S` is a Markov kernel. -/
theorem isMarkovKernel_mvNormalKernel {α : Type*} [MeasurableSpace α]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : α → EuclideanSpace ℝ ι} (hm : Measurable m) (S : Matrix ι ι ℝ) :
    IsMarkovKernel (mvNormalKernel m S) :=
  Kernel.IsMarkovKernel.map _ ((hm.comp measurable_fst).add measurable_snd)

private lemma compProd_mvNormalKernel_eq_map_prod {α : Type*} [MeasurableSpace α]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure α) [SFinite μ]
    {m : α → EuclideanSpace ℝ ι} (hm : Measurable m) (S : Matrix ι ι ℝ) :
    μ ⊗ₘ mvNormalKernel m S =
      (μ.prod (multivariateGaussian (0 : EuclideanSpace ℝ ι) S)).map
        (fun p => (p.1, m p.1 + p.2)) := by
  have : IsMarkovKernel (mvNormalKernel m S) := isMarkovKernel_mvNormalKernel hm S
  have hφ : Measurable (fun p : α × EuclideanSpace ℝ ι => (p.1, m p.1 + p.2)) :=
    measurable_fst.prodMk ((hm.comp measurable_fst).add measurable_snd)
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [Measure.lintegral_compProd hf, lintegral_map hf hφ]
  have hrhs := MeasureTheory.lintegral_prod
    (μ := μ) (ν := multivariateGaussian (0 : EuclideanSpace ℝ ι) S)
    (f := fun p => f (p.1, m p.1 + p.2)) (hf.comp hφ).aemeasurable
  rw [hrhs]
  refine lintegral_congr fun x => ?_
  have hmx : multivariateGaussian (m x) S =
      (multivariateGaussian (0 : EuclideanSpace ℝ ι) S).map (fun y => m x + y) := by
    rw [multivariateGaussian_map_add_left, add_zero]
  rw [mvNormalKernel_apply hm S x, hmx,
    lintegral_map (f := fun b => f (x, b))
      (hf.comp (measurable_const.prodMk measurable_id)) (measurable_const_add (m x))]

private lemma map_toEuclideanCLM_multivariateGaussian_gen {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    (multivariateGaussian μ S).map (Matrix.toEuclideanCLM (𝕜 := ℝ) M) =
      multivariateGaussian (Matrix.toEuclideanCLM (𝕜 := ℝ) M μ) (M * S * Mᵀ) := by
  have hT : (M * S * Mᵀ).PosSemidef := by
    have := hS.mul_mul_conjTranspose_same M
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hInt : Integrable (fun x : EuclideanSpace ℝ ι => x) (multivariateGaussian μ S) :=
    ProbabilityTheory.IsGaussian.integrable_id
  have hMemLp : MemLp (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) 2
      (multivariateGaussian μ S) := ProbabilityTheory.IsGaussian.memLp_two_id
  refine IsGaussian.ext ?_ ?_
  · simp only [id_eq]
    rw [integral_id_multivariateGaussian, integral_map (by fun_prop) (by fun_prop),
      ContinuousLinearMap.integral_comp_id_comm hInt, integral_id_multivariateGaussian]
  · ext u v
    set_option backward.isDefEq.respectTransparency false in
    have h_adj : ContinuousLinearMap.adjoint (Matrix.toEuclideanCLM (𝕜 := ℝ) M) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) Mᵀ := by
      rw [← ContinuousLinearMap.star_eq_adjoint, ← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (map_star (Matrix.toEuclideanCLM (𝕜 := ℝ)) M).symm
    rw [covarianceBilin_map hMemLp, covarianceBilin_multivariateGaussian hS,
      covarianceBilin_multivariateGaussian hT, h_adj]
    simp only [Matrix.ofLp_toEuclideanCLM]
    have key : ∀ u' v' : ι → ℝ,
        u' ⬝ᵥ (M * S * Mᵀ).mulVec v' = Mᵀ.mulVec u' ⬝ᵥ S.mulVec (Mᵀ.mulVec v') := by
      intro u' v'
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      congr 1; ext i
      change ∑ j, u' j * M j i = ∑ j, M j i * u' j
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    exact (key u.ofLp v.ofLp).symm

private lemma fromBlocks_diag_posSemidef {d₁ d₂ : ℕ}
    {A : Matrix (Fin d₁) (Fin d₁) ℝ} {D : Matrix (Fin d₂) (Fin d₂) ℝ}
    (hA : A.PosSemidef) (hD : D.PosSemidef) :
    (Matrix.fromBlocks A 0 0 D).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hA hD ⊢
  refine ⟨?_, fun z => ?_⟩
  · rw [Matrix.isHermitian_fromBlocks_iff]
    exact ⟨hA.1, by simp, by simp, hD.1⟩
  · have hz : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by ext i; cases i <;> rfl
    conv_rhs => rw [hz, Matrix.fromBlocks_mulVec]
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Matrix.zero_mulVec, add_zero, zero_add, star_trivial]
    exact add_nonneg (hA.2 (z ∘ Sum.inl)) (hD.2 (z ∘ Sum.inr))

private lemma multivariateGaussian_blockDiag_eq_map_prod {d₁ d₂ : ℕ}
    (μ₁ : EuclideanSpace ℝ (Fin d₁)) (μ₂ : EuclideanSpace ℝ (Fin d₂))
    {A : Matrix (Fin d₁) (Fin d₁) ℝ} {D : Matrix (Fin d₂) (Fin d₂) ℝ}
    (hA : A.PosSemidef) (hD : D.PosSemidef) :
    multivariateGaussian (blockVec μ₁ μ₂) (Matrix.fromBlocks A 0 0 D) =
      ((multivariateGaussian μ₁ A).prod (multivariateGaussian μ₂ D)).map
        (blockVecCLE (Fin d₁) (Fin d₂)) := by
  have hAD : (Matrix.fromBlocks A 0 0 D).PosSemidef := fromBlocks_diag_posSemidef hA hD
  let P_prod := (multivariateGaussian μ₁ A).prod (multivariateGaussian μ₂ D)
  let e := (blockVecCLE (Fin d₁) (Fin d₂)).toContinuousLinearMap
  have : IsGaussian P_prod := inferInstance
  have hInt_prod : Integrable
      (fun x : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) => x) P_prod :=
    IsGaussian.integrable_id
  refine IsGaussian.ext ?_ ?_
  · simp only [id_eq]
    rw [integral_id_multivariateGaussian,
      show Measure.map (⇑(blockVecCLE (Fin d₁) (Fin d₂))) P_prod = P_prod.map e from rfl,
      integral_map e.continuous.measurable.aemeasurable
        (f := fun x => x) measurable_id.aestronglyMeasurable,
      e.integral_comp_id_comm hInt_prod,
      show (∫ x, x ∂P_prod) = ∫ x, (x.1, x.2) ∂P_prod from rfl,
      integral_pair hInt_prod.fst hInt_prod.snd]
    have h1 : ∫ p, p.1 ∂P_prod = μ₁ := by
      have hm := MeasureTheory.integral_map (μ := P_prod) (φ := Prod.fst) (f := fun x => x)
        measurable_fst.aemeasurable measurable_id.aestronglyMeasurable
      have hf1 : Measure.map Prod.fst P_prod = multivariateGaussian μ₁ A := Measure.fst_prod
      rw [hf1] at hm
      exact hm.symm.trans integral_id_multivariateGaussian
    have h2 : ∫ p, p.2 ∂P_prod = μ₂ := by
      have hm := MeasureTheory.integral_map (μ := P_prod) (φ := Prod.snd) (f := fun x => x)
        measurable_snd.aemeasurable measurable_id.aestronglyMeasurable
      have hf2 : Measure.map Prod.snd P_prod = multivariateGaussian μ₂ D := Measure.snd_prod
      rw [hf2] at hm
      exact hm.symm.trans integral_id_multivariateGaussian
    rw [h1, h2]; rfl
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_of_isSymm
      isPosSemidef_covarianceBilin.isSymm isPosSemidef_covarianceBilin.isSymm fun u => ?_
    change covarianceBilin (multivariateGaussian (blockVec μ₁ μ₂) (Matrix.fromBlocks A 0 0 D)) u u =
      covarianceBilin (P_prod.map e) u u
    rw [covarianceBilin_multivariateGaussian hAD u u,
      covarianceBilin_self IsGaussian.memLp_two_id u]
    have hdual : (fun z => ⟪u, z⟫) = ⇑(InnerProductSpace.toDual ℝ _ u) := rfl
    rw [hdual, variance_map (InnerProductSpace.toDual ℝ _ u).continuous.aemeasurable
      e.continuous.aemeasurable]
    let L := (InnerProductSpace.toDual ℝ _ u).comp e
    have hL_coe : (⇑(InnerProductSpace.toDual ℝ _ u) ∘ ⇑e) = ⇑L := rfl
    rw [hL_coe, ProbabilityTheory.variance_dual_prod IsGaussian.memLp_two_id IsGaussian.memLp_two_id]
    set u₁ : EuclideanSpace ℝ (Fin d₁) := WithLp.toLp 2 (u.ofLp ∘ Sum.inl)
    set u₂ : EuclideanSpace ℝ (Fin d₂) := WithLp.toLp 2 (u.ofLp ∘ Sum.inr)
    have hL1 : ⇑(L.comp (.inl ℝ _ _)) = fun y => ⟪u₁, y⟫ := by
      ext y
      change ⟪u, blockVec y 0⟫ = ⟪u₁, y⟫
      simp [PiLp.inner_apply, blockVec, u₁, Fintype.sum_sum_type]
    have hL2 : ⇑(L.comp (.inr ℝ _ _)) = fun x => ⟪u₂, x⟫ := by
      ext x
      change ⟪u, blockVec 0 x⟫ = ⟪u₂, x⟫
      simp [PiLp.inner_apply, blockVec, u₂, Fintype.sum_sum_type]
    rw [hL1, hL2, ← covarianceBilin_self IsGaussian.memLp_two_id u₁,
      ← covarianceBilin_self IsGaussian.memLp_two_id u₂,
      covarianceBilin_multivariateGaussian hA, covarianceBilin_multivariateGaussian hD]
    have hu_elim : u.ofLp = Sum.elim u₁.ofLp u₂.ofLp := by
      ext i; cases i <;> rfl
    conv_lhs => rw [hu_elim, Matrix.fromBlocks_mulVec]
    simp [dotProduct, Fintype.sum_sum_type]

/-- PSE Theorem 5.16.
One-direction conditional Gaussian distribution (`Y | X`), requiring only `S_joint.PosSemidef` and
`S_XX.PosDef` (so it applies directly even when `S_YY` or the Schur complement is singular, as in
Theorem 5.17). -/
theorem hasCondDistrib_fst_of_joint_multivariateGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {dY dX : ℕ} {Y : Ω → EuclideanSpace ℝ (Fin dY)} {X : Ω → EuclideanSpace ℝ (Fin dX)}
    {μY : EuclideanSpace ℝ (Fin dY)} {μX : EuclideanSpace ℝ (Fin dX)}
    {S_YY : Matrix (Fin dY) (Fin dY) ℝ} {S_YX : Matrix (Fin dY) (Fin dX) ℝ}
    {S_XY : Matrix (Fin dX) (Fin dY) ℝ} {S_XX : Matrix (Fin dX) (Fin dX) ℝ}
    (hS : (Matrix.fromBlocks S_YY S_YX S_XY S_XX).PosSemidef)
    (hS_XX : S_XX.PosDef)
    (hJoint : HasLaw (fun ω => blockVec (Y ω) (X ω))
      (multivariateGaussian (blockVec μY μX) (Matrix.fromBlocks S_YY S_YX S_XY S_XX)) P) :
    HasCondDistrib Y X
      (mvNormalKernel
        (fun x => μY + matrixToEuclideanCLMRect (S_YX * S_XX⁻¹) (x - μX))
        (S_YY - S_YX * S_XX⁻¹ * S_XY)) P := by
  classical
  have h_symm := hS.isHermitian
  rw [Matrix.isHermitian_fromBlocks_iff] at h_symm
  obtain ⟨_, hYX_XY, _, _⟩ := h_symm
  have hXY_eq : S_XY = S_YXᵀ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← hYX_XY]
  have : Invertible S_XX := hS_XX.isUnit.invertible
  have hSchur_psd : (S_YY - S_YX * S_XX⁻¹ * S_XY).PosSemidef := by
    have hfb := Matrix.PosDef.fromBlocks₂₂ S_YY S_YX hS_XX
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, ← hXY_eq] at hfb
    exact hfb.mp hS
  set M : Matrix (Fin dY) (Fin dX) ℝ := S_YX * S_XX⁻¹
  set S_schur : Matrix (Fin dY) (Fin dY) ℝ := S_YY - S_YX * S_XX⁻¹ * S_XY
  let mX : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dY) :=
    fun x => μY + matrixToEuclideanCLMRect M (x - μX)
  have hmX_meas : Measurable mX := by dsimp only [mX]; fun_prop
  let Lmat : Matrix (Fin dY ⊕ Fin dX) (Fin dY ⊕ Fin dX) ℝ := Matrix.fromBlocks 1 (-M) 0 1
  have hXX_det : IsUnit S_XX.det := isUnit_iff_ne_zero.mpr hS_XX.det_pos.ne'
  have hXX_mul_inv : S_XX * S_XX⁻¹ = 1 := Matrix.mul_nonsing_inv _ hXX_det
  have hXX_inv_mul : S_XX⁻¹ * S_XX = 1 := Matrix.nonsing_inv_mul _ hXX_det
  have hXXinv_T : (S_XX⁻¹)ᵀ = S_XX⁻¹ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hS_XX.inv.isHermitian
  have hMT : Mᵀ = S_XX⁻¹ * S_XY := by
    simp only [M, Matrix.transpose_mul, hXXinv_T, hXY_eq]
  have hLSLT : Lmat * Matrix.fromBlocks S_YY S_YX S_XY S_XX * Lmatᵀ =
      Matrix.fromBlocks S_schur 0 0 S_XX := by
    simp only [Lmat, Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
      Matrix.transpose_neg, Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
      Matrix.neg_mul, Matrix.mul_neg, zero_add]
    congr 1
    · have hMS : M * S_XX = S_YX := by
        simp only [M, Matrix.mul_assoc, hXX_inv_mul, Matrix.mul_one]
      rw [hMS]
      simp [S_schur, M, sub_eq_add_neg]
    · simp only [M, Matrix.mul_assoc, hXX_inv_mul, Matrix.mul_one]
      abel
    · simp only [hMT, ← Matrix.mul_assoc, hXX_mul_inv, Matrix.one_mul]
      abel
  let U : Ω → EuclideanSpace ℝ (Fin dY) := fun ω => Y ω - mX (X ω)
  have hY_meas : AEMeasurable Y P := by
    have h1 := ((blockVecCLE (Fin dY) (Fin dX)).symm.continuous.measurable.fst).comp_aemeasurable
      hJoint.aemeasurable
    exact h1
  have hX_meas : AEMeasurable X P := by
    have h2 := ((blockVecCLE (Fin dY) (Fin dX)).symm.continuous.measurable.snd).comp_aemeasurable
      hJoint.aemeasurable
    exact h2
  have hZ_law : HasLaw (fun ω => blockVec (Y ω) (X ω) - blockVec μY μX)
      (multivariateGaussian 0 (Matrix.fromBlocks S_YY S_YX S_XY S_XX)) P := by
    have hmap : (multivariateGaussian (blockVec μY μX) (Matrix.fromBlocks S_YY S_YX S_XY S_XX)).map
        (fun z => -blockVec μY μX + z) =
        multivariateGaussian 0 (Matrix.fromBlocks S_YY S_YX S_XY S_XX) := by
      rw [multivariateGaussian_map_add_left, neg_add_cancel]
    have hfn : (fun ω => blockVec (Y ω) (X ω) - blockVec μY μX) =
        (fun z => -blockVec μY μX + z) ∘ (fun ω => blockVec (Y ω) (X ω)) := by
      ext ω k; simp [sub_eq_add_neg, add_comm]
    rw [hfn]
    exact HasLaw.comp ⟨(measurable_const_add _).aemeasurable, hmap⟩ hJoint
  have hLZ_pt : ∀ ω, Matrix.toEuclideanCLM (𝕜 := ℝ) Lmat
      (blockVec (Y ω) (X ω) - blockVec μY μX) = blockVec (U ω) (X ω - μX) := by
    intro ω
    ext k
    cases k with
    | inl i =>
      simp only [Matrix.ofLp_toEuclideanCLM, Lmat, WithLp.ofLp_sub, blockVec, WithLp.ofLp_toLp]
      have hsub_elim : (Sum.elim (Y ω).ofLp (X ω).ofLp - Sum.elim μY.ofLp μX.ofLp) =
          Sum.elim (Y ω - μY).ofLp (X ω - μX).ofLp := by
        ext r; cases r <;> rfl
      rw [hsub_elim, Matrix.fromBlocks_mulVec]
      simp only [Sum.elim_inl, Matrix.one_mulVec, Matrix.neg_mulVec, U, mX]
      change (Y ω - μY).ofLp i + -(M.mulVec (X ω - μX).ofLp i) =
        (Y ω).ofLp i - (μY.ofLp i + M.mulVec (X ω - μX).ofLp i)
      simp only [WithLp.ofLp_sub, Pi.sub_apply]
      ring
    | inr j =>
      simp only [Matrix.ofLp_toEuclideanCLM, Lmat, WithLp.ofLp_sub, blockVec, WithLp.ofLp_toLp]
      have hsub_elim : (Sum.elim (Y ω).ofLp (X ω).ofLp - Sum.elim μY.ofLp μX.ofLp) =
          Sum.elim (Y ω - μY).ofLp (X ω - μX).ofLp := by
        ext r; cases r <;> rfl
      rw [hsub_elim, Matrix.fromBlocks_mulVec]
      simp [Sum.elim_inr]
  have hUX_law : P.map (fun ω => blockVec (U ω) (X ω - μX)) =
      ((multivariateGaussian 0 S_schur).prod (multivariateGaussian 0 S_XX)).map
        (blockVecCLE (Fin dY) (Fin dX)) := by
    have hfn : (fun ω => blockVec (U ω) (X ω - μX)) =
        (Matrix.toEuclideanCLM (𝕜 := ℝ) Lmat) ∘
          (fun ω => blockVec (Y ω) (X ω) - blockVec μY μX) :=
      funext fun ω => (hLZ_pt ω).symm
    rw [hfn, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hZ_law.aemeasurable,
      hZ_law.map_eq, map_toEuclideanCLM_multivariateGaussian_gen Lmat 0 hS, map_zero, hLSLT]
    have h00 : blockVec (0 : EuclideanSpace ℝ (Fin dY)) (0 : EuclideanSpace ℝ (Fin dX)) = 0 := by
      ext k; cases k <;> rfl
    rw [← h00]
    exact multivariateGaussian_blockDiag_eq_map_prod 0 0 hSchur_psd hS_XX.posSemidef
  let ψ : EuclideanSpace ℝ (Fin dY ⊕ Fin dX) →
      EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY) :=
    fun z => (μX + ((blockVecCLE (Fin dY) (Fin dX)).symm z).2,
      ((blockVecCLE (Fin dY) (Fin dX)).symm z).1)
  have hψ_meas : Measurable ψ := by dsimp only [ψ]; fun_prop
  have hXU_prod : P.map (fun ω => (X ω, U ω)) =
      (multivariateGaussian μX S_XX).prod (multivariateGaussian 0 S_schur) := by
    have hfn : (fun ω => (X ω, U ω)) = ψ ∘ (fun ω => blockVec (U ω) (X ω - μX)) := by
      ext ω i <;> simp [ψ, blockVecCLE, blockVec]
    have hae_b : AEMeasurable (fun ω => blockVec (U ω) (X ω - μX)) P := by
      have hU_aem : AEMeasurable U P := hY_meas.sub (hmX_meas.comp_aemeasurable hX_meas)
      exact (blockVecCLE (Fin dY) (Fin dX)).continuous.measurable.comp_aemeasurable
        (hU_aem.prodMk (hX_meas.sub_const μX))
    rw [hfn, ← AEMeasurable.map_map_of_aemeasurable hψ_meas.aemeasurable hae_b, hUX_law,
      Measure.map_map hψ_meas (blockVecCLE (Fin dY) (Fin dX)).continuous.measurable]
    have hcomp_ψ : ψ ∘ (blockVecCLE (Fin dY) (Fin dX)) =
        (Prod.map (fun v => μX + v) id) ∘ Prod.swap := by
      ext p <;> simp [ψ]
    rw [hcomp_ψ, ← Measure.map_map (by fun_prop) measurable_swap,
      Measure.prod_swap, ← Measure.map_prod_map _ _ (measurable_const_add μX) measurable_id,
      Measure.map_id, multivariateGaussian_map_add_left, add_zero]
  have hX_map : P.map X = multivariateGaussian μX S_XX := by
    have h1 : (P.map (fun ω => (X ω, U ω))).map Prod.fst = P.map X := by
      have hU_aem : AEMeasurable U P := hY_meas.sub (hmX_meas.comp_aemeasurable hX_meas)
      rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
        (hX_meas.prodMk hU_aem)]
      rfl
    rw [← h1, hXU_prod]
    exact Measure.fst_prod
  refine ⟨hX_meas.prodMk hY_meas, ?_⟩
  rw [hX_map, compProd_mvNormalKernel_eq_map_prod _ hmX_meas S_schur, ← hXU_prod]
  have hU_aem : AEMeasurable U P := hY_meas.sub (hmX_meas.comp_aemeasurable hX_meas)
  have hg_meas : Measurable
      (fun p : EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY) =>
        (p.1, mX p.1 + p.2)) :=
    measurable_fst.prodMk ((hmX_meas.comp measurable_fst).add measurable_snd)
  rw [AEMeasurable.map_map_of_aemeasurable (g := fun p => (p.1, mX p.1 + p.2))
    hg_meas.aemeasurable (hX_meas.prodMk hU_aem)]
  congr 1
  ext ω <;> simp [U]

private lemma hasLaw_swap_blockVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d₁ d₂ : ℕ} {Y : Ω → EuclideanSpace ℝ (Fin d₁)} {X : Ω → EuclideanSpace ℝ (Fin d₂)}
    {μY : EuclideanSpace ℝ (Fin d₁)} {μX : EuclideanSpace ℝ (Fin d₂)}
    {S_YY : Matrix (Fin d₁) (Fin d₁) ℝ} {S_YX : Matrix (Fin d₁) (Fin d₂) ℝ}
    {S_XY : Matrix (Fin d₂) (Fin d₁) ℝ} {S_XX : Matrix (Fin d₂) (Fin d₂) ℝ}
    (hS : (Matrix.fromBlocks S_YY S_YX S_XY S_XX).PosSemidef)
    (hJoint : HasLaw (fun ω => blockVec (Y ω) (X ω))
      (multivariateGaussian (blockVec μY μX) (Matrix.fromBlocks S_YY S_YX S_XY S_XX)) P) :
    (Matrix.fromBlocks S_XX S_XY S_YX S_YY).PosSemidef ∧
      HasLaw (fun ω => blockVec (X ω) (Y ω))
        (multivariateGaussian (blockVec μX μY) (Matrix.fromBlocks S_XX S_XY S_YX S_YY)) P := by
  have hS_swap : (Matrix.fromBlocks S_XX S_XY S_YX S_YY).PosSemidef := by
    have hsub : Matrix.fromBlocks S_XX S_XY S_YX S_YY =
        (Matrix.fromBlocks S_YY S_YX S_XY S_XX).submatrix
          (Equiv.sumComm (Fin d₂) (Fin d₁)) (Equiv.sumComm (Fin d₂) (Fin d₁)) := by
      ext i j; cases i <;> cases j <;> rfl
    rw [hsub]
    exact hS.submatrix (Equiv.sumComm (Fin d₂) (Fin d₁))
  let swapCLE : EuclideanSpace ℝ (Fin d₁ ⊕ Fin d₂) ≃L[ℝ] EuclideanSpace ℝ (Fin d₂ ⊕ Fin d₁) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun z => WithLp.toLp 2 (z.ofLp ∘ Equiv.sumComm (Fin d₂) (Fin d₁))
        invFun := fun w => WithLp.toLp 2 (w.ofLp ∘ Equiv.sumComm (Fin d₁) (Fin d₂))
        map_add' := fun a b => by ext i; cases i <;> rfl
        map_smul' := fun c a => by ext i; cases i <;> rfl
        left_inv := fun z => by ext i; cases i <;> rfl
        right_inv := fun w => by ext i; cases i <;> rfl }
  let eSwap : EuclideanSpace ℝ (Fin d₁ ⊕ Fin d₂) →L[ℝ] EuclideanSpace ℝ (Fin d₂ ⊕ Fin d₁) :=
    swapCLE.toContinuousLinearMap
  have hswap_mvg : (multivariateGaussian (blockVec μY μX)
        (Matrix.fromBlocks S_YY S_YX S_XY S_XX)).map eSwap =
      multivariateGaussian (blockVec μX μY) (Matrix.fromBlocks S_XX S_XY S_YX S_YY) := by
    have hInt : Integrable (fun z : EuclideanSpace ℝ (Fin d₁ ⊕ Fin d₂) => z)
        (multivariateGaussian (blockVec μY μX) (Matrix.fromBlocks S_YY S_YX S_XY S_XX)) :=
      IsGaussian.integrable_id
    have hMem : MemLp (id : EuclideanSpace ℝ (Fin d₁ ⊕ Fin d₂) → _) 2
        (multivariateGaussian (blockVec μY μX) (Matrix.fromBlocks S_YY S_YX S_XY S_XX)) :=
      IsGaussian.memLp_two_id
    refine IsGaussian.ext ?_ ?_
    · simp only [id_eq]
      rw [integral_map eSwap.continuous.measurable.aemeasurable
          (f := fun x => x) measurable_id.aestronglyMeasurable,
        eSwap.integral_comp_id_comm hInt,
        integral_id_multivariateGaussian, integral_id_multivariateGaussian]
      ext i; cases i <;> rfl
    · ext u v
      have hadj : ∀ (z : EuclideanSpace ℝ (Fin d₂ ⊕ Fin d₁))
          (w : EuclideanSpace ℝ (Fin d₁ ⊕ Fin d₂)),
          ⟪z, eSwap w⟫ = ⟪swapCLE.symm z, w⟫ := by
        intro z w
        simp [PiLp.inner_apply, eSwap, swapCLE, Fintype.sum_sum_type, add_comm]
      have hadj_clm : ∀ z : EuclideanSpace ℝ (Fin d₂ ⊕ Fin d₁),
          ContinuousLinearMap.adjoint eSwap z = swapCLE.symm z := by
        intro z
        apply ext_inner_right ℝ; intro w
        rw [ContinuousLinearMap.adjoint_inner_left, ← hadj z w]
      rw [covarianceBilin_map hMem, covarianceBilin_multivariateGaussian hS,
        covarianceBilin_multivariateGaussian hS_swap, hadj_clm u, hadj_clm v]
      have h1 : (swapCLE.symm u).ofLp = u.ofLp ∘ Equiv.sumComm (Fin d₁) (Fin d₂) := rfl
      have h2 : (swapCLE.symm v).ofLp = v.ofLp ∘ Equiv.sumComm (Fin d₁) (Fin d₂) := rfl
      rw [h1, h2]
      have hu : u.ofLp = Sum.elim (u.ofLp ∘ Sum.inl) (u.ofLp ∘ Sum.inr) := by
        ext i; cases i <;> rfl
      have hv : v.ofLp = Sum.elim (v.ofLp ∘ Sum.inl) (v.ofLp ∘ Sum.inr) := by
        ext i; cases i <;> rfl
      have hus : (u.ofLp ∘ Equiv.sumComm (Fin d₁) (Fin d₂)) =
          Sum.elim (u.ofLp ∘ Sum.inr) (u.ofLp ∘ Sum.inl) := by
        ext i; cases i <;> rfl
      have hvs : (v.ofLp ∘ Equiv.sumComm (Fin d₁) (Fin d₂)) =
          Sum.elim (v.ofLp ∘ Sum.inr) (v.ofLp ∘ Sum.inl) := by
        ext i; cases i <;> rfl
      rw [hus, hvs]
      conv_rhs => rw [hu, hv]
      simp only [Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type,
        Sum.elim_inl, Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.add_apply,
        mul_add, Finset.sum_add_distrib]
      ring
  have hfn : (fun ω => blockVec (X ω) (Y ω)) = eSwap ∘ (fun ω => blockVec (Y ω) (X ω)) := by
    ext ω i; cases i <;> simp [eSwap, swapCLE, blockVec]
  refine ⟨hS_swap, ?_⟩
  rw [hfn]
  exact HasLaw.comp ⟨eSwap.continuous.measurable.aemeasurable, hswap_mvg⟩ hJoint

/-- PSE Theorem 5.16.
Conditional distributions of jointly multivariate normal subvectors `(Y, X)` under
`S_joint.PosSemidef`, `S_YY.PosDef`, and `S_XX.PosDef`:
- `Y | X ~ N(μY + S_YX S_XX⁻¹ (X - μX), S_YY - S_YX S_XX⁻¹ S_XY)`,
- `X | Y ~ N(μX + S_XY S_YY⁻¹ (Y - μY), S_XX - S_XY S_YY⁻¹ S_YX)`. -/
theorem theorem_5_16 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {dY dX : ℕ} {Y : Ω → EuclideanSpace ℝ (Fin dY)} {X : Ω → EuclideanSpace ℝ (Fin dX)}
    {μY : EuclideanSpace ℝ (Fin dY)} {μX : EuclideanSpace ℝ (Fin dX)}
    {S_YY : Matrix (Fin dY) (Fin dY) ℝ} {S_YX : Matrix (Fin dY) (Fin dX) ℝ}
    {S_XY : Matrix (Fin dX) (Fin dY) ℝ} {S_XX : Matrix (Fin dX) (Fin dX) ℝ}
    (hS : (Matrix.fromBlocks S_YY S_YX S_XY S_XX).PosSemidef)
    (hS_YY : S_YY.PosDef) (hS_XX : S_XX.PosDef)
    (hJoint : HasLaw (fun ω => blockVec (Y ω) (X ω))
      (multivariateGaussian (blockVec μY μX) (Matrix.fromBlocks S_YY S_YX S_XY S_XX)) P) :
    HasCondDistrib Y X
      (mvNormalKernel
        (fun x => μY + matrixToEuclideanCLMRect (S_YX * S_XX⁻¹) (x - μX))
        (S_YY - S_YX * S_XX⁻¹ * S_XY)) P ∧
    HasCondDistrib X Y
      (mvNormalKernel
        (fun y => μX + matrixToEuclideanCLMRect (S_XY * S_YY⁻¹) (y - μY))
        (S_XX - S_XY * S_YY⁻¹ * S_YX)) P := by
  obtain ⟨hS_swap, hJoint_swap⟩ := hasLaw_swap_blockVec hS hJoint
  exact ⟨hasCondDistrib_fst_of_joint_multivariateGaussian hS hS_XX hJoint,
    hasCondDistrib_fst_of_joint_multivariateGaussian hS_swap hS_YY hJoint_swap⟩

/-- PSE Theorem 5.16.
Conditional law of `X` given `Y` under `S_YY.PosDef` alone (`X | Y` requires
only `Σ_YY > 0`): `X | Y ~ N(μX + S_XY S_YY⁻¹ (Y - μY), S_XX - S_XY S_YY⁻¹ S_YX)`. The companion
half `Y | X` under `S_XX.PosDef` alone is `hasCondDistrib_fst_of_joint_multivariateGaussian`. -/
theorem theorem_5_16_snd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {dY dX : ℕ} {Y : Ω → EuclideanSpace ℝ (Fin dY)} {X : Ω → EuclideanSpace ℝ (Fin dX)}
    {μY : EuclideanSpace ℝ (Fin dY)} {μX : EuclideanSpace ℝ (Fin dX)}
    {S_YY : Matrix (Fin dY) (Fin dY) ℝ} {S_YX : Matrix (Fin dY) (Fin dX) ℝ}
    {S_XY : Matrix (Fin dX) (Fin dY) ℝ} {S_XX : Matrix (Fin dX) (Fin dX) ℝ}
    (hS : (Matrix.fromBlocks S_YY S_YX S_XY S_XX).PosSemidef)
    (hS_YY : S_YY.PosDef)
    (hJoint : HasLaw (fun ω => blockVec (Y ω) (X ω))
      (multivariateGaussian (blockVec μY μX) (Matrix.fromBlocks S_YY S_YX S_XY S_XX)) P) :
    HasCondDistrib X Y
      (mvNormalKernel
        (fun y => μX + matrixToEuclideanCLMRect (S_XY * S_YY⁻¹) (y - μY))
        (S_XX - S_XY * S_YY⁻¹ * S_YX)) P := by
  obtain ⟨hS_swap, hJoint_swap⟩ := hasLaw_swap_blockVec hS hJoint
  exact hasCondDistrib_fst_of_joint_multivariateGaussian hS_swap hS_YY hJoint_swap

/-- PSE Theorem 5.17.
Hierarchical (conjugate) multivariate normal model: if `X ~ N(μ, S_XX)`,
`Y | X ~ N(X, S_YY)` (`mvNormalKernel id S_YY`), `S_XX.PosSemidef`, `S_YY.PosSemidef`, and
`(S_YY + S_XX).PosDef`, then:
1. `(Y, X) ~ N((μ, μ), [[S_YY + S_XX, S_XX], [S_XX, S_XX]])`, and
2. `X | Y ~ N(S_YY (S_YY + S_XX)⁻¹ μ + S_XX (S_YY + S_XX)⁻¹ Y, S_XX - S_XX (S_YY + S_XX)⁻¹ S_XX)`. -/
theorem theorem_5_17 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {Y X : Ω → EuclideanSpace ℝ (Fin d)}
    {μ : EuclideanSpace ℝ (Fin d)}
    {S_YY S_XX : Matrix (Fin d) (Fin d) ℝ}
    (hS_YY : S_YY.PosSemidef) (hS_XX : S_XX.PosSemidef)
    (hSum : (S_YY + S_XX).PosDef)
    (hX : HasLaw X (multivariateGaussian μ S_XX) P)
    (hYX : HasCondDistrib Y X (mvNormalKernel id S_YY) P) :
    HasLaw (fun ω => blockVec (Y ω) (X ω))
      (multivariateGaussian (blockVec μ μ)
        (Matrix.fromBlocks (S_YY + S_XX) S_XX S_XX S_XX)) P ∧
    HasCondDistrib X Y
      (mvNormalKernel
        (fun y => matrixToEuclideanCLMRect (S_YY * (S_YY + S_XX)⁻¹) μ +
          matrixToEuclideanCLMRect (S_XX * (S_YY + S_XX)⁻¹) y)
        (S_XX - S_XX * (S_YY + S_XX)⁻¹ * S_XX)) P := by
  classical
  have hXY_map : P.map (fun ω => (X ω, Y ω)) =
      ((multivariateGaussian μ S_XX).prod (multivariateGaussian 0 S_YY)).map
        (fun p => (p.1, p.1 + p.2)) := by
    rw [hYX.map_eq, hX.map_eq, compProd_mvNormalKernel_eq_map_prod _ measurable_id S_YY]
    rfl
  let Amat : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ := Matrix.fromBlocks 1 1 1 0
  have hA_mean : Matrix.toEuclideanCLM (𝕜 := ℝ) Amat (blockVec μ 0) = blockVec μ μ := by
    ext k; cases k <;> simp [Amat, blockVec, Matrix.fromBlocks_mulVec]
  have hA_cov : Amat * Matrix.fromBlocks S_XX 0 0 S_YY * Amatᵀ =
      Matrix.fromBlocks (S_YY + S_XX) S_XX S_XX S_XX := by
    simp only [Amat, Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
      Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
      add_zero, zero_add]
    rw [add_comm S_XX S_YY]
  have hdiag : (Matrix.fromBlocks S_XX 0 0 S_YY).PosSemidef :=
    fromBlocks_diag_posSemidef hS_XX hS_YY
  have hJoint : HasLaw (fun ω => blockVec (Y ω) (X ω))
      (multivariateGaussian (blockVec μ μ)
        (Matrix.fromBlocks (S_YY + S_XX) S_XX S_XX S_XX)) P := by
    have hae : AEMeasurable (fun ω => blockVec (Y ω) (X ω)) P :=
      (blockVecCLE (Fin d) (Fin d)).continuous.measurable.comp_aemeasurable
        (hYX.aemeasurable_snd.prodMk hYX.aemeasurable_fst)
    refine ⟨hae, ?_⟩
    let φ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d ⊕ Fin d) := fun p => blockVec p.2 p.1
    have hφ_meas : Measurable φ :=
      (blockVecCLE (Fin d) (Fin d)).continuous.measurable.comp measurable_swap
    have hfn : (fun ω => blockVec (Y ω) (X ω)) = φ ∘ (fun ω => (X ω, Y ω)) := rfl
    rw [hfn, ← AEMeasurable.map_map_of_aemeasurable hφ_meas.aemeasurable hYX.aemeasurable,
      hXY_map, Measure.map_map hφ_meas (by fun_prop)]
    have hcomp_A : φ ∘ (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
          (p.1, p.1 + p.2)) =
        (Matrix.toEuclideanCLM (𝕜 := ℝ) Amat) ∘ (blockVecCLE (Fin d) (Fin d)) := by
      ext p k
      cases k <;> simp [φ, Amat, blockVec, blockVecCLE,
        Matrix.fromBlocks_mulVec, WithLp.ofLp_add]
    rw [hcomp_A, ← Measure.map_map (by fun_prop)
        (blockVecCLE (Fin d) (Fin d)).continuous.measurable,
      ← multivariateGaussian_blockDiag_eq_map_prod μ 0 hS_XX hS_YY,
      map_toEuclideanCLM_multivariateGaussian_gen Amat (blockVec μ 0) hdiag,
      hA_mean, hA_cov]
  refine ⟨hJoint, ?_⟩
  have hS_joint : (Matrix.fromBlocks (S_YY + S_XX) S_XX S_XX S_XX).PosSemidef := by
    rw [← hA_cov, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hdiag.mul_mul_conjTranspose_same Amat
  obtain ⟨hS_swap, hJoint_swap⟩ := hasLaw_swap_blockVec hS_joint hJoint
  have hcond := hasCondDistrib_fst_of_joint_multivariateGaussian hS_swap hSum hJoint_swap
  have hSum_det : IsUnit (S_YY + S_XX).det := isUnit_iff_ne_zero.mpr hSum.det_pos.ne'
  have hSum_mul_inv : (S_YY + S_XX) * (S_YY + S_XX)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hSum_det
  have hmean_eq : (fun y : EuclideanSpace ℝ (Fin d) =>
        μ + matrixToEuclideanCLMRect (S_XX * (S_YY + S_XX)⁻¹) (y - μ)) =
      fun y => matrixToEuclideanCLMRect (S_YY * (S_YY + S_XX)⁻¹) μ +
        matrixToEuclideanCLMRect (S_XX * (S_YY + S_XX)⁻¹) y := by
    ext y i
    simp only [WithLp.ofLp_add, ofLp_matrixToEuclideanCLMRect, WithLp.ofLp_sub]
    have hId : (1 : Matrix (Fin d) (Fin d) ℝ).mulVec μ.ofLp =
        (S_YY * (S_YY + S_XX)⁻¹).mulVec μ.ofLp + (S_XX * (S_YY + S_XX)⁻¹).mulVec μ.ofLp := by
      rw [← Matrix.add_mulVec, ← Matrix.add_mul, hSum_mul_inv]
    have hId_i := congrFun hId i
    simp only [Matrix.one_mulVec, Pi.add_apply] at hId_i
    have hsub_mv : (S_XX * (S_YY + S_XX)⁻¹).mulVec (y.ofLp - μ.ofLp) i =
        (S_XX * (S_YY + S_XX)⁻¹).mulVec y.ofLp i - (S_XX * (S_YY + S_XX)⁻¹).mulVec μ.ofLp i := by
      rw [Matrix.mulVec_sub]; rfl
    simp only [Pi.add_apply]
    linarith [hId_i, hsub_mv]
  rwa [hmean_eq] at hcond

end Hansen_PSE.Ch05
