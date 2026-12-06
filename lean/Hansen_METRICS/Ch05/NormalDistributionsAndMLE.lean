import Hansen_PSE.Common.StudentT
import Hansen_PSE.Common.NoncentralChiSq
import Hansen_PSE.Common.MultivariateGaussian
import Hansen_PSE.Ch05.UnivariateNormalAndMills
import Hansen_PSE.Ch05.MultivariateNormal
import Hansen_PSE.Ch05.QuadraticFormsAndRatios
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
ECON Chapter 5, Part 1: Normal Distributions, Linear CEF, MLE, and OLS Moments.

Formalizes Sections 5.2-5.6 of Bruce E. Hansen (2022), *Econometrics*, Chapter 5:
- `theorem_5_1` (`Theorem 5.1`: univariate standard normal moments),
- `theorem_5_2` (`Theorem 5.2`: affine transformation of a multivariate normal),
- `theorem_5_3` (`Theorem 5.3`: eight properties of the multivariate normal distribution),
- `result_5_4_joint_normality_implies_normal` (`Result 5.4`: joint normality implies a normal linear CEF),
- `result_5_5_normal_regression_maximum_likelihood` (`Result 5.5`: normal regression MLEs equal OLS),
- `result_5_5_maximized_log_likelihood` (`Result 5.5`: maximized log-likelihood closed form),
- `theorem_5_4` (`Theorem 5.4`: exact conditional normal distribution of OLS),
- `result_5_6_conditional_distribution_ols_coefficient` (`Result 5.6`: conditional law of a single OLS coefficient),
- `theorem_5_5` (`Theorem 5.5`, Kinal 1980: unconditional OLS moment existence threshold `r < n - k + 1`).
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Real Matrix
open Hansen_PSE.Common
open scoped ENNReal NNReal Topology RealInnerProductSpace Nat

namespace Hansen_METRICS.Ch05

/-! ### Univariate and Multivariate Normal Distributions & Linear CEF (Sections 5.2-5.4) -/

/-- ECON Theorem 5.1.
Moments of a standard normal random variable `Z ~ N(0, 1)`:
(1) all integer moments `Z ^ m` are integrable,
(2) all odd moments `𝔼[Z ^ (2 * m + 1)] = 0`,
(3) even moments `𝔼[Z ^ (2 * m)] = (2 * m - 1)‼` for `1 ≤ m`, and
(4) absolute real moments `𝔼[|Z| ^ r] = 2 ^ (r / 2) / √π * Γ((r + 1) / 2)` for `0 < r`. -/
theorem theorem_5_1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P) :
    (∀ m : ℕ, Integrable (fun ω => Z ω ^ m) P) ∧
      (∀ m : ℕ, ∫ ω, Z ω ^ (2 * m + 1) ∂P = 0) ∧
      (∀ m : ℕ, 1 ≤ m → ∫ ω, Z ω ^ (2 * m) ∂P = ((2 * m - 1)‼ : ℝ)) ∧
      (∀ r : ℝ, 0 < r → Integrable (fun ω => |Z ω| ^ r) P ∧
        ∫ ω, |Z ω| ^ r ∂P =
          (2 : ℝ) ^ (r / 2) / Real.sqrt Real.pi * Real.Gamma ((r + 1) / 2)) := by
  have : IsProbabilityMeasure (P.map Z) := by rw [hZ.map_eq]; infer_instance
  have : IsProbabilityMeasure P := P.isProbabilityMeasure_of_map hZ.aemeasurable
  have hint_id : ∀ m : ℕ, Integrable (fun x : ℝ => x ^ m) (gaussianReal 0 1) := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hmem : MemLp (id : ℝ → ℝ) (m : ℝ≥0) (gaussianReal 0 1) := memLp_id_gaussianReal m
      exact Integrable.mono' (hmem.integrable_norm_pow hm.ne') (by fun_prop)
        (ae_of_all _ fun x => by simp)
  have h1 : ∀ m : ℕ, Integrable (fun ω => Z ω ^ m) P := by
    intro m
    have hm : Integrable (fun x : ℝ => x ^ m) (P.map Z) := by rw [hZ.map_eq]; exact hint_id m
    exact (integrable_map_measure hm.aestronglyMeasurable hZ.aemeasurable).mp hm
  have h2 : ∀ m : ℕ, ∫ ω, Z ω ^ (2 * m + 1) ∂P = 0 := by
    intro m
    have hpull := integral_map hZ.aemeasurable (f := fun x : ℝ => x ^ (2 * m + 1))
      (by fun_prop : Measurable fun x : ℝ => x ^ (2 * m + 1)).aestronglyMeasurable
    rw [hZ.map_eq] at hpull
    rw [← hpull]
    have hsym : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
      simpa using gaussianReal_map_neg (μ := 0) (v := 1)
    have hneg := integral_map (μ := gaussianReal 0 1)
      (measurable_neg : Measurable fun x : ℝ => -x).aemeasurable
      (by fun_prop : Measurable fun x : ℝ => x ^ (2 * m + 1)).aestronglyMeasurable
    rw [hsym] at hneg
    have hodd : (fun x : ℝ => (-x) ^ (2 * m + 1)) = fun x => -(x ^ (2 * m + 1)) := by
      ext x; exact Odd.neg_pow ⟨m, rfl⟩ x
    rw [hodd, integral_neg] at hneg
    linarith
  have h3 : ∀ m : ℕ, 1 ≤ m → ∫ ω, Z ω ^ (2 * m) ∂P = ((2 * m - 1)‼ : ℝ) := by
    intro m _hm
    have hpull := integral_map hZ.aemeasurable (f := fun x : ℝ => x ^ (2 * m))
      (by fun_prop : Measurable fun x : ℝ => x ^ (2 * m)).aestronglyMeasurable
    rw [hZ.map_eq] at hpull
    exact hpull.symm.trans (Hansen_PSE.Ch05.theorem_5_6 m)
  have h4 : ∀ r : ℝ, 0 < r → Integrable (fun ω => |Z ω| ^ r) P ∧
      ∫ ω, |Z ω| ^ r ∂P =
        (2 : ℝ) ^ (r / 2) / Real.sqrt Real.pi * Real.Gamma ((r + 1) / 2) := by
    intro r hr
    obtain ⟨hint_r, hval_r⟩ := Hansen_PSE.Ch05.theorem_5_4 hr
    have hmeas_r : Measurable (fun x : ℝ => |x| ^ r) :=
      (measurable_id.abs).pow_const r
    have hint_map : Integrable (fun x : ℝ => |x| ^ r) (P.map Z) := by
      rwa [hZ.map_eq]
    refine ⟨(integrable_map_measure hint_map.aestronglyMeasurable hZ.aemeasurable).mp hint_map, ?_⟩
    have hpull := integral_map hZ.aemeasurable hmeas_r.aestronglyMeasurable
    rw [hZ.map_eq] at hpull
    exact hpull.symm.trans hval_r
  exact ⟨h1, h2, h3, h4⟩

/-- ECON Theorem 5.2.
Affine transformation of a multivariate normal vector (allowing singular covariance `S`): if
`S.PosSemidef` and `X ~ N(μ, S)`, then `a + B X ~ N(a + B μ, B S Bᵀ)`. -/
theorem theorem_5_2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {q k : ℕ} (a : EuclideanSpace ℝ (Fin q)) (B : Matrix (Fin q) (Fin k) ℝ)
    {μ : EuclideanSpace ℝ (Fin k)} {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosSemidef)
    {X : Ω → EuclideanSpace ℝ (Fin k)} (hX : HasLaw X (multivariateGaussian μ S) P) :
    HasLaw (fun ω => a + ProbabilityTheory.matrixToEuclideanCLMRect B (X ω))
      (multivariateGaussian (a + ProbabilityTheory.matrixToEuclideanCLMRect B μ) (B * S * Bᵀ)) P :=
  Hansen_PSE.Ch05.theorem_5_15_hasLaw a B hS hX

private lemma multivariateGaussian_map_fst_blockVec {d₁ d₂ : ℕ}
    (μ₁ : EuclideanSpace ℝ (Fin d₁)) (μ₂ : EuclideanSpace ℝ (Fin d₂))
    {S₁₁ : Matrix (Fin d₁) (Fin d₁) ℝ} {S₁₂ : Matrix (Fin d₁) (Fin d₂) ℝ}
    {S₂₁ : Matrix (Fin d₂) (Fin d₁) ℝ} {S₂₂ : Matrix (Fin d₂) (Fin d₂) ℝ}
    (hS : (Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂).PosSemidef) (h11 : S₁₁.PosSemidef) :
    let L : EuclideanSpace ℝ (Fin d₁ ⊕ Fin d₂) →L[ℝ] EuclideanSpace ℝ (Fin d₁) :=
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d₁)) (EuclideanSpace ℝ (Fin d₂))).comp
        (Hansen_PSE.Ch05.blockVecCLE (Fin d₁) (Fin d₂)).symm.toContinuousLinearMap
    (multivariateGaussian (Hansen_PSE.Ch05.blockVec μ₁ μ₂)
        (Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂)).map L =
      multivariateGaussian μ₁ S₁₁ := by
  intro L
  apply IsGaussian.ext
  · simp only [id_eq, integral_id_multivariateGaussian]
    rw [L.integral_id_map IsGaussian.integrable_id, integral_id_multivariateGaussian]
    ext i; simp [L, Hansen_PSE.Ch05.blockVecCLE, Hansen_PSE.Ch05.blockVec]
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun (Fin d₁) ℝ).toBasis fun i j => ?_
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covariance_map (by fun_prop) (by fun_prop) L.continuous.measurable.aemeasurable]
    have hcomp : ∀ r : Fin d₁,
        (fun u => ⟪(EuclideanSpace.basisFun (Fin d₁) ℝ).toBasis r, u⟫) ∘ ⇑L =
          fun z => z (Sum.inl r) := by
      intro r; ext z; simp [L, Hansen_PSE.Ch05.blockVecCLE, PiLp.inner_apply]
    rw [hcomp i, hcomp j, covariance_eval_multivariateGaussian hS,
      covarianceBilin_multivariateGaussian h11]
    simp

private lemma multivariateGaussian_map_snd_blockVec {d₁ d₂ : ℕ}
    (μ₁ : EuclideanSpace ℝ (Fin d₁)) (μ₂ : EuclideanSpace ℝ (Fin d₂))
    {S₁₁ : Matrix (Fin d₁) (Fin d₁) ℝ} {S₁₂ : Matrix (Fin d₁) (Fin d₂) ℝ}
    {S₂₁ : Matrix (Fin d₂) (Fin d₁) ℝ} {S₂₂ : Matrix (Fin d₂) (Fin d₂) ℝ}
    (hS : (Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂).PosSemidef) (h22 : S₂₂.PosSemidef) :
    let L : EuclideanSpace ℝ (Fin d₁ ⊕ Fin d₂) →L[ℝ] EuclideanSpace ℝ (Fin d₂) :=
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d₁)) (EuclideanSpace ℝ (Fin d₂))).comp
        (Hansen_PSE.Ch05.blockVecCLE (Fin d₁) (Fin d₂)).symm.toContinuousLinearMap
    (multivariateGaussian (Hansen_PSE.Ch05.blockVec μ₁ μ₂)
        (Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂)).map L =
      multivariateGaussian μ₂ S₂₂ := by
  intro L
  apply IsGaussian.ext
  · simp only [id_eq, integral_id_multivariateGaussian]
    rw [L.integral_id_map IsGaussian.integrable_id, integral_id_multivariateGaussian]
    ext j; simp [L, Hansen_PSE.Ch05.blockVecCLE, Hansen_PSE.Ch05.blockVec]
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun (Fin d₂) ℝ).toBasis fun i j => ?_
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covariance_map (by fun_prop) (by fun_prop) L.continuous.measurable.aemeasurable]
    have hcomp : ∀ r : Fin d₂,
        (fun u => ⟪(EuclideanSpace.basisFun (Fin d₂) ℝ).toBasis r, u⟫) ∘ ⇑L =
          fun z => z (Sum.inr r) := by
      intro r; ext z; simp [L, Hansen_PSE.Ch05.blockVecCLE, PiLp.inner_apply]
    rw [hcomp i, hcomp j, covariance_eval_multivariateGaussian hS,
      covarianceBilin_multivariateGaussian h22]
    simp

/-- ECON Theorem 5.3.
Orthogonal-projection residual form of Theorem 5.3(8) requiring only `S_XX.PosDef` (allowing
singular `S_YY` or singular Schur complement): for jointly Gaussian `(Y, X)` with block covariance
`[[S_YY, S_YX], [S_XY, S_XX]]`, the linear projection residual
`U = Y - μY - S_YX S_XX⁻¹ (X - μX)` is independent of `X` with law
`N(0, S_YY - S_YX S_XX⁻¹ S_XY)`, and `Y | X` has conditional Gaussian kernel `mvNormalKernel`. -/
private theorem theorem_5_3_item_8_residual {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {dY dX : ℕ} {Y : Ω → EuclideanSpace ℝ (Fin dY)} {X : Ω → EuclideanSpace ℝ (Fin dX)}
    {μY : EuclideanSpace ℝ (Fin dY)} {μX : EuclideanSpace ℝ (Fin dX)}
    {S_YY : Matrix (Fin dY) (Fin dY) ℝ} {S_YX : Matrix (Fin dY) (Fin dX) ℝ}
    {S_XY : Matrix (Fin dX) (Fin dY) ℝ} {S_XX : Matrix (Fin dX) (Fin dX) ℝ}
    (hS : (Matrix.fromBlocks S_YY S_YX S_XY S_XX).PosSemidef)
    (hS_XX : S_XX.PosDef)
    (hJoint : HasLaw (fun ω => Hansen_PSE.Ch05.blockVec (Y ω) (X ω))
      (multivariateGaussian (Hansen_PSE.Ch05.blockVec μY μX)
        (Matrix.fromBlocks S_YY S_YX S_XY S_XX)) P) :
    let U : Ω → EuclideanSpace ℝ (Fin dY) :=
      fun ω => Y ω - μY - ProbabilityTheory.matrixToEuclideanCLMRect (S_YX * S_XX⁻¹) (X ω - μX)
    IndepFun U X P ∧
      HasLaw U (multivariateGaussian 0 (S_YY - S_YX * S_XX⁻¹ * S_XY)) P ∧
      HasCondDistrib Y X
        (Hansen_PSE.Ch05.mvNormalKernel
          (fun x => μY + ProbabilityTheory.matrixToEuclideanCLMRect (S_YX * S_XX⁻¹) (x - μX))
          (S_YY - S_YX * S_XX⁻¹ * S_XY)) P := by
  classical
  intro U
  have : IsProbabilityMeasure (P.map (fun ω => Hansen_PSE.Ch05.blockVec (Y ω) (X ω))) := by
    rw [hJoint.map_eq]; infer_instance
  have : IsProbabilityMeasure P := P.isProbabilityMeasure_of_map hJoint.aemeasurable
  have hcond := Hansen_PSE.Ch05.hasCondDistrib_fst_of_joint_multivariateGaussian hS hS_XX hJoint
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
  set M_reg : Matrix (Fin dY) (Fin dX) ℝ := S_YX * S_XX⁻¹
  set S_schur : Matrix (Fin dY) (Fin dY) ℝ := S_YY - S_YX * S_XX⁻¹ * S_XY
  have hXX_det : IsUnit S_XX.det := isUnit_iff_ne_zero.mpr hS_XX.det_pos.ne'
  have hXX_mul_inv : S_XX * S_XX⁻¹ = 1 := Matrix.mul_nonsing_inv _ hXX_det
  have hXX_inv_mul : S_XX⁻¹ * S_XX = 1 := Matrix.nonsing_inv_mul _ hXX_det
  have hXXinv_T : (S_XX⁻¹)ᵀ = S_XX⁻¹ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hS_XX.inv.isHermitian
  have hMT : M_regᵀ = S_XX⁻¹ * S_XY := by
    simp only [M_reg, Matrix.transpose_mul, hXXinv_T, hXY_eq]
  let Lmat : Matrix (Fin dY ⊕ Fin dX) (Fin dY ⊕ Fin dX) ℝ := Matrix.fromBlocks 1 (-M_reg) 0 1
  have hLSLT : Lmat * Matrix.fromBlocks S_YY S_YX S_XY S_XX * Lmatᵀ =
      Matrix.fromBlocks S_schur 0 0 S_XX := by
    simp only [Lmat, Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
      Matrix.transpose_neg, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
      Matrix.zero_mul, Matrix.mul_zero, Matrix.neg_mul, Matrix.mul_neg, zero_add]
    congr 1
    · have hMS : M_reg * S_XX = S_YX := by
        simp only [M_reg, Matrix.mul_assoc, hXX_inv_mul, Matrix.mul_one]
      rw [hMS]; simp [S_schur, M_reg, sub_eq_add_neg]
    · simp only [M_reg, Matrix.mul_assoc, hXX_inv_mul, Matrix.mul_one]; abel
    · simp only [hMT, ← Matrix.mul_assoc, hXX_mul_inv, Matrix.one_mul]; abel
  have hS_diag : (Matrix.fromBlocks S_schur 0 0 S_XX).PosSemidef := by
    rw [← hLSLT, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hS.mul_mul_conjTranspose_same Lmat
  let shift : EuclideanSpace ℝ (Fin dY ⊕ Fin dX) :=
    -(Matrix.toEuclideanCLM (𝕜 := ℝ) Lmat (Hansen_PSE.Ch05.blockVec μY μX)) +
      Hansen_PSE.Ch05.blockVec 0 μX
  let aff : EuclideanSpace ℝ (Fin dY ⊕ Fin dX) → EuclideanSpace ℝ (Fin dY ⊕ Fin dX) :=
    fun z => shift + Matrix.toEuclideanCLM (𝕜 := ℝ) Lmat z
  have haff_pt : ∀ ω, aff (Hansen_PSE.Ch05.blockVec (Y ω) (X ω)) =
      Hansen_PSE.Ch05.blockVec (U ω) (X ω) := by
    intro ω
    ext k
    cases k with
    | inl i =>
      simp only [aff, shift, WithLp.ofLp_add, WithLp.ofLp_neg, Matrix.ofLp_toEuclideanCLM,
        Hansen_PSE.Ch05.blockVec, WithLp.ofLp_toLp, Lmat, Matrix.fromBlocks_mulVec,
        Sum.elim_inl, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.one_mulVec, Matrix.neg_mulVec, U,
        WithLp.ofLp_sub, ProbabilityTheory.ofLp_matrixToEuclideanCLMRect,
        WithLp.ofLp_zero, Pi.zero_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
      have hm_sub : M_reg *ᵥ ((X ω).ofLp - μX.ofLp) = M_reg *ᵥ (X ω).ofLp - M_reg *ᵥ μX.ofLp :=
        Matrix.mulVec_sub M_reg (X ω).ofLp μX.ofLp
      have hm_i := congrFun hm_sub i
      simp only [Pi.sub_apply] at hm_i
      dsimp only [M_reg] at hm_i
      linarith
    | inr j =>
      simp [aff, shift, Hansen_PSE.Ch05.blockVec, Lmat, Matrix.fromBlocks_mulVec]
  have haff_map : (multivariateGaussian (Hansen_PSE.Ch05.blockVec μY μX)
      (Matrix.fromBlocks S_YY S_YX S_XY S_XX)).map aff =
      multivariateGaussian (Hansen_PSE.Ch05.blockVec 0 μX) (Matrix.fromBlocks S_schur 0 0 S_XX) := by
    have hInt : Integrable (fun z : EuclideanSpace ℝ (Fin dY ⊕ Fin dX) => z)
        (multivariateGaussian (Hansen_PSE.Ch05.blockVec μY μX)
          (Matrix.fromBlocks S_YY S_YX S_XY S_XX)) := IsGaussian.integrable_id
    have hMem : MemLp (id : EuclideanSpace ℝ (Fin dY ⊕ Fin dX) → _) 2
        (multivariateGaussian (Hansen_PSE.Ch05.blockVec μY μX)
          (Matrix.fromBlocks S_YY S_YX S_XY S_XX)) := IsGaussian.memLp_two_id
    have hL_map : (multivariateGaussian (Hansen_PSE.Ch05.blockVec μY μX)
        (Matrix.fromBlocks S_YY S_YX S_XY S_XX)).map (Matrix.toEuclideanCLM (𝕜 := ℝ) Lmat) =
        multivariateGaussian (Matrix.toEuclideanCLM (𝕜 := ℝ) Lmat (Hansen_PSE.Ch05.blockVec μY μX))
          (Matrix.fromBlocks S_schur 0 0 S_XX) := by
      rw [← hLSLT]
      refine IsGaussian.ext ?_ ?_
      · simp only [id_eq]
        rw [integral_id_multivariateGaussian, integral_map (by fun_prop) (by fun_prop),
          ContinuousLinearMap.integral_comp_id_comm hInt, integral_id_multivariateGaussian]
      · ext u v
        set_option backward.isDefEq.respectTransparency false in
        have h_adj : ContinuousLinearMap.adjoint (Matrix.toEuclideanCLM (𝕜 := ℝ) Lmat) =
            Matrix.toEuclideanCLM (𝕜 := ℝ) Lmatᵀ := by
          rw [← ContinuousLinearMap.star_eq_adjoint, ← Matrix.conjTranspose_eq_transpose_of_trivial]
          exact (map_star (Matrix.toEuclideanCLM (𝕜 := ℝ)) Lmat).symm
        have hT_psd : (Lmat * Matrix.fromBlocks S_YY S_YX S_XY S_XX * Lmatᵀ).PosSemidef := by
          rwa [hLSLT]
        rw [covarianceBilin_map hMem, covarianceBilin_multivariateGaussian hS,
          covarianceBilin_multivariateGaussian hT_psd, h_adj]
        simp only [Matrix.ofLp_toEuclideanCLM]
        have key : ∀ u' v' : Fin dY ⊕ Fin dX → ℝ,
            u' ⬝ᵥ (Lmat * Matrix.fromBlocks S_YY S_YX S_XY S_XX * Lmatᵀ).mulVec v' =
              Lmatᵀ.mulVec u' ⬝ᵥ
                (Matrix.fromBlocks S_YY S_YX S_XY S_XX).mulVec (Lmatᵀ.mulVec v') := by
          intro u' v'
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
          congr 1; ext r
          change ∑ c, u' c * Lmat c r = ∑ c, Lmat c r * u' c
          exact Finset.sum_congr rfl fun c _ => mul_comm _ _
        exact (key u.ofLp v.ofLp).symm
    have hcomp_aff : aff = (fun w => shift + w) ∘ Matrix.toEuclideanCLM (𝕜 := ℝ) Lmat := rfl
    rw [hcomp_aff, ← Measure.map_map (measurable_const_add shift) (by fun_prop), hL_map]
    unfold multivariateGaussian
    rw [Measure.map_map (measurable_const_add shift) (by fun_prop)]
    congr 1; ext z; simp [shift, ← add_assoc]
  have hUX_law : HasLaw (fun ω => Hansen_PSE.Ch05.blockVec (U ω) (X ω))
      (multivariateGaussian (Hansen_PSE.Ch05.blockVec 0 μX)
        (Matrix.fromBlocks S_schur 0 0 S_XX)) P := by
    have hfn : (fun ω => Hansen_PSE.Ch05.blockVec (U ω) (X ω)) =
        aff ∘ (fun ω => Hansen_PSE.Ch05.blockVec (Y ω) (X ω)) := funext fun ω => (haff_pt ω).symm
    rw [hfn]
    exact HasLaw.comp ⟨(by dsimp [aff]; fun_prop : Measurable aff).aemeasurable, haff_map⟩ hJoint
  have hU_law : HasLaw U (multivariateGaussian 0 S_schur) P := by
    let L1 : EuclideanSpace ℝ (Fin dY ⊕ Fin dX) →L[ℝ] EuclideanSpace ℝ (Fin dY) :=
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin dY)) (EuclideanSpace ℝ (Fin dX))).comp
        (Hansen_PSE.Ch05.blockVecCLE (Fin dY) (Fin dX)).symm.toContinuousLinearMap
    have hmap_L1 := multivariateGaussian_map_fst_blockVec 0 μX hS_diag hSchur_psd
    have hU_comp : U = L1 ∘ (fun ω => Hansen_PSE.Ch05.blockVec (U ω) (X ω)) := by
      ext ω i; simp [L1, Hansen_PSE.Ch05.blockVecCLE, Hansen_PSE.Ch05.blockVec]
    rw [hU_comp]
    exact HasLaw.comp ⟨L1.continuous.measurable.aemeasurable, hmap_L1⟩ hUX_law
  have hUX_gauss : HasGaussianLaw (fun ω => (U ω, X ω)) P := by
    have hbg : HasGaussianLaw (fun ω => Hansen_PSE.Ch05.blockVec (U ω) (X ω)) P :=
      ⟨hUX_law.aemeasurable, by rw [hUX_law.map_eq]; infer_instance⟩
    have heq_pair : (fun ω => (U ω, X ω)) =
        ⇑(Hansen_PSE.Ch05.blockVecCLE (Fin dY) (Fin dX)).symm ∘
          (fun ω => Hansen_PSE.Ch05.blockVec (U ω) (X ω)) := by
      ext ω i <;> rfl
    rw [heq_pair]
    exact hbg.map_equiv (Hansen_PSE.Ch05.blockVecCLE (Fin dY) (Fin dX)).symm
  have hUX_cov0 : ∀ (i : Fin dY) (j : Fin dX),
      cov[fun ω => U ω i, fun ω => X ω j; P] = 0 := by
    intro i j
    let pi_i : EuclideanSpace ℝ (Fin dY ⊕ Fin dX) → ℝ := fun z => z (Sum.inl i)
    let pj_j : EuclideanSpace ℝ (Fin dY ⊕ Fin dX) → ℝ := fun z => z (Sum.inr j)
    have hpi : Measurable pi_i := (PiLp.continuous_apply 2 _ (Sum.inl i)).measurable
    have hpj : Measurable pj_j := (PiLp.continuous_apply 2 _ (Sum.inr j)).measurable
    have hc := covariance_map hpi.aestronglyMeasurable hpj.aestronglyMeasurable
      hUX_law.aemeasurable
    rw [hUX_law.map_eq] at hc
    have hmv := covariance_eval_multivariateGaussian
      (μ := Hansen_PSE.Ch05.blockVec 0 μX) hS_diag (Sum.inl i) (Sum.inr j)
    exact hc.symm.trans (hmv.trans rfl)
  exact ⟨Hansen_PSE.Ch05.theorem_5_13_euclidean hUX_gauss hUX_cov0, hU_law, hcond⟩

/-- ECON Theorem 5.3.
Properties of the multivariate normal distribution (items 1-8):
(1) mean `μ` and covariance matrix `S` of `N(μ, S)`,
(2) zero cross-covariance iff independence for jointly Gaussian vectors (allowing singular `S`),
(3) affine transformation `a + B X ~ N(a + B μ, B S Bᵀ)`,
(4) standard normal squared norm `‖X‖² ~ χ²_k`,
(5) centered quadratic form `⟪X, S⁻¹ X⟫ ~ χ²_k` for `S.PosDef`,
(6) noncentral quadratic form `⟪X, S⁻¹ X⟫ ~ χ²_r(⟪μ, S⁻¹ μ⟫)` for `S.PosDef`,
(7) Student `t` ratio `Z / √(Q / k) ~ t_k` for independent `Z ~ N(0, 1)` and `Q ~ χ²_k`, and
(8) conditional normal distributions `Y | X` and `X | Y` for jointly Gaussian `(Y, X)`. -/
theorem theorem_5_3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] :
    (∀ {k : ℕ} (μ : EuclideanSpace ℝ (Fin k)) {S : Matrix (Fin k) (Fin k) ℝ},
      S.PosSemidef →
        ∫ x, x ∂(multivariateGaussian μ S) = μ ∧
          covMatrix id (multivariateGaussian μ S) = S) ∧
    (∀ {d₁ d₂ : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d₁)} {Y : Ω → EuclideanSpace ℝ (Fin d₂)},
      HasGaussianLaw (fun ω => (X ω, Y ω)) P →
        (IndepFun X Y P ↔
          ∀ (i : Fin d₁) (j : Fin d₂), cov[fun ω => X ω i, fun ω => Y ω j; P] = 0)) ∧
    (∀ {q k : ℕ} (a : EuclideanSpace ℝ (Fin q)) (B : Matrix (Fin q) (Fin k) ℝ)
        {μ : EuclideanSpace ℝ (Fin k)} {S : Matrix (Fin k) (Fin k) ℝ},
      S.PosSemidef → ∀ {X : Ω → EuclideanSpace ℝ (Fin k)},
        HasLaw X (multivariateGaussian μ S) P →
          HasLaw (fun ω => a + ProbabilityTheory.matrixToEuclideanCLMRect B (X ω))
            (multivariateGaussian
              (a + ProbabilityTheory.matrixToEuclideanCLMRect B μ) (B * S * Bᵀ)) P) ∧
    (∀ {k : ℕ}, 0 < k → ∀ {X : Ω → EuclideanSpace ℝ (Fin k)},
      HasLaw X (multivariateGaussian 0 1) P →
        HasLaw (fun ω => ‖X ω‖ ^ 2) (chiSquared k) P) ∧
    (∀ {k : ℕ}, 0 < k → ∀ {S : Matrix (Fin k) (Fin k) ℝ}, S.PosDef →
      ∀ {X : Ω → EuclideanSpace ℝ (Fin k)},
        HasLaw X (multivariateGaussian 0 S) P →
          HasLaw (fun ω => ⟪X ω, Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹ (X ω)⟫)
            (chiSquared k) P) ∧
    (∀ {r : ℕ}, 0 < r → ∀ {S : Matrix (Fin r) (Fin r) ℝ}, S.PosDef →
      ∀ (μ : EuclideanSpace ℝ (Fin r)) {X : Ω → EuclideanSpace ℝ (Fin r)},
        HasLaw X (multivariateGaussian μ S) P →
          HasLaw (fun ω => ⟪X ω, Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹ (X ω)⟫)
            (StatLean.HypothesisTesting.noncentralChiSquared r
              (⟪μ, Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹ μ⟫).toNNReal) P) ∧
    (∀ {Z Q : Ω → ℝ} {k : ℕ}, 0 < k →
      IndepFun Z Q P → HasLaw Z (gaussianReal 0 1) P → HasLaw Q (chiSquared k) P →
        HasLaw (fun ω => Z ω / Real.sqrt (Q ω / (k : ℝ))) (studentT (k : ℝ)) P) ∧
    (∀ {dY dX : ℕ} {Y : Ω → EuclideanSpace ℝ (Fin dY)} {X : Ω → EuclideanSpace ℝ (Fin dX)}
        {μY : EuclideanSpace ℝ (Fin dY)} {μX : EuclideanSpace ℝ (Fin dX)}
        {S_YY : Matrix (Fin dY) (Fin dY) ℝ} {S_YX : Matrix (Fin dY) (Fin dX) ℝ}
        {S_XY : Matrix (Fin dX) (Fin dY) ℝ} {S_XX : Matrix (Fin dX) (Fin dX) ℝ},
      (Matrix.fromBlocks S_YY S_YX S_XY S_XX).PosSemidef →
      S_YY.PosDef → S_XX.PosDef →
      HasLaw (fun ω => Hansen_PSE.Ch05.blockVec (Y ω) (X ω))
        (multivariateGaussian (Hansen_PSE.Ch05.blockVec μY μX)
          (Matrix.fromBlocks S_YY S_YX S_XY S_XX)) P →
        HasCondDistrib Y X
          (Hansen_PSE.Ch05.mvNormalKernel
            (fun x => μY + ProbabilityTheory.matrixToEuclideanCLMRect (S_YX * S_XX⁻¹) (x - μX))
            (S_YY - S_YX * S_XX⁻¹ * S_XY)) P ∧
        HasCondDistrib X Y
          (Hansen_PSE.Ch05.mvNormalKernel
            (fun y => μX + ProbabilityTheory.matrixToEuclideanCLMRect (S_XY * S_YY⁻¹) (y - μY))
            (S_XX - S_XY * S_YY⁻¹ * S_YX)) P) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k μ S hS
    obtain ⟨hm, hc⟩ := Hansen_PSE.Ch05.theorem_5_12 μ hS
    refine ⟨hm, ?_⟩
    ext i j; exact hc i j
  · intro d₁ d₂ X Y hXY
    constructor
    · intro hind i j
      have hX_gauss : HasGaussianLaw X P := hXY.fst
      have hY_gauss : HasGaussianLaw Y P := hXY.snd
      have hXi_L2 : MemLp (fun ω => X ω i) 2 P :=
        (hX_gauss.memLp (p := 2) (by simp)).eval_piLp i
      have hYj_L2 : MemLp (fun ω => Y ω j) 2 P :=
        (hY_gauss.memLp (p := 2) (by simp)).eval_piLp j
      have hind_ij : IndepFun (fun ω => X ω i) (fun ω => Y ω j) P :=
        hind.comp (PiLp.continuous_apply 2 _ i).measurable
          (PiLp.continuous_apply 2 _ j).measurable
      exact hind_ij.covariance_eq_zero hXi_L2 hYj_L2
    · exact Hansen_PSE.Ch05.theorem_5_13_euclidean hXY
  · intro q k a B μ S hS X hX
    exact theorem_5_2 a B hS hX
  · intro k hk X hX
    exact Hansen_PSE.Ch05.theorem_5_18_multivariate hk hX
  · intro k hk S hS X hX
    exact Hansen_PSE.Ch05.theorem_5_19_hasLaw hk hS hX
  · intro r hr S hS μ X hX
    exact Hansen_PSE.Ch05.theorem_5_23 hr hS μ hX
  · intro Z Q k hk hZQ hZ hQ
    exact Hansen_PSE.Ch05.theorem_5_20_nat hk hZQ hZ hQ
  · intro dY dX Y X μY μX S_YY S_YX S_XY S_XX hS hS_YY hS_XX hJoint
    exact Hansen_PSE.Ch05.theorem_5_16 hS hS_YY hS_XX hJoint

/-- ECON Theorem 5.3.
Item 8 under one-sided positive definiteness: for jointly Gaussian `(Y, X)`
with PSD block covariance, `Y | X ~ N(μY + S_YX S_XX⁻¹ (X - μX), S_YY - S_YX S_XX⁻¹ S_XY)` needs
only `S_XX.PosDef`, and `X | Y ~ N(μX + S_XY S_YY⁻¹ (Y - μY), S_XX - S_XY S_YY⁻¹ S_YX)` needs only
`S_YY.PosDef` (the public `theorem_5_3` assumes both). -/
theorem theorem_5_3_item_8_of_posDef {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {dY dX : ℕ} {Y : Ω → EuclideanSpace ℝ (Fin dY)} {X : Ω → EuclideanSpace ℝ (Fin dX)}
    {μY : EuclideanSpace ℝ (Fin dY)} {μX : EuclideanSpace ℝ (Fin dX)}
    {S_YY : Matrix (Fin dY) (Fin dY) ℝ} {S_YX : Matrix (Fin dY) (Fin dX) ℝ}
    {S_XY : Matrix (Fin dX) (Fin dY) ℝ} {S_XX : Matrix (Fin dX) (Fin dX) ℝ}
    (hS : (Matrix.fromBlocks S_YY S_YX S_XY S_XX).PosSemidef)
    (hJoint : HasLaw (fun ω => Hansen_PSE.Ch05.blockVec (Y ω) (X ω))
      (multivariateGaussian (Hansen_PSE.Ch05.blockVec μY μX)
        (Matrix.fromBlocks S_YY S_YX S_XY S_XX)) P) :
    (S_XX.PosDef → HasCondDistrib Y X
      (Hansen_PSE.Ch05.mvNormalKernel
        (fun x => μY + ProbabilityTheory.matrixToEuclideanCLMRect (S_YX * S_XX⁻¹) (x - μX))
        (S_YY - S_YX * S_XX⁻¹ * S_XY)) P) ∧
    (S_YY.PosDef → HasCondDistrib X Y
      (Hansen_PSE.Ch05.mvNormalKernel
        (fun y => μX + ProbabilityTheory.matrixToEuclideanCLMRect (S_XY * S_YY⁻¹) (y - μY))
        (S_XX - S_XY * S_YY⁻¹ * S_YX)) P) :=
  ⟨fun hS_XX => Hansen_PSE.Ch05.hasCondDistrib_fst_of_joint_multivariateGaussian hS hS_XX hJoint,
    fun hS_YY => Hansen_PSE.Ch05.theorem_5_16_snd hS hS_YY hJoint⟩

/-- ECON Result (5.4 joint normality implies a normal linear CEF).
If `(Y, X)` are jointly multivariate normal with `S_XX.PosDef`, setting
`β = S_XX⁻¹ *ᵥ S_XY_col`, `α = μY - ⟪μX, β⟫`, and `e = Y - α - ⟪X, β⟫` yields a normal linear
regression `Y = ⟪X, β⟫ + α + e` where `e` is statistically independent of `X` and
`e ~ N(0, S_YY - S_YX S_XX⁻¹ S_XY)`. -/
theorem result_5_4_joint_normality_implies_normal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {Y : Ω → ℝ} {X : Ω → EuclideanSpace ℝ (Fin d)}
    {μY : ℝ} {μX : EuclideanSpace ℝ (Fin d)}
    {S_YY : Matrix (Fin 1) (Fin 1) ℝ} {S_YX : Matrix (Fin 1) (Fin d) ℝ}
    {S_XY : Matrix (Fin d) (Fin 1) ℝ} {S_XX : Matrix (Fin d) (Fin d) ℝ}
    (hS : (Matrix.fromBlocks S_YY S_YX S_XY S_XX).PosSemidef)
    (hS_XX : S_XX.PosDef)
    (hJoint : HasLaw
      (fun ω => Hansen_PSE.Ch05.blockVec (WithLp.toLp 2 fun _ : Fin 1 => Y ω) (X ω))
      (multivariateGaussian
        (Hansen_PSE.Ch05.blockVec (WithLp.toLp 2 fun _ : Fin 1 => μY) μX)
        (Matrix.fromBlocks S_YY S_YX S_XY S_XX)) P) :
    let β : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (S_XX⁻¹ *ᵥ fun j => S_XY j 0)
    let α : ℝ := μY - ⟪μX, β⟫
    let e : Ω → ℝ := fun ω => Y ω - α - ⟪X ω, β⟫
    (∀ ω, Y ω = ⟪X ω, β⟫ + α + e ω) ∧
      IndepFun e X P ∧
      HasLaw e (gaussianReal 0 ((S_YY - S_YX * S_XX⁻¹ * S_XY) 0 0).toNNReal) P := by
  intro β α e
  have h_symm := hS.isHermitian
  rw [Matrix.isHermitian_fromBlocks_iff] at h_symm
  obtain ⟨_, hYX_XY, _, _⟩ := h_symm
  have hXY_eq : S_XY = S_YXᵀ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← hYX_XY]
  have hXXinv_T : (S_XX⁻¹)ᵀ = S_XX⁻¹ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hS_XX.inv.isHermitian
  obtain ⟨hInd_U, hLaw_U, _⟩ := theorem_5_3_item_8_residual hS hS_XX hJoint
  set U : Ω → EuclideanSpace ℝ (Fin 1) :=
    fun ω => (WithLp.toLp 2 fun _ : Fin 1 => Y ω) - (WithLp.toLp 2 fun _ : Fin 1 => μY) -
      ProbabilityTheory.matrixToEuclideanCLMRect (S_YX * S_XX⁻¹) (X ω - μX)
  have he_eq_U0 : e = (fun u : EuclideanSpace ℝ (Fin 1) => u 0) ∘ U := by
    ext ω
    simp only [Function.comp_apply, e, α, β, U, WithLp.ofLp_sub,
      ProbabilityTheory.ofLp_matrixToEuclideanCLMRect, Pi.sub_apply]
    have hrow : ∀ v : EuclideanSpace ℝ (Fin d),
        ((S_YX * S_XX⁻¹) *ᵥ v.ofLp) 0 = ⟪v, WithLp.toLp 2 (S_XX⁻¹ *ᵥ fun j => S_XY j 0)⟫ := by
      intro v
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      have hβ_row : S_XX⁻¹ *ᵥ (fun j => S_XY j 0) = fun i => (S_YX * S_XX⁻¹) 0 i := by
        ext i
        simp only [mulVec, dotProduct, Matrix.mul_apply, hXY_eq, transpose_apply]
        have hsym_i : ∀ j, S_XX⁻¹ i j = S_XX⁻¹ j i := fun j => by
          have := congrFun (congrFun hXXinv_T j) i
          simpa [transpose_apply] using this
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hsym_i j, mul_comm]
      rw [hβ_row]
      simp only [mulVec, dotProduct]
    have hsub := Matrix.mulVec_sub (S_YX * S_XX⁻¹) (X ω).ofLp μX.ofLp
    have hsub0 := congrFun hsub 0
    simp only [Pi.sub_apply] at hsub0
    rw [hsub0, hrow (X ω), hrow μX]
    ring
  refine ⟨fun ω => by dsimp [e]; ring, ?_, ?_⟩
  · rw [he_eq_U0]
    exact hInd_U.comp (PiLp.continuous_apply 2 _ 0).measurable measurable_id
  · have : Invertible S_XX := hS_XX.isUnit.invertible
    have hSchur_psd : (S_YY - S_YX * S_XX⁻¹ * S_XY).PosSemidef := by
      have hfb := Matrix.PosDef.fromBlocks₂₂ S_YY S_YX hS_XX
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, ← hXY_eq] at hfb
      exact hfb.mp hS
    have hmp := measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (Fin 1))) hSchur_psd (i := 0)
    have heval_map : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1))
        (S_YY - S_YX * S_XX⁻¹ * S_XY)).map (fun u => u 0) =
        gaussianReal 0 ((S_YY - S_YX * S_XX⁻¹ * S_XY) 0 0).toNNReal := by
      simpa using hmp.map_eq
    rw [he_eq_U0]
    exact HasLaw.comp ⟨(PiLp.continuous_apply 2 _ 0).measurable.aemeasurable, heval_map⟩ hLaw_U

/-! ### Normal Regression Log-Likelihood, MLE, and Conditional OLS Laws (Sections 5.5-5.6) -/

/-- ECON Result (5.5 normal regression maximum likelihood estimates).
Normal regression log-likelihood `ℓ_n(β, v) = -(n / 2) log(2π v) - (1 / (2 v)) ∑ i, (Y_i - X_i' β)²`
evaluated at coefficient vector `β : Fin k → ℝ` and error variance `v = σ²`. -/
def normalLogLik {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (Y : Fin n → ℝ)
    (β : Fin k → ℝ) (v : ℝ) : ℝ :=
  -((n : ℝ) / 2) * Real.log (2 * Real.pi * v) -
    (1 / (2 * v)) * ∑ i : Fin n, (Y i - (X *ᵥ β) i) ^ 2

/-- ECON Theorem 5.4.
Equivalence between full column rank `X.rank = k`, positive definiteness of `Xᵀ * X`, and
invertibility `IsUnit (Xᵀ * X).det` for `X : Matrix (Fin n) (Fin k) ℝ`. -/
private lemma rank_eq_iff_posDef_and_isUnit {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) :
    X.rank = k ↔ (Xᵀ * X).PosDef ∧ IsUnit (Xᵀ * X).det := by
  constructor
  · intro hrank
    have hker0 : LinearMap.ker X.mulVecLin = ⊥ := by
      have hrr := LinearMap.finrank_range_add_finrank_ker X.mulVecLin
      change X.rank + Module.finrank ℝ (LinearMap.ker X.mulVecLin) =
        Module.finrank ℝ (Fin k → ℝ) at hrr
      rw [hrank, Module.finrank_fin_fun] at hrr
      exact Submodule.finrank_eq_zero.mp (by omega)
    have hpd : (Xᵀ * X).PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨?_, fun v hv => ?_⟩
      · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
          Matrix.transpose_mul, Matrix.transpose_transpose]
      · simp only [star_trivial]
        have hdot : v ⬝ᵥ ((Xᵀ * X) *ᵥ v) = ∑ i : Fin n, ((X *ᵥ v) i) ^ 2 := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
          simp [dotProduct, sq]
        rw [hdot]
        have hXv_ne : X *ᵥ v ≠ 0 := by
          intro h0
          have hmem : v ∈ LinearMap.ker X.mulVecLin := h0
          rw [hker0, Submodule.mem_bot] at hmem
          exact hv hmem
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hXv_ne
        exact Finset.sum_pos' (fun i _ => sq_nonneg _)
          ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
    exact ⟨hpd, isUnit_iff_ne_zero.mpr hpd.det_pos.ne'⟩
  · rintro ⟨_hpd, hdet⟩
    have hunit_mat : IsUnit (Xᵀ * X) := (Matrix.isUnit_iff_isUnit_det (Xᵀ * X)).mpr hdet
    have hrank_gram : (Xᵀ * X).rank = k := by
      simpa using Matrix.rank_of_isUnit (Xᵀ * X) hunit_mat
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.rank_conjTranspose_mul_self] at hrank_gram
    exact hrank_gram

/-- ECON Result (5.5 normal regression maximum likelihood estimates).
When `0 < n`, `X.rank = k`, and the residual sum of squares at `β̂_ols = (Xᵀ X)⁻¹ Xᵀ Y` is strictly
positive, `(β̂_ols, σ̂²_ols)` with `σ̂²_ols = n⁻¹ ∑ i, (Y_i - (X β̂_ols)_i)²` is the unique strict
global maximizer of `normalLogLik X Y` over `ℝ^k × (0, ∞)`. -/
theorem result_5_5_normal_regression_maximum_likelihood {n k : ℕ} (hn : 0 < n)
    {X : Matrix (Fin n) (Fin k) ℝ} (hrank : X.rank = k) {Y : Fin n → ℝ}
    (hSSR : 0 < ∑ i : Fin n, (Y i - (X *ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ Y))) i) ^ 2) :
    let β_hat : Fin k → ℝ := (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ Y)
    let v_hat : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, (Y i - (X *ᵥ β_hat) i) ^ 2
    0 < v_hat ∧
      ∀ (β : Fin k → ℝ) {v : ℝ}, 0 < v →
        normalLogLik X Y β v ≤ normalLogLik X Y β_hat v_hat ∧
          (normalLogLik X Y β v = normalLogLik X Y β_hat v_hat ↔ β = β_hat ∧ v = v_hat) := by
  intro β_hat v_hat
  obtain ⟨hpd, hdet⟩ := (rank_eq_iff_posDef_and_isUnit X).mp hrank
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hv_hat_pos : 0 < v_hat := mul_pos (inv_pos.mpr hn_pos) hSSR
  -- Normal equations Xᵀ *ᵥ e_hat = 0 and Pythagorean identity
  set e_hat : Fin n → ℝ := Y - X *ᵥ β_hat
  have horth : Xᵀ *ᵥ e_hat = 0 := by
    dsimp [e_hat, β_hat]
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec, sub_self]
  have hpyth : ∀ β : Fin k → ℝ,
      (∑ i : Fin n, (Y i - (X *ᵥ β) i) ^ 2) =
        (∑ i : Fin n, (e_hat i) ^ 2) + (β - β_hat) ⬝ᵥ ((Xᵀ * X) *ᵥ (β - β_hat)) := by
    intro β
    set d : Fin k → ℝ := β - β_hat
    have hsplit : ∀ i : Fin n, Y i - (X *ᵥ β) i = e_hat i - (X *ᵥ d) i := by
      intro i
      have hd : X *ᵥ β = X *ᵥ β_hat + X *ᵥ d := by
        rw [← Matrix.mulVec_add]; congr 1; ext j; simp [d]
      simp [e_hat, hd, sub_sub]
    have hcross : ∑ i : Fin n, e_hat i * (X *ᵥ d) i = 0 := by
      change e_hat ⬝ᵥ (X *ᵥ d) = 0
      rw [← Matrix.transpose_transpose X, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
        horth, zero_dotProduct]
    have hquad : d ⬝ᵥ ((Xᵀ * X) *ᵥ d) = ∑ i : Fin n, ((X *ᵥ d) i) ^ 2 := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp [dotProduct, sq]
    simp_rw [hsplit]
    rw [hquad]
    have hexp : ∑ i : Fin n, (e_hat i - (X *ᵥ d) i) ^ 2 =
        (∑ i : Fin n, (e_hat i) ^ 2) - 2 * (∑ i : Fin n, e_hat i * (X *ᵥ d) i) +
          ∑ i : Fin n, ((X *ᵥ d) i) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hexp, hcross, mul_zero, sub_zero]
  refine ⟨hv_hat_pos, fun β v hv => ?_⟩
  have hquad_nn : 0 ≤ (β - β_hat) ⬝ᵥ ((Xᵀ * X) *ᵥ (β - β_hat)) :=
    hpd.posSemidef.dotProduct_mulVec_nonneg (β - β_hat)
  have hquad_eq0 : (β - β_hat) ⬝ᵥ ((Xᵀ * X) *ᵥ (β - β_hat)) = 0 ↔ β = β_hat := by
    constructor
    · intro h0
      by_contra hne
      have hd_ne : β - β_hat ≠ 0 := sub_ne_zero.mpr hne
      exact (hpd.dotProduct_mulVec_pos hd_ne).ne' h0
    · rintro rfl; simp
  have hstep1 : normalLogLik X Y β v ≤ normalLogLik X Y β_hat v := by
    unfold normalLogLik
    rw [hpyth β]
    change -((n : ℝ) / 2) * Real.log (2 * Real.pi * v) -
        1 / (2 * v) * ((∑ i : Fin n, (e_hat i) ^ 2) + (β - β_hat) ⬝ᵥ ((Xᵀ * X) *ᵥ (β - β_hat))) ≤
      -((n : ℝ) / 2) * Real.log (2 * Real.pi * v) -
        1 / (2 * v) * ∑ i : Fin n, (e_hat i) ^ 2
    have hdiv_pos : 0 < 1 / (2 * v) := by positivity
    have h1 : (∑ i : Fin n, (e_hat i) ^ 2) ≤
        (∑ i : Fin n, (e_hat i) ^ 2) + (β - β_hat) ⬝ᵥ ((Xᵀ * X) *ᵥ (β - β_hat)) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hdiv_pos.le
    linarith
  -- Profile log-likelihood comparison at β_hat
  set u : ℝ := v_hat / v
  have hu_pos : 0 < u := div_pos hv_hat_pos hv
  have hSSR_eq : (∑ i : Fin n, (e_hat i) ^ 2) = (n : ℝ) * v_hat := by
    dsimp [v_hat, e_hat]
    field_simp [hn_pos.ne']
  have hprof_diff : normalLogLik X Y β_hat v - normalLogLik X Y β_hat v_hat =
      ((n : ℝ) / 2) * (Real.log u - (u - 1)) := by
    unfold normalLogLik
    change (-((n : ℝ) / 2) * Real.log (2 * Real.pi * v) -
        1 / (2 * v) * ∑ i : Fin n, (e_hat i) ^ 2) -
      (-((n : ℝ) / 2) * Real.log (2 * Real.pi * v_hat) -
        1 / (2 * v_hat) * ∑ i : Fin n, (e_hat i) ^ 2) = _
    rw [hSSR_eq]
    have hlog : Real.log (2 * Real.pi * v_hat) - Real.log (2 * Real.pi * v) = Real.log u := by
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1
      dsimp [u]
      field_simp [Real.pi_ne_zero, hv.ne']
    have halg : 1 / (2 * v_hat) * ((n : ℝ) * v_hat) = (n : ℝ) / 2 := by
      field_simp [hv_hat_pos.ne']
    have halg2 : 1 / (2 * v) * ((n : ℝ) * v_hat) = ((n : ℝ) / 2) * u := by
      dsimp [u]; field_simp [hv.ne']
    have hlog' : Real.log (2 * Real.pi * v_hat) = Real.log (2 * Real.pi * v) + Real.log u := by
      linarith [hlog]
    rw [halg, halg2, hlog']
    ring
  have hlog_le : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
  have hstep2 : normalLogLik X Y β_hat v ≤ normalLogLik X Y β_hat v_hat := by
    have : normalLogLik X Y β_hat v - normalLogLik X Y β_hat v_hat ≤ 0 := by
      rw [hprof_diff]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    linarith
  refine ⟨hstep1.trans hstep2, ?_⟩
  constructor
  · intro heq
    have heq1 : normalLogLik X Y β v = normalLogLik X Y β_hat v := le_antisymm hstep1 (by linarith)
    have heq2 : normalLogLik X Y β_hat v = normalLogLik X Y β_hat v_hat := by linarith
    have hβ_eq : β = β_hat := by
      unfold normalLogLik at heq1
      change -((n : ℝ) / 2) * Real.log (2 * Real.pi * v) -
          1 / (2 * v) * ∑ i : Fin n, (Y i - (X *ᵥ β) i) ^ 2 =
        -((n : ℝ) / 2) * Real.log (2 * Real.pi * v) -
          1 / (2 * v) * ∑ i : Fin n, (e_hat i) ^ 2 at heq1
      rw [hpyth β] at heq1
      have hdiv_ne : (1 / (2 * v) : ℝ) ≠ 0 := by positivity
      have hsum_eq : (∑ i : Fin n, (e_hat i) ^ 2) +
          (β - β_hat) ⬝ᵥ ((Xᵀ * X) *ᵥ (β - β_hat)) = ∑ i : Fin n, (e_hat i) ^ 2 :=
        mul_left_cancel₀ hdiv_ne (by linarith)
      exact hquad_eq0.mp (by linarith)
    have hv_eq : v = v_hat := by
      have hdiff0 : normalLogLik X Y β_hat v - normalLogLik X Y β_hat v_hat = 0 := by
        linarith
      rw [hprof_diff] at hdiff0
      have hn2_ne : ((n : ℝ) / 2) ≠ 0 := by positivity
      have hlu : Real.log u - (u - 1) = 0 := (mul_eq_zero.mp hdiff0).resolve_left hn2_ne
      have hu1 : u = 1 := by
        by_contra hne
        have hlt := Real.log_lt_sub_one_of_pos hu_pos hne
        linarith
      dsimp [u] at hu1
      exact ((div_eq_one_iff_eq hv.ne').mp hu1).symm
    exact ⟨hβ_eq, hv_eq⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- ECON Result (5.5 maximized log-likelihood).
Closed form of the maximized normal regression log-likelihood at `(β̂_ols, σ̂²_ols)` when `0 < σ̂²_ols`:
`normalLogLik X Y β̂_ols σ̂²_ols = -(n / 2) * log(2π σ̂²_ols) - n / 2`. -/
theorem result_5_5_maximized_log_likelihood {n k : ℕ} (hn : 0 < n)
    (X : Matrix (Fin n) (Fin k) ℝ) (Y : Fin n → ℝ)
    (hv_hat : 0 < (n : ℝ)⁻¹ * ∑ i : Fin n, (Y i - (X *ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ Y))) i) ^ 2) :
    let β_hat : Fin k → ℝ := (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ Y)
    let v_hat : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, (Y i - (X *ᵥ β_hat) i) ^ 2
    normalLogLik X Y β_hat v_hat = -((n : ℝ) / 2) * Real.log (2 * Real.pi * v_hat) - (n : ℝ) / 2 := by
  intro β_hat v_hat
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hv_ne : v_hat ≠ 0 := hv_hat.ne'
  have hSSR : (∑ i : Fin n, (Y i - (X *ᵥ β_hat) i) ^ 2) = (n : ℝ) * v_hat := by
    dsimp [v_hat]; field_simp [hn_ne]
  unfold normalLogLik
  rw [hSSR]
  field_simp [hv_ne]

/-- ECON Theorem 5.4.
Exact conditional normal distribution of the OLS estimator in the normal regression model
(fixed-design statement): if `X.rank = k`, `e ~ N(0, σ² I_n)`, and `Y = X β + e`, then
`β̂_ols ~ N(β, σ² (Xᵀ X)⁻¹)`. -/
theorem theorem_5_4 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n k : ℕ} {X : Matrix (Fin n) (Fin k) ℝ} (hrank : X.rank = k)
    (β : Fin k → ℝ) (σ : ℝ)
    {e : Ω → EuclideanSpace ℝ (Fin n)}
    (he : HasLaw e (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    {Y : Ω → Fin n → ℝ} (hY : ∀ ω, Y ω = X *ᵥ β + (e ω).ofLp) :
    HasLaw (fun ω => WithLp.toLp 2 ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ Y ω)))
      (multivariateGaussian (WithLp.toLp 2 β) (σ ^ 2 • (Xᵀ * X)⁻¹)) P := by
  obtain ⟨hpd, hdet⟩ := (rank_eq_iff_posDef_and_isUnit X).mp hrank
  have hXXinv_T : ((Xᵀ * X)⁻¹)ᵀ = (Xᵀ * X)⁻¹ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hpd.inv.isHermitian
  set A : Matrix (Fin k) (Fin n) ℝ := (Xᵀ * X)⁻¹ * Xᵀ
  have hAX : A * X = 1 := by
    dsimp [A]; rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet]
  have hcov : A * (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) * Aᵀ = σ ^ 2 • (Xᵀ * X)⁻¹ := by
    dsimp [A]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.transpose_mul,
      Matrix.transpose_transpose, hXXinv_T]
    congr 1
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Xᵀ X (Xᵀ * X)⁻¹,
      Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
  have hS_psd : (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ)
  have hlaw := theorem_5_2 (WithLp.toLp 2 β) A hS_psd he
  rw [map_zero, add_zero, hcov] at hlaw
  refine hlaw.congr ?_
  filter_upwards with ω
  ext j
  simp only [WithLp.ofLp_add, ProbabilityTheory.ofLp_matrixToEuclideanCLMRect, hY ω]
  have hexp : (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ (X *ᵥ β + (e ω).ofLp)) =
      β + A *ᵥ (e ω).ofLp := by
    rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec, Matrix.mulVec_mulVec]
  exact congrFun hexp j

/-- ECON Theorem 5.4.
Random-design lift: if `X` and `e` are independent, then the
conditional law of `f X e` given `X` is the kernel `x ↦ (law e).map (f x)`. -/
theorem theorem_5_4_condDistrib_lift {Ω 𝓧 𝓔 𝓩 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓧]
    [MeasurableSpace 𝓔] [MeasurableSpace 𝓩] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝓧} {e : Ω → 𝓔} (hX : AEMeasurable X P) (he : AEMeasurable e P)
    (hind : IndepFun X e P) {f : 𝓧 → 𝓔 → 𝓩} (hf : Measurable (Function.uncurry f)) :
    HasCondDistrib (fun ω => f (X ω) (e ω)) X
        ((Kernel.id ×ₖ Kernel.const 𝓧 (P.map e)).map (Function.uncurry f)) P ∧
      ∀ x, (Kernel.id ×ₖ Kernel.const 𝓧 (P.map e)).map (Function.uncurry f) x =
        (P.map e).map (f x) := by
  have hν : IsProbabilityMeasure (P.map e) := (Measure.isProbabilityMeasure_map_iff he).mpr inferInstance
  have hfx : ∀ x, Measurable (f x) := fun x =>
    (hf.comp (measurable_prodMk_left : Measurable (Prod.mk x : 𝓔 → 𝓧 × 𝓔)) :)
  have happ : ∀ x, (Kernel.id ×ₖ Kernel.const 𝓧 (P.map e)).map (Function.uncurry f) x =
      (P.map e).map (f x) := by
    intro x
    rw [Kernel.map_apply _ hf x, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply]
    ext B hB
    rw [Measure.map_apply hf hB, Measure.prod_apply (hf hB),
      lintegral_dirac' _ (measurable_measure_prodMk_left (hf hB)),
      Measure.map_apply (hfx x) hB]
    rfl
  refine ⟨?_, happ⟩
  have hφ : Measurable (fun p : 𝓧 × 𝓔 => (p.1, Function.uncurry f p)) :=
    measurable_fst.prodMk hf
  have hmk : IsMarkovKernel ((Kernel.id ×ₖ Kernel.const 𝓧 (P.map e)).map (Function.uncurry f)) :=
    Kernel.IsMarkovKernel.map _ hf
  have hcomp : (P.map X) ⊗ₘ ((Kernel.id ×ₖ Kernel.const 𝓧 (P.map e)).map (Function.uncurry f)) =
      ((P.map X).prod (P.map e)).map (fun p : 𝓧 × 𝓔 => (p.1, Function.uncurry f p)) := by
    refine Measure.ext_of_lintegral _ fun g hg => ?_
    rw [Measure.lintegral_compProd hg, lintegral_map hg hφ,
      lintegral_prod (fun p : 𝓧 × 𝓔 => g (p.1, Function.uncurry f p)) (hg.comp hφ).aemeasurable]
    refine lintegral_congr fun x => ?_
    rw [happ x, lintegral_map (f := fun b => g (x, b))
      (hg.comp (measurable_const.prodMk measurable_id)) (hfx x)]
    rfl
  have hjoint : P.map (fun ω => (X ω, e ω)) = (P.map X).prod (P.map e) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX he).mp hind
  have hpair : HasLaw (fun ω => (X ω, e ω)) ((P.map X).prod (P.map e)) P := ⟨hX.prodMk he, hjoint⟩
  exact HasLaw.comp ⟨hφ.aemeasurable, hcomp.symm⟩ hpair

/-- ECON Theorem 5.4.
Measurability of the OLS map `(x, u) ↦ (xᵀ x)⁻¹ xᵀ (x β + u)` in the design and the error. -/
theorem theorem_5_4_measurable_olsMap {n k : ℕ} (β : Fin k → ℝ) :
    Measurable (fun z : Matrix (Fin n) (Fin k) ℝ × EuclideanSpace ℝ (Fin n) =>
      ((z.1)ᵀ * z.1)⁻¹ *ᵥ ((z.1)ᵀ *ᵥ (z.1 *ᵥ β + (z.2).ofLp))) := by
  have hinv : Measurable (fun B : Matrix (Fin k) (Fin k) ℝ => B⁻¹) := by
    have hentryB : ∀ (i j : Fin k), Measurable (fun B : Matrix (Fin k) (Fin k) ℝ => B i j) :=
      fun i j => (measurable_pi_apply j).comp (measurable_pi_apply i)
    refine measurable_pi_iff.mpr fun r => measurable_pi_iff.mpr fun c => ?_
    have hfn : (fun B : Matrix (Fin k) (Fin k) ℝ => B⁻¹ r c) =
        fun B => (B.det)⁻¹ * (B.updateRow c (Pi.single r (1 : ℝ))).det := by
      ext B
      rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, Matrix.adjugate_apply,
        smul_eq_mul]
    rw [hfn]
    have hdet : Continuous (fun B : Matrix (Fin k) (Fin k) ℝ => B.det) := by fun_prop
    have hupd : Measurable (fun B : Matrix (Fin k) (Fin k) ℝ =>
        B.updateRow c (Pi.single r (1 : ℝ))) := by
      refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
      by_cases h : i = c
      · subst h; simp only [Matrix.updateRow_self]; exact measurable_const
      · simp only [Matrix.updateRow_ne h]; exact hentryB i j
    exact hdet.measurable.inv.mul (hdet.measurable.comp hupd)
  have hmv : ∀ {a b : ℕ}
      {F : Matrix (Fin n) (Fin k) ℝ × EuclideanSpace ℝ (Fin n) → Matrix (Fin a) (Fin b) ℝ}
      {v : Matrix (Fin n) (Fin k) ℝ × EuclideanSpace ℝ (Fin n) → Fin b → ℝ},
      Measurable F → Measurable v → Measurable (fun z => F z *ᵥ v z) := by
    intro a b F v hF hv
    refine measurable_pi_iff.mpr fun i => ?_
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum Finset.univ fun j _ =>
      (hF.eval_matrix (i := i) (j := j)).mul ((measurable_pi_apply j).comp hv)
  have hXt : Measurable (fun z : Matrix (Fin n) (Fin k) ℝ × EuclideanSpace ℝ (Fin n) => (z.1)ᵀ) :=
    (continuous_id.matrix_transpose).measurable.comp measurable_fst
  have hG : Measurable (fun z : Matrix (Fin n) (Fin k) ℝ × EuclideanSpace ℝ (Fin n) =>
      ((z.1)ᵀ * z.1)⁻¹) :=
    hinv.comp ((continuous_id.matrix_transpose.matrix_mul continuous_id).measurable.comp
      measurable_fst)
  have hu : Measurable (fun z : Matrix (Fin n) (Fin k) ℝ × EuclideanSpace ℝ (Fin n) =>
      (z.2).ofLp) := by fun_prop
  have hXb : Measurable (fun z : Matrix (Fin n) (Fin k) ℝ × EuclideanSpace ℝ (Fin n) =>
      z.1 *ᵥ β) := hmv (F := fun z => z.1) (v := fun _ => β) measurable_fst measurable_const
  exact hmv (F := fun z => ((z.1)ᵀ * z.1)⁻¹)
    (v := fun z => (z.1)ᵀ *ᵥ (z.1 *ᵥ β + (z.2).ofLp)) hG
    (hmv (F := fun z => (z.1)ᵀ) (v := fun z => z.1 *ᵥ β + (z.2).ofLp) hXt (hXb.add hu))

/-- ECON Theorem 5.4.
Random-design (conditional on `X`) form: if the design `X` is independent of `e ~ N(0, σ² I_n)`
and `Y = X β + e`, then `β̂_ols` has a conditional law given `X` whose value at every full-rank
design `x` is `N(β, σ² (xᵀ x)⁻¹)`. -/
theorem theorem_5_4_condDistrib {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n k : ℕ} {X : Ω → Matrix (Fin n) (Fin k) ℝ} (hX : Measurable X)
    (β : Fin k → ℝ) (σ : ℝ)
    {e : Ω → EuclideanSpace ℝ (Fin n)}
    (he : HasLaw e (multivariateGaussian 0 (σ ^ 2 • 1)) P) (hind : IndepFun X e P)
    {Y : Ω → Fin n → ℝ} (hY : ∀ ω, Y ω = X ω *ᵥ β + (e ω).ofLp) :
    ∃ κ : Kernel (Matrix (Fin n) (Fin k) ℝ) (EuclideanSpace ℝ (Fin k)),
      HasCondDistrib (fun ω => WithLp.toLp 2 (((X ω)ᵀ * X ω)⁻¹ *ᵥ ((X ω)ᵀ *ᵥ Y ω))) X κ P ∧
      ∀ x : Matrix (Fin n) (Fin k) ℝ, x.rank = k →
        κ x = multivariateGaussian (WithLp.toLp 2 β) (σ ^ 2 • (xᵀ * x)⁻¹) := by
  let f : Matrix (Fin n) (Fin k) ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) :=
    fun x u => WithLp.toLp 2 ((xᵀ * x)⁻¹ *ᵥ (xᵀ *ᵥ (x *ᵥ β + u.ofLp)))
  have hf : Measurable (Function.uncurry f) := by
    have h2 : Measurable (fun w : Fin k → ℝ => (WithLp.toLp 2 w : EuclideanSpace ℝ (Fin k))) := by
      fun_prop
    exact h2.comp (theorem_5_4_measurable_olsMap (n := n) β)
  obtain ⟨hcd, happ⟩ := theorem_5_4_condDistrib_lift hX.aemeasurable he.aemeasurable hind hf
  refine ⟨(Kernel.id ×ₖ Kernel.const _ (P.map e)).map (Function.uncurry f), ?_, ?_⟩
  · have hfun : (fun ω => WithLp.toLp 2 (((X ω)ᵀ * X ω)⁻¹ *ᵥ ((X ω)ᵀ *ᵥ Y ω))) =
        fun ω => f (X ω) (e ω) := by
      funext ω; simp only [f, hY ω]
    rw [hfun]; exact hcd
  · intro x hx
    rw [happ x, he.map_eq]
    exact (theorem_5_4 (P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (σ ^ 2 • 1))
      hx β σ (e := id) HasLaw.id (Y := fun u => x *ᵥ β + u.ofLp) (fun _ => rfl)).map_eq

/-- ECON Result (5.6 conditional distribution of an OLS coefficient).
Exact conditional marginal normal distribution of the `j`-th OLS coefficient in the normal
regression model: `β̂_j ~ N(β_j, σ² [(Xᵀ X)⁻¹]_{jj})`. -/
theorem result_5_6_conditional_distribution_ols_coefficient
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n k : ℕ} {X : Matrix (Fin n) (Fin k) ℝ} (hrank : X.rank = k)
    (β : Fin k → ℝ) (σ : ℝ) (j : Fin k)
    {e : Ω → EuclideanSpace ℝ (Fin n)}
    (he : HasLaw e (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    {Y : Ω → Fin n → ℝ} (hY : ∀ ω, Y ω = X *ᵥ β + (e ω).ofLp) :
    HasLaw (fun ω => ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ Y ω)) j)
      (gaussianReal (β j) (σ ^ 2 * (Xᵀ * X)⁻¹ j j).toNNReal) P := by
  obtain ⟨hpd, _⟩ := (rank_eq_iff_posDef_and_isUnit X).mp hrank
  have hcov_psd : (σ ^ 2 • (Xᵀ * X)⁻¹).PosSemidef :=
    hpd.inv.posSemidef.smul (sq_nonneg σ)
  have hvec := theorem_5_4 hrank β σ he hY
  have hmp := measurePreserving_eval_multivariateGaussian
    (μ := WithLp.toLp 2 β) hcov_psd (i := j)
  have heval : (multivariateGaussian (WithLp.toLp 2 β) (σ ^ 2 • (Xᵀ * X)⁻¹)).map
      (fun v => v j) = gaussianReal (β j) (σ ^ 2 * (Xᵀ * X)⁻¹ j j).toNNReal := by
    simpa [Matrix.smul_apply, smul_eq_mul] using hmp.map_eq
  change HasLaw ((fun v : EuclideanSpace ℝ (Fin k) => v j) ∘
    (fun ω => WithLp.toLp 2 ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ Y ω)))) _ P
  exact HasLaw.comp ⟨(PiLp.continuous_apply 2 _ j).measurable.aemeasurable, heval⟩ hvec

/-- ECON Result (5.6 conditional distribution of an OLS coefficient).
Random-design (conditional on `X`) form: under the hypotheses of `theorem_5_4_condDistrib`,
`β̂_j` has a conditional law given `X` whose value at every full-rank design `x` is
`N(β_j, σ² [(xᵀ x)⁻¹]_{jj})`. -/
theorem result_5_6_conditional_distribution_ols_coefficient_condDistrib
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n k : ℕ} {X : Ω → Matrix (Fin n) (Fin k) ℝ} (hX : Measurable X)
    (β : Fin k → ℝ) (σ : ℝ) (j : Fin k)
    {e : Ω → EuclideanSpace ℝ (Fin n)}
    (he : HasLaw e (multivariateGaussian 0 (σ ^ 2 • 1)) P) (hind : IndepFun X e P)
    {Y : Ω → Fin n → ℝ} (hY : ∀ ω, Y ω = X ω *ᵥ β + (e ω).ofLp) :
    ∃ κ : Kernel (Matrix (Fin n) (Fin k) ℝ) ℝ,
      HasCondDistrib (fun ω => (((X ω)ᵀ * X ω)⁻¹ *ᵥ ((X ω)ᵀ *ᵥ Y ω)) j) X κ P ∧
      ∀ x : Matrix (Fin n) (Fin k) ℝ, x.rank = k →
        κ x = gaussianReal (β j) (σ ^ 2 * (xᵀ * x)⁻¹ j j).toNNReal := by
  let f : Matrix (Fin n) (Fin k) ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x u => ((xᵀ * x)⁻¹ *ᵥ (xᵀ *ᵥ (x *ᵥ β + u.ofLp))) j
  have hf : Measurable (Function.uncurry f) :=
    (measurable_pi_apply j).comp (theorem_5_4_measurable_olsMap (n := n) β)
  obtain ⟨hcd, happ⟩ := theorem_5_4_condDistrib_lift hX.aemeasurable he.aemeasurable hind hf
  refine ⟨(Kernel.id ×ₖ Kernel.const _ (P.map e)).map (Function.uncurry f), ?_, ?_⟩
  · have hfun : (fun ω => (((X ω)ᵀ * X ω)⁻¹ *ᵥ ((X ω)ᵀ *ᵥ Y ω)) j) =
        fun ω => f (X ω) (e ω) := by
      funext ω; simp only [f, hY ω]
    rw [hfun]; exact hcd
  · intro x hx
    rw [happ x, he.map_eq]
    exact (result_5_6_conditional_distribution_ols_coefficient
      (P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (σ ^ 2 • 1))
      hx β σ j (e := id) HasLaw.id (Y := fun u => x *ᵥ β + u.ofLp) (fun _ => rfl)).map_eq

/-! ### Theorem 5.5 (Kinal 1980: Exact OLS Moment Threshold) -/

/-- ECON Theorem 5.5.
Upper bound `< ⊤` on `∫⁻ q, ofReal (q ^ (-r / 2)) ∂(chiSquared ν)` when `0 < ν` and `r < ν`. -/
private lemma lintegral_rpow_neg_div_two_chiSquared_lt_top {ν : ℕ} (hν : 0 < ν)
    {r : ℝ} (hr : r < (ν : ℝ)) :
    (∫⁻ q : ℝ, ENNReal.ofReal (q ^ (-r / 2)) ∂(chiSquared ν)) < ⊤ := by
  have hν2 : 0 < (ν : ℝ) / 2 := by positivity
  have hf_meas : Measurable (fun q : ℝ => ENNReal.ofReal (q ^ (-r / 2))) :=
    (measurable_id.pow_const (-r / 2)).ennreal_ofReal
  have hg_meas : Measurable (gammaPDF ((ν : ℝ) / 2) (1 / 2)) :=
    (measurable_gammaPDFReal ((ν : ℝ) / 2) (1 / 2)).ennreal_ofReal
  rw [chiSquared, chiSqReal, gammaMeasure,
    lintegral_withDensity_eq_lintegral_mul volume hg_meas hf_meas]
  simp only [Pi.mul_apply]
  rw [← lintegral_add_compl _ (measurableSet_Ici (a := (0 : ℝ))), compl_Ici]
  have hneg : (∫⁻ q in Iio (0 : ℝ),
      gammaPDF ((ν : ℝ) / 2) (1 / 2) q * ENNReal.ofReal (q ^ (-r / 2))) = 0 := by
    rw [setLIntegral_congr_fun measurableSet_Iio (g := fun _ => 0)]
    · simp
    · intro q hq; dsimp only; rw [gammaPDF_of_neg hq, zero_mul]
  rw [hneg, add_zero, setLIntegral_congr (Ioi_ae_eq_Ici (a := (0 : ℝ))).symm]
  set C : ℝ := (1 / 2 : ℝ) ^ ((ν : ℝ) / 2) / Real.Gamma ((ν : ℝ) / 2)
  have hC_pos : 0 < C := div_pos (by positivity) (Real.Gamma_pos_of_pos hν2)
  have hcongr : (∫⁻ q in Ioi (0 : ℝ),
      gammaPDF ((ν : ℝ) / 2) (1 / 2) q * ENNReal.ofReal (q ^ (-r / 2))) =
      ∫⁻ q in Ioi (0 : ℝ),
        ENNReal.ofReal (C * (q ^ (((ν : ℝ) - r) / 2 - 1) * Real.exp (-(1 / 2 : ℝ) * q))) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun q hq => ?_
    rw [mem_Ioi] at hq
    have hg_nn : 0 ≤ (1 / 2 : ℝ) ^ ((ν : ℝ) / 2) / Real.Gamma ((ν : ℝ) / 2) *
        q ^ ((ν : ℝ) / 2 - 1) * Real.exp (-(1 / 2 * q)) := by
      have : 0 < Real.Gamma ((ν : ℝ) / 2) := Real.Gamma_pos_of_pos hν2
      positivity
    rw [gammaPDF, gammaPDFReal, ite_eq_left hq.le, ← ENNReal.ofReal_mul hg_nn]
    congr 1
    have hpow : q ^ ((ν : ℝ) / 2 - 1) * q ^ (-r / 2) = q ^ (((ν : ℝ) - r) / 2 - 1) := by
      rw [← Real.rpow_add hq]; congr 1; ring
    dsimp [C]
    calc
      (1 / 2 : ℝ) ^ ((ν : ℝ) / 2) / Real.Gamma ((ν : ℝ) / 2) * q ^ ((ν : ℝ) / 2 - 1) *
          Real.exp (-(1 / 2 * q)) * q ^ (-r / 2)
        = (1 / 2 : ℝ) ^ ((ν : ℝ) / 2) / Real.Gamma ((ν : ℝ) / 2) *
            ((q ^ ((ν : ℝ) / 2 - 1) * q ^ (-r / 2)) * Real.exp (-(1 / 2 : ℝ) * q)) := by
          rw [neg_mul]; ring
      _ = _ := by rw [hpow]
  rw [hcongr]
  have hint : IntegrableOn
      (fun q : ℝ => C * (q ^ (((ν : ℝ) - r) / 2 - 1) * Real.exp (-(1 / 2 : ℝ) * q)))
      (Ioi 0) volume := by
    have hbase := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1)
      (s := ((ν : ℝ) - r) / 2 - 1) (b := 1 / 2) (by linarith) (by norm_num) (by norm_num)
    refine IntegrableOn.congr_fun (hbase.const_mul C) (fun q _ => ?_) measurableSet_Ioi
    change C * (q ^ (((ν : ℝ) - r) / 2 - 1) * Real.exp (-(1 / 2 : ℝ) * q ^ (1 : ℝ))) = _
    rw [Real.rpow_one]
  have hnn : ∀ᵐ q ∂volume.restrict (Ioi (0 : ℝ)),
      0 ≤ C * (q ^ (((ν : ℝ) - r) / 2 - 1) * Real.exp (-(1 / 2 : ℝ) * q)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
    rw [mem_Ioi] at hq; positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  exact ENNReal.ofReal_lt_top

/-- ECON Theorem 5.5.
Divergence `= ⊤` of `∫⁻ q, ofReal (q ^ (-r / 2)) ∂(chiSquared ν)` when `0 < ν` and `ν ≤ r`. -/
private lemma lintegral_rpow_neg_div_two_chiSquared_eq_top {ν : ℕ} (hν : 0 < ν)
    {r : ℝ} (hr : (ν : ℝ) ≤ r) :
    (∫⁻ q : ℝ, ENNReal.ofReal (q ^ (-r / 2)) ∂(chiSquared ν)) = ⊤ := by
  have hν2 : 0 < (ν : ℝ) / 2 := by positivity
  have hΓ : 0 < Real.Gamma ((ν : ℝ) / 2) := Real.Gamma_pos_of_pos hν2
  have hf_meas : Measurable (fun q : ℝ => ENNReal.ofReal (q ^ (-r / 2))) :=
    (measurable_id.pow_const (-r / 2)).ennreal_ofReal
  have hg_meas : Measurable (gammaPDF ((ν : ℝ) / 2) (1 / 2)) :=
    (measurable_gammaPDFReal ((ν : ℝ) / 2) (1 / 2)).ennreal_ofReal
  rw [chiSquared, chiSqReal, gammaMeasure,
    lintegral_withDensity_eq_lintegral_mul volume hg_meas hf_meas]
  set c₀ : ℝ := ((1 / 2 : ℝ) ^ ((ν : ℝ) / 2) / Real.Gamma ((ν : ℝ) / 2)) * Real.exp (-(1 / 2 : ℝ))
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  by_contra hne_top
  have hlt_top : (∫⁻ a, (gammaPDF ((ν : ℝ) / 2) (1 / 2) *
      fun q => ENNReal.ofReal (q ^ (-r / 2))) a) < ⊤ := lt_top_iff_ne_top.mpr hne_top
  let dyad : ℕ → Set ℝ := fun m => Ioc ((2 : ℝ) ^ (-(m + 1 : ℤ))) ((2 : ℝ) ^ (-(m : ℤ)))
  have hdyad_meas : ∀ m, MeasurableSet (dyad m) := fun _ => measurableSet_Ioc
  have hdyad_disj : Pairwise (Disjoint on dyad) := by
    intro m₁ m₂ hne
    wlog hlt : m₁ < m₂ generalizing m₁ m₂
    · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
    refine Set.disjoint_left.mpr fun q hq1 hq2 => ?_
    rw [mem_Ioc] at hq1 hq2
    have hle_exp : (-(m₂ : ℤ)) ≤ -(m₁ + 1 : ℤ) := by omega
    have hpow_le : (2 : ℝ) ^ (-(m₂ : ℤ)) ≤ (2 : ℝ) ^ (-(m₁ + 1 : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle_exp
    linarith
  have hdyad_lb : ∀ m : ℕ, ENNReal.ofReal (c₀ / 2) ≤
      ∫⁻ q in dyad m, (gammaPDF ((ν : ℝ) / 2) (1 / 2) q * ENNReal.ofReal (q ^ (-r / 2))) := by
    intro m
    have hpt : ∀ q ∈ dyad m, ENNReal.ofReal (c₀ * (2 : ℝ) ^ m) ≤
        gammaPDF ((ν : ℝ) / 2) (1 / 2) q * ENNReal.ofReal (q ^ (-r / 2)) := by
      intro q hq
      rw [mem_Ioc] at hq
      have hq_pos : 0 < q := lt_trans (zpow_pos two_pos _) hq.1
      have hq_le1 : q ≤ 1 := hq.2.trans (by
        have : (-(m : ℤ)) ≤ 0 := by omega
        exact (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) this).trans_eq (by norm_num))
      rw [gammaPDF, gammaPDFReal, ite_eq_left hq_pos.le, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpow : q ^ ((ν : ℝ) / 2 - 1) * q ^ (-r / 2) = q ^ (((ν : ℝ) - r) / 2 - 1) := by
        rw [← Real.rpow_add hq_pos]; congr 1; ring
      have hexp_ge : Real.exp (-(1 / 2 : ℝ)) ≤ Real.exp (-(1 / 2 * q)) :=
        Real.exp_le_exp.mpr (by linarith)
      have hrpow_ge : (2 : ℝ) ^ m ≤ q ^ (((ν : ℝ) - r) / 2 - 1) := by
        have h1 : q ^ (-1 : ℝ) ≤ q ^ (((ν : ℝ) - r) / 2 - 1) :=
          Real.rpow_le_rpow_of_exponent_ge hq_pos hq_le1 (by linarith)
        rw [Real.rpow_neg_one] at h1
        have h2 : (2 : ℝ) ^ m ≤ q⁻¹ := by
          rw [le_inv_comm₀ (by positivity) hq_pos]
          convert hq.2 using 1
          rw [_root_.zpow_neg, zpow_natCast]
        exact h2.trans h1
      calc
        c₀ * (2 : ℝ) ^ m
          = ((1 / 2 : ℝ) ^ ((ν : ℝ) / 2) / Real.Gamma ((ν : ℝ) / 2)) *
              (Real.exp (-(1 / 2 : ℝ)) * (2 : ℝ) ^ m) := by dsimp [c₀]; ring
        _ ≤ ((1 / 2 : ℝ) ^ ((ν : ℝ) / 2) / Real.Gamma ((ν : ℝ) / 2)) *
              (Real.exp (-(1 / 2 * q)) * q ^ (((ν : ℝ) - r) / 2 - 1)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul hexp_ge hrpow_ge (by positivity) (by positivity)
        _ = (1 / 2 : ℝ) ^ ((ν : ℝ) / 2) / Real.Gamma ((ν : ℝ) / 2) * q ^ ((ν : ℝ) / 2 - 1) *
              Real.exp (-(1 / 2 * q)) * q ^ (-r / 2) := by
            rw [← hpow]; ring
    have hvol : volume (dyad m) = ENNReal.ofReal ((2 : ℝ) ^ (-(m + 1 : ℤ))) := by
      dsimp [dyad]
      rw [Real.volume_Ioc]
      congr 1
      have h1 : (2 : ℝ) ^ (-(m : ℤ)) = 2 * (2 : ℝ) ^ (-(m + 1 : ℤ)) := by
        rw [show (-(m : ℤ)) = 1 + (-(m + 1 : ℤ)) by omega, zpow_add₀ two_ne_zero, zpow_one]
      linarith
    calc
      ENNReal.ofReal (c₀ / 2)
        = ENNReal.ofReal (c₀ * (2 : ℝ) ^ m) * ENNReal.ofReal ((2 : ℝ) ^ (-(m + 1 : ℤ))) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have hcancel : (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m + 1 : ℤ)) = 1 / 2 := by
              rw [← zpow_natCast (2 : ℝ) m, ← zpow_add₀ two_ne_zero,
                show (m : ℤ) + -(m + 1 : ℤ) = -1 by omega]
              norm_num
            calc c₀ / 2 = c₀ * (1 / 2) := by ring
              _ = c₀ * ((2 : ℝ) ^ m * (2 : ℝ) ^ (-(m + 1 : ℤ))) := by rw [hcancel]
              _ = c₀ * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m + 1 : ℤ)) := by ring
      _ = ∫⁻ _q in dyad m, ENNReal.ofReal (c₀ * (2 : ℝ) ^ m) := by simp [hvol]
      _ ≤ ∫⁻ q in dyad m, (gammaPDF ((ν : ℝ) / 2) (1 / 2) q * ENNReal.ofReal (q ^ (-r / 2))) :=
          setLIntegral_mono' (hdyad_meas m) hpt
  have hall_M : ∀ M : ℕ, (M : ℝ) * (c₀ / 2) ≤
      (∫⁻ a, (gammaPDF ((ν : ℝ) / 2) (1 / 2) *
        fun q => ENNReal.ofReal (q ^ (-r / 2))) a).toReal := by
    intro M
    have hsum_le : ∑ m ∈ Finset.range M, ENNReal.ofReal (c₀ / 2) ≤
        ∫⁻ a, (gammaPDF ((ν : ℝ) / 2) (1 / 2) *
          fun q => ENNReal.ofReal (q ^ (-r / 2))) a := by
      calc
        ∑ m ∈ Finset.range M, ENNReal.ofReal (c₀ / 2)
          ≤ ∑ m ∈ Finset.range M, ∫⁻ q in dyad m,
              (gammaPDF ((ν : ℝ) / 2) (1 / 2) q * ENNReal.ofReal (q ^ (-r / 2))) :=
            Finset.sum_le_sum fun m _ => hdyad_lb m
        _ = ∫⁻ q in ⋃ m ∈ Finset.range M, dyad m,
              (gammaPDF ((ν : ℝ) / 2) (1 / 2) q * ENNReal.ofReal (q ^ (-r / 2))) :=
            (lintegral_biUnion_finset (hdyad_disj.set_pairwise _) (fun m _ => hdyad_meas m) _).symm
        _ ≤ ∫⁻ a, (gammaPDF ((ν : ℝ) / 2) (1 / 2) *
              fun q => ENNReal.ofReal (q ^ (-r / 2))) a := setLIntegral_le_lintegral _ _
    rw [Finset.sum_const, Finset.card_range, ← ENNReal.ofReal_nsmul, nsmul_eq_mul] at hsum_le
    exact (ENNReal.ofReal_le_iff_le_toReal hlt_top.ne).mp hsum_le
  obtain ⟨M, hM⟩ := exists_nat_gt
    ((∫⁻ a, (gammaPDF ((ν : ℝ) / 2) (1 / 2) *
      fun q => ENNReal.ofReal (q ^ (-r / 2))) a).toReal / (c₀ / 2))
  have hgt : (∫⁻ a, (gammaPDF ((ν : ℝ) / 2) (1 / 2) *
      fun q => ENNReal.ofReal (q ^ (-r / 2))) a).toReal < (M : ℝ) * (c₀ / 2) :=
    (div_lt_iff₀ (half_pos hc₀_pos)).mp hM
  linarith [hall_M M]

/-- ECON Theorem 5.5.
Uniform upper bound `∫⁻ q, ofReal (q ^ (-r / 2)) ∂(noncentralChiSquared ν l) ≤
∫⁻ q, ofReal (q ^ (-r / 2)) ∂(chiSquared ν)` for all `l : ℝ≥0` and `0 ≤ r`. -/
private lemma lintegral_rpow_neg_div_two_noncentralChiSquared_le {ν : ℕ} (hν : 0 < ν)
    (l : ℝ≥0) {r : ℝ} (hr0 : 0 ≤ r) :
    (∫⁻ q : ℝ, ENNReal.ofReal (q ^ (-r / 2)) ∂(StatLean.HypothesisTesting.noncentralChiSquared ν l)) ≤
      ∫⁻ q : ℝ, ENNReal.ofReal (q ^ (-r / 2)) ∂(chiSquared ν) := by
  have hf_meas : Measurable (fun q : ℝ => ENNReal.ofReal (q ^ (-r / 2))) :=
    (measurable_id.pow_const (-r / 2)).ennreal_ofReal
  have hstep : ∀ m : ℕ,
      (∫⁻ q : ℝ, ENNReal.ofReal (q ^ (-r / 2)) ∂(chiSquared (ν + 2 * m))) ≤
        ∫⁻ q : ℝ, ENNReal.ofReal (q ^ (-r / 2)) ∂(chiSquared ν) := by
    intro m
    let P_m := Measure.pi (fun _ : Fin (ν + 2 * m) => gaussianReal 0 1)
    let Z : Fin (ν + 2 * m) → (Fin (ν + 2 * m) → ℝ) → ℝ := fun i ω => ω i
    have hZ_indep : iIndepFun Z P_m := iIndepFun_pi fun _ => measurable_id.aemeasurable
    have hZ_law : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P_m :=
      fun i => ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
    let S_all : (Fin (ν + 2 * m) → ℝ) → ℝ := fun ω => ∑ i : Fin (ν + 2 * m), (ω i) ^ 2
    have hS_all_law : HasLaw S_all (chiSquared (ν + 2 * m)) P_m :=
      Hansen_PSE.Ch05.theorem_5_18 (by omega) hZ_indep hZ_law
    let emb : Fin ν ↪o Fin (ν + 2 * m) := Fin.castLEOrderEmb (by omega)
    let S_sub : (Fin (ν + 2 * m) → ℝ) → ℝ := fun ω => ∑ j : Fin ν, (ω (emb j)) ^ 2
    have hS_sub_law : HasLaw S_sub (chiSquared ν) P_m :=
      Hansen_PSE.Ch05.theorem_5_18 hν (hZ_indep.precomp emb.injective) (fun j => hZ_law (emb j))
    rw [← hS_all_law.map_eq, ← hS_sub_law.map_eq,
      lintegral_map' hf_meas.aemeasurable hS_all_law.aemeasurable,
      lintegral_map' hf_meas.aemeasurable hS_sub_law.aemeasurable]
    have hpos_ae : ∀ᵐ ω ∂P_m, 0 < S_sub ω := by
      have h0 : P_m {ω | S_sub ω ≤ 0} = 0 := by
        have hS_meas : Measurable S_sub :=
          Finset.measurable_sum Finset.univ fun j _ => (measurable_pi_apply (emb j)).pow_const 2
        change P_m (S_sub ⁻¹' Iic 0) = 0
        rw [← Measure.map_apply hS_meas measurableSet_Iic, hS_sub_law.map_eq]
        exact chiSqReal_Iic_zero (Nat.cast_pos.mpr hν)
      rw [ae_iff]
      have hset : {ω | ¬ 0 < S_sub ω} = {ω | S_sub ω ≤ 0} := by ext ω; simp
      rw [hset]
      exact h0
    refine lintegral_mono_ae ?_
    filter_upwards [hpos_ae] with ω hω_pos
    refine ENNReal.ofReal_le_ofReal ?_
    have hle_sum : S_sub ω ≤ S_all ω := by
      dsimp [S_sub, S_all]
      have himg : (∑ j : Fin ν, (ω (emb j)) ^ 2) =
          ∑ i ∈ Finset.univ.image emb, (ω i) ^ 2 :=
        (Finset.sum_image (f := fun i => (ω i) ^ 2) (s := Finset.univ)
          fun _ _ _ _ h => emb.injective h).symm
      rw [himg]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    exact Real.rpow_le_rpow_of_nonpos hω_pos hle_sum (by linarith)
  rw [noncentralChiSquared_eq_poisson_bind_chiSquared hν l,
    Measure.lintegral_bind Measurable.of_discrete.aemeasurable hf_meas.aemeasurable]
  calc
    (∫⁻ m : ℕ, ∫⁻ q, ENNReal.ofReal (q ^ (-r / 2)) ∂(chiSquared (ν + 2 * m)) ∂(poissonMeasure (l / 2)))
      ≤ ∫⁻ _m : ℕ, (∫⁻ q, ENNReal.ofReal (q ^ (-r / 2)) ∂(chiSquared ν)) ∂(poissonMeasure (l / 2)) :=
        lintegral_mono hstep
    _ = ∫⁻ q, ENNReal.ofReal (q ^ (-r / 2)) ∂(chiSquared ν) := by
        simp [measure_univ]

/-- ECON Theorem 5.5.
Divergence `= ⊤` of `∫⁻ q, ofReal (q ^ (-r / 2)) ∂(noncentralChiSquared ν l)` for all `l : ℝ≥0`
whenever `0 < ν` and `ν ≤ r`. -/
private lemma lintegral_rpow_neg_div_two_noncentralChiSquared_eq_top {ν : ℕ} (hν : 0 < ν)
    (l : ℝ≥0) {r : ℝ} (hr : (ν : ℝ) ≤ r) :
    (∫⁻ q : ℝ, ENNReal.ofReal (q ^ (-r / 2)) ∂(StatLean.HypothesisTesting.noncentralChiSquared ν l)) = ⊤ := by
  have heq_nc : StatLean.HypothesisTesting.noncentralChiSquared ν l = ncChiSqReal (ν : ℝ) l := by
    rw [noncentralChiSquared_eq_poisson_bind_chiSquared hν l, ncChiSqReal]
    congr 1; funext i; change chiSqReal _ = chiSqReal _; congr 1; push_cast; rfl
  rw [heq_nc, ncChiSqReal_eq_sum, lintegral_sum_measure, ENNReal.tsum_eq_top_of_eq_top]
  refine ⟨0, ?_⟩
  rw [lintegral_smul_measure, smul_eq_mul]
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
  change ENNReal.ofReal (Real.exp (-(l : ℝ) / 2)) *
      (∫⁻ q, ENNReal.ofReal (q ^ (-r / 2)) ∂(chiSqReal ((ν : ℝ) + 2 * (0 : ℕ)))) = ⊤
  simp only [Nat.cast_zero, mul_zero, add_zero]
  change ENNReal.ofReal (Real.exp (-(l : ℝ) / 2)) *
      (∫⁻ q, ENNReal.ofReal (q ^ (-r / 2)) ∂(chiSquared ν)) = ⊤
  rw [lintegral_rpow_neg_div_two_chiSquared_eq_top hν hr,
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne']

/-- ECON Theorem 5.5.
Spectral noncentral chi-square representation for a symmetric idempotent matrix `Q` of trace `ν`:
for `z ~ N(μ, I_n)`, `‖Q z‖²` has law `noncentralChiSquared ν (‖B_Q μ‖₊ ^ 2)` for an explicit
`ν × n` partial isometry `B_Q`. -/
private lemma hasLaw_norm_sq_symm_idempotent_noncentral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n ν : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ_symm : Qᵀ = Q) (hQ_idem : Q * Q = Q) (hQ_tr : Q.trace = (ν : ℝ))
    (μ : EuclideanSpace ℝ (Fin n)) {z : Ω → EuclideanSpace ℝ (Fin n)}
    (hz : HasLaw z (multivariateGaussian μ 1) P) :
    ∃ l : ℝ≥0,
      HasLaw (fun ω => ∑ i : Fin n, ((Q *ᵥ (z ω).ofLp) i) ^ 2)
        (StatLean.HypothesisTesting.noncentralChiSquared ν l) P := by
  classical
  have hQ_herm : Q.IsHermitian := by
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hidem_elem : IsIdempotentElem Q := hQ_idem
  have hspec : spectrum ℝ Q ⊆ ({0, 1} : Set ℝ) := IsIdempotentElem.spectrum_subset ℝ hidem_elem
  set ev := hQ_herm.eigenvalues
  have hev01 : ∀ i : Fin n, ev i = 0 ∨ ev i = 1 := fun i => by
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using
      hspec (hQ_herm.eigenvalues_mem_spectrum_real i)
  set S₁ := Finset.univ.filter (fun i : Fin n => ev i = 1)
  set S₀ := Finset.univ.filter (fun i : Fin n => ev i = 0)
  have hdisj : Disjoint S₁ S₀ := by
    rw [Finset.disjoint_filter]; intro i _ h1 h0; linarith
  have hunion : S₁ ∪ S₀ = Finset.univ := by
    ext i; simp only [S₁, S₀, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact (hev01 i).symm
  have hcard1 : Fintype.card {i : Fin n // ev i = 1} = ν := by
    have htr := hQ_herm.trace_eq_sum_eigenvalues
    change Q.trace = ∑ i : Fin n, ev i at htr
    rw [hQ_tr, ← hunion, Finset.sum_union hdisj] at htr
    have hsum1 : ∑ i ∈ S₁, ev i = (S₁.card : ℝ) := by
      calc ∑ i ∈ S₁, ev i = ∑ _i ∈ S₁, (1 : ℝ) :=
            Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
        _ = (S₁.card : ℝ) := by simp
    have hsum0 : ∑ i ∈ S₀, ev i = 0 :=
      Finset.sum_eq_zero fun i hi => (Finset.mem_filter.mp hi).2
    rw [hsum1, hsum0, add_zero] at htr
    have hS1_eq : S₁.card = ν := Nat.cast_injective htr.symm
    exact (Fintype.card_subtype _).trans hS1_eq
  let e_sub : Fin ν ≃ {i : Fin n // ev i = 1} := (Fintype.equivFinOfCardEq hcard1).symm
  set U : Matrix (Fin n) (Fin n) ℝ := (hQ_herm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hUtU : star U * U = 1 := hQ_herm.eigenvectorUnitary.prop.1
  have hUt_eq : star U = Uᵀ := Matrix.conjTranspose_eq_transpose_of_trivial U
  let B : Matrix (Fin ν) (Fin n) ℝ := Matrix.of fun r c => Uᵀ (e_sub r).1 c
  have hBBt : B * Bᵀ = 1 := by
    ext r₁ r₂
    have h1 : (B * Bᵀ) r₁ r₂ = (Uᵀ * U) (e_sub r₁).1 (e_sub r₂).1 := by
      simp [B, Matrix.mul_apply, Matrix.transpose_apply]
    rw [h1, ← hUt_eq, hUtU, Matrix.one_apply, Matrix.one_apply]
    by_cases h : r₁ = r₂
    · subst h; simp
    · have hne : (e_sub r₁).1 ≠ (e_sub r₂).1 := fun hc => h (e_sub.injective (Subtype.ext hc))
      simp [hne, h]
  have hnorm_eq : ∀ v : Fin n → ℝ,
      (∑ i : Fin n, ((Q *ᵥ v) i) ^ 2) = ‖WithLp.toLp 2 (B *ᵥ v)‖ ^ 2 := by
    intro v
    have hspec_eq : Q = U * Matrix.diagonal ev * Uᵀ := by
      have hs := hQ_herm.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hs
      simpa [U, ev, hUt_eq] using hs
    have hQv : (∑ i : Fin n, ((Q *ᵥ v) i) ^ 2) = v ⬝ᵥ (Q *ᵥ v) := by
      have hsq_dot : (∑ i : Fin n, ((Q *ᵥ v) i) ^ 2) = (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v) := by
        simp [dotProduct, sq]
      rw [hsq_dot]
      calc (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v)
          = ((Q *ᵥ v) ᵥ* Qᵀ) ⬝ᵥ v := by rw [Matrix.dotProduct_mulVec, hQ_symm]
        _ = (Q *ᵥ (Q *ᵥ v)) ⬝ᵥ v := by rw [Matrix.vecMul_transpose]
        _ = (Q *ᵥ v) ⬝ᵥ v := by rw [Matrix.mulVec_mulVec, hQ_idem]
        _ = v ⬝ᵥ (Q *ᵥ v) := dotProduct_comm _ _
    rw [hQv, hspec_eq]
    have hdiag : v ⬝ᵥ ((U * Matrix.diagonal ev * Uᵀ) *ᵥ v) =
        ∑ i : Fin n, ev i * ((Uᵀ *ᵥ v) i) ^ 2 := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hswap : v ⬝ᵥ (U *ᵥ (Matrix.diagonal ev *ᵥ (Uᵀ *ᵥ v))) =
          (Uᵀ *ᵥ v) ⬝ᵥ (Matrix.diagonal ev *ᵥ (Uᵀ *ᵥ v)) := by
        rw [Matrix.dotProduct_mulVec]
        congr 1
        rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose]
      rw [hswap]
      simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hdiag, ← hunion, Finset.sum_union hdisj]
    have h0 : ∑ i ∈ S₀, ev i * ((Uᵀ *ᵥ v) i) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [(Finset.mem_filter.mp hi).2, zero_mul]
    have h1 : ∑ i ∈ S₁, ev i * ((Uᵀ *ᵥ v) i) ^ 2 = ∑ i ∈ S₁, ((Uᵀ *ᵥ v) i) ^ 2 :=
      Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2, one_mul]
    rw [h0, add_zero, h1, EuclideanSpace.real_norm_sq_eq]
    have hsub_sum : (∑ i ∈ S₁, ((Uᵀ *ᵥ v) i) ^ 2) =
        ∑ s : {i : Fin n // ev i = 1}, ((Uᵀ *ᵥ v) s.1) ^ 2 :=
      Finset.sum_subtype S₁ (fun i => by simp [S₁]) (fun i => ((Uᵀ *ᵥ v) i) ^ 2)
    rw [hsub_sum, ← Equiv.sum_comp e_sub (fun s => ((Uᵀ *ᵥ v) s.1) ^ 2)]
    refine Finset.sum_congr rfl fun r _ => by simp [B, mulVec, dotProduct]
  set μ_B : EuclideanSpace ℝ (Fin ν) := ProbabilityTheory.matrixToEuclideanCLMRect B μ
  refine ⟨‖μ_B‖₊ ^ 2, ?_⟩
  have hBz : HasLaw (fun ω => ProbabilityTheory.matrixToEuclideanCLMRect B (z ω))
      (multivariateGaussian μ_B 1) P := by
    have h := theorem_5_2 0 B Matrix.PosSemidef.one hz
    simpa [zero_add, Matrix.mul_one, hBBt, μ_B] using h
  have hnc := HasLaw.comp
    ⟨(continuous_norm.pow 2).measurable.aemeasurable,
      Hansen_PSE.Ch05.theorem_5_22_part_a ν μ_B⟩ hBz
  refine hnc.congr ?_
  filter_upwards with ω
  dsimp only [Function.comp_apply]
  rw [hnorm_eq (z ω).ofLp]
  rfl

private def skipIdx {k : ℕ} (j : Fin k) (m : Fin (k - 1)) : Fin k :=
  ⟨if m.1 < j.1 then m.1 else m.1 + 1, by
    have := j.isLt; have := m.isLt; split_ifs <;> omega⟩

private lemma skipIdx_injective {k : ℕ} (j : Fin k) : Function.Injective (skipIdx j) := by
  intro m₁ m₂ h
  apply Fin.ext
  have hv := congrArg Fin.val h
  dsimp [skipIdx] at hv
  split_ifs at hv <;> omega

private lemma skipIdx_ne {k : ℕ} (j : Fin k) (m : Fin (k - 1)) : skipIdx j m ≠ j := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [skipIdx] at hv
  split_ifs at hv <;> omega

private lemma exists_skipIdx_eq {k : ℕ} {j q : Fin k} (hq : q ≠ j) :
    ∃ m : Fin (k - 1), skipIdx j m = q := by
  have hqv : q.1 ≠ j.1 := fun he => hq (Fin.ext he)
  by_cases hlt : q.1 < j.1
  · refine ⟨⟨q.1, by have := j.isLt; omega⟩, ?_⟩
    ext; simp [skipIdx, hlt]
  · refine ⟨⟨q.1 - 1, by have := q.isLt; omega⟩, ?_⟩
    ext; dsimp [skipIdx]
    have hnot : ¬ (q.1 - 1 < j.1) := by omega
    rw [ite_eq_right hnot]; omega

private lemma skipIdx_last {d : ℕ} (m : Fin (d + 1 - 1)) :
    skipIdx (Fin.last d) m = ⟨m.1, by omega⟩ := by
  ext; dsimp [skipIdx, Fin.last]
  have hlt : m.1 < d := by omega
  rw [ite_eq_left hlt]

private lemma measurable_nonsing_inv {p : ℕ} :
    Measurable (fun B : Matrix (Fin p) (Fin p) ℝ => B⁻¹) := by
  have hentryB : ∀ (i j : Fin p), Measurable (fun B : Matrix (Fin p) (Fin p) ℝ => B i j) :=
    fun i j => (measurable_pi_apply j).comp (measurable_pi_apply i)
  refine measurable_pi_iff.mpr fun r => measurable_pi_iff.mpr fun c => ?_
  have hfn : (fun B : Matrix (Fin p) (Fin p) ℝ => B⁻¹ r c) =
      fun B => (B.det)⁻¹ * (B.updateRow c (Pi.single r (1 : ℝ))).det := by
    ext B
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, Matrix.adjugate_apply, smul_eq_mul]
  rw [hfn]
  have hdet : Continuous (fun B : Matrix (Fin p) (Fin p) ℝ => B.det) := by fun_prop
  have hupd : Measurable (fun B : Matrix (Fin p) (Fin p) ℝ =>
      B.updateRow c (Pi.single r (1 : ℝ))) := by
    refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
    by_cases h : i = c
    · subst h; simp only [Matrix.updateRow_self]; exact measurable_const
    · simp only [Matrix.updateRow_ne h]; exact hentryB i j
  exact hdet.measurable.inv.mul (hdet.measurable.comp hupd)

private lemma measurable_gram {n m : ℕ} :
    Measurable (fun A : Matrix (Fin n) (Fin m) ℝ => Aᵀ * A) := by
  have hentry : ∀ (i : Fin n) (q : Fin m),
      Measurable (fun A : Matrix (Fin n) (Fin m) ℝ => A i q) :=
    fun i q => (measurable_pi_apply q).comp (measurable_pi_apply i)
  refine measurable_pi_iff.mpr fun r => measurable_pi_iff.mpr fun c => ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.measurable_sum Finset.univ fun i _ => (hentry i r).mul (hentry i c)

private lemma measurable_annih {n m : ℕ} :
    Measurable (fun A : Matrix (Fin n) (Fin m) ℝ => 1 - A * (Aᵀ * A)⁻¹ * Aᵀ) := by
  have hinv : Measurable (fun A : Matrix (Fin n) (Fin m) ℝ => (Aᵀ * A)⁻¹) :=
    measurable_nonsing_inv.comp measurable_gram
  have hentryA : ∀ (i : Fin n) (q : Fin m),
      Measurable (fun A : Matrix (Fin n) (Fin m) ℝ => A i q) :=
    fun i q => (measurable_pi_apply q).comp (measurable_pi_apply i)
  have hentryInv : ∀ (q₁ q₂ : Fin m),
      Measurable (fun A : Matrix (Fin n) (Fin m) ℝ => (Aᵀ * A)⁻¹ q₁ q₂) :=
    fun q₁ q₂ => (measurable_pi_apply q₂).comp ((measurable_pi_apply q₁).comp hinv)
  refine measurable_pi_iff.mpr fun r => measurable_pi_iff.mpr fun c => ?_
  have hexp : (fun A : Matrix (Fin n) (Fin m) ℝ =>
      ((1 : Matrix (Fin n) (Fin n) ℝ) - A * (Aᵀ * A)⁻¹ * Aᵀ) r c) =
      fun A => (1 : Matrix (Fin n) (Fin n) ℝ) r c -
        ∑ q₁ : Fin m, (∑ q₂ : Fin m, A r q₂ * (Aᵀ * A)⁻¹ q₂ q₁) * A c q₁ := by
    ext A
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [hexp]
  refine measurable_const.sub ?_
  refine Finset.measurable_sum Finset.univ fun q₁ _ => ?_
  exact (Finset.measurable_sum Finset.univ fun q₂ _ =>
    (hentryA r q₂).mul (hentryInv q₂ q₁)).mul (hentryA c q₁)

/-- ECON Theorem 5.5.
Frisch-Waugh-Lovell single-coordinate identity: for `X : Matrix (Fin n) (Fin k) ℝ` of rank `k` and
any column `j : Fin k`, let `X_{-j}` be the remaining `k - 1` columns and
`u_j = (1 - X_{-j} (X_{-j}ᵀ X_{-j})⁻¹ X_{-j}ᵀ) x_j`. Then `u_j ⬝ᵥ u_j > 0` and
`((Xᵀ X)⁻¹ Xᵀ w) j = (u_j ⬝ᵥ w) / (u_j ⬝ᵥ u_j)` for every `w : Fin n → ℝ`. -/
private lemma fwl_coord_identity {n k : ℕ} {X : Matrix (Fin n) (Fin k) ℝ}
    (hrank : X.rank = k) (j : Fin k) :
    let X_rem : Matrix (Fin n) (Fin (k - 1)) ℝ :=
      Matrix.of fun i (m : Fin (k - 1)) => X i (skipIdx j m)
    let M_rem : Matrix (Fin n) (Fin n) ℝ := 1 - X_rem * (X_remᵀ * X_rem)⁻¹ * X_remᵀ
    let u_j : Fin n → ℝ := M_rem *ᵥ (fun i => X i j)
    X_rem.rank = k - 1 ∧
      0 < u_j ⬝ᵥ u_j ∧
      ∀ w : Fin n → ℝ, ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ w)) j = (u_j ⬝ᵥ w) / (u_j ⬝ᵥ u_j) := by
  intro X_rem M_rem u_j
  obtain ⟨hpd_X, hdet_X⟩ := (rank_eq_iff_posDef_and_isUnit X).mp hrank
  let emb : Fin (k - 1) → Fin k := skipIdx j
  have hemb_inj : Function.Injective emb := skipIdx_injective j
  have hemb_ne : ∀ m, emb m ≠ j := skipIdx_ne j
  -- Full rank of X_rem
  have hrank_rem : X_rem.rank = k - 1 := by
    rw [rank_eq_iff_posDef_and_isUnit]
    have hpd_rem : (X_remᵀ * X_rem).PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨?_, fun c hc => ?_⟩
      · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
          Matrix.transpose_mul, Matrix.transpose_transpose]
      · simp only [star_trivial]
        let c_ext : Fin k → ℝ := fun q =>
          ∑ m : Fin (k - 1), if emb m = q then c m else 0
        have hc_ext_ne : c_ext ≠ 0 := by
          obtain ⟨m₀, hm₀⟩ := Function.ne_iff.mp hc
          intro h0
          have hm := congrFun h0 (emb m₀)
          simp only [c_ext, Pi.zero_apply] at hm
          rw [Finset.sum_eq_single m₀
            (fun m _ hne => ite_eq_right (fun he => hne (hemb_inj he)))
            (fun h => False.elim (h (Finset.mem_univ m₀))), ite_eq_left rfl] at hm
          exact hm₀ hm
        have hmul_eq : X_rem *ᵥ c = X *ᵥ c_ext := by
          ext i
          simp only [X_rem, c_ext, mulVec, dotProduct, of_apply, Finset.mul_sum, mul_ite, mul_zero]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_eq_single (emb m)
            (fun q _ hne => ite_eq_right hne.symm)
            (fun h => False.elim (h (Finset.mem_univ _))), ite_eq_left rfl]
        have hdot_eq : c ⬝ᵥ ((X_remᵀ * X_rem) *ᵥ c) = c_ext ⬝ᵥ ((Xᵀ * X) *ᵥ c_ext) := by
          have h1 : ∀ {p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) (v : Fin p → ℝ),
              v ⬝ᵥ ((Aᵀ * A) *ᵥ v) = (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := fun A v => by
            rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
          rw [h1, h1, hmul_eq]
        rw [hdot_eq]
        exact hpd_X.dotProduct_mulVec_pos hc_ext_ne
    exact ⟨hpd_rem, isUnit_iff_ne_zero.mpr hpd_rem.det_pos.ne'⟩
  obtain ⟨hpd_rem, hdet_rem⟩ := (rank_eq_iff_posDef_and_isUnit X_rem).mp hrank_rem
  have hM_symm : M_remᵀ = M_rem := by
    dsimp [M_rem]
    have hinv_sym : ((X_remᵀ * X_rem)⁻¹)ᵀ = (X_remᵀ * X_rem)⁻¹ := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hpd_rem.inv.isHermitian
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hinv_sym, Matrix.mul_assoc]
  have hM_ann : M_rem * X_rem = 0 := by
    dsimp [M_rem]
    have hcancel : X_rem * (X_remᵀ * X_rem)⁻¹ * X_remᵀ * X_rem = X_rem := by
      calc X_rem * (X_remᵀ * X_rem)⁻¹ * X_remᵀ * X_rem
          = (X_rem * (X_remᵀ * X_rem)⁻¹) * (X_remᵀ * X_rem) := by
            simp only [Matrix.mul_assoc]
        _ = X_rem * ((X_remᵀ * X_rem)⁻¹ * (X_remᵀ * X_rem)) := by
            rw [Matrix.mul_assoc]
        _ = X_rem := by rw [Matrix.nonsing_inv_mul _ hdet_rem, Matrix.mul_one]
    rw [Matrix.sub_mul, Matrix.one_mul, hcancel, sub_self]
  have hXt_rem_u : X_remᵀ *ᵥ u_j = 0 := by
    dsimp [u_j]
    rw [Matrix.mulVec_mulVec, ← hM_symm, ← Matrix.transpose_mul, hM_ann,
      Matrix.transpose_zero, Matrix.zero_mulVec]
  -- u_j ≠ 0 since X has rank k
  have hu_ne : u_j ≠ 0 := by
    intro hu0
    set γ : Fin (k - 1) → ℝ := (X_remᵀ * X_rem)⁻¹ *ᵥ (X_remᵀ *ᵥ fun i => X i j)
    have hxj_eq : (fun i => X i j) = X_rem *ᵥ γ := by
      have h1 : u_j = (fun i => X i j) - X_rem *ᵥ γ := by
        dsimp [u_j, M_rem, γ]
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          Matrix.mul_assoc]
      exact sub_eq_zero.mp (h1.symm.trans hu0)
    let c_bad : Fin k → ℝ := fun q =>
      if q = j then 1 else -(∑ m : Fin (k - 1), if emb m = q then γ m else 0)
    have hc_bad_ne : c_bad ≠ 0 :=
      fun h0 => (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [c_bad] using congrFun h0 j)
    have hXc0 : X *ᵥ c_bad = 0 := by
      ext i
      have hrem_i : (X_rem *ᵥ γ) i =
          ∑ q ∈ Finset.univ.erase j, X i q * (∑ m : Fin (k - 1), if emb m = q then γ m else 0) := by
        simp only [X_rem, mulVec, dotProduct, of_apply, Finset.mul_sum, mul_ite, mul_zero]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_eq_single (emb m)
          (fun q _ hne => ite_eq_right hne.symm)
          (fun h => False.elim (h (Finset.mem_erase.mpr ⟨hemb_ne m, Finset.mem_univ _⟩))),
          ite_eq_left rfl]
      have hsum_split := (Finset.add_sum_erase Finset.univ (fun q => X i q * c_bad q)
        (Finset.mem_univ j)).symm
      change (X *ᵥ c_bad) i = 0
      simp only [mulVec, dotProduct]
      rw [hsum_split]
      have hj_term : X i j * c_bad j = X i j := by simp [c_bad]
      have herase_term : ∑ q ∈ Finset.univ.erase j, X i q * c_bad q = -(X_rem *ᵥ γ) i := by
        rw [hrem_i, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hqj : q ≠ j := (Finset.mem_erase.mp hq).1
        simp [c_bad, hqj]
      rw [hj_term, herase_term, congrFun hxj_eq i, add_neg_cancel]
    have h0g : (Xᵀ * X) *ᵥ c_bad = 0 := by rw [← Matrix.mulVec_mulVec, hXc0, Matrix.mulVec_zero]
    have hc0 : c_bad = 0 := by
      have := congrArg ((Xᵀ * X)⁻¹ *ᵥ ·) h0g
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet_X, Matrix.one_mulVec,
        Matrix.mulVec_zero] at this
    exact hc_bad_ne hc0
  have hu_pos : 0 < u_j ⬝ᵥ u_j := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu_ne
    exact Finset.sum_pos' (fun i _ => mul_self_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
  -- u_j ∈ range X and Xᵀ *ᵥ u_j = Pi.single j (u_j ⬝ᵥ u_j)
  have hu_in_col : ∃ d : Fin k → ℝ, u_j = X *ᵥ d := by
    set γ : Fin (k - 1) → ℝ := (X_remᵀ * X_rem)⁻¹ *ᵥ (X_remᵀ *ᵥ fun i => X i j)
    let d : Fin k → ℝ := fun q =>
      if q = j then 1 else -(∑ m : Fin (k - 1), if emb m = q then γ m else 0)
    refine ⟨d, ?_⟩
    ext i
    have h1 : u_j i = X i j - (X_rem *ᵥ γ) i := by
      have hu_eq : u_j = (fun r => X r j) - X_rem *ᵥ γ := by
        dsimp [u_j, M_rem, γ]
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          Matrix.mul_assoc]
      exact congrFun hu_eq i
    have hrem_i : (X_rem *ᵥ γ) i =
        ∑ q ∈ Finset.univ.erase j, X i q * (∑ m : Fin (k - 1), if emb m = q then γ m else 0) := by
      simp only [X_rem, mulVec, dotProduct, of_apply, Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_eq_single (emb m)
        (fun q _ hne => ite_eq_right hne.symm)
        (fun h => False.elim (h (Finset.mem_erase.mpr ⟨hemb_ne m, Finset.mem_univ _⟩))),
        ite_eq_left rfl]
    change u_j i = ∑ q : Fin k, X i q * d q
    rw [← Finset.add_sum_erase Finset.univ (fun q => X i q * d q) (Finset.mem_univ j), h1, hrem_i]
    have hj_d : X i j * d j = X i j := by simp [d]
    have her_d : ∑ q ∈ Finset.univ.erase j, X i q * d q =
        -(∑ q ∈ Finset.univ.erase j, X i q * (∑ m : Fin (k - 1), if emb m = q then γ m else 0)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun q hq => by
        have hqj : q ≠ j := (Finset.mem_erase.mp hq).1
        simp [d, hqj]
    rw [hj_d, her_d, sub_eq_add_neg]
  have hXtu : Xᵀ *ᵥ u_j = Pi.single j (u_j ⬝ᵥ u_j) := by
    ext q
    rcases eq_or_ne q j with rfl | hqj
    · simp only [Pi.single_eq_same, mulVec, transpose_apply]
      have hM_idem : M_rem * M_rem = M_rem := by
        have hP_idem : (X_rem * (X_remᵀ * X_rem)⁻¹ * X_remᵀ) *
            (X_rem * (X_remᵀ * X_rem)⁻¹ * X_remᵀ) =
            X_rem * (X_remᵀ * X_rem)⁻¹ * X_remᵀ := by
          calc (X_rem * (X_remᵀ * X_rem)⁻¹ * X_remᵀ) * (X_rem * (X_remᵀ * X_rem)⁻¹ * X_remᵀ)
              = ((X_rem * (X_remᵀ * X_rem)⁻¹) * (X_remᵀ * X_rem)) *
                  ((X_remᵀ * X_rem)⁻¹ * X_remᵀ) := by simp only [Matrix.mul_assoc]
            _ = (X_rem * ((X_remᵀ * X_rem)⁻¹ * (X_remᵀ * X_rem))) *
                  ((X_remᵀ * X_rem)⁻¹ * X_remᵀ) := by rw [Matrix.mul_assoc X_rem]
            _ = X_rem * (X_remᵀ * X_rem)⁻¹ * X_remᵀ := by
                  rw [Matrix.nonsing_inv_mul _ hdet_rem, Matrix.mul_one, Matrix.mul_assoc]
        dsimp [M_rem]
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hP_idem,
          sub_self, sub_zero]
      let xq : Fin n → ℝ := fun i => X i q
      change xq ⬝ᵥ (M_rem *ᵥ xq) = (M_rem *ᵥ xq) ⬝ᵥ (M_rem *ᵥ xq)
      symm
      calc (M_rem *ᵥ xq) ⬝ᵥ (M_rem *ᵥ xq)
          = ((M_rem *ᵥ xq) ᵥ* M_remᵀ) ⬝ᵥ xq := by rw [Matrix.dotProduct_mulVec, hM_symm]
        _ = (M_rem *ᵥ (M_rem *ᵥ xq)) ⬝ᵥ xq := by rw [Matrix.vecMul_transpose]
        _ = (M_rem *ᵥ xq) ⬝ᵥ xq := by rw [Matrix.mulVec_mulVec, hM_idem]
        _ = xq ⬝ᵥ (M_rem *ᵥ xq) := dotProduct_comm _ _
    · rw [Pi.single_eq_of_ne hqj]
      obtain ⟨m, hem⟩ := exists_skipIdx_eq hqj
      have h0 := congrFun hXt_rem_u m
      simp only [X_rem, mulVec, dotProduct, transpose_apply, of_apply, Pi.zero_apply] at h0 ⊢
      simpa [hem] using h0
  refine ⟨hrank_rem, hu_pos, fun w => ?_⟩
  obtain ⟨d, hd⟩ := hu_in_col
  have hPX_u : X *ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ u_j)) = u_j := by
    have hcanc : (X * (Xᵀ * X)⁻¹) * Xᵀ * X = X := by
      calc (X * (Xᵀ * X)⁻¹) * Xᵀ * X
          = X * ((Xᵀ * X)⁻¹ * (Xᵀ * X)) := by simp only [Matrix.mul_assoc]
        _ = X := by rw [Matrix.nonsing_inv_mul _ hdet_X, Matrix.mul_one]
    rw [hd, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hcanc]
  have hkey : ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ w)) j * (u_j ⬝ᵥ u_j) = u_j ⬝ᵥ w := by
    have h1 : Pi.single j (u_j ⬝ᵥ u_j) ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ w)) =
        (u_j ⬝ᵥ u_j) * ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ w)) j := by simp
    have h2 : (Xᵀ *ᵥ u_j) ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ w)) = u_j ⬝ᵥ w := by
      have hinv_sym : ((Xᵀ * X)⁻¹)ᵀ = (Xᵀ * X)⁻¹ := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hpd_X.inv.isHermitian
      calc
        (Xᵀ *ᵥ u_j) ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ w))
          = ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ u_j)) ⬝ᵥ (Xᵀ *ᵥ w) := by
              rw [Matrix.dotProduct_mulVec, ← hinv_sym, Matrix.vecMul_transpose, hinv_sym]
        _ = (X *ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ u_j))) ⬝ᵥ w := by
              rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        _ = u_j ⬝ᵥ w := by rw [hPX_u]
    rw [← hXtu] at h1
    linarith
  exact eq_div_of_mul_eq hu_pos.ne' hkey

/-- ECON Theorem 5.5.
Elementary power inequality `(a + b) ^ r ≤ (2 : ℝ) ^ r * (a ^ r + b ^ r)` for `0 ≤ a, b` and `0 ≤ r`. -/
private lemma add_rpow_le_two_rpow_mul {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    (a + b) ^ r ≤ (2 : ℝ) ^ r * (a ^ r + b ^ r) := by
  have hm : a + b ≤ 2 * max a b := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have hmax_nn : 0 ≤ max a b := le_max_of_le_left ha
  calc
    (a + b) ^ r ≤ (2 * max a b) ^ r := Real.rpow_le_rpow (by positivity) hm hr
    _ = (2 : ℝ) ^ r * (max a b) ^ r := Real.mul_rpow zero_le_two hmax_nn
    _ ≤ (2 : ℝ) ^ r * (a ^ r + b ^ r) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases le_total a b with h | h
        · rw [max_eq_right h]; linarith [Real.rpow_nonneg ha r]
        · rw [max_eq_left h]; linarith [Real.rpow_nonneg hb r]

/-- ECON Theorem 5.5.
Stacking `n` mutually independent jointly Gaussian pairs `(u_i, w_i)` where `u_i ~ N(0, τ²)` is
independent of `w_i` for every `i : Fin n` yields `IndepFun u_vec w_vec P` and
`HasLaw u_vec (multivariateGaussian 0 (τ² • 1)) P`. -/
private lemma indepFun_and_hasLaw_stacked_gaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n d : ℕ} {u : Fin n → Ω → ℝ} {w : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    {τ : ℝ} (_hτ : 0 ≤ τ)
    (h_pair_gauss : ∀ i : Fin n,
      HasGaussianLaw (fun ω => (u i ω, w i ω)) P)
    (h_iindep : iIndepFun (fun i ω => (u i ω, w i ω)) P)
    (h_indep_each : ∀ i : Fin n, IndepFun (u i) (w i) P)
    (h_law_each : ∀ i : Fin n, HasLaw (u i) (gaussianReal 0 ⟨τ ^ 2, sq_nonneg τ⟩) P) :
    let u_vec : Ω → EuclideanSpace ℝ (Fin n) := fun ω => WithLp.toLp 2 (fun i => u i ω)
    let w_mat : Ω → Matrix (Fin n) (Fin d) ℝ := fun ω i j => w i ω j
    IndepFun u_vec w_mat P ∧
      HasLaw u_vec (multivariateGaussian 0 (τ ^ 2 • 1)) P := by
  intro u_vec w_mat
  have hu_iindep : iIndepFun u P :=
    h_iindep.comp (fun _ => Prod.fst) (fun _ => measurable_fst)
  have hu_pi_map : P.map (fun ω i => u i ω) =
      Measure.pi (fun _ : Fin n => gaussianReal 0 ⟨τ ^ 2, sq_nonneg τ⟩) := by
    have h1 := (iIndepFun_iff_map_fun_eq_pi_map fun i => (h_law_each i).aemeasurable).mp hu_iindep
    rw [h1]
    congr 1; funext i; exact (h_law_each i).map_eq
  have hpi_scale : (Measure.pi fun _ : Fin n => gaussianReal 0 ⟨τ ^ 2, sq_nonneg τ⟩).map
      (WithLp.toLp 2) = multivariateGaussian 0 (τ ^ 2 • 1) := by
    have hscale1 : gaussianReal 0 ⟨τ ^ 2, sq_nonneg τ⟩ =
        (gaussianReal 0 1).map (fun x : ℝ => τ * x) := by
      have hm := gaussianReal_map_const_mul (μ := 0) (v := (1 : ℝ≥0)) τ
      rw [mul_zero, mul_one] at hm
      exact hm.symm
    have : ∀ i : Fin n,
        IsProbabilityMeasure ((fun _ : Fin n => gaussianReal 0 ⟨τ ^ 2, sq_nonneg τ⟩) i) :=
      fun _ => ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 ⟨τ ^ 2, sq_nonneg τ⟩
    have hpi_eq : Measure.pi (fun _ : Fin n => gaussianReal 0 ⟨τ ^ 2, sq_nonneg τ⟩) =
        (Measure.pi fun _ : Fin n => gaussianReal 0 1).map (fun z i => τ * z i) := by
      have hmp : MeasurePreserving (fun (z : Fin n → ℝ) (i : Fin n) => τ * z i)
          (Measure.pi fun _ : Fin n => gaussianReal 0 1)
          (Measure.pi fun _ : Fin n => gaussianReal 0 ⟨τ ^ 2, sq_nonneg τ⟩) :=
        measurePreserving_pi _ _ fun _ => ⟨measurable_const_mul τ, hscale1.symm⟩
      exact hmp.map_eq.symm
    have hstd : (Measure.pi fun _ : Fin n => gaussianReal 0 1).map (WithLp.toLp 2) =
        multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [map_pi_eq_stdGaussian, multivariateGaussian]; simp [CFC.sqrt_one]
    have hmv := Hansen_PSE.Ch05.theorem_5_15 (0 : EuclideanSpace ℝ (Fin n))
      (τ • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 Matrix.PosSemidef.one
    have hmat : (τ • (1 : Matrix (Fin n) (Fin n) ℝ)) * 1 *
        (τ • (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ = τ ^ 2 • 1 := by
      ext i j; simp [Matrix.mul_apply, Matrix.one_apply, sq]
    rw [map_zero, add_zero, hmat] at hmv
    rw [hpi_eq, Measure.map_map (by fun_prop) (by fun_prop)]
    have hcomp_eq : ((WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ∘
        fun (z : Fin n → ℝ) i => τ * z i) =
        (fun x => 0 + ProbabilityTheory.matrixToEuclideanCLMRect (τ • 1) x) ∘
          (WithLp.toLp 2) := by
      ext z i
      simp [ProbabilityTheory.ofLp_matrixToEuclideanCLMRect, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hcomp_eq, ← Measure.map_map (by fun_prop) (by fun_prop), hstd, hmv]
  have hu_aem : AEMeasurable (fun ω i => u i ω) P :=
    aemeasurable_pi_iff.mpr fun i => (h_law_each i).aemeasurable
  have hu_vec_law : HasLaw u_vec (multivariateGaussian 0 (τ ^ 2 • 1)) P := by
    refine ⟨(PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable hu_aem, ?_⟩
    change P.map ((WithLp.toLp 2) ∘ fun ω i => u i ω) = _
    rw [← AEMeasurable.map_map_of_aemeasurable (PiLp.continuous_toLp 2 _).measurable.aemeasurable
      hu_aem, hu_pi_map, hpi_scale]
  have hall_gauss : HasGaussianLaw (fun ω (i : Fin n) => (u i ω, w i ω)) P :=
    ProbabilityTheory.iIndepFun.hasGaussianLaw h_pair_gauss h_iindep
  let flatL : (Fin n → ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ]
      ((Fin n → ℝ) × (Fin n × Fin d → ℝ)) :=
    ContinuousLinearMap.prod
      (ContinuousLinearMap.pi fun i =>
        (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))).comp
          (ContinuousLinearMap.proj i))
      (ContinuousLinearMap.pi fun p : Fin n × Fin d =>
        (EuclideanSpace.proj (𝕜 := ℝ) p.2).comp
          ((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d))).comp
            (ContinuousLinearMap.proj p.1)))
  have hflat_gauss : HasGaussianLaw
      (fun ω => (fun i : Fin n => u i ω, fun p : Fin n × Fin d => w p.1 ω p.2)) P :=
    hall_gauss.map_fun flatL
  have hcov0 : ∀ (i : Fin n) (p : Fin n × Fin d),
      cov[u i, fun ω => w p.1 ω p.2; P] = 0 := by
    intro i p
    have hui_L2 : MemLp (u i) 2 P := ((h_pair_gauss i).fst).memLp (p := 2) (by simp)
    have hwp_L2 : MemLp (fun ω => w p.1 ω p.2) 2 P :=
      (((h_pair_gauss p.1).snd).memLp (p := 2) (by simp)).eval_piLp p.2
    let ev_p : EuclideanSpace ℝ (Fin d) → ℝ := fun x => x p.2
    have hev_m : Measurable ev_p := (EuclideanSpace.proj (𝕜 := ℝ) p.2).continuous.measurable
    by_cases hip : p.1 = i
    · rw [hip] at hwp_L2 ⊢
      have hind_c : IndepFun (u i) (ev_p ∘ w i) P :=
        (h_indep_each i).comp measurable_id hev_m
      exact hind_c.covariance_eq_zero hui_L2 hwp_L2
    · have hind_pair : IndepFun (fun ω => (u i ω, w i ω)) (fun ω => (u p.1 ω, w p.1 ω)) P :=
        h_iindep.indepFun (Ne.symm hip)
      have hind_c : IndepFun (Prod.fst ∘ fun ω => (u i ω, w i ω))
          ((ev_p ∘ Prod.snd) ∘ fun ω => (u p.1 ω, w p.1 ω)) P :=
        hind_pair.comp measurable_fst (hev_m.comp measurable_snd)
      exact hind_c.covariance_eq_zero hui_L2 hwp_L2
  have hind_flat := Hansen_PSE.Ch05.theorem_5_13 hflat_gauss hcov0
  let rebuildW : (Fin n × Fin d → ℝ) → Matrix (Fin n) (Fin d) ℝ :=
    fun f i j => f (i, j)
  have hrebuild_meas : Measurable rebuildW :=
    measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => measurable_pi_apply (i, j)
  have hind_uw : IndepFun u_vec w_mat P :=
    hind_flat.comp (PiLp.continuous_toLp 2 _).measurable hrebuild_meas
  exact ⟨hind_uw, hu_vec_law⟩

/-- ECON Theorem 5.5.
Extracting one column `j` from `d` i.i.d. `N(μ, S)` rows (`S.PosDef`) gives
`x_j = α_j • 1 + X_{-j} γ_j + v_j` where `v_j ~ N(0, τ_j² I_n)` (`τ_j > 0`) is independent of `X_{-j}`. -/
private lemma gaussian_column_conditional_decomposition
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n d : ℕ} {W : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    {μW : EuclideanSpace ℝ (Fin d)} {S_WW : Matrix (Fin d) (Fin d) ℝ}
    (hSW : S_WW.PosDef)
    (h_iindep : iIndepFun W P)
    (h_law : ∀ i : Fin n, HasLaw (W i) (multivariateGaussian μW S_WW) P)
    (j : Fin d) :
    let W_rem : Ω → Matrix (Fin n) (Fin (d - 1)) ℝ :=
      fun ω i m => W i ω (skipIdx j m)
    ∃ (m_fn : Matrix (Fin n) (Fin (d - 1)) ℝ → (Fin n → ℝ))
      (v : Ω → EuclideanSpace ℝ (Fin n)) (τ : ℝ),
      0 < τ ∧
      Continuous m_fn ∧
      (∀ ω i, W i ω j = m_fn (W_rem ω) i + v ω i) ∧
      IndepFun v W_rem P ∧
      HasLaw v (multivariateGaussian 0 (τ ^ 2 • 1)) P := by
  intro W_rem
  let emb : Fin (d - 1) → Fin d := skipIdx j
  have hemb_inj : Function.Injective emb := skipIdx_injective j
  let idx : Fin 1 ⊕ Fin (d - 1) → Fin d := Sum.elim (fun _ => j) emb
  have hidx_inj : Function.Injective idx := by
    intro a b hab
    cases a with
    | inl u₁ =>
      cases b with
      | inl u₂ => exact congrArg Sum.inl (Subsingleton.elim u₁ u₂)
      | inr m₂ => exact False.elim (skipIdx_ne j m₂ hab.symm)
    | inr m₁ =>
      cases b with
      | inl u₂ => exact False.elim (skipIdx_ne j m₁ hab)
      | inr m₂ => exact congrArg Sum.inr (hemb_inj hab)
  let S_perm : Matrix (Fin 1 ⊕ Fin (d - 1)) (Fin 1 ⊕ Fin (d - 1)) ℝ := S_WW.submatrix idx idx
  have hS_perm_pd : S_perm.PosDef := hSW.submatrix hidx_inj
  set S_11 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun a b => S_perm (Sum.inl a) (Sum.inl b)
  set S_12 : Matrix (Fin 1) (Fin (d - 1)) ℝ := Matrix.of fun a b => S_perm (Sum.inl a) (Sum.inr b)
  set S_21 : Matrix (Fin (d - 1)) (Fin 1) ℝ := Matrix.of fun a b => S_perm (Sum.inr a) (Sum.inl b)
  set S_22 : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ := Matrix.of fun a b => S_perm (Sum.inr a) (Sum.inr b)
  have hfb_eq : S_perm = Matrix.fromBlocks S_11 S_12 S_21 S_22 := by
    ext a b; cases a <;> cases b <;> rfl
  have hS22_pd : S_22.PosDef := hSW.submatrix hemb_inj
  -- Schur complement positivity: test hS_perm_pd on (1, - S_22⁻¹ *ᵥ S_21_col)
  set s_schur : ℝ := (S_11 - S_12 * S_22⁻¹ * S_21) 0 0
  have hs_pos : 0 < s_schur := by
    let c2 : Fin (d - 1) → ℝ := -(S_22⁻¹ *ᵥ fun m => S_21 m 0)
    let w : Fin 1 ⊕ Fin (d - 1) → ℝ := Sum.elim (fun _ => 1) c2
    have hw_ne : w ≠ 0 :=
      fun h0 => (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [w] using congrFun h0 (Sum.inl (0 : Fin 1)))
    have hpos := hS_perm_pd.dotProduct_mulVec_pos hw_ne
    have h22_det : IsUnit S_22.det := isUnit_iff_ne_zero.mpr hS22_pd.det_pos.ne'
    have h22_mul : S_22 * S_22⁻¹ = 1 := Matrix.mul_nonsing_inv _ h22_det
    have hsym_perm := hS_perm_pd.isHermitian
    rw [hfb_eq, Matrix.isHermitian_fromBlocks_iff] at hsym_perm
    obtain ⟨_, h12_21, _, _⟩ := hsym_perm
    have h21_eq : S_21 = S_12ᵀ := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← h12_21]
    have h22inv_T : (S_22⁻¹)ᵀ = S_22⁻¹ := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hS22_pd.inv.isHermitian
    have hval : star w ⬝ᵥ (S_perm *ᵥ w) = s_schur := by
      rw [star_trivial, hfb_eq]
      have hmv : Matrix.fromBlocks S_11 S_12 S_21 S_22 *ᵥ w =
          Sum.elim (fun _ : Fin 1 => s_schur) 0 := by
        dsimp [w]
        rw [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
        congr 1
        · ext u
          have hu0 : u = 0 := Subsingleton.elim u 0; subst hu0
          simp only [c2, Matrix.mulVec_neg, Pi.add_apply, Pi.neg_apply, s_schur,
            Matrix.sub_apply]
          have h1 : (S_12 *ᵥ (S_22⁻¹ *ᵥ fun m => S_21 m 0)) 0 =
              (S_12 * S_22⁻¹ * S_21) 0 0 := by
            rw [Matrix.mulVec_mulVec]
            simp [mulVec, dotProduct, Matrix.mul_apply]
          have h11 : (S_11 *ᵥ fun _ : Fin 1 => (1 : ℝ)) 0 = S_11 0 0 := by
            simp [mulVec, dotProduct]
          rw [h11, h1]; ring
        · ext m
          simp only [c2, Matrix.mulVec_neg, Matrix.mulVec_mulVec, h22_mul, Matrix.one_mulVec,
            Pi.add_apply, Pi.neg_apply, Pi.zero_apply]
          have h21_1 : (S_21 *ᵥ fun _ : Fin 1 => (1 : ℝ)) m = S_21 m 0 := by
            simp [mulVec, dotProduct]
          rw [h21_1, add_neg_cancel]
      rw [hmv]
      simp [w, dotProduct, Fintype.sum_sum_type]
    rwa [hval] at hpos
  -- Apply Result 5.4 to each row i : Fin n
  let B_perm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin 1 ⊕ Fin (d - 1)) :=
    (Hansen_PSE.Ch05.blockVecCLE (Fin 1) (Fin (d - 1))).toContinuousLinearMap.comp
      (ContinuousLinearMap.prod
        ((WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun _ => EuclideanSpace.proj (𝕜 := ℝ) j))
        ((WithLp.linearEquiv 2 ℝ (Fin (d - 1) → ℝ)).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun m => EuclideanSpace.proj (𝕜 := ℝ) (emb m))))
  have hB_pt : ∀ x : EuclideanSpace ℝ (Fin d),
      B_perm x = Hansen_PSE.Ch05.blockVec
        (WithLp.toLp 2 fun _ : Fin 1 => x j)
        (WithLp.toLp 2 fun m : Fin (d - 1) => x (emb m)) := fun _ => rfl
  have hB_map : (multivariateGaussian μW S_WW).map B_perm =
      multivariateGaussian
        (Hansen_PSE.Ch05.blockVec
          (WithLp.toLp 2 fun _ : Fin 1 => μW j)
          (WithLp.toLp 2 fun m : Fin (d - 1) => μW (emb m)))
        (Matrix.fromBlocks S_11 S_12 S_21 S_22) := by
    apply IsGaussian.ext
    · simp only [id_eq, integral_id_multivariateGaussian]
      rw [B_perm.integral_id_map IsGaussian.integrable_id, integral_id_multivariateGaussian]
      exact hB_pt μW
    · rw [← ContinuousLinearMap.toBilinForm_inj]
      refine LinearMap.BilinForm.ext_basis
        (EuclideanSpace.basisFun (Fin 1 ⊕ Fin (d - 1)) ℝ).toBasis fun r₁ r₂ => ?_
      rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
        covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
        covariance_map (by fun_prop) (by fun_prop) B_perm.continuous.measurable.aemeasurable]
      have hcomp : ∀ r : Fin 1 ⊕ Fin (d - 1),
          (fun u => ⟪(EuclideanSpace.basisFun (Fin 1 ⊕ Fin (d - 1)) ℝ).toBasis r, u⟫) ∘ ⇑B_perm =
            fun x => x (idx r) := by
        intro r; ext x
        cases r <;> simp [B_perm, idx, Hansen_PSE.Ch05.blockVecCLE, Hansen_PSE.Ch05.blockVec,
          PiLp.inner_apply]
      rw [hcomp r₁, hcomp r₂, covariance_eval_multivariateGaussian hSW.posSemidef,
        covarianceBilin_multivariateGaussian (hfb_eq ▸ hS_perm_pd.posSemidef), ← hfb_eq]
      simp [S_perm]
  have hJoint_each : ∀ i : Fin n,
      HasLaw (fun ω => Hansen_PSE.Ch05.blockVec
        (WithLp.toLp 2 fun _ : Fin 1 => W i ω j)
        (WithLp.toLp 2 fun m : Fin (d - 1) => W i ω (emb m)))
      (multivariateGaussian
        (Hansen_PSE.Ch05.blockVec
          (WithLp.toLp 2 fun _ : Fin 1 => μW j)
          (WithLp.toLp 2 fun m : Fin (d - 1) => μW (emb m)))
        (Matrix.fromBlocks S_11 S_12 S_21 S_22)) P := by
    intro i
    have hcomp_eq : (fun ω => Hansen_PSE.Ch05.blockVec
        (WithLp.toLp 2 fun _ : Fin 1 => W i ω j)
        (WithLp.toLp 2 fun m : Fin (d - 1) => W i ω (emb m))) = B_perm ∘ W i := rfl
    refine ⟨B_perm.continuous.measurable.comp_aemeasurable (h_law i).aemeasurable, ?_⟩
    rw [hcomp_eq, ← AEMeasurable.map_map_of_aemeasurable
      B_perm.continuous.measurable.aemeasurable (h_law i).aemeasurable,
      (h_law i).map_eq, hB_map]
  set γ : EuclideanSpace ℝ (Fin (d - 1)) := WithLp.toLp 2 (S_22⁻¹ *ᵥ fun m => S_21 m 0)
  set α : ℝ := μW j - ⟪WithLp.toLp 2 fun m => μW (emb m), γ⟫
  let u_row : Fin n → Ω → ℝ := fun i ω =>
    W i ω j - α - ⟪WithLp.toLp 2 fun m => W i ω (emb m), γ⟫
  let w_row : Fin n → Ω → EuclideanSpace ℝ (Fin (d - 1)) :=
    fun i ω => WithLp.toLp 2 fun m => W i ω (emb m)
  have hres_each := fun i : Fin n =>
    result_5_4_joint_normality_implies_normal (hfb_eq ▸ hS_perm_pd.posSemidef) hS22_pd (hJoint_each i)
  set τ : ℝ := Real.sqrt s_schur
  have hτ_pos : 0 < τ := Real.sqrt_pos.mpr hs_pos
  have hτ_sq : (⟨τ ^ 2, sq_nonneg τ⟩ : ℝ≥0) = s_schur.toNNReal := by
    ext; simp [τ, Real.sq_sqrt hs_pos.le, max_eq_left hs_pos.le]
  have hu_law : ∀ i : Fin n, HasLaw (u_row i) (gaussianReal 0 ⟨τ ^ 2, sq_nonneg τ⟩) P := by
    intro i
    rw [hτ_sq]
    exact (hres_each i).2.2
  have hu_ind : ∀ i : Fin n, IndepFun (u_row i) (w_row i) P := fun i => (hres_each i).2.1
  let rowMap : EuclideanSpace ℝ (Fin d) → ℝ × EuclideanSpace ℝ (Fin (d - 1)) :=
    fun x => (x j - α - ⟪WithLp.toLp 2 fun m => x (emb m), γ⟫,
              WithLp.toLp 2 fun m => x (emb m))
  have hrow_cont : Continuous rowMap := by
    dsimp [rowMap]
    refine Continuous.prodMk ?_ ?_
    · refine (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.sub continuous_const).sub ?_)
      exact Continuous.inner ((PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun m => (EuclideanSpace.proj (𝕜 := ℝ) (emb m)).continuous)) continuous_const
    · exact (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun m => (EuclideanSpace.proj (𝕜 := ℝ) (emb m)).continuous)
  have hw_gauss : ∀ i : Fin n, HasGaussianLaw (w_row i) P := by
    intro i
    let Lw : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d - 1)) :=
      (WithLp.linearEquiv 2 ℝ (Fin (d - 1) → ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun m => EuclideanSpace.proj (𝕜 := ℝ) (emb m))
    exact ((h_law i).hasGaussianLaw).map_fun Lw
  have hpair_gauss : ∀ i : Fin n, HasGaussianLaw (fun ω => (u_row i ω, w_row i ω)) P :=
    fun i => IndepFun.hasGaussianLaw
      ⟨(hu_law i).aemeasurable, by rw [(hu_law i).map_eq]; exact isGaussian_gaussianReal _ _⟩
      (hw_gauss i) (hu_ind i)
  have hpair_iindep : iIndepFun (fun i ω => (u_row i ω, w_row i ω)) P :=
    h_iindep.comp (fun _ => rowMap) (fun _ => hrow_cont.measurable)
  obtain ⟨hind_vec, hlaw_vec⟩ :=
    indepFun_and_hasLaw_stacked_gaussian hτ_pos.le hpair_gauss hpair_iindep hu_ind hu_law
  let m_fn : Matrix (Fin n) (Fin (d - 1)) ℝ → (Fin n → ℝ) :=
    fun A i => α + ∑ m : Fin (d - 1), A i m * γ m
  have hm_cont : Continuous m_fn := by
    have hentry_c : ∀ (i : Fin n) (m : Fin (d - 1)),
        Continuous (fun A : Matrix (Fin n) (Fin (d - 1)) ℝ => A i m) :=
      fun i m => (continuous_apply m).comp (continuous_apply i)
    refine continuous_pi fun i => continuous_const.add ?_
    exact continuous_finsetSum Finset.univ fun m _ => (hentry_c i m).mul continuous_const
  refine ⟨m_fn, fun ω => WithLp.toLp 2 (fun i => u_row i ω), τ, hτ_pos, hm_cont, ?_, hind_vec, hlaw_vec⟩
  intro ω i
  dsimp [m_fn, u_row, W_rem]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have hcomm : ∑ m : Fin (d - 1), W i ω (emb m) * γ m = ∑ m : Fin (d - 1), γ m * W i ω (emb m) :=
    Finset.sum_congr rfl fun m _ => mul_comm _ _
  linarith

/-- ECON Theorem 5.5.
Almost-sure full column rank `P(X.rank = k) = 1` by finite column-by-column Gaussian conditioning:
adding a conditionally Gaussian column `x_last = m(X_prev) + v` (`v ~ N(0, τ² I_n)` independent of
`X_prev`, `0 < τ`) to an a.s.-rank-`m` matrix (`m + 1 ≤ n`) preserves a.s. full rank `m + 1`. -/
private lemma ae_rank_succ_of_indep_gaussian_col
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n m : ℕ} (hmn : m + 1 ≤ n)
    {A : Ω → Matrix (Fin n) (Fin m) ℝ} (hA_meas : Measurable A)
    (hA_rank : ∀ᵐ ω ∂P, (A ω).rank = m)
    {m_fn : Matrix (Fin n) (Fin m) ℝ → (Fin n → ℝ)} (hm_meas : Measurable m_fn)
    {v : Ω → EuclideanSpace ℝ (Fin n)} {τ : ℝ} (hτ : 0 < τ)
    (hv_ind : IndepFun v A P)
    (hv_law : HasLaw v (multivariateGaussian 0 (τ ^ 2 • 1)) P) :
    ∀ᵐ ω ∂P,
      (Matrix.of fun i (q : Fin (m + 1)) =>
        if h : q.1 < m then A ω i ⟨q.1, h⟩ else m_fn (A ω) i + v ω i).rank = m + 1 := by
  set ν : ℕ := n - m
  have hν_pos : 0 < ν := by omega
  let M_of : Matrix (Fin n) (Fin m) ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun M => 1 - M * (Mᵀ * M)⁻¹ * Mᵀ
  let F_rank : Set (Matrix (Fin n) (Fin m) ℝ) := {M | M.rank = m}
  have hF_eq : F_rank = {M : Matrix (Fin n) (Fin m) ℝ | (Mᵀ * M).det ≠ 0} := by
    ext M
    change M.rank = m ↔ (Mᵀ * M).det ≠ 0
    constructor
    · intro hrk
      exact isUnit_iff_ne_zero.mp ((rank_eq_iff_posDef_and_isUnit M).mp hrk).2
    · intro hne
      have hunit_mat : IsUnit (Mᵀ * M) :=
        (Matrix.isUnit_iff_isUnit_det (Mᵀ * M)).mpr (isUnit_iff_ne_zero.mpr hne)
      have hrank_gram : (Mᵀ * M).rank = m := by
        simpa using Matrix.rank_of_isUnit (Mᵀ * M) hunit_mat
      rwa [← Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.rank_conjTranspose_mul_self] at hrank_gram
  have hF_meas : MeasurableSet F_rank := by
    rw [hF_eq]
    have hcont : Continuous (fun M : Matrix (Fin n) (Fin m) ℝ => (Mᵀ * M).det) := by fun_prop
    exact (hcont.isOpen_preimage {x : ℝ | x ≠ 0} isOpen_ne).measurableSet
  let S_bad : Set (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (Fin n)) :=
    {p | p.1 ∈ F_rank} ∩ {p | M_of p.1 *ᵥ (m_fn p.1 + p.2.ofLp) = 0}
  have hM_meas : Measurable M_of := measurable_annih
  have hS_bad_meas : MeasurableSet S_bad := by
    refine (measurable_fst hF_meas).inter ?_
    have hf : Measurable (fun p : Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (Fin n) =>
        M_of p.1 *ᵥ (m_fn p.1 + p.2.ofLp)) := by
      refine measurable_pi_iff.mpr fun i => ?_
      simp only [mulVec, dotProduct, Pi.add_apply]
      refine Finset.measurable_sum Finset.univ fun r _ => ?_
      exact (((measurable_pi_apply r).comp ((measurable_pi_apply i).comp
        (hM_meas.comp measurable_fst)))).mul
        (((measurable_pi_apply r).comp (hm_meas.comp measurable_fst)).add
          ((EuclideanSpace.proj (𝕜 := ℝ) r).continuous.measurable.comp measurable_snd))
    exact hf (measurableSet_singleton 0)
  have hprod_eq : P.map (fun ω => (A ω, v ω)) = (P.map A).prod (P.map v) :=
    (indepFun_iff_map_prod_eq_prod_map_map hA_meas.aemeasurable hv_law.aemeasurable).mp hv_ind.symm
  have hslice_zero : ∀ M : Matrix (Fin n) (Fin m) ℝ,
      (P.map v) (Prod.mk M ⁻¹' S_bad) = 0 := by
    intro M
    by_cases hMrank : M.rank = m
    · obtain ⟨hpd_M, hdet_M⟩ := (rank_eq_iff_posDef_and_isUnit M).mp hMrank
      have hM_symm : (M_of M)ᵀ = M_of M := by
        dsimp [M_of]
        have hinv_s : ((Mᵀ * M)⁻¹)ᵀ = (Mᵀ * M)⁻¹ := by
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hpd_M.inv.isHermitian
        rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_transpose, hinv_s, Matrix.mul_assoc]
      have hM_idem : M_of M * M_of M = M_of M := by
        have hP_idem : (M * (Mᵀ * M)⁻¹ * Mᵀ) * (M * (Mᵀ * M)⁻¹ * Mᵀ) =
            M * (Mᵀ * M)⁻¹ * Mᵀ := by
          calc (M * (Mᵀ * M)⁻¹ * Mᵀ) * (M * (Mᵀ * M)⁻¹ * Mᵀ)
              = ((M * (Mᵀ * M)⁻¹) * (Mᵀ * M)) * ((Mᵀ * M)⁻¹ * Mᵀ) := by
                  simp only [Matrix.mul_assoc]
            _ = (M * ((Mᵀ * M)⁻¹ * (Mᵀ * M))) * ((Mᵀ * M)⁻¹ * Mᵀ) := by
                  rw [Matrix.mul_assoc M]
            _ = M * (Mᵀ * M)⁻¹ * Mᵀ := by
                  rw [Matrix.nonsing_inv_mul _ hdet_M, Matrix.mul_one, Matrix.mul_assoc]
        dsimp [M_of]
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hP_idem,
          sub_self, sub_zero]
      have hM_tr : (M_of M).trace = (ν : ℝ) := by
        have htr_P : (M * (Mᵀ * M)⁻¹ * Mᵀ).trace = (m : ℝ) := by
          rw [Matrix.trace_mul_comm (M * (Mᵀ * M)⁻¹) Mᵀ, ← Matrix.mul_assoc Mᵀ M (Mᵀ * M)⁻¹,
            Matrix.mul_nonsing_inv _ hdet_M, Matrix.trace_one, Fintype.card_fin]
        dsimp [M_of, ν]
        rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, htr_P,
          Nat.cast_sub (by omega : m ≤ n)]
      set μ_v := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (τ ^ 2 • 1)
      rw [hv_law.map_eq]
      set μ_M : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (τ⁻¹ • m_fn M)
      let z_map : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
        fun u => μ_M + ProbabilityTheory.matrixToEuclideanCLMRect
          (τ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) u
      have hz_law : HasLaw z_map (multivariateGaussian μ_M 1) μ_v := by
        have hid : HasLaw (id : EuclideanSpace ℝ (Fin n) → _) μ_v μ_v :=
          ⟨measurable_id.aemeasurable, Measure.map_id⟩
        have hm := theorem_5_2 μ_M (τ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))
          (Matrix.PosSemidef.one.smul (sq_nonneg τ)) hid
        have hcov1 : (τ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) * (τ ^ 2 • 1) *
            (τ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ = 1 := by
          rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.one_mul, Matrix.mul_one]
          ext i₁ i₂
          simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
          by_cases h12 : i₁ = i₂
          · subst h12; simp only [ite_true]; field_simp [hτ.ne']
          · simp [h12]
        rw [map_zero, add_zero, hcov1] at hm
        exact hm
      obtain ⟨l, hq_law⟩ := hasLaw_norm_sq_symm_idempotent_noncentral hM_symm hM_idem hM_tr μ_M hz_law
      have hsub : Prod.mk M ⁻¹' S_bad ⊆
          (fun u => ∑ i : Fin n, ((M_of M *ᵥ (z_map u).ofLp) i) ^ 2) ⁻¹' Iic 0 := by
        intro u hu
        have hu0 : M_of M *ᵥ (m_fn M + u.ofLp) = 0 := hu.2
        have hscale_z : (z_map u).ofLp = τ⁻¹ • (m_fn M + u.ofLp) := by
          ext i
          simp [z_map, μ_M, ProbabilityTheory.ofLp_matrixToEuclideanCLMRect,
            Matrix.smul_mulVec, Matrix.one_mulVec, mul_add]
        rw [mem_preimage, mem_Iic, hscale_z, Matrix.mulVec_smul, hu0]
        simp
      refine measure_mono_null hsub ?_
      have hfn_meas : Measurable (fun u : EuclideanSpace ℝ (Fin n) =>
          ∑ i : Fin n, ((M_of M *ᵥ (z_map u).ofLp) i) ^ 2) := by
        dsimp [z_map]; fun_prop
      rw [← Measure.map_apply hfn_meas measurableSet_Iic, hq_law.map_eq,
        noncentralChiSquared_eq_poisson_bind_chiSquared hν_pos l,
        Measure.bind_apply measurableSet_Iic Measurable.of_discrete.aemeasurable]
      have h0_all : ∀ k : ℕ, StatLean.MultipleTesting.chiSquared (ν + 2 * k) (Iic 0) = 0 :=
        fun k => chiSqReal_Iic_zero (by positivity)
      rw [lintegral_congr fun k => h0_all k, lintegral_zero]
    · have hemp : Prod.mk M ⁻¹' S_bad = ∅ := by
        ext u; simp [S_bad, F_rank, hMrank]
      simp [hemp]
  have hbad_zero : P ((fun ω => (A ω, v ω)) ⁻¹' S_bad) = 0 := by
    have : IsProbabilityMeasure (P.map v) := by rw [hv_law.map_eq]; infer_instance
    have : IsProbabilityMeasure (P.map A) := isProbabilityMeasure_map_of_aemeasurable hA_meas.aemeasurable
    rw [← Measure.map_apply_of_aemeasurable (hA_meas.aemeasurable.prodMk hv_law.aemeasurable) hS_bad_meas,
      hprod_eq, Measure.prod_apply hS_bad_meas]
    simp [hslice_zero]
  have hae_not_bad : ∀ᵐ ω ∂P, (A ω, v ω) ∉ S_bad := by
    rw [ae_iff]
    have hset : {ω | ¬ (A ω, v ω) ∉ S_bad} = (fun ω => (A ω, v ω)) ⁻¹' S_bad := by
      ext ω; simp
    rw [hset]
    exact hbad_zero
  filter_upwards [hA_rank, hae_not_bad] with ω hrk hnb
  have hM_ne : M_of (A ω) *ᵥ (m_fn (A ω) + (v ω).ofLp) ≠ 0 :=
    fun h0 => hnb ⟨hrk, h0⟩
  obtain ⟨hpd_A, hdet_A⟩ := (rank_eq_iff_posDef_and_isUnit (A ω)).mp hrk
  let X_next : Matrix (Fin n) (Fin (m + 1)) ℝ :=
    Matrix.of fun i (q : Fin (m + 1)) =>
      if h : q.1 < m then A ω i ⟨q.1, h⟩ else m_fn (A ω) i + v ω i
  rw [rank_eq_iff_posDef_and_isUnit]
  have hpd_next : (X_nextᵀ * X_next).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun c hc => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_mul, Matrix.transpose_transpose]
    · simp only [star_trivial]
      have hdot : c ⬝ᵥ ((X_nextᵀ * X_next) *ᵥ c) = ∑ i : Fin n, ((X_next *ᵥ c) i) ^ 2 := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        simp [dotProduct, sq]
      rw [hdot]
      have hXc_ne : X_next *ᵥ c ≠ 0 := by
        intro h0
        let c_first : Fin m → ℝ := fun r => c ⟨r.1, Nat.lt_succ_of_lt r.2⟩
        set c_last : ℝ := c ⟨m, Nat.lt_succ_self m⟩
        have hsplit : X_next *ᵥ c = A ω *ᵥ c_first + c_last • (m_fn (A ω) + (v ω).ofLp) := by
          ext i
          simp only [X_next, mulVec, dotProduct, of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [Fin.sum_univ_castSucc]
          congr 1
          · refine Finset.sum_congr rfl fun r _ => ?_
            have hr_lt : (r.castSucc).1 < m := r.isLt
            rw [dite_eq_left hr_lt]
            rfl
          · have hm_nlt : ¬ ((Fin.last m).1 < m) := by simp
            rw [dite_eq_right hm_nlt]
            change (m_fn (A ω) i + (v ω).ofLp i) * c ⟨m, Nat.lt_succ_self m⟩ =
              c_last * (m_fn (A ω) i + (v ω).ofLp i)
            dsimp [c_last]; ring
        rw [hsplit] at h0
        have hM_ann : M_of (A ω) * A ω = 0 := by
          have hcancel : A ω * ((A ω)ᵀ * A ω)⁻¹ * (A ω)ᵀ * A ω = A ω := by
            calc A ω * ((A ω)ᵀ * A ω)⁻¹ * (A ω)ᵀ * A ω
                = (A ω * ((A ω)ᵀ * A ω)⁻¹) * ((A ω)ᵀ * A ω) := by simp only [Matrix.mul_assoc]
              _ = A ω * (((A ω)ᵀ * A ω)⁻¹ * ((A ω)ᵀ * A ω)) := by rw [Matrix.mul_assoc]
              _ = A ω := by rw [Matrix.nonsing_inv_mul _ hdet_A, Matrix.mul_one]
          dsimp [M_of]
          rw [Matrix.sub_mul, Matrix.one_mul, hcancel, sub_self]
        have hproj0 := congrArg (M_of (A ω) *ᵥ ·) h0
        rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hM_ann, Matrix.zero_mulVec,
          zero_add, Matrix.mulVec_smul, Matrix.mulVec_zero] at hproj0
        have hcl0 : c_last = 0 := (smul_eq_zero.mp hproj0).resolve_right hM_ne
        rw [hcl0, zero_smul, add_zero] at h0
        have h0g : ((A ω)ᵀ * A ω) *ᵥ c_first = 0 := by
          rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
        have hcf0 : c_first = 0 := by
          have := congrArg (((A ω)ᵀ * A ω)⁻¹ *ᵥ ·) h0g
          rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet_A, Matrix.one_mulVec,
            Matrix.mulVec_zero] at this
        apply hc
        ext q
        by_cases hqm : q.1 < m
        · exact congrFun hcf0 ⟨q.1, hqm⟩
        · have hqv : q.1 < m + 1 := q.2
          have hqe : q = ⟨m, Nat.lt_succ_self m⟩ := by
            apply Fin.ext
            show q.1 = m
            omega
          rw [hqe]; exact hcl0
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hXc_ne
      exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  exact ⟨hpd_next, isUnit_iff_ne_zero.mpr hpd_next.det_pos.ne'⟩

/-- ECON Theorem 5.5.
Almost-sure full column rank when appending `d` i.i.d. `N(μW, S_WW)` columns (`S_WW.PosDef`) to a
deterministic `m₀`-column matrix `A₀` (`m₀ + d ≤ n`) of rank `m₀`. -/
private lemma ae_rank_append_gaussian_cols
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n m₀ d : ℕ} (hmd : m₀ + d ≤ n)
    (A₀ : Matrix (Fin n) (Fin m₀) ℝ) (hA₀_rank : A₀.rank = m₀) :
    ∀ {W : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
      {μW : EuclideanSpace ℝ (Fin d)} {S_WW : Matrix (Fin d) (Fin d) ℝ},
      S_WW.PosDef →
      (∀ i : Fin n, Measurable (W i)) →
      iIndepFun W P →
      (∀ i : Fin n, HasLaw (W i) (multivariateGaussian μW S_WW) P) →
      ∀ᵐ ω ∂P,
        (Matrix.of fun i (q : Fin (m₀ + d)) =>
          if h : q.1 < m₀ then A₀ i ⟨q.1, h⟩
          else W i ω ⟨q.1 - m₀, by omega⟩).rank = m₀ + d := by
  induction d with
  | zero =>
    intro W _ _ _ _ _ _
    refine ae_of_all _ fun ω => ?_
    have heq : (Matrix.of fun i (q : Fin (m₀ + 0)) =>
        if h : q.1 < m₀ then A₀ i ⟨q.1, h⟩ else W i ω ⟨q.1 - m₀, by omega⟩) = A₀ := by
      ext i q
      change (if h : q.1 < m₀ then A₀ i ⟨q.1, h⟩ else W i ω ⟨q.1 - m₀, by omega⟩) = A₀ i q
      have hq : q.1 < m₀ := q.isLt
      rw [dite_eq_left hq]
      rfl
    rw [heq]
    exact hA₀_rank
  | succ d ih =>
    intro W μW S_WW hSW hW_meas hW_iindep hW_law
    let emb_d : Fin d → Fin (d + 1) := Fin.castSucc
    have hemb_inj : Function.Injective emb_d := Fin.castSucc_injective d
    let P_proj : Matrix (Fin d) (Fin (d + 1)) ℝ :=
      Matrix.of fun r c => if emb_d r = c then 1 else 0
    let W_prev : Fin n → Ω → EuclideanSpace ℝ (Fin d) :=
      fun i ω => ProbabilityTheory.matrixToEuclideanCLMRect P_proj (W i ω)
    have hP_cov : P_proj * S_WW * P_projᵀ = S_WW.submatrix emb_d emb_d := by
      ext r₁ r₂; simp [P_proj, Matrix.mul_apply]
    have hSW_prev : (S_WW.submatrix emb_d emb_d).PosDef := hSW.submatrix hemb_inj
    have hW_prev_meas : ∀ i, Measurable (W_prev i) :=
      fun i => (ProbabilityTheory.matrixToEuclideanCLMRect P_proj).continuous.measurable.comp (hW_meas i)
    have hW_prev_iindep : iIndepFun W_prev P :=
      hW_iindep.comp (fun _ => ProbabilityTheory.matrixToEuclideanCLMRect P_proj)
        (fun _ => (ProbabilityTheory.matrixToEuclideanCLMRect P_proj).continuous.measurable)
    have hW_prev_law : ∀ i, HasLaw (W_prev i)
        (multivariateGaussian (ProbabilityTheory.matrixToEuclideanCLMRect P_proj μW)
          (S_WW.submatrix emb_d emb_d)) P := by
      intro i
      have hm := theorem_5_2 0 P_proj hSW.posSemidef (hW_law i)
      rw [zero_add, hP_cov] at hm
      exact hm.congr (ae_of_all _ fun ω => (zero_add _).symm)
    have hprev_rank := ih (by omega) hSW_prev hW_prev_meas hW_prev_iindep hW_prev_law
    let j_last : Fin (d + 1) := Fin.last d
    obtain ⟨m_fn, v, τ, hτ_pos, hm_cont, hW_last_eq, hv_ind_rem, hv_law⟩ :=
      gaussian_column_conditional_decomposition hSW hW_iindep hW_law j_last
    let W_rem : Ω → Matrix (Fin n) (Fin (d + 1 - 1)) ℝ :=
      fun ω i m => W i ω (skipIdx j_last m)
    have hW_prev_pt : ∀ ω i (m : Fin d), W_prev i ω m = W i ω m.castSucc := by
      intro ω i m
      simp [W_prev, P_proj, emb_d, ProbabilityTheory.ofLp_matrixToEuclideanCLMRect, mulVec, dotProduct]
    let A_comb : Ω → Matrix (Fin n) (Fin (m₀ + d)) ℝ :=
      fun ω => Matrix.of fun i (q : Fin (m₀ + d)) =>
        if h : q.1 < m₀ then A₀ i ⟨q.1, h⟩
        else W_prev i ω ⟨q.1 - m₀, by omega⟩
    have hA_comb_meas : Measurable A_comb := by
      refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun q => ?_
      by_cases hq : q.1 < m₀
      · simp only [A_comb, of_apply, dite_eq_left hq]
        exact measurable_const
      · simp only [A_comb, of_apply, dite_eq_right hq]
        exact (EuclideanSpace.proj (𝕜 := ℝ) ⟨q.1 - m₀, by omega⟩).continuous.measurable.comp (hW_prev_meas i)
    let buildComb : Matrix (Fin n) (Fin (d + 1 - 1)) ℝ → Matrix (Fin n) (Fin (m₀ + d)) ℝ :=
      fun wr => Matrix.of fun i (q : Fin (m₀ + d)) =>
        if h : q.1 < m₀ then A₀ i ⟨q.1, h⟩ else wr i ⟨q.1 - m₀, by omega⟩
    have hbuild_meas : Measurable buildComb := by
      refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun q => ?_
      by_cases hq : q.1 < m₀
      · simp only [buildComb, of_apply, dite_eq_left hq]
        exact measurable_const
      · simp only [buildComb, of_apply, dite_eq_right hq]
        exact (measurable_pi_apply (⟨q.1 - m₀, by omega⟩ : Fin (d + 1 - 1))).comp (measurable_pi_apply i)
    have hbuild_eq : buildComb ∘ W_rem = A_comb := by
      ext ω i q
      by_cases hq : q.1 < m₀
      · simp only [Function.comp_apply, buildComb, A_comb, of_apply, dite_eq_left hq]
      · simp only [Function.comp_apply, buildComb, A_comb, of_apply, dite_eq_right hq]
        rw [hW_prev_pt]
        dsimp [W_rem, j_last]
        rw [skipIdx_last]
    have hv_ind_comb : IndepFun v A_comb P := by
      rw [← hbuild_eq]
      exact hv_ind_rem.comp measurable_id hbuild_meas
    let extractRem : Matrix (Fin n) (Fin (m₀ + d)) ℝ → Matrix (Fin n) (Fin (d + 1 - 1)) ℝ :=
      fun M i m => M i ⟨m₀ + m.1, by omega⟩
    have hextract_cont : Continuous extractRem :=
      continuous_pi fun i => continuous_pi fun m =>
        (continuous_apply (⟨m₀ + m.1, by omega⟩ : Fin (m₀ + d))).comp (continuous_apply i)
    let m_comb : Matrix (Fin n) (Fin (m₀ + d)) ℝ → (Fin n → ℝ) := m_fn ∘ extractRem
    have hm_comb_meas : Measurable m_comb := (hm_cont.comp hextract_cont).measurable
    have hsucc_rank := ae_rank_succ_of_indep_gaussian_col (by omega : (m₀ + d) + 1 ≤ n)
      hA_comb_meas hprev_rank hm_comb_meas hτ_pos hv_ind_comb hv_law
    filter_upwards [hsucc_rank] with ω hrk_succ
    let e_cast : Fin (m₀ + (d + 1)) ≃ Fin ((m₀ + d) + 1) :=
      (Fin.castOrderIso (by omega : m₀ + (d + 1) = (m₀ + d) + 1)).toEquiv
    have hmat_eq : (Matrix.of fun i (q : Fin (m₀ + (d + 1))) =>
        if h : q.1 < m₀ then A₀ i ⟨q.1, h⟩
        else W i ω ⟨q.1 - m₀, by omega⟩) =
        (Matrix.of fun i (q : Fin ((m₀ + d) + 1)) =>
          if h : q.1 < m₀ + d then A_comb ω i ⟨q.1, h⟩
          else m_comb (A_comb ω) i + v ω i).submatrix (Equiv.refl _) e_cast := by
      ext i q
      have hcast_val : (e_cast q).1 = q.1 := rfl
      dsimp only [of_apply, submatrix_apply, Equiv.refl_apply]
      by_cases h1 : q.1 < m₀
      · have h2 : (e_cast q).1 < m₀ + d := by rw [hcast_val]; omega
        rw [dite_eq_left h1, dite_eq_left h2]
        dsimp only [A_comb, of_apply]
        have h1' : (⟨(e_cast q).1, h2⟩ : Fin (m₀ + d)).1 < m₀ := h1
        rw [dite_eq_left h1']
        rfl
      · by_cases h2 : q.1 < m₀ + d
        · have h2' : (e_cast q).1 < m₀ + d := h2
          rw [dite_eq_right h1, dite_eq_left h2']
          dsimp only [A_comb, of_apply]
          have h1' : ¬ ((⟨(e_cast q).1, h2'⟩ : Fin (m₀ + d)).1 < m₀) := h1
          rw [dite_eq_right h1', hW_prev_pt]
          rfl
        · have h2' : ¬ ((e_cast q).1 < m₀ + d) := h2
          rw [dite_eq_right h1, dite_eq_right h2']
          have hq_lt : q.1 < m₀ + (d + 1) := q.2
          have hq_top : q.1 - m₀ = d := by omega
          have hj_eq : (⟨q.1 - m₀, by omega⟩ : Fin (d + 1)) = j_last := Fin.ext hq_top
          rw [hj_eq]
          have hex_eq : extractRem (A_comb ω) = W_rem ω := by
            ext r m
            have hm_not : ¬ (m₀ + m.1 < m₀) := by omega
            have hm_sub : m₀ + m.1 - m₀ = m.1 := by omega
            simp only [extractRem, A_comb, of_apply, dite_eq_right hm_not, hW_prev_pt, W_rem, j_last]
            rw [skipIdx_last]
            exact congrArg (W r ω).ofLp (Fin.ext hm_sub)
          change W i ω j_last = m_fn (extractRem (A_comb ω)) i + v ω i
          rw [hex_eq]
          exact hW_last_eq ω i
    rw [hmat_eq, Matrix.rank_submatrix]
    omega

private def fwlRem {n k : ℕ} (j : Fin k) (M : Matrix (Fin n) (Fin k) ℝ) :
    Matrix (Fin n) (Fin (k - 1)) ℝ :=
  Matrix.of fun i (m : Fin (k - 1)) => M i (skipIdx j m)

private def annihMat {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - A * (Aᵀ * A)⁻¹ * Aᵀ

private def fwlRes {n k : ℕ} (j : Fin k) (M : Matrix (Fin n) (Fin k) ℝ) : Fin n → ℝ :=
  annihMat (fwlRem j M) *ᵥ (fun i => M i j)

private def olsCoordFn {n k : ℕ} (α₀ : ℝ) (β : Fin k → ℝ) (j : Fin k)
    (p : Matrix (Fin n) (Fin k) ℝ × EuclideanSpace ℝ (Fin n)) : ℝ :=
  (((p.1ᵀ * p.1)⁻¹ *ᵥ (p.1ᵀ *ᵥ (α₀ • (fun _ : Fin n => (1 : ℝ)) + p.1 *ᵥ β + p.2.ofLp))) j)

private lemma measurable_fwlRes {n k : ℕ} (j : Fin k) :
    Measurable (fwlRes (n := n) j) := by
  have hM_rem_meas : Measurable (@annihMat n (k - 1)) := measurable_annih
  have hX_rem_cont : Continuous (fwlRem (n := n) j) :=
    continuous_pi fun i => continuous_pi fun m =>
      (continuous_apply (skipIdx j m)).comp (continuous_apply i)
  have hentry : ∀ (i : Fin n) (q : Fin k),
      Measurable (fun M : Matrix (Fin n) (Fin k) ℝ => M i q) :=
    fun i q => (measurable_pi_apply q).comp (measurable_pi_apply i)
  refine measurable_pi_iff.mpr fun i => ?_
  simp only [fwlRes, mulVec, dotProduct]
  refine Finset.measurable_sum Finset.univ fun c _ => ?_
  exact (((measurable_pi_apply c).comp ((measurable_pi_apply i).comp
    (hM_rem_meas.comp hX_rem_cont.measurable)))).mul (hentry c j)

private lemma lintegral_fwlRes_rpow_iff
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n k : ℕ} (hk_pos : 1 ≤ k) (hkn : k ≤ n) (j : Fin k)
    {r : ℝ} (hr0 : 0 < r)
    {X : Ω → Matrix (Fin n) (Fin k) ℝ} (hX_meas : Measurable X)
    (hX_rank : ∀ᵐ ω ∂P, (X ω).rank = k)
    {m_j : Matrix (Fin n) (Fin (k - 1)) ℝ → (Fin n → ℝ)} (hm_meas : Measurable m_j)
    {v_j : Ω → EuclideanSpace ℝ (Fin n)} (hv_meas : Measurable v_j) {τ_j : ℝ} (hτ_j : 0 < τ_j)
    (hx_j : ∀ ω i, X ω i j =
      m_j (Matrix.of fun r' (m : Fin (k - 1)) => X ω r' (skipIdx j m)) i + v_j ω i)
    (hv_ind : IndepFun v_j
      (fun ω => Matrix.of fun i (m : Fin (k - 1)) => X ω i (skipIdx j m)) P)
    (hv_law : HasLaw v_j (multivariateGaussian 0 (τ_j ^ 2 • 1)) P) :
    ((r < ((n - k + 1 : ℕ) : ℝ)) →
      (∫⁻ ω, ENNReal.ofReal ((fwlRes j (X ω) ⬝ᵥ fwlRes j (X ω)) ^ (-r / 2)) ∂P) < ⊤) ∧
    ((((n - k + 1 : ℕ) : ℝ) ≤ r) →
      (∫⁻ ω, ENNReal.ofReal ((fwlRes j (X ω) ⬝ᵥ fwlRes j (X ω)) ^ (-r / 2)) ∂P) = ⊤) := by
  set ν : ℕ := n - k + 1
  have hν_pos : 0 < ν := by omega
  have hν_cast : (ν : ℝ) = (n : ℝ) - (k : ℝ) + 1 := by
    have : ν = n + 1 - k := by omega
    rw [this, Nat.cast_sub (by omega : k ≤ n + 1), Nat.cast_add, Nat.cast_one]
    ring
  have hM_rem_meas : Measurable (@annihMat n (k - 1)) := measurable_annih
  have hX_rem_cont : Continuous (fwlRem (n := n) j) :=
    continuous_pi fun i => continuous_pi fun m =>
      (continuous_apply (skipIdx j m)).comp (continuous_apply i)
  let X_rem : Ω → Matrix (Fin n) (Fin (k - 1)) ℝ := fun ω => fwlRem j (X ω)
  have hX_rem_meas : Measurable X_rem := hX_rem_cont.measurable.comp hX_meas
  have hX_rem_rank : ∀ᵐ ω ∂P, (X_rem ω).rank = k - 1 := by
    filter_upwards [hX_rank] with ω hrk
    exact (fwl_coord_identity hrk j).1
  let q_fun : Matrix (Fin n) (Fin (k - 1)) ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun p => ENNReal.ofReal
      (((annihMat p.1 *ᵥ (m_j p.1 + p.2.ofLp)) ⬝ᵥ (annihMat p.1 *ᵥ (m_j p.1 + p.2.ofLp))) ^ (-r / 2))
  have hq_meas : Measurable q_fun := by
    refine Measurable.ennreal_ofReal (Measurable.pow_const ?_ (-r / 2))
    have hvec : Measurable (fun p : Matrix (Fin n) (Fin (k - 1)) ℝ × EuclideanSpace ℝ (Fin n) =>
        annihMat p.1 *ᵥ (m_j p.1 + p.2.ofLp)) := by
      refine measurable_pi_iff.mpr fun i => ?_
      simp only [mulVec, dotProduct, Pi.add_apply]
      refine Finset.measurable_sum Finset.univ fun c _ => ?_
      exact (((measurable_pi_apply c).comp ((measurable_pi_apply i).comp
        (hM_rem_meas.comp measurable_fst)))).mul
        (((measurable_pi_apply c).comp (hm_meas.comp measurable_fst)).add
          ((EuclideanSpace.proj (𝕜 := ℝ) c).continuous.measurable.comp measurable_snd))
    simp only [dotProduct]
    refine Finset.measurable_sum Finset.univ fun i _ => ?_
    exact ((measurable_pi_apply i).comp hvec).mul ((measurable_pi_apply i).comp hvec)
  have hu_eq_q : ∀ ω, ENNReal.ofReal ((fwlRes j (X ω) ⬝ᵥ fwlRes j (X ω)) ^ (-r / 2)) =
      q_fun (X_rem ω, v_j ω) := by
    intro ω
    have hxj : (fun i => X ω i j) = m_j (X_rem ω) + (v_j ω).ofLp := funext (hx_j ω)
    dsimp [q_fun, fwlRes, X_rem]
    rw [hxj]
  have hslice_q : ∀ A : Matrix (Fin n) (Fin (k - 1)) ℝ, A.rank = k - 1 →
      ∃ l : ℝ≥0,
        (∫⁻ v, q_fun (A, v) ∂(P.map v_j)) =
          ENNReal.ofReal (τ_j ^ (-r)) *
            ∫⁻ q : ℝ, ENNReal.ofReal (q ^ (-r / 2))
              ∂(StatLean.HypothesisTesting.noncentralChiSquared ν l) := by
    intro A hArank
    obtain ⟨hpd_A, hdet_A⟩ := (rank_eq_iff_posDef_and_isUnit A).mp hArank
    have hM_symm : (annihMat A)ᵀ = annihMat A := by
      dsimp [annihMat]
      have hinv_s : ((Aᵀ * A)⁻¹)ᵀ = (Aᵀ * A)⁻¹ := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hpd_A.inv.isHermitian
      rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hinv_s, Matrix.mul_assoc]
    have hM_idem : annihMat A * annihMat A = annihMat A := by
      have hP_idem : (A * (Aᵀ * A)⁻¹ * Aᵀ) * (A * (Aᵀ * A)⁻¹ * Aᵀ) =
          A * (Aᵀ * A)⁻¹ * Aᵀ := by
        calc (A * (Aᵀ * A)⁻¹ * Aᵀ) * (A * (Aᵀ * A)⁻¹ * Aᵀ)
            = ((A * (Aᵀ * A)⁻¹) * (Aᵀ * A)) * ((Aᵀ * A)⁻¹ * Aᵀ) := by
                simp only [Matrix.mul_assoc]
          _ = (A * ((Aᵀ * A)⁻¹ * (Aᵀ * A))) * ((Aᵀ * A)⁻¹ * Aᵀ) := by
                rw [Matrix.mul_assoc A]
          _ = A * (Aᵀ * A)⁻¹ * Aᵀ := by
                rw [Matrix.nonsing_inv_mul _ hdet_A, Matrix.mul_one, Matrix.mul_assoc]
      dsimp [annihMat]
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hP_idem,
        sub_self, sub_zero]
    have hM_tr : (annihMat A).trace = (ν : ℝ) := by
      have htr_P : (A * (Aᵀ * A)⁻¹ * Aᵀ).trace = ((k - 1 : ℕ) : ℝ) := by
        rw [Matrix.trace_mul_comm (A * (Aᵀ * A)⁻¹) Aᵀ, ← Matrix.mul_assoc Aᵀ A (Aᵀ * A)⁻¹,
          Matrix.mul_nonsing_inv _ hdet_A, Matrix.trace_one, Fintype.card_fin]
      dsimp [annihMat]
      rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, htr_P,
        Nat.cast_sub hk_pos, hν_cast]
      ring
    set μ_v := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (τ_j ^ 2 • 1)
    rw [hv_law.map_eq]
    set μ_A : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (τ_j⁻¹ • m_j A)
    let z_map : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun u => μ_A + ProbabilityTheory.matrixToEuclideanCLMRect
        (τ_j⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) u
    have hz_law : HasLaw z_map (multivariateGaussian μ_A 1) μ_v := by
      have hid : HasLaw (id : EuclideanSpace ℝ (Fin n) → _) μ_v μ_v :=
        ⟨measurable_id.aemeasurable, Measure.map_id⟩
      have hm := theorem_5_2 μ_A (τ_j⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))
        (Matrix.PosSemidef.one.smul (sq_nonneg τ_j)) hid
      have hcov1 : (τ_j⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) * (τ_j ^ 2 • 1) *
          (τ_j⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ = 1 := by
        rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one]
        ext i₁ i₂
        simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        by_cases h12 : i₁ = i₂
        · subst h12; simp only [ite_true]; field_simp [hτ_j.ne']
        · simp [h12]
      rw [map_zero, add_zero, hcov1] at hm
      exact hm
    obtain ⟨l, hq_law⟩ :=
      hasLaw_norm_sq_symm_idempotent_noncentral hM_symm hM_idem hM_tr μ_A hz_law
    refine ⟨l, ?_⟩
    let S_fn : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun u => ∑ i : Fin n, ((annihMat A *ᵥ (z_map u).ofLp) i) ^ 2
    have hpt : ∀ u : EuclideanSpace ℝ (Fin n),
        q_fun (A, u) = ENNReal.ofReal (τ_j ^ (-r)) * ENNReal.ofReal (S_fn u ^ (-r / 2)) := by
      intro u
      have hscale : annihMat A *ᵥ (m_j A + u.ofLp) = τ_j • (annihMat A *ᵥ (z_map u).ofLp) := by
        have hz_eq : (z_map u).ofLp = τ_j⁻¹ • (m_j A + u.ofLp) := by
          ext i
          simp [z_map, μ_A, ProbabilityTheory.ofLp_matrixToEuclideanCLMRect,
            Matrix.smul_mulVec, Matrix.one_mulVec, mul_add]
        rw [hz_eq, Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hτ_j.ne', one_smul]
      have hS_nn : 0 ≤ S_fn u := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hdot_eq : (annihMat A *ᵥ (m_j A + u.ofLp)) ⬝ᵥ (annihMat A *ᵥ (m_j A + u.ofLp)) =
          τ_j ^ 2 * S_fn u := by
        rw [hscale]
        simp only [dotProduct, Pi.smul_apply, smul_eq_mul, S_fn, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      dsimp [q_fun]
      rw [hdot_eq, Real.mul_rpow (sq_nonneg τ_j) hS_nn, ← Real.rpow_natCast τ_j 2,
        ← Real.rpow_mul hτ_j.le, show (2 : ℕ) * (-r / 2) = -r by push_cast; ring,
        ENNReal.ofReal_mul (Real.rpow_nonneg hτ_j.le _)]
    simp_rw [hpt]
    have hf_m : Measurable (fun q : ℝ => ENNReal.ofReal (q ^ (-r / 2))) :=
      (measurable_id.pow_const (-r / 2)).ennreal_ofReal
    have hS_meas : Measurable S_fn := by
      dsimp [S_fn, z_map]; fun_prop
    have hg_meas : Measurable (fun u => ENNReal.ofReal (S_fn u ^ (-r / 2))) :=
      (hS_meas.pow_const (-r / 2)).ennreal_ofReal
    rw [lintegral_const_mul _ hg_meas, ← lintegral_map hf_m hS_meas, hq_law.map_eq]
  have hprod_vj : P.map (fun ω => (X_rem ω, v_j ω)) = (P.map X_rem).prod (P.map v_j) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX_rem_meas.aemeasurable hv_meas.aemeasurable).mp
      hv_ind.symm
  have : IsProbabilityMeasure (P.map v_j) := by rw [hv_law.map_eq]; infer_instance
  have : IsProbabilityMeasure (P.map X_rem) :=
    isProbabilityMeasure_map_of_aemeasurable hX_rem_meas.aemeasurable
  have hswap : (∫⁻ ω, ENNReal.ofReal ((fwlRes j (X ω) ⬝ᵥ fwlRes j (X ω)) ^ (-r / 2)) ∂P) =
      ∫⁻ A, (∫⁻ v, q_fun (A, v) ∂(P.map v_j)) ∂(P.map X_rem) := by
    simp_rw [hu_eq_q]
    rw [← lintegral_map hq_meas (hX_rem_meas.prodMk hv_meas), hprod_vj,
      lintegral_prod q_fun hq_meas.aemeasurable]
  have hae_A : ∀ᵐ A ∂(P.map X_rem), A.rank = k - 1 := by
    have hF : MeasurableSet {A : Matrix (Fin n) (Fin (k - 1)) ℝ | A.rank = k - 1} := by
      have heq_det : {A : Matrix (Fin n) (Fin (k - 1)) ℝ | A.rank = k - 1} =
          {A | (Aᵀ * A).det ≠ 0} := by
        ext A
        change A.rank = k - 1 ↔ (Aᵀ * A).det ≠ 0
        refine ⟨fun hrk => isUnit_iff_ne_zero.mp ((rank_eq_iff_posDef_and_isUnit A).mp hrk).2,
          fun hne => ?_⟩
        have hunit : IsUnit (Aᵀ * A) :=
          (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne)
        have hrg : (Aᵀ * A).rank = k - 1 := by
          simpa using Matrix.rank_of_isUnit (Aᵀ * A) hunit
        rwa [← Matrix.conjTranspose_eq_transpose_of_trivial,
          Matrix.rank_conjTranspose_mul_self] at hrg
      rw [heq_det]
      exact ((by fun_prop : Continuous fun A : Matrix (Fin n) (Fin (k - 1)) ℝ =>
        (Aᵀ * A).det).isOpen_preimage {x : ℝ | x ≠ 0} isOpen_ne).measurableSet
    have hc : {A : Matrix (Fin n) (Fin (k - 1)) ℝ | ¬ A.rank = k - 1} =
        {A : Matrix (Fin n) (Fin (k - 1)) ℝ | A.rank = k - 1}ᶜ := rfl
    rw [ae_iff, hc, Measure.map_apply hX_rem_meas hF.compl]
    exact mem_ae_iff.mp hX_rem_rank
  rw [hswap]
  constructor
  · intro hr_lt
    have hle_const : ∀ᵐ A ∂(P.map X_rem),
        (∫⁻ v, q_fun (A, v) ∂(P.map v_j)) ≤
          ENNReal.ofReal (τ_j ^ (-r)) *
            ∫⁻ q : ℝ, ENNReal.ofReal (q ^ (-r / 2)) ∂(chiSquared ν) := by
      filter_upwards [hae_A] with A hAr
      obtain ⟨l, hl⟩ := hslice_q A hAr
      rw [hl]
      exact mul_le_mul_of_nonneg_left
        (lintegral_rpow_neg_div_two_noncentralChiSquared_le hν_pos l hr0.le) zero_le
    calc
      (∫⁻ A, (∫⁻ v, q_fun (A, v) ∂(P.map v_j)) ∂(P.map X_rem))
        ≤ ∫⁻ _A, (ENNReal.ofReal (τ_j ^ (-r)) *
            ∫⁻ q : ℝ, ENNReal.ofReal (q ^ (-r / 2)) ∂(chiSquared ν)) ∂(P.map X_rem) :=
          lintegral_mono_ae hle_const
      _ = ENNReal.ofReal (τ_j ^ (-r)) *
            ∫⁻ q : ℝ, ENNReal.ofReal (q ^ (-r / 2)) ∂(chiSquared ν) := by
          simp [measure_univ]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (lintegral_rpow_neg_div_two_chiSquared_lt_top hν_pos hr_lt)
  · intro hr_ge
    have heq_top_ae : ∀ᵐ A ∂(P.map X_rem),
        (∫⁻ v, q_fun (A, v) ∂(P.map v_j)) = ⊤ := by
      filter_upwards [hae_A] with A hAr
      obtain ⟨l, hl⟩ := hslice_q A hAr
      rw [hl, lintegral_rpow_neg_div_two_noncentralChiSquared_eq_top hν_pos l hr_ge,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hτ_j _)).ne']
    rw [lintegral_congr_ae heq_top_ae]
    simp [measure_univ]

private lemma lintegral_fwl_err_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n k : ℕ} (j : Fin k)
    {r : ℝ} (hr0 : 0 < r)
    {X : Ω → Matrix (Fin n) (Fin k) ℝ} (hX_meas : Measurable X)
    (hu_pos_ae : ∀ᵐ ω ∂P, 0 < fwlRes j (X ω) ⬝ᵥ fwlRes j (X ω))
    {σ : ℝ} (hσ : 0 < σ)
    {e : Ω → EuclideanSpace ℝ (Fin n)} (he_meas : Measurable e)
    (he_ind : IndepFun e X P)
    (he_law : HasLaw e (multivariateGaussian 0 (σ ^ 2 • 1)) P) :
    ∃ c_Z : ℝ, 0 < c_Z ∧
      (∫⁻ ω, ENNReal.ofReal
        (|((fwlRes j (X ω) ⬝ᵥ (e ω).ofLp) / (fwlRes j (X ω) ⬝ᵥ fwlRes j (X ω)))| ^ r) ∂P) =
        ENNReal.ofReal c_Z *
          ∫⁻ ω, ENNReal.ofReal ((fwlRes j (X ω) ⬝ᵥ fwlRes j (X ω)) ^ (-r / 2)) ∂P := by
  have hu_meas : Measurable (fwlRes (n := n) j) := measurable_fwlRes j
  set c_Z : ℝ := σ ^ r * ((2 : ℝ) ^ (r / 2) / Real.sqrt Real.pi * Real.Gamma ((r + 1) / 2))
  have hc_Z_pos : 0 < c_Z := by
    dsimp [c_Z]
    have : 0 < Real.Gamma ((r + 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
    positivity
  refine ⟨c_Z, hc_Z_pos, ?_⟩
  let e_term : Matrix (Fin n) (Fin k) ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun p => ENNReal.ofReal (|((fwlRes j p.1 ⬝ᵥ p.2.ofLp) / (fwlRes j p.1 ⬝ᵥ fwlRes j p.1))| ^ r)
  have he_term_meas : Measurable e_term := by
    refine Measurable.ennreal_ofReal ((Measurable.abs ?_).pow_const r)
    have hnum : Measurable (fun p : Matrix (Fin n) (Fin k) ℝ × EuclideanSpace ℝ (Fin n) =>
        fwlRes j p.1 ⬝ᵥ p.2.ofLp) := by
      simp only [dotProduct]
      refine Finset.measurable_sum Finset.univ fun i _ => ?_
      exact ((measurable_pi_apply i).comp (hu_meas.comp measurable_fst)).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp measurable_snd)
    have hden : Measurable (fun p : Matrix (Fin n) (Fin k) ℝ × EuclideanSpace ℝ (Fin n) =>
        fwlRes j p.1 ⬝ᵥ fwlRes j p.1) := by
      simp only [dotProduct]
      refine Finset.measurable_sum Finset.univ fun i _ => ?_
      exact ((measurable_pi_apply i).comp (hu_meas.comp measurable_fst)).mul
        ((measurable_pi_apply i).comp (hu_meas.comp measurable_fst))
    exact hnum.div hden
  have hprod_eX : P.map (fun ω => (X ω, e ω)) = (P.map X).prod (P.map e) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX_meas.aemeasurable he_meas.aemeasurable).mp he_ind.symm
  have he_slice : ∀ M : Matrix (Fin n) (Fin k) ℝ, 0 < fwlRes j M ⬝ᵥ fwlRes j M →
      (∫⁻ u, e_term (M, u) ∂(P.map e)) =
        ENNReal.ofReal c_Z * ENNReal.ofReal ((fwlRes j M ⬝ᵥ fwlRes j M) ^ (-r / 2)) := by
    intro M huM_pos
    set norm_u : ℝ := Real.sqrt (fwlRes j M ⬝ᵥ fwlRes j M)
    have hnorm_pos : 0 < norm_u := Real.sqrt_pos.mpr huM_pos
    let w_row : Matrix (Fin 1) (Fin n) ℝ := Matrix.of fun _ i => fwlRes j M i / (norm_u * σ)
    have hw_unit : w_row * (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) * w_rowᵀ = 1 := by
      ext a b
      have ha : a = 0 := Subsingleton.elim a 0
      have hb : b = 0 := Subsingleton.elim b 0
      subst ha hb
      simp only [w_row, of_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.transpose_apply,
        Matrix.one_apply, smul_eq_mul]
      have h1 : (∑ x : Fin n,
          (∑ x_1 : Fin n, fwlRes j M x_1 / (norm_u * σ) * (σ ^ 2 * if x_1 = x then 1 else 0)) *
            (fwlRes j M x / (norm_u * σ))) =
          ∑ x : Fin n, (fwlRes j M x / (norm_u * σ)) * (σ ^ 2 * (fwlRes j M x / (norm_u * σ))) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring
      rw [h1]
      have hsum_sq : ∑ x : Fin n, (fwlRes j M x / (norm_u * σ)) *
          (σ ^ 2 * (fwlRes j M x / (norm_u * σ))) =
          (fwlRes j M ⬝ᵥ fwlRes j M) / norm_u ^ 2 := by
        simp only [dotProduct, Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ => ?_
        field_simp [hnorm_pos.ne', hσ.ne']
      rw [hsum_sq, Real.sq_sqrt huM_pos.le, div_self huM_pos.ne']
      rfl
    rw [he_law.map_eq]
    set μ_e := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (σ ^ 2 • 1)
    have hZ_vec : HasLaw (ProbabilityTheory.matrixToEuclideanCLMRect w_row)
        (multivariateGaussian 0 1) μ_e := by
      have hid : HasLaw (id : EuclideanSpace ℝ (Fin n) → _) μ_e μ_e :=
        ⟨measurable_id.aemeasurable, Measure.map_id⟩
      have hm := theorem_5_2 0 w_row (Matrix.PosSemidef.one.smul (sq_nonneg σ)) hid
      rw [map_zero, zero_add, hw_unit] at hm
      exact hm.congr (ae_of_all _ fun u => (zero_add _).symm)
    have hmp0 := measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (Fin 1))) Matrix.PosSemidef.one (i := 0)
    have hZ_real : HasLaw (fun u : EuclideanSpace ℝ (Fin n) =>
        (ProbabilityTheory.matrixToEuclideanCLMRect w_row u) 0) (gaussianReal 0 1) μ_e := by
      have heval : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) 1).map
          (EuclideanSpace.proj (𝕜 := ℝ) 0) = gaussianReal 0 1 := by
        have h := hmp0.map_eq
        simp only [WithLp.ofLp_zero, Pi.zero_apply, Matrix.one_apply, ite_true,
          Real.toNNReal_one] at h
        exact h
      refine ⟨((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp
        (ProbabilityTheory.matrixToEuclideanCLMRect w_row).continuous).measurable.aemeasurable, ?_⟩
      change μ_e.map ((EuclideanSpace.proj (𝕜 := ℝ) 0) ∘
        ProbabilityTheory.matrixToEuclideanCLMRect w_row) = gaussianReal 0 1
      rw [← AEMeasurable.map_map_of_aemeasurable
        (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable.aemeasurable hZ_vec.aemeasurable,
        hZ_vec.map_eq, heval]
    obtain ⟨hint_Z, hval_Z⟩ := (theorem_5_1 hZ_real).2.2.2 r hr0
    let Z_fn : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun u => (ProbabilityTheory.matrixToEuclideanCLMRect w_row u) 0
    have hpt_e : ∀ u : EuclideanSpace ℝ (Fin n),
        e_term (M, u) =
          ENNReal.ofReal ((fwlRes j M ⬝ᵥ fwlRes j M) ^ (-r / 2) * σ ^ r) *
            ENNReal.ofReal (|Z_fn u| ^ r) := by
      intro u
      have hw_val : Z_fn u = (fwlRes j M ⬝ᵥ u.ofLp) / (norm_u * σ) := by
        change (ProbabilityTheory.matrixToEuclideanCLMRect w_row u).ofLp 0 = _
        rw [ProbabilityTheory.ofLp_matrixToEuclideanCLMRect]
        simp only [w_row, of_apply, mulVec, dotProduct, Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by ring
      have hquot : (fwlRes j M ⬝ᵥ u.ofLp) / (fwlRes j M ⬝ᵥ fwlRes j M) =
          ((norm_u)⁻¹ * σ) * Z_fn u := by
        rw [hw_val]
        have hsq_n : norm_u ^ 2 = fwlRes j M ⬝ᵥ fwlRes j M := Real.sq_sqrt huM_pos.le
        field_simp [hnorm_pos.ne', huM_pos.ne', hσ.ne']
        rw [hsq_n]
      have hscale_pow : |((norm_u)⁻¹ * σ)| ^ r = (fwlRes j M ⬝ᵥ fwlRes j M) ^ (-r / 2) * σ ^ r := by
        rw [abs_of_pos (by positivity), Real.mul_rpow (by positivity) hσ.le]
        congr 1
        dsimp [norm_u]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg huM_pos.le, ← Real.rpow_mul huM_pos.le]
        congr 1; ring
      dsimp [e_term]
      rw [hquot, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), hscale_pow,
        ENNReal.ofReal_mul (by positivity)]
    simp_rw [hpt_e]
    have hZr_meas : Measurable (fun u : EuclideanSpace ℝ (Fin n) => |Z_fn u| ^ r) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp
        (ProbabilityTheory.matrixToEuclideanCLMRect w_row).continuous).measurable.abs).pow_const r
    rw [lintegral_const_mul _ hZr_meas.ennreal_ofReal,
      ← ofReal_integral_eq_lintegral_ofReal hint_Z (ae_of_all _ fun _ => by positivity),
      hval_Z, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hc_Z_pos.le]
    congr 1; dsimp [c_Z]; ring
  have : IsProbabilityMeasure (P.map e) := by rw [he_law.map_eq]; infer_instance
  have : IsProbabilityMeasure (P.map X) :=
    isProbabilityMeasure_map_of_aemeasurable hX_meas.aemeasurable
  have h1 : (∫⁻ ω, e_term (X ω, e ω) ∂P) =
      ∫⁻ M, (∫⁻ u, e_term (M, u) ∂(P.map e)) ∂(P.map X) := by
    rw [← lintegral_map he_term_meas (hX_meas.prodMk he_meas), hprod_eX,
      lintegral_prod e_term he_term_meas.aemeasurable]
  have hae_pos_X : ∀ᵐ M ∂(P.map X), 0 < fwlRes j M ⬝ᵥ fwlRes j M := by
    have hopen_pos : MeasurableSet {M : Matrix (Fin n) (Fin k) ℝ | 0 < fwlRes j M ⬝ᵥ fwlRes j M} := by
      have hd_m : Measurable (fun M : Matrix (Fin n) (Fin k) ℝ => fwlRes j M ⬝ᵥ fwlRes j M) := by
        simp only [dotProduct]
        exact Finset.measurable_sum Finset.univ fun i _ =>
          ((measurable_pi_apply i).comp hu_meas).mul ((measurable_pi_apply i).comp hu_meas)
      exact hd_m measurableSet_Ioi
    have hc : {M : Matrix (Fin n) (Fin k) ℝ | ¬ 0 < fwlRes j M ⬝ᵥ fwlRes j M} =
        {M : Matrix (Fin n) (Fin k) ℝ | 0 < fwlRes j M ⬝ᵥ fwlRes j M}ᶜ := rfl
    rw [ae_iff, hc, Measure.map_apply hX_meas hopen_pos.compl]
    exact mem_ae_iff.mp hu_pos_ae
  have hcongr_M : (fun M => ∫⁻ u, e_term (M, u) ∂(P.map e)) =ᵐ[P.map X]
      fun M => ENNReal.ofReal c_Z * ENNReal.ofReal ((fwlRes j M ⬝ᵥ fwlRes j M) ^ (-r / 2)) := by
    filter_upwards [hae_pos_X] with M hM
    exact he_slice M hM
  have hden_m : Measurable (fun M : Matrix (Fin n) (Fin k) ℝ =>
      ENNReal.ofReal ((fwlRes j M ⬝ᵥ fwlRes j M) ^ (-r / 2))) := by
    refine Measurable.ennreal_ofReal (Measurable.pow_const ?_ (-r / 2))
    simp only [dotProduct]
    exact Finset.measurable_sum Finset.univ fun i _ =>
      ((measurable_pi_apply i).comp hu_meas).mul ((measurable_pi_apply i).comp hu_meas)
  change (∫⁻ ω, e_term (X ω, e ω) ∂P) = _
  rw [h1, lintegral_congr_ae hcongr_M, lintegral_const_mul _ hden_m,
    lintegral_map hden_m hX_meas]

/-- ECON Theorem 5.5.
Single-slope-coordinate moment equivalence via FWL + Gaussian conditioning: when `X` has rank `k`
a.s., `e ~ N(0, σ² I_n)` (`0 < σ`) is independent of `X`, `Y = α₀ 1_n + X β + e`, and column `j`
satisfies `x_j = m_j(X_{-j}) + v_j` (`v_j ~ N(0, τ_j² I_n)` independent of `X_{-j}`, `0 < τ_j`),
for `0 < r` we have `Integrable |β̂_j|^r ↔ r < n - k + 1` (and when `r < n - k + 1`,
`Integrable |β̂_j - β_j|^r` holds as well). -/
private lemma integrable_ols_slope_coord_iff
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n k : ℕ} (hk_pos : 1 ≤ k) (hkn : k ≤ n) (j : Fin k)
    {r : ℝ} (hr0 : 0 < r)
    {X : Ω → Matrix (Fin n) (Fin k) ℝ} (hX_meas : Measurable X)
    (hX_rank : ∀ᵐ ω ∂P, (X ω).rank = k)
    (α₀ : ℝ) (β : Fin k → ℝ) {σ : ℝ} (hσ : 0 < σ)
    {e : Ω → EuclideanSpace ℝ (Fin n)} (he_meas : Measurable e)
    (he_ind : IndepFun e X P)
    (he_law : HasLaw e (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    {Y : Ω → Fin n → ℝ} (hY_meas : Measurable Y)
    (hY : ∀ ω, Y ω = α₀ • (fun _ : Fin n => (1 : ℝ)) + X ω *ᵥ β + (e ω).ofLp)
    {m_j : Matrix (Fin n) (Fin (k - 1)) ℝ → (Fin n → ℝ)} (hm_meas : Measurable m_j)
    {v_j : Ω → EuclideanSpace ℝ (Fin n)} (hv_meas : Measurable v_j) {τ_j : ℝ} (hτ_j : 0 < τ_j)
    (hx_j : ∀ ω i, X ω i j =
      m_j (Matrix.of fun r' (m : Fin (k - 1)) => X ω r' (skipIdx j m)) i +
        v_j ω i)
    (hv_ind : IndepFun v_j
      (fun ω => Matrix.of fun i (m : Fin (k - 1)) => X ω i (skipIdx j m)) P)
    (hv_law : HasLaw v_j (multivariateGaussian 0 (τ_j ^ 2 • 1)) P) :
    let β_hat : Ω → Fin k → ℝ := fun ω => ((X ω)ᵀ * X ω)⁻¹ *ᵥ ((X ω)ᵀ *ᵥ Y ω)
    (r < (n : ℝ) - (k : ℝ) + 1 →
      Integrable (fun ω => |β_hat ω j - β j| ^ r) P ∧
        Integrable (fun ω => |β_hat ω j| ^ r) P) ∧
      (Integrable (fun ω => |β_hat ω j| ^ r) P → r < (n : ℝ) - (k : ℝ) + 1) := by
  intro β_hat
  set ν : ℕ := n - k + 1
  have hν_cast : (ν : ℝ) = (n : ℝ) - (k : ℝ) + 1 := by
    have : ν = n + 1 - k := by omega
    rw [this, Nat.cast_sub (by omega : k ≤ n + 1), Nat.cast_add, Nat.cast_one]
    ring
  have hu_meas : Measurable (fwlRes (n := n) j) := measurable_fwlRes j
  have hu_pos_ae : ∀ᵐ ω ∂P, 0 < fwlRes j (X ω) ⬝ᵥ fwlRes j (X ω) := by
    filter_upwards [hX_rank] with ω hrk
    exact (fwl_coord_identity hrk j).2.1
  have h_u_lintegral := lintegral_fwlRes_rpow_iff hk_pos hkn j hr0 hX_meas hX_rank
    hm_meas hv_meas hτ_j hx_j hv_ind hv_law
  obtain ⟨c_Z, hc_Z_pos, he_lintegral_eq⟩ :=
    lintegral_fwl_err_eq j hr0 hX_meas hu_pos_ae hσ he_meas he_ind he_law
  have hprod_eX : P.map (fun ω => (X ω, e ω)) = (P.map X).prod (P.map e) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX_meas.aemeasurable he_meas.aemeasurable).mp he_ind.symm
  have hβ_meas : Measurable (fun ω => β_hat ω j) := by
    dsimp [β_hat]
    have hXtX_inv : Measurable (fun ω => ((X ω)ᵀ * X ω)⁻¹) :=
      measurable_nonsing_inv.comp (measurable_gram.comp hX_meas)
    have hXtY : Measurable (fun ω => (X ω)ᵀ *ᵥ Y ω) := by
      refine measurable_pi_iff.mpr fun q => ?_
      simp only [mulVec, dotProduct, transpose_apply]
      exact Finset.measurable_sum Finset.univ fun i _ =>
        (((measurable_pi_apply q).comp ((measurable_pi_apply i).comp hX_meas))).mul
          ((measurable_pi_apply i).comp hY_meas)
    simp only [mulVec, dotProduct]
    exact Finset.measurable_sum Finset.univ fun q _ =>
      (((measurable_pi_apply q).comp ((measurable_pi_apply j).comp hXtX_inv))).mul
        ((measurable_pi_apply q).comp hXtY)
  have hfwl_ae : ∀ᵐ ω ∂P,
      β_hat ω j - β j =
        α₀ * ((fwlRes j (X ω) ⬝ᵥ fun _ => (1 : ℝ)) / (fwlRes j (X ω) ⬝ᵥ fwlRes j (X ω))) +
          (fwlRes j (X ω) ⬝ᵥ (e ω).ofLp) / (fwlRes j (X ω) ⬝ᵥ fwlRes j (X ω)) := by
    filter_upwards [hX_rank] with ω hrk
    obtain ⟨_, hdet_X⟩ := (rank_eq_iff_posDef_and_isUnit (X ω)).mp hrk
    have hcanc : ((X ω)ᵀ * X ω)⁻¹ * (X ω)ᵀ * X ω = 1 := by
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet_X]
    have hlin : β_hat ω = β +
        ((X ω)ᵀ * X ω)⁻¹ *ᵥ ((X ω)ᵀ *ᵥ (α₀ • (fun _ : Fin n => (1 : ℝ)) + (e ω).ofLp)) := by
      dsimp [β_hat]
      rw [hY ω, add_right_comm, Matrix.mulVec_add, Matrix.mulVec_add,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        hcanc, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, add_comm]
    have hj_eq := congrFun hlin j
    simp only [Pi.add_apply] at hj_eq
    have hfwl := (fwl_coord_identity hrk j).2.2 (α₀ • (fun _ : Fin n => (1 : ℝ)) + (e ω).ofLp)
    have hdot_split : fwlRes j (X ω) ⬝ᵥ (α₀ • (fun _ : Fin n => (1 : ℝ)) + (e ω).ofLp) =
        α₀ * (fwlRes j (X ω) ⬝ᵥ fun _ => (1 : ℝ)) + fwlRes j (X ω) ⬝ᵥ (e ω).ofLp := by
      simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one,
        mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hfwl_eq : (((X ω)ᵀ * X ω)⁻¹ *ᵥ ((X ω)ᵀ *ᵥ (α₀ • (fun _ => 1) + (e ω).ofLp))) j =
        (fwlRes j (X ω) ⬝ᵥ (α₀ • (fun _ => 1) + (e ω).ofLp)) /
          (fwlRes j (X ω) ⬝ᵥ fwlRes j (X ω)) := hfwl
    rw [hj_eq, add_sub_cancel_left, hfwl_eq, hdot_split]
    ring
  have huX_meas : Measurable (fun ω => fwlRes j (X ω)) := hu_meas.comp hX_meas
  have hnum_ω : Measurable (fun ω => fwlRes j (X ω) ⬝ᵥ (e ω).ofLp) := by
    simp only [dotProduct]
    exact Finset.measurable_sum Finset.univ fun i _ =>
      ((measurable_pi_apply i).comp huX_meas).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp he_meas)
  have hden_ω : Measurable (fun ω => fwlRes j (X ω) ⬝ᵥ fwlRes j (X ω)) := by
    simp only [dotProduct]
    exact Finset.measurable_sum Finset.univ fun i _ =>
      ((measurable_pi_apply i).comp huX_meas).mul ((measurable_pi_apply i).comp huX_meas)
  have herr_meas : Measurable (fun ω =>
      |((fwlRes j (X ω) ⬝ᵥ (e ω).ofLp) / (fwlRes j (X ω) ⬝ᵥ fwlRes j (X ω)))| ^ r) :=
    ((hnum_ω.div hden_ω).abs).pow_const r
  rw [← hν_cast]
  constructor
  · intro hr_lt
    have hu_fin := h_u_lintegral.1 hr_lt
    have he_fin : (∫⁻ ω, ENNReal.ofReal
        (|((fwlRes j (X ω) ⬝ᵥ (e ω).ofLp) / (fwlRes j (X ω) ⬝ᵥ fwlRes j (X ω)))| ^ r) ∂P) < ⊤ := by
      rw [he_lintegral_eq]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu_fin
    have hint_err : Integrable
        (fun ω => |((fwlRes j (X ω) ⬝ᵥ (e ω).ofLp) / (fwlRes j (X ω) ⬝ᵥ fwlRes j (X ω)))| ^ r) P := by
      refine ⟨herr_meas.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      refine (lintegral_congr fun ω => ?_).trans_lt he_fin
      exact Real.enorm_eq_ofReal (by positivity)
    have hint_drift : Integrable
        (fun ω => |α₀ * ((fwlRes j (X ω) ⬝ᵥ fun _ => (1 : ℝ)) / (fwlRes j (X ω) ⬝ᵥ fwlRes j (X ω)))| ^ r) P := by
      have hu_rpow_int : Integrable
          (fun ω => (fwlRes j (X ω) ⬝ᵥ fwlRes j (X ω)) ^ (-r / 2)) P := by
        have hm : Measurable (fun ω => (fwlRes j (X ω) ⬝ᵥ fwlRes j (X ω)) ^ (-r / 2)) := by
          refine Measurable.pow_const ?_ (-r / 2)
          simp only [dotProduct]
          exact Finset.measurable_sum Finset.univ fun i _ =>
            ((measurable_pi_apply i).comp (hu_meas.comp hX_meas)).mul
              ((measurable_pi_apply i).comp (hu_meas.comp hX_meas))
        refine ⟨hm.aestronglyMeasurable, ?_⟩
        rw [HasFiniteIntegral]
        refine (lintegral_congr fun ω => ?_).trans_lt hu_fin
        have hnn : 0 ≤ fwlRes j (X ω) ⬝ᵥ fwlRes j (X ω) :=
          Finset.sum_nonneg fun i _ => mul_self_nonneg _
        exact Real.enorm_eq_ofReal (Real.rpow_nonneg hnn _)
      have hm_drift : Measurable (fun ω =>
          |α₀ * ((fwlRes j (X ω) ⬝ᵥ fun _ => (1 : ℝ)) / (fwlRes j (X ω) ⬝ᵥ fwlRes j (X ω)))| ^ r) := by
        refine (Measurable.abs (measurable_const.mul ?_)).pow_const r
        have hnum : Measurable (fun ω => fwlRes j (X ω) ⬝ᵥ fun _ => (1 : ℝ)) := by
          simp only [dotProduct, mul_one]
          exact Finset.measurable_sum Finset.univ fun i _ =>
            (measurable_pi_apply i).comp (hu_meas.comp hX_meas)
        have hden : Measurable (fun ω => fwlRes j (X ω) ⬝ᵥ fwlRes j (X ω)) := by
          simp only [dotProduct]
          exact Finset.measurable_sum Finset.univ fun i _ =>
            ((measurable_pi_apply i).comp (hu_meas.comp hX_meas)).mul
              ((measurable_pi_apply i).comp (hu_meas.comp hX_meas))
        exact hnum.div hden
      refine Integrable.mono' (hu_rpow_int.const_mul ((|α₀| * Real.sqrt n) ^ r))
        hm_drift.aestronglyMeasurable ?_
      filter_upwards [hu_pos_ae] with ω hu_pos
      rw [Real.norm_of_nonneg (by positivity)]
      have hcs_sq : (fwlRes j (X ω) ⬝ᵥ fun _ => (1 : ℝ)) ^ 2 ≤
          (n : ℝ) * (fwlRes j (X ω) ⬝ᵥ fwlRes j (X ω)) := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
          (fwlRes j (X ω)) (fun _ => (1 : ℝ))
        rw [mul_comm (n : ℝ)]
        simpa [dotProduct, sq] using h
      have hcs : |fwlRes j (X ω) ⬝ᵥ fun _ => (1 : ℝ)| ≤
          Real.sqrt n * Real.sqrt (fwlRes j (X ω) ⬝ᵥ fwlRes j (X ω)) := by
        have h1 := Real.sqrt_le_sqrt hcs_sq
        rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul (Nat.cast_nonneg n)] at h1
      have hquot_le : |α₀ * ((fwlRes j (X ω) ⬝ᵥ fun _ => (1 : ℝ)) / (fwlRes j (X ω) ⬝ᵥ fwlRes j (X ω)))| ≤
          (|α₀| * Real.sqrt n) * (fwlRes j (X ω) ⬝ᵥ fwlRes j (X ω)) ^ (-(1 : ℝ) / 2) := by
        rw [abs_mul, abs_div, abs_of_pos hu_pos]
        have hdiv : |fwlRes j (X ω) ⬝ᵥ fun _ => (1 : ℝ)| / (fwlRes j (X ω) ⬝ᵥ fwlRes j (X ω)) ≤
            Real.sqrt n * (fwlRes j (X ω) ⬝ᵥ fwlRes j (X ω)) ^ (-(1 : ℝ) / 2) := by
          calc
            |fwlRes j (X ω) ⬝ᵥ fun _ => (1 : ℝ)| / (fwlRes j (X ω) ⬝ᵥ fwlRes j (X ω))
              ≤ Real.sqrt n * Real.sqrt (fwlRes j (X ω) ⬝ᵥ fwlRes j (X ω)) /
                  (fwlRes j (X ω) ⬝ᵥ fwlRes j (X ω)) :=
                div_le_div_of_nonneg_right hcs hu_pos.le
            _ = Real.sqrt n * (fwlRes j (X ω) ⬝ᵥ fwlRes j (X ω)) ^ (-(1 : ℝ) / 2) := by
                have hsq_u : (Real.sqrt (fwlRes j (X ω) ⬝ᵥ fwlRes j (X ω))) ^ 2 =
                    fwlRes j (X ω) ⬝ᵥ fwlRes j (X ω) := Real.sq_sqrt hu_pos.le
                have hrp : (fwlRes j (X ω) ⬝ᵥ fwlRes j (X ω)) ^ (-(1 : ℝ) / 2) =
                    (Real.sqrt (fwlRes j (X ω) ⬝ᵥ fwlRes j (X ω)))⁻¹ := by
                  rw [neg_div, Real.rpow_neg hu_pos.le, Real.sqrt_eq_rpow]
                rw [hrp]
                have hsu : Real.sqrt (fwlRes j (X ω) ⬝ᵥ fwlRes j (X ω)) ≠ 0 :=
                  (Real.sqrt_pos.mpr hu_pos).ne'
                field_simp [hsu, hu_pos.ne']
                rw [hsq_u]
        calc
          |α₀| * (|fwlRes j (X ω) ⬝ᵥ fun _ => (1 : ℝ)| / (fwlRes j (X ω) ⬝ᵥ fwlRes j (X ω)))
            ≤ |α₀| * (Real.sqrt n * (fwlRes j (X ω) ⬝ᵥ fwlRes j (X ω)) ^ (-(1 : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_left hdiv (abs_nonneg α₀)
          _ = (|α₀| * Real.sqrt n) * (fwlRes j (X ω) ⬝ᵥ fwlRes j (X ω)) ^ (-(1 : ℝ) / 2) := by ring
      calc
        |α₀ * ((fwlRes j (X ω) ⬝ᵥ fun _ => (1 : ℝ)) / (fwlRes j (X ω) ⬝ᵥ fwlRes j (X ω)))| ^ r
          ≤ ((|α₀| * Real.sqrt n) * (fwlRes j (X ω) ⬝ᵥ fwlRes j (X ω)) ^ (-(1 : ℝ) / 2)) ^ r :=
            Real.rpow_le_rpow (by positivity) hquot_le hr0.le
        _ = (|α₀| * Real.sqrt n) ^ r * (fwlRes j (X ω) ⬝ᵥ fwlRes j (X ω)) ^ (-r / 2) := by
            rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hu_pos.le _),
              ← Real.rpow_mul hu_pos.le]
            congr 2; ring
    have hint_diff : Integrable (fun ω => |β_hat ω j - β j| ^ r) P := by
      refine Integrable.mono' ((hint_drift.add hint_err).const_mul ((2 : ℝ) ^ r))
        (((hβ_meas.sub measurable_const).abs).pow_const r).aestronglyMeasurable ?_
      filter_upwards [hfwl_ae] with ω hfwl
      rw [Real.norm_of_nonneg (by positivity), hfwl]
      have htri : |α₀ * ((fwlRes j (X ω) ⬝ᵥ fun _ => (1 : ℝ)) / (fwlRes j (X ω) ⬝ᵥ fwlRes j (X ω))) +
          (fwlRes j (X ω) ⬝ᵥ (e ω).ofLp) / (fwlRes j (X ω) ⬝ᵥ fwlRes j (X ω))| ≤
          |α₀ * ((fwlRes j (X ω) ⬝ᵥ fun _ => (1 : ℝ)) / (fwlRes j (X ω) ⬝ᵥ fwlRes j (X ω)))| +
          |(fwlRes j (X ω) ⬝ᵥ (e ω).ofLp) / (fwlRes j (X ω) ⬝ᵥ fwlRes j (X ω))| := abs_add_le _ _
      exact (Real.rpow_le_rpow (by positivity) htri hr0.le).trans
        (add_rpow_le_two_rpow_mul (abs_nonneg _) (abs_nonneg _) hr0.le)
    have hint_raw : Integrable (fun ω => |β_hat ω j| ^ r) P := by
      refine Integrable.mono' ((hint_diff.add (integrable_const (|β j| ^ r))).const_mul ((2 : ℝ) ^ r))
        ((hβ_meas.abs).pow_const r).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      have htri : |β_hat ω j| ≤ |β_hat ω j - β j| + |β j| := by
        simpa using abs_add_le (β_hat ω j - β j) (β j)
      exact (Real.rpow_le_rpow (by positivity) htri hr0.le).trans
        (add_rpow_le_two_rpow_mul (abs_nonneg _) (abs_nonneg _) hr0.le)
    exact ⟨hint_diff, hint_raw⟩
  · intro hint_raw
    have hols_meas : Measurable (olsCoordFn (n := n) α₀ β j) := by
      unfold olsCoordFn
      have hentry_p1 : ∀ (i : Fin n) (q : Fin k),
          Measurable (fun p : Matrix (Fin n) (Fin k) ℝ × EuclideanSpace ℝ (Fin n) => p.1 i q) :=
        fun i q => (measurable_pi_apply q).comp ((measurable_pi_apply i).comp measurable_fst)
      have hXtX_inv : Measurable (fun p : Matrix (Fin n) (Fin k) ℝ × EuclideanSpace ℝ (Fin n) =>
          (p.1ᵀ * p.1)⁻¹) :=
        measurable_nonsing_inv.comp (measurable_gram.comp measurable_fst)
      have hXtY : Measurable (fun p : Matrix (Fin n) (Fin k) ℝ × EuclideanSpace ℝ (Fin n) =>
          p.1ᵀ *ᵥ (α₀ • (fun _ : Fin n => (1 : ℝ)) + p.1 *ᵥ β + p.2.ofLp)) := by
        refine measurable_pi_iff.mpr fun q => ?_
        simp only [mulVec, dotProduct, transpose_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.measurable_sum Finset.univ fun i _ => ?_
        refine (hentry_p1 i q).mul ?_
        refine (measurable_const.add ?_).add
          ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp measurable_snd)
        exact Finset.measurable_sum Finset.univ fun c _ => (hentry_p1 i c).mul measurable_const
      simp only [mulVec, dotProduct]
      exact Finset.measurable_sum Finset.univ fun q _ =>
        (((measurable_pi_apply q).comp ((measurable_pi_apply j).comp hXtX_inv))).mul
          ((measurable_pi_apply q).comp hXtY)
    have hols_pos_eq : ∀ ω, β_hat ω j = olsCoordFn α₀ β j (X ω, e ω) := by
      intro ω; dsimp [β_hat, olsCoordFn]; rw [hY ω]
    have he_neg_map : P.map (fun ω => -e ω) = P.map e := by
      change P.map ((fun u : EuclideanSpace ℝ (Fin n) => -u) ∘ e) = P.map e
      rw [← Measure.map_map (by fun_prop) he_meas, he_law.map_eq]
      have hneg_mv := Hansen_PSE.Ch05.theorem_5_15 (0 : EuclideanSpace ℝ (Fin n))
        (-(1 : Matrix (Fin n) (Fin n) ℝ)) 0 (Matrix.PosSemidef.one.smul (sq_nonneg σ))
      have hcov_neg : (-(1 : Matrix (Fin n) (Fin n) ℝ)) * (σ ^ 2 • 1) *
          (-(1 : Matrix (Fin n) (Fin n) ℝ))ᵀ = σ ^ 2 • 1 := by simp
      rw [map_zero, add_zero, hcov_neg] at hneg_mv
      have hfn_neg : (fun x : EuclideanSpace ℝ (Fin n) =>
          0 + ProbabilityTheory.matrixToEuclideanCLMRect (-1) x) = fun x => -x := by
        ext x i; simp [ProbabilityTheory.ofLp_matrixToEuclideanCLMRect,
          Matrix.neg_mulVec, Matrix.one_mulVec]
      rwa [hfn_neg] at hneg_mv
    have hpair_neg_map : P.map (fun ω => (X ω, -e ω)) = P.map (fun ω => (X ω, e ω)) := by
      have hind_neg : IndepFun X (fun ω => -e ω) P :=
        he_ind.symm.comp measurable_id (by fun_prop)
      have hneg_aem : AEMeasurable (fun ω => -e ω) P := he_meas.neg.aemeasurable
      rw [(indepFun_iff_map_prod_eq_prod_map_map hX_meas.aemeasurable hneg_aem).mp hind_neg,
        he_neg_map, ← hprod_eX]
    have hint_map : Integrable (fun p => |olsCoordFn α₀ β j p| ^ r) (P.map (fun ω => (X ω, e ω))) := by
      refine (integrable_map_measure
        (((hols_meas.abs).pow_const r).aestronglyMeasurable)
        (hX_meas.prodMk he_meas).aemeasurable).mpr ?_
      exact hint_raw.congr (ae_of_all _ fun ω => by simp [hols_pos_eq ω])
    have hint_neg : Integrable (fun ω => |olsCoordFn α₀ β j (X ω, -e ω)| ^ r) P := by
      rw [← hpair_neg_map] at hint_map
      exact (integrable_map_measure
        (((hols_meas.abs).pow_const r).aestronglyMeasurable)
        (hX_meas.aemeasurable.prodMk he_meas.neg.aemeasurable)).mp hint_map
    have hdiff_ae : ∀ᵐ ω ∂P,
        olsCoordFn α₀ β j (X ω, e ω) - olsCoordFn α₀ β j (X ω, -e ω) =
          2 * ((fwlRes j (X ω) ⬝ᵥ (e ω).ofLp) / (fwlRes j (X ω) ⬝ᵥ fwlRes j (X ω))) := by
      filter_upwards [hX_rank, hfwl_ae] with ω hrk hfwl_pos
      obtain ⟨_, hdet_X⟩ := (rank_eq_iff_posDef_and_isUnit (X ω)).mp hrk
      have hcanc : ((X ω)ᵀ * X ω)⁻¹ * (X ω)ᵀ * X ω = 1 := by
        rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet_X]
      have hlin_neg : ((X ω)ᵀ * X ω)⁻¹ *ᵥ
          ((X ω)ᵀ *ᵥ (α₀ • (fun _ : Fin n => (1 : ℝ)) + X ω *ᵥ β + (-e ω).ofLp)) =
          β + ((X ω)ᵀ * X ω)⁻¹ *ᵥ ((X ω)ᵀ *ᵥ (α₀ • (fun _ : Fin n => (1 : ℝ)) + (-e ω).ofLp)) := by
        rw [add_right_comm, Matrix.mulVec_add, Matrix.mulVec_add,
          Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          hcanc, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, add_comm]
      have hj_neg := congrFun hlin_neg j
      have hfwl_neg := (fwl_coord_identity hrk j).2.2 (α₀ • (fun _ : Fin n => (1 : ℝ)) + (-e ω).ofLp)
      have hdot_neg : fwlRes j (X ω) ⬝ᵥ (α₀ • (fun _ : Fin n => (1 : ℝ)) + (-e ω).ofLp) =
          α₀ * (fwlRes j (X ω) ⬝ᵥ fun _ => (1 : ℝ)) - fwlRes j (X ω) ⬝ᵥ (e ω).ofLp := by
        simp only [dotProduct, Pi.add_apply, Pi.smul_apply, WithLp.ofLp_neg, Pi.neg_apply,
          smul_eq_mul, mul_one, mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
          Finset.mul_sum, sub_eq_add_neg]
        congr 1
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      have hfwl_neg_eq : (((X ω)ᵀ * X ω)⁻¹ *ᵥ
          ((X ω)ᵀ *ᵥ (α₀ • (fun _ : Fin n => (1 : ℝ)) + (-e ω).ofLp))) j =
          (fwlRes j (X ω) ⬝ᵥ (α₀ • (fun _ : Fin n => (1 : ℝ)) + (-e ω).ofLp)) /
            (fwlRes j (X ω) ⬝ᵥ fwlRes j (X ω)) := hfwl_neg
      have hval_neg : olsCoordFn α₀ β j (X ω, -e ω) = β j +
          (α₀ * ((fwlRes j (X ω) ⬝ᵥ fun _ => (1 : ℝ)) / (fwlRes j (X ω) ⬝ᵥ fwlRes j (X ω))) -
            (fwlRes j (X ω) ⬝ᵥ (e ω).ofLp) / (fwlRes j (X ω) ⬝ᵥ fwlRes j (X ω))) := by
        unfold olsCoordFn
        rw [hj_neg, Pi.add_apply, hfwl_neg_eq, hdot_neg]
        ring
      rw [← hols_pos_eq ω, hval_neg]
      linarith [hfwl_pos]
    have hint_err : Integrable
        (fun ω => |((fwlRes j (X ω) ⬝ᵥ (e ω).ofLp) / (fwlRes j (X ω) ⬝ᵥ fwlRes j (X ω)))| ^ r) P := by
      refine Integrable.mono' (hint_raw.add hint_neg) herr_meas.aestronglyMeasurable ?_
      filter_upwards [hdiff_ae] with ω hdiff
      rw [Real.norm_of_nonneg (by positivity)]
      set E_val : ℝ := (fwlRes j (X ω) ⬝ᵥ (e ω).ofLp) / (fwlRes j (X ω) ⬝ᵥ fwlRes j (X ω))
      have h2le : 2 * |E_val| ≤ |β_hat ω j| + |olsCoordFn α₀ β j (X ω, -e ω)| := by
        have h1 : |2 * E_val| ≤ |olsCoordFn α₀ β j (X ω, e ω)| + |olsCoordFn α₀ β j (X ω, -e ω)| := by
          rw [← hdiff]; exact abs_sub _ _
        rw [abs_mul, abs_of_pos two_pos, ← hols_pos_eq ω] at h1
        exact h1
      have hmax : |E_val| ≤ max |β_hat ω j| |olsCoordFn α₀ β j (X ω, -e ω)| := by
        rcases le_total |β_hat ω j| |olsCoordFn α₀ β j (X ω, -e ω)| with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h]; linarith
      calc
        |E_val| ^ r ≤ (max |β_hat ω j| |olsCoordFn α₀ β j (X ω, -e ω)|) ^ r :=
          Real.rpow_le_rpow (abs_nonneg _) hmax hr0.le
        _ ≤ |β_hat ω j| ^ r + |olsCoordFn α₀ β j (X ω, -e ω)| ^ r := by
          rcases le_total |β_hat ω j| |olsCoordFn α₀ β j (X ω, -e ω)| with h | h
          · rw [max_eq_right h]; linarith [Real.rpow_nonneg (abs_nonneg (β_hat ω j)) r]
          · rw [max_eq_left h]; linarith [Real.rpow_nonneg (abs_nonneg (olsCoordFn α₀ β j (X ω, -e ω))) r]
    have he_lt_top : (∫⁻ ω, ENNReal.ofReal
        (|((fwlRes j (X ω) ⬝ᵥ (e ω).ofLp) / (fwlRes j (X ω) ⬝ᵥ fwlRes j (X ω)))| ^ r) ∂P) < ⊤ := by
      have hfin := hint_err.hasFiniteIntegral
      rw [HasFiniteIntegral] at hfin
      refine (lintegral_congr fun ω => ?_).trans_lt hfin
      exact (Real.enorm_eq_ofReal (by positivity)).symm
    rw [he_lintegral_eq] at he_lt_top
    by_contra hnot_lt
    have hr_ge : (ν : ℝ) ≤ r := not_lt.mp hnot_lt
    rw [h_u_lintegral.2 hr_ge, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_Z_pos).ne'] at he_lt_top
    exact lt_irrefl ⊤ he_lt_top

/-- ECON Theorem 5.5.
Kinal (1980) unconditional OLS moment existence theorem in the joint normal regression model:
for `1 ≤ k`, `k ≤ n`, and real moment order `0 ≤ r`, suppose the `n` sample rows are mutually
independent and identically distributed, with either:
1. (no-intercept joint normal design) `(Y_i, X_i) ~ N((μ_Y, μ_X), [[S_YY, S_YX], [S_XY, S_XX]])`
   with `S_XX.PosDef` and conditional variance `σ² = (S_YY - S_YX S_XX⁻¹ S_XY)_{00} > 0`, or
2. (with-intercept joint normal design, `2 ≤ k`) `X_{i,0} = 1` and `(Y_i, X_{2,i})` jointly normal
   with `S_22.PosDef` and conditional variance `σ² = (S_YY - S_Y2 S_22⁻¹ S_2Y)_{00} > 0`.
Then `Integrable (fun ω => ‖β̂_ols ω‖ ^ r) P ↔ r < n - k + 1`. -/
theorem theorem_5_5 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {r : ℝ} (hr0 : 0 ≤ r)
    {X : Ω → Matrix (Fin n) (Fin k) ℝ} (hX_meas : Measurable X)
    {Y : Ω → Fin n → ℝ} (hY_meas : Measurable Y)
    (hDesign :
      (∃ (μY : ℝ) (μX : EuclideanSpace ℝ (Fin k))
         (S_YY : Matrix (Fin 1) (Fin 1) ℝ) (S_YX : Matrix (Fin 1) (Fin k) ℝ)
         (S_XY : Matrix (Fin k) (Fin 1) ℝ) (S_XX : Matrix (Fin k) (Fin k) ℝ),
        (Matrix.fromBlocks S_YY S_YX S_XY S_XX).PosSemidef ∧
        S_XX.PosDef ∧
        0 < (S_YY - S_YX * S_XX⁻¹ * S_XY) 0 0 ∧
        iIndepFun (fun (i : Fin n) ω => Hansen_PSE.Ch05.blockVec
          (WithLp.toLp 2 fun _ : Fin 1 => Y ω i)
          (WithLp.toLp 2 (X ω i))) P ∧
        ∀ i : Fin n, HasLaw (fun ω => Hansen_PSE.Ch05.blockVec
          (WithLp.toLp 2 fun _ : Fin 1 => Y ω i)
          (WithLp.toLp 2 (X ω i)))
          (multivariateGaussian
            (Hansen_PSE.Ch05.blockVec (WithLp.toLp 2 fun _ : Fin 1 => μY) μX)
            (Matrix.fromBlocks S_YY S_YX S_XY S_XX)) P) ∨
      (∃ (_hk2 : 2 ≤ k) (μY : ℝ) (μ2 : EuclideanSpace ℝ (Fin (k - 1)))
         (S_YY : Matrix (Fin 1) (Fin 1) ℝ) (S_Y2 : Matrix (Fin 1) (Fin (k - 1)) ℝ)
         (S_2Y : Matrix (Fin (k - 1)) (Fin 1) ℝ) (S_22 : Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ),
        (Matrix.fromBlocks S_YY S_Y2 S_2Y S_22).PosSemidef ∧
        S_22.PosDef ∧
        0 < (S_YY - S_Y2 * S_22⁻¹ * S_2Y) 0 0 ∧
        (∀ ω (i : Fin n), X ω i ⟨0, by omega⟩ = 1) ∧
        iIndepFun (fun (i : Fin n) ω => Hansen_PSE.Ch05.blockVec
          (WithLp.toLp 2 fun _ : Fin 1 => Y ω i)
          (WithLp.toLp 2 fun m : Fin (k - 1) => X ω i ⟨m.1 + 1, by omega⟩)) P ∧
        ∀ i : Fin n, HasLaw (fun ω => Hansen_PSE.Ch05.blockVec
          (WithLp.toLp 2 fun _ : Fin 1 => Y ω i)
          (WithLp.toLp 2 fun m : Fin (k - 1) => X ω i ⟨m.1 + 1, by omega⟩))
          (multivariateGaussian
            (Hansen_PSE.Ch05.blockVec (WithLp.toLp 2 fun _ : Fin 1 => μY) μ2)
            (Matrix.fromBlocks S_YY S_Y2 S_2Y S_22)) P)) :
    let β_hat : Ω → EuclideanSpace ℝ (Fin k) :=
      fun ω => WithLp.toLp 2 (((X ω)ᵀ * X ω)⁻¹ *ᵥ ((X ω)ᵀ *ᵥ Y ω))
    Integrable (fun ω => ‖β_hat ω‖ ^ r) P ↔ r < (n : ℝ) - (k : ℝ) + 1 := by
  intro β_hat
  -- Handle r = 0 immediately
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · simp only [Real.rpow_zero, integrable_const, true_iff]
    have hle : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn
    linarith
  have hβ_coord_meas : ∀ j : Fin k, Measurable (fun ω => β_hat ω j) := by
    intro j
    dsimp [β_hat]
    have hXtX_inv : Measurable (fun ω => ((X ω)ᵀ * X ω)⁻¹) :=
      measurable_nonsing_inv.comp (measurable_gram.comp hX_meas)
    have hXtY : Measurable (fun ω => (X ω)ᵀ *ᵥ Y ω) := by
      refine measurable_pi_iff.mpr fun q => ?_
      simp only [mulVec, dotProduct, transpose_apply]
      exact Finset.measurable_sum Finset.univ fun i _ =>
        (((measurable_pi_apply q).comp ((measurable_pi_apply i).comp hX_meas))).mul
          ((measurable_pi_apply i).comp hY_meas)
    simp only [mulVec, dotProduct]
    exact Finset.measurable_sum Finset.univ fun q _ =>
      (((measurable_pi_apply q).comp ((measurable_pi_apply j).comp hXtX_inv))).mul
        ((measurable_pi_apply q).comp hXtY)
  have hβ_meas : Measurable β_hat :=
    (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr hβ_coord_meas)
  have hnorm_iff_coords :
      Integrable (fun ω => ‖β_hat ω‖ ^ r) P ↔
        ∀ j : Fin k, Integrable (fun ω => |β_hat ω j| ^ r) P := by
    constructor
    · intro hnorm j
      refine Integrable.mono' hnorm (((hβ_coord_meas j).abs).pow_const r).aestronglyMeasurable
        (ae_of_all _ fun ω => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      have hle_j : |β_hat ω j| ≤ ‖β_hat ω‖ := by
        have hsq : |β_hat ω j| ^ 2 ≤ ‖β_hat ω‖ ^ 2 := by
          rw [sq_abs, EuclideanSpace.real_norm_sq_eq]
          exact Finset.single_le_sum (fun q _ => sq_nonneg (β_hat ω q)) (Finset.mem_univ j)
        have hrt := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (abs_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hrt
      exact Real.rpow_le_rpow (abs_nonneg _) hle_j hr_pos.le
    · intro hcoords
      -- ‖v‖ ≤ ∑ j, |v j| on EuclideanSpace ℝ (Fin k), and finite sum of L^r is in L^r
      have hsum_rpow_int : ∀ s : Finset (Fin k),
          Integrable (fun ω => (∑ j ∈ s, |β_hat ω j|) ^ r) P := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [Real.zero_rpow hr_pos.ne']
        | @insert a s ha ih =>
          have hm : Measurable (fun ω => (∑ j ∈ insert a s, |β_hat ω j|) ^ r) :=
            (Finset.measurable_sum _ fun j _ => (hβ_coord_meas j).abs).pow_const r
          refine Integrable.mono' (((hcoords a).add ih).const_mul ((2 : ℝ) ^ r))
            hm.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
          rw [Real.norm_of_nonneg (by positivity), Finset.sum_insert ha]
          exact add_rpow_le_two_rpow_mul (abs_nonneg _)
            (Finset.sum_nonneg fun _ _ => abs_nonneg _) hr_pos.le
      refine Integrable.mono' (hsum_rpow_int Finset.univ)
        ((continuous_norm.measurable.comp hβ_meas).pow_const r).aestronglyMeasurable
        (ae_of_all _ fun ω => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      have hle_sum : ‖β_hat ω‖ ≤ ∑ j : Fin k, |β_hat ω j| := by
        have hsq : ‖β_hat ω‖ ^ 2 ≤ (∑ j : Fin k, |β_hat ω j|) ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          have h1 : ∑ j : Fin k, (β_hat ω j) ^ 2 = ∑ j : Fin k, |β_hat ω j| ^ 2 :=
            Finset.sum_congr rfl fun j _ => (sq_abs _).symm
          rw [h1]
          exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _
        have hrt := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (norm_nonneg _),
          Real.sqrt_sq (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at hrt
      exact Real.rpow_le_rpow (norm_nonneg _) hle_sum hr_pos.le
  rw [hnorm_iff_coords]
  rcases hDesign with
    ⟨μY, μX, S_YY, S_YX, S_XY, S_XX, hS_psd, hS_XX, hs_pos, h_iindep, h_law⟩ |
    ⟨hk2, μY, μ2, S_YY, S_Y2, S_2Y, S_22, hS_psd, hS_22, hs_pos, h_ones, h_iindep, h_law⟩
  · -- Branch 1: No-intercept joint normal design
    let W_row : Fin n → Ω → EuclideanSpace ℝ (Fin k) := fun i ω => WithLp.toLp 2 (X ω i)
    have hW_meas : ∀ i, Measurable (W_row i) :=
      fun i => (PiLp.continuous_toLp 2 _).measurable.comp ((measurable_pi_apply i).comp hX_meas)
    let projX_clm : EuclideanSpace ℝ (Fin 1 ⊕ Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin k))).comp
        (Hansen_PSE.Ch05.blockVecCLE (Fin 1) (Fin k)).symm.toContinuousLinearMap
    have hW_iindep : iIndepFun W_row P :=
      h_iindep.comp (fun _ => projX_clm) (fun _ => projX_clm.continuous.measurable)
    have hW_law : ∀ i, HasLaw (W_row i) (multivariateGaussian μX S_XX) P := by
      intro i
      have hmap := multivariateGaussian_map_snd_blockVec
        (WithLp.toLp 2 fun _ : Fin 1 => μY) μX hS_psd hS_XX.posSemidef
      refine ⟨(hW_meas i).aemeasurable, ?_⟩
      have hcomp : W_row i = projX_clm ∘ fun ω => Hansen_PSE.Ch05.blockVec
          (WithLp.toLp 2 fun _ : Fin 1 => Y ω i) (W_row i ω) := by
        ext ω q
        simp [projX_clm, Hansen_PSE.Ch05.blockVecCLE, Hansen_PSE.Ch05.blockVec]
      rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable
        projX_clm.continuous.measurable.aemeasurable (h_law i).aemeasurable,
        (h_law i).map_eq, hmap]
    have hX_rank : ∀ᵐ ω ∂P, (X ω).rank = k := by
      let A₀ : Matrix (Fin n) (Fin 0) ℝ := 0
      have hA₀_rank : A₀.rank = 0 := by
        rw [rank_eq_iff_posDef_and_isUnit]
        have hpd0 : (A₀ᵀ * A₀).PosDef :=
          Matrix.posDef_iff_dotProduct_mulVec.mpr
            ⟨by ext a b; exact Fin.elim0 a, fun v hv => False.elim (hv (funext fun a => Fin.elim0 a))⟩
        exact ⟨hpd0, isUnit_iff_ne_zero.mpr hpd0.det_pos.ne'⟩
      have hrk0 := ae_rank_append_gaussian_cols (m₀ := 0) (d := k) (by omega)
        A₀ hA₀_rank hS_XX hW_meas hW_iindep hW_law
      filter_upwards [hrk0] with ω hrk
      have heq_X : (Matrix.of fun i (q : Fin (0 + k)) =>
          if h : q.1 < 0 then A₀ i ⟨q.1, h⟩
          else W_row i ω ⟨q.1 - 0, by omega⟩) =
          (X ω).submatrix (Equiv.refl _) (Fin.castOrderIso (by omega)).toEquiv := by
        ext i q
        have hnot : ¬ (q.1 < 0) := by omega
        simp only [of_apply, dite_eq_right hnot, Nat.sub_zero, W_row,
          submatrix_apply, Equiv.refl_apply]
        rfl
      rw [heq_X, Matrix.rank_submatrix] at hrk
      omega
    set β_vec : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (S_XX⁻¹ *ᵥ fun j => S_XY j 0)
    set α₀ : ℝ := μY - ⟪μX, β_vec⟫
    set σ : ℝ := Real.sqrt ((S_YY - S_YX * S_XX⁻¹ * S_XY) 0 0)
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hs_pos
    let e_row : Fin n → Ω → ℝ := fun i ω => Y ω i - α₀ - ⟪W_row i ω, β_vec⟫
    have hres_i := fun i : Fin n =>
      result_5_4_joint_normality_implies_normal hS_psd hS_XX (h_law i)
    have he_law_i : ∀ i, HasLaw (e_row i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P := by
      intro i
      have hsq : (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) =
          ((S_YY - S_YX * S_XX⁻¹ * S_XY) 0 0).toNNReal := by
        have hsub_00 : (S_YY - S_YX * S_XX⁻¹ * S_XY) 0 0 =
            S_YY 0 0 - (S_YX * S_XX⁻¹ * S_XY) 0 0 := rfl
        simp only [σ, hsub_00] at hs_pos ⊢
        ext; simp [Real.sq_sqrt hs_pos.le, max_eq_left hs_pos.le]
      rw [hsq]; exact (hres_i i).2.2
    have he_ind_i : ∀ i, IndepFun (e_row i) (W_row i) P := fun i => (hres_i i).2.1
    have hpair_gauss : ∀ i : Fin n, HasGaussianLaw (fun ω => (e_row i ω, W_row i ω)) P :=
      fun i => IndepFun.hasGaussianLaw
        ⟨(he_law_i i).aemeasurable, by rw [(he_law_i i).map_eq]; exact isGaussian_gaussianReal _ _⟩
        (hW_law i).hasGaussianLaw (he_ind_i i)
    have hpair_iindep : iIndepFun (fun i ω => (e_row i ω, W_row i ω)) P := by
      let f_pair : EuclideanSpace ℝ (Fin 1 ⊕ Fin k) → ℝ × EuclideanSpace ℝ (Fin k) :=
        fun z => (z (Sum.inl 0) - α₀ - ⟪projX_clm z, β_vec⟫, projX_clm z)
      have hf_cont : Continuous f_pair := by
        dsimp [f_pair]
        refine Continuous.prodMk ?_ projX_clm.continuous
        exact (((EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl 0)).continuous.sub continuous_const).sub
          (Continuous.inner projX_clm.continuous continuous_const))
      exact h_iindep.comp (fun _ => f_pair) (fun _ => hf_cont.measurable)
    obtain ⟨he_ind_X, he_vec_law⟩ :=
      indepFun_and_hasLaw_stacked_gaussian hσ_pos.le hpair_gauss hpair_iindep he_ind_i he_law_i
    let e_vec : Ω → EuclideanSpace ℝ (Fin n) := fun ω => WithLp.toLp 2 (fun i => e_row i ω)
    have he_meas : Measurable e_vec := by
      refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i => ?_)
      dsimp [e_row]
      exact (((measurable_pi_apply i).comp hY_meas).sub measurable_const).sub
        ((Continuous.inner continuous_id continuous_const).measurable.comp (hW_meas i))
    have hY_decomp : ∀ ω, Y ω = α₀ • (fun _ : Fin n => (1 : ℝ)) + X ω *ᵥ β_vec.ofLp + (e_vec ω).ofLp := by
      intro ω; ext i
      change Y ω i = α₀ * 1 + (X ω *ᵥ β_vec.ofLp) i + e_row i ω
      dsimp [e_row, W_row]
      simp only [mul_one, mulVec, dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      have hc : ∑ j : Fin k, X ω i j * β_vec.ofLp j = ∑ j : Fin k, β_vec.ofLp j * X ω i j :=
        Finset.sum_congr rfl fun j _ => mul_comm _ _
      linarith
    have hcoord_all : ∀ j : Fin k,
        (r < (n : ℝ) - (k : ℝ) + 1 → Integrable (fun ω => |β_hat ω j| ^ r) P) ∧
          (Integrable (fun ω => |β_hat ω j| ^ r) P → r < (n : ℝ) - (k : ℝ) + 1) := by
      intro j
      obtain ⟨m_j, v_j, τ_j, hτ_j, hm_cont, hxj_eq, hv_ind, hv_law⟩ :=
        gaussian_column_conditional_decomposition hS_XX hW_iindep hW_law j
      have hentry_X : ∀ (i : Fin n) (q : Fin k), Measurable (fun ω => X ω i q) :=
        fun i q => (measurable_pi_apply q).comp ((measurable_pi_apply i).comp hX_meas)
      have hv_meas : Measurable v_j := by
        have hrem_meas : Measurable (fun ω => Matrix.of fun i (m : Fin (k - 1)) =>
            X ω i (skipIdx j m)) :=
          measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun m =>
            hentry_X i (skipIdx j m)
        have hv_eq : v_j = fun ω => WithLp.toLp 2 (fun i =>
            X ω i j - m_j (Matrix.of fun r' (m : Fin (k - 1)) =>
              X ω r' (skipIdx j m)) i) := by
          ext ω i
          have h := hxj_eq ω i
          change (v_j ω).ofLp i = X ω i j - m_j (fun r' m => X ω r' (skipIdx j m)) i
          change X ω i j = m_j (fun r' m => X ω r' (skipIdx j m)) i + (v_j ω).ofLp i at h
          linarith
        rw [hv_eq]
        refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i => ?_)
        exact (hentry_X i j).sub ((measurable_pi_apply i).comp (hm_cont.measurable.comp hrem_meas))
      have hres_j := integrable_ols_slope_coord_iff hk hkn j hr_pos hX_meas hX_rank
        α₀ β_vec.ofLp hσ_pos he_meas he_ind_X he_vec_law hY_meas hY_decomp
        hm_cont.measurable hv_meas hτ_j hxj_eq hv_ind hv_law
      exact ⟨fun h => (hres_j.1 h).2, hres_j.2⟩
    exact ⟨fun hall => (hcoord_all ⟨0, hk⟩).2 (hall ⟨0, hk⟩),
      fun hr_lt j => (hcoord_all j).1 hr_lt⟩
  · -- Branch 2: With-intercept joint normal design (k ≥ 2, column 0 = 1)
    have hn_pos : 0 < n := lt_of_lt_of_le (by omega) hkn
    have hentry_X : ∀ (i : Fin n) (q : Fin k), Measurable (fun ω => X ω i q) :=
      fun i q => (measurable_pi_apply q).comp ((measurable_pi_apply i).comp hX_meas)
    let W2_row : Fin n → Ω → EuclideanSpace ℝ (Fin (k - 1)) :=
      fun i ω => WithLp.toLp 2 fun m : Fin (k - 1) => X ω i ⟨m.1 + 1, by omega⟩
    have hW2_meas : ∀ i, Measurable (W2_row i) :=
      fun i => (PiLp.continuous_toLp 2 _).measurable.comp
        (measurable_pi_iff.mpr fun m => hentry_X i ⟨m.1 + 1, by omega⟩)
    let proj2_clm : EuclideanSpace ℝ (Fin 1 ⊕ Fin (k - 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k - 1)) :=
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin (k - 1)))).comp
        (Hansen_PSE.Ch05.blockVecCLE (Fin 1) (Fin (k - 1))).symm.toContinuousLinearMap
    have hW2_iindep : iIndepFun W2_row P :=
      h_iindep.comp (fun _ => proj2_clm) (fun _ => proj2_clm.continuous.measurable)
    have hW2_law : ∀ i, HasLaw (W2_row i) (multivariateGaussian μ2 S_22) P := by
      intro i
      have hmap := multivariateGaussian_map_snd_blockVec
        (WithLp.toLp 2 fun _ : Fin 1 => μY) μ2 hS_psd hS_22.posSemidef
      refine ⟨(hW2_meas i).aemeasurable, ?_⟩
      have hcomp : W2_row i = proj2_clm ∘ fun ω => Hansen_PSE.Ch05.blockVec
          (WithLp.toLp 2 fun _ : Fin 1 => Y ω i) (W2_row i ω) := by
        ext ω q
        simp [proj2_clm, Hansen_PSE.Ch05.blockVecCLE, Hansen_PSE.Ch05.blockVec]
      rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable
        proj2_clm.continuous.measurable.aemeasurable (h_law i).aemeasurable,
        (h_law i).map_eq, hmap]
    have hX_rank : ∀ᵐ ω ∂P, (X ω).rank = k := by
      let A₁ : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun _ _ => 1
      have hA₁_rank : A₁.rank = 1 := by
        rw [rank_eq_iff_posDef_and_isUnit]
        have hgram1 : A₁ᵀ * A₁ = Matrix.of fun _ _ : Fin 1 => (n : ℝ) := by
          ext a b; simp [A₁, Matrix.mul_apply]
        have hdet1 : IsUnit (A₁ᵀ * A₁).det := by
          rw [hgram1, Matrix.det_fin_one, of_apply]
          exact isUnit_iff_ne_zero.mpr (Nat.cast_pos.mpr hn_pos).ne'
        have hpd1 : (A₁ᵀ * A₁).PosDef := by
          rw [hgram1, Matrix.posDef_iff_dotProduct_mulVec]
          refine ⟨by ext a b; rfl, fun c hc => ?_⟩
          have hc0 : c 0 ≠ 0 := fun h0 => hc (funext fun u => Subsingleton.elim u 0 ▸ h0)
          have hpos_val : 0 < c 0 * ((n : ℝ) * c 0) :=
            mul_pos_iff.mpr (Or.casesOn (lt_or_gt_of_ne hc0)
              (fun hn => Or.inr ⟨hn, mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hn_pos) hn⟩)
              (fun hp => Or.inl ⟨hp, mul_pos (Nat.cast_pos.mpr hn_pos) hp⟩))
          simpa [star_trivial, dotProduct, mulVec, of_apply, Fintype.univ_ofSubsingleton]
            using hpos_val
        exact ⟨hpd1, hdet1⟩
      have hrk1 := ae_rank_append_gaussian_cols (m₀ := 1) (d := k - 1) (by omega)
        A₁ hA₁_rank hS_22 hW2_meas hW2_iindep hW2_law
      filter_upwards [hrk1] with ω hrk
      have heq_X : (Matrix.of fun i (q : Fin (1 + (k - 1))) =>
          if h : q.1 < 1 then A₁ i ⟨q.1, h⟩
          else W2_row i ω ⟨q.1 - 1, by omega⟩) =
          (X ω).submatrix (Equiv.refl _) (Fin.castOrderIso (by omega)).toEquiv := by
        ext i q
        by_cases h0 : q.1 < 1
        · have hq0 : ((Fin.castOrderIso (by omega)).toEquiv q : Fin k) = ⟨0, by omega⟩ := by
            apply Fin.ext
            show q.1 = 0
            omega
          simp only [of_apply, dite_eq_left h0, A₁, submatrix_apply, Equiv.refl_apply,
            hq0, h_ones ω i]
        · simp only [of_apply, dite_eq_right h0, W2_row, submatrix_apply, Equiv.refl_apply]
          congr 2
          omega
      rw [heq_X, Matrix.rank_submatrix] at hrk
      omega
    set β2_vec : EuclideanSpace ℝ (Fin (k - 1)) := WithLp.toLp 2 (S_22⁻¹ *ᵥ fun m => S_2Y m 0)
    set β0_val : ℝ := μY - ⟪μ2, β2_vec⟫
    let β_full : Fin k → ℝ := fun q =>
      if h : q.1 = 0 then β0_val else β2_vec ⟨q.1 - 1, by omega⟩
    set σ : ℝ := Real.sqrt ((S_YY - S_Y2 * S_22⁻¹ * S_2Y) 0 0)
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hs_pos
    let e_row : Fin n → Ω → ℝ := fun i ω => Y ω i - β0_val - ⟪W2_row i ω, β2_vec⟫
    have hres_i := fun i : Fin n =>
      result_5_4_joint_normality_implies_normal hS_psd hS_22 (h_law i)
    have he_law_i : ∀ i, HasLaw (e_row i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P := by
      intro i
      have hsq : (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) =
          ((S_YY - S_Y2 * S_22⁻¹ * S_2Y) 0 0).toNNReal := by
        have hsub_00 : (S_YY - S_Y2 * S_22⁻¹ * S_2Y) 0 0 =
            S_YY 0 0 - (S_Y2 * S_22⁻¹ * S_2Y) 0 0 := rfl
        simp only [σ, hsub_00] at hs_pos ⊢
        ext; simp [Real.sq_sqrt hs_pos.le, max_eq_left hs_pos.le]
      rw [hsq]; exact (hres_i i).2.2
    have he_ind_i : ∀ i, IndepFun (e_row i) (W2_row i) P := fun i => (hres_i i).2.1
    have hpair_gauss : ∀ i : Fin n, HasGaussianLaw (fun ω => (e_row i ω, W2_row i ω)) P :=
      fun i => IndepFun.hasGaussianLaw
        ⟨(he_law_i i).aemeasurable, by rw [(he_law_i i).map_eq]; exact isGaussian_gaussianReal _ _⟩
        (hW2_law i).hasGaussianLaw (he_ind_i i)
    have hpair_iindep : iIndepFun (fun i ω => (e_row i ω, W2_row i ω)) P := by
      let f_pair : EuclideanSpace ℝ (Fin 1 ⊕ Fin (k - 1)) → ℝ × EuclideanSpace ℝ (Fin (k - 1)) :=
        fun z => (z (Sum.inl 0) - β0_val - ⟪proj2_clm z, β2_vec⟫, proj2_clm z)
      have hf_cont : Continuous f_pair := by
        dsimp [f_pair]
        refine Continuous.prodMk ?_ proj2_clm.continuous
        exact (((EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl 0)).continuous.sub continuous_const).sub
          (Continuous.inner proj2_clm.continuous continuous_const))
      exact h_iindep.comp (fun _ => f_pair) (fun _ => hf_cont.measurable)
    obtain ⟨he_ind_X2, he_vec_law⟩ :=
      indepFun_and_hasLaw_stacked_gaussian hσ_pos.le hpair_gauss hpair_iindep he_ind_i he_law_i
    let e_vec : Ω → EuclideanSpace ℝ (Fin n) := fun ω => WithLp.toLp 2 (fun i => e_row i ω)
    have he_meas : Measurable e_vec := by
      refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i => ?_)
      dsimp [e_row]
      exact (((measurable_pi_apply i).comp hY_meas).sub measurable_const).sub
        ((Continuous.inner continuous_id continuous_const).measurable.comp (hW2_meas i))
    let buildX : Matrix (Fin n) (Fin (k - 1)) ℝ → Matrix (Fin n) (Fin k) ℝ :=
      fun M2 => Matrix.of fun i q =>
        if h : q.1 = 0 then 1 else M2 i ⟨q.1 - 1, by omega⟩
    have hbuildX_meas : Measurable buildX := by
      have hentry_M2 : ∀ (i : Fin n) (m : Fin (k - 1)),
          Measurable (fun M2 : Matrix (Fin n) (Fin (k - 1)) ℝ => M2 i m) :=
        fun i m => (measurable_pi_apply m).comp (measurable_pi_apply i)
      refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun q => ?_
      by_cases hq : q.1 = 0
      · simp only [buildX, of_apply, dite_eq_left hq]
        exact measurable_const
      · simp only [buildX, of_apply, dite_eq_right hq]
        exact hentry_M2 i ⟨q.1 - 1, by omega⟩
    have hbuildX_eq : buildX ∘ (fun ω i m => W2_row i ω m) = X := by
      ext ω i q
      change buildX (fun i m => W2_row i ω m) i q = X ω i q
      by_cases hq : q.1 = 0
      · have hq0 : q = ⟨0, hk⟩ := Fin.ext hq
        rw [hq0]
        simp [buildX, h_ones ω i]
      · simp only [buildX, of_apply, dite_eq_right hq, W2_row]
        congr 2
        omega
    have he_ind_X : IndepFun e_vec X P := by
      rw [← hbuildX_eq]
      exact he_ind_X2.comp measurable_id hbuildX_meas
    have hY_decomp : ∀ ω, Y ω = (0 : ℝ) • (fun _ : Fin n => (1 : ℝ)) +
        X ω *ᵥ β_full + (e_vec ω).ofLp := by
      intro ω; ext i
      simp only [zero_smul, zero_add, Pi.add_apply, mulVec, dotProduct, e_vec, e_row]
      have hsplit_sum : ∑ q : Fin k, X ω i q * β_full q =
          β0_val + ⟪W2_row i ω, β2_vec⟫ := by
        let e_fin : Fin 1 ⊕ Fin (k - 1) ≃ Fin k :=
          (finSumFinEquiv).trans (Fin.castOrderIso (by omega)).toEquiv
        rw [← Equiv.sum_comp e_fin (fun q => X ω i q * β_full q), Fintype.sum_sum_type]
        congr 1
        · have he0 : e_fin (Sum.inl 0) = ⟨0, by omega⟩ := by ext; simp [e_fin]
          simp [he0, h_ones ω i, β_full]
        · simp only [PiLp.inner_apply, W2_row, RCLike.inner_apply, conj_trivial]
          refine Finset.sum_congr rfl fun m _ => ?_
          have he_m : e_fin (Sum.inr m) = ⟨m.1 + 1, by omega⟩ := by
            ext; simp [e_fin]; omega
          rw [he_m]
          have hne0 : ¬ (m.1 + 1 = 0) := by omega
          simp only [β_full, dite_eq_right hne0, Nat.add_sub_cancel, mul_comm]
      linarith [hsplit_sum]
    have hslope_each : ∀ m : Fin (k - 1),
        let j : Fin k := ⟨m.1 + 1, by omega⟩
        (r < (n : ℝ) - (k : ℝ) + 1 →
          Integrable (fun ω => |β_hat ω j - β_full j| ^ r) P ∧
            Integrable (fun ω => |β_hat ω j| ^ r) P) ∧
          (Integrable (fun ω => |β_hat ω j| ^ r) P → r < (n : ℝ) - (k : ℝ) + 1) := by
      intro m
      let j : Fin k := ⟨m.1 + 1, by omega⟩
      obtain ⟨m_fn, v_m, τ_m, hτ_m, hm_cont, hxm_eq, hv_ind_rem2, hv_law_m⟩ :=
        gaussian_column_conditional_decomposition hS_22 hW2_iindep hW2_law m
      let extractWrem : Matrix (Fin n) (Fin (k - 1)) ℝ → Matrix (Fin n) (Fin (k - 1 - 1)) ℝ :=
        fun A i r' => A i ⟨r'.1 + 1, by omega⟩
      have hex_cont : Continuous extractWrem :=
        continuous_pi fun i => continuous_pi fun r' =>
          (continuous_apply (⟨r'.1 + 1, by omega⟩ : Fin (k - 1))).comp (continuous_apply i)
      let m_j : Matrix (Fin n) (Fin (k - 1)) ℝ → (Fin n → ℝ) := m_fn ∘ extractWrem
      have hex_eq : ∀ ω, extractWrem
          (Matrix.of fun i (q : Fin (k - 1)) => X ω i (skipIdx j q)) =
          fun i (r' : Fin (k - 1 - 1)) =>
            W2_row i ω (skipIdx m r') := by
        intro ω; ext i r'
        simp only [extractWrem, of_apply, W2_row]
        congr 2
        ext
        dsimp [j, skipIdx]
        by_cases hr' : r'.1 < m.1
        · have h1 : r'.1 + 1 < m.1 + 1 := by omega
          rw [ite_eq_left h1, ite_eq_left hr']
        · have h1 : ¬ (r'.1 + 1 < m.1 + 1) := by omega
          rw [ite_eq_right h1, ite_eq_right hr']
      let buildXrem : Matrix (Fin n) (Fin (k - 1 - 1)) ℝ → Matrix (Fin n) (Fin (k - 1)) ℝ :=
        fun B => Matrix.of fun i q =>
          if h : q.1 = 0 then 1 else B i ⟨q.1 - 1, by omega⟩
      have hbuild_rem_meas : Measurable buildXrem := by
        have hentry_B : ∀ (i : Fin n) (r' : Fin (k - 1 - 1)),
            Measurable (fun B : Matrix (Fin n) (Fin (k - 1 - 1)) ℝ => B i r') :=
          fun i r' => (measurable_pi_apply r').comp (measurable_pi_apply i)
        refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun q => ?_
        by_cases hq : q.1 = 0
        · simp only [buildXrem, of_apply, dite_eq_left hq]
          exact measurable_const
        · simp only [buildXrem, of_apply, dite_eq_right hq]
          exact hentry_B i ⟨q.1 - 1, by omega⟩
      have hbuild_rem_eq : ∀ ω, buildXrem (fun i r' => W2_row i ω (skipIdx m r')) =
          Matrix.of fun i (q : Fin (k - 1)) => X ω i (skipIdx j q) := by
        intro ω; ext i q
        by_cases hq : q.1 = 0
        · have hsucc0 : skipIdx j q = ⟨0, by omega⟩ := by
            ext; dsimp [j, skipIdx]; rw [hq, ite_eq_left (by omega)]
          simp only [buildXrem, of_apply, dite_eq_left hq, hsucc0, h_ones ω i]
        · simp only [buildXrem, of_apply, dite_eq_right hq]
          have hq_eq : (⟨q.1 - 1 + 1, by omega⟩ : Fin (k - 1)) = q := by
            apply Fin.ext
            show q.1 - 1 + 1 = q.1
            omega
          have h := congrFun (congrFun (hex_eq ω) i) ⟨q.1 - 1, by omega⟩
          simp only [extractWrem, of_apply, hq_eq] at h
          exact h.symm
      have hv_ind_Xrem : IndepFun v_m
          (fun ω => Matrix.of fun i (q : Fin (k - 1)) => X ω i (skipIdx j q)) P := by
        have hfn : (fun ω => Matrix.of fun i (q : Fin (k - 1)) => X ω i (skipIdx j q)) =
            buildXrem ∘ (fun ω i r' => W2_row i ω (skipIdx m r')) :=
          funext fun ω => (hbuild_rem_eq ω).symm
        rw [hfn]
        exact hv_ind_rem2.comp measurable_id hbuild_rem_meas
      have hx_j_eq : ∀ ω i, X ω i j =
          m_j (Matrix.of fun r' (q : Fin (k - 1)) => X ω r' (skipIdx j q)) i + v_m ω i := by
        intro ω i
        dsimp [m_j]
        rw [hex_eq ω]
        exact hxm_eq ω i
      have hv_m_meas : Measurable v_m := by
        have hrem_meas : Measurable (fun ω => Matrix.of fun i (q : Fin (k - 1)) =>
            X ω i (skipIdx j q)) :=
          measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun q =>
            hentry_X i (skipIdx j q)
        have hv_eq : v_m = fun ω => WithLp.toLp 2 (fun i =>
            X ω i j - m_j (Matrix.of fun r' (q : Fin (k - 1)) =>
              X ω r' (skipIdx j q)) i) := by
          ext ω i
          have h := hx_j_eq ω i
          change (v_m ω).ofLp i = X ω i j - m_j (fun r' q => X ω r' (skipIdx j q)) i
          change X ω i j = m_j (fun r' q => X ω r' (skipIdx j q)) i + (v_m ω).ofLp i at h
          linarith
        rw [hv_eq]
        refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i => ?_)
        exact (hentry_X i j).sub
          ((measurable_pi_apply i).comp ((hm_cont.comp hex_cont).measurable.comp hrem_meas))
      exact integrable_ols_slope_coord_iff hk hkn j hr_pos hX_meas hX_rank
        0 β_full hσ_pos he_meas he_ind_X he_vec_law hY_meas hY_decomp
        (hm_cont.comp hex_cont).measurable hv_m_meas hτ_m hx_j_eq hv_ind_Xrem hv_law_m
    constructor
    · intro hall
      let m₀ : Fin (k - 1) := ⟨0, by omega⟩
      exact (hslope_each m₀).2 (hall ⟨m₀.1 + 1, by omega⟩)
    · intro hr_lt
      have hslopes_int : ∀ m : Fin (k - 1),
          Integrable (fun ω => |β_hat ω ⟨m.1 + 1, by omega⟩ -
            β_full ⟨m.1 + 1, by omega⟩| ^ r) P ∧
          Integrable (fun ω => |β_hat ω ⟨m.1 + 1, by omega⟩| ^ r) P :=
        fun m => (hslope_each m).1 hr_lt
      let j₀ : Fin k := ⟨0, hk⟩
      let M_1 : Matrix (Fin n) (Fin n) ℝ :=
        1 - (n : ℝ)⁻¹ • Matrix.of (fun _ _ : Fin n => (1 : ℝ))
      let X2_mat : Ω → Matrix (Fin n) (Fin (k - 1)) ℝ := fun ω i m => W2_row i ω m
      let X2_tilde : Ω → Matrix (Fin n) (Fin (k - 1)) ℝ := fun ω => M_1 * X2_mat ω
      let X_bar2 : Ω → Fin (k - 1) → ℝ :=
        fun ω m => (n : ℝ)⁻¹ * ∑ i : Fin n, X2_mat ω i m
      let e_bar : Ω → ℝ := fun ω => (n : ℝ)⁻¹ * ∑ i : Fin n, e_row i ω
      have hall_gauss : HasGaussianLaw (fun ω (i : Fin n) => (e_row i ω, W2_row i ω)) P :=
        ProbabilityTheory.iIndepFun.hasGaussianLaw hpair_gauss hpair_iindep
      have hXbar_indep : ∀ m : Fin (k - 1),
          IndepFun (fun ω => X_bar2 ω m) (fun ω => (X2_tilde ω, e_vec ω)) P ∧
            Integrable (fun ω => |X_bar2 ω m| ^ r) P := by
        intro m
        let L_bar : (Fin n → ℝ × EuclideanSpace ℝ (Fin (k - 1))) →L[ℝ] ℝ :=
          (n : ℝ)⁻¹ • ∑ i : Fin n,
            (EuclideanSpace.proj (𝕜 := ℝ) m).comp
              ((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin (k - 1)))).comp
                (ContinuousLinearMap.proj i))
        let L_rest : (Fin n → ℝ × EuclideanSpace ℝ (Fin (k - 1))) →L[ℝ]
            (((Fin n × Fin (k - 1)) ⊕ Fin n) → ℝ) :=
          ContinuousLinearMap.pi fun idx : (Fin n × Fin (k - 1)) ⊕ Fin n =>
            match idx with
            | Sum.inl p =>
              ∑ c : Fin n, M_1 p.1 c •
                ((EuclideanSpace.proj (𝕜 := ℝ) p.2).comp
                  ((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin (k - 1)))).comp
                    (ContinuousLinearMap.proj c)))
            | Sum.inr i =>
              (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin (k - 1)))).comp
                (ContinuousLinearMap.proj i)
        have hpair_bar_rest : HasGaussianLaw
            (fun ω => (fun _ : Unit => L_bar (fun i => (e_row i ω, W2_row i ω)),
                       L_rest (fun i => (e_row i ω, W2_row i ω)))) P := by
          let L_both := ContinuousLinearMap.prod
            (ContinuousLinearMap.pi fun _ : Unit => L_bar) L_rest
          exact hall_gauss.map_fun L_both
        have hcov_bar_rest : ∀ (_u : Unit) (idx : (Fin n × Fin (k - 1)) ⊕ Fin n),
            cov[fun ω => L_bar (fun i => (e_row i ω, W2_row i ω)),
                fun ω => L_rest (fun i => (e_row i ω, W2_row i ω)) idx; P] = 0 := by
          intro _ idx
          have hW_L2 : ∀ (i : Fin n) (q : Fin (k - 1)),
              MemLp (fun ω => W2_row i ω q) 2 P :=
            fun i q => (((hpair_gauss i).snd).memLp (p := 2) (by simp)).eval_piLp q
          have he_L2 : ∀ i : Fin n, MemLp (e_row i) 2 P :=
            fun i => ((hpair_gauss i).fst).memLp (p := 2) (by simp)
          have hbar_fn : (fun ω => L_bar (fun i => (e_row i ω, W2_row i ω))) =
              fun ω => (n : ℝ)⁻¹ * ∑ i : Fin n, W2_row i ω m := by
            ext ω; simp [L_bar]
          rw [hbar_fn]
          cases idx with
          | inl p =>
            have hrest_p : (fun ω => L_rest (fun i => (e_row i ω, W2_row i ω)) (Sum.inl p)) =
                fun ω => ∑ c : Fin n, M_1 p.1 c * W2_row c ω p.2 := by
              ext ω; simp [L_rest]
            rw [hrest_p, covariance_const_mul_left,
              covariance_fun_sum_fun_sum (fun i => hW_L2 i m)
                (fun c => (hW_L2 c p.2).const_mul (M_1 p.1 c))]
            have hcov_W : ∀ i c : Fin n,
                cov[fun ω => W2_row i ω m, fun ω => M_1 p.1 c * W2_row c ω p.2; P] =
                  if i = c then M_1 p.1 i * S_22 m p.2 else 0 := by
              intro i c
              rw [covariance_const_mul_right]
              by_cases hic : i = c
              · subst hic
                rw [ite_eq_left rfl]
                congr 1
                have hc_map := covariance_map
                  (EuclideanSpace.proj (𝕜 := ℝ) m).continuous.measurable.aestronglyMeasurable
                  (EuclideanSpace.proj (𝕜 := ℝ) p.2).continuous.measurable.aestronglyMeasurable
                  (hW2_law i).aemeasurable
                rw [(hW2_law i).map_eq] at hc_map
                exact hc_map.symm.trans (covariance_eval_multivariateGaussian hS_22.posSemidef m p.2)
              · rw [ite_eq_right hic]
                have hind_ic : IndepFun (fun ω => W2_row i ω m) (fun ω => W2_row c ω p.2) P :=
                  (hW2_iindep.indepFun hic).comp
                    (EuclideanSpace.proj (𝕜 := ℝ) m).continuous.measurable
                    (EuclideanSpace.proj (𝕜 := ℝ) p.2).continuous.measurable
                rw [hind_ic.covariance_eq_zero (hW_L2 i m) (hW_L2 c p.2), mul_zero]
            have hsum_zero : (∑ i : Fin n, ∑ c : Fin n,
                cov[fun ω => W2_row i ω m, fun ω => M_1 p.1 c * W2_row c ω p.2; P]) = 0 := by
              have hin : ∀ i : Fin n,
                  (∑ c : Fin n, cov[fun ω => W2_row i ω m,
                    fun ω => M_1 p.1 c * W2_row c ω p.2; P]) = M_1 p.1 i * S_22 m p.2 := by
                intro i
                rw [Finset.sum_eq_single i
                  (fun c _ hne => by rw [hcov_W i c, ite_eq_right hne.symm])
                  (fun hi => False.elim (hi (Finset.mem_univ i))),
                  hcov_W i i, ite_eq_left rfl]
              simp_rw [hin, ← Finset.sum_mul]
              have hM1_row : ∑ i : Fin n, M_1 p.1 i = 0 := by
                have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn_pos).ne'
                simp only [M_1, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
                  of_apply, smul_eq_mul, mul_one, Finset.sum_sub_distrib, Finset.sum_ite_eq,
                  Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  nsmul_eq_mul]
                field_simp [hn_ne]
                ring
              rw [hM1_row, zero_mul]
            rw [hsum_zero, mul_zero]
          | inr c =>
            have hrest_c : (fun ω => L_rest (fun i => (e_row i ω, W2_row i ω)) (Sum.inr c)) =
                e_row c := by
              ext ω; simp [L_rest]
            rw [hrest_c, covariance_const_mul_left]
            have hbar_L2 : MemLp (fun ω => ∑ i : Fin n, W2_row i ω m) 2 P :=
              memLp_finsetSum Finset.univ fun i _ => hW_L2 i m
            have hind_ec : IndepFun (fun ω => ∑ i : Fin n, W2_row i ω m) (e_row c) P := by
              have h1 : (fun ω => ∑ i : Fin n, W2_row i ω m) =
                  (fun M : Matrix (Fin n) (Fin (k - 1)) ℝ => ∑ i : Fin n, M i m) ∘ X2_mat := rfl
              have h2 : e_row c = (fun u : EuclideanSpace ℝ (Fin n) => u c) ∘ e_vec := rfl
              rw [h1, h2]
              exact he_ind_X2.symm.comp
                (Finset.measurable_sum Finset.univ fun i _ =>
                  (measurable_pi_apply m).comp (measurable_pi_apply i))
                (EuclideanSpace.proj (𝕜 := ℝ) c).continuous.measurable
            rw [hind_ec.covariance_eq_zero hbar_L2 (he_L2 c), mul_zero]
        have hind_raw := Hansen_PSE.Ch05.theorem_5_13 hpair_bar_rest hcov_bar_rest
        let unU : (Unit → ℝ) → ℝ := fun f => f ()
        let unRest : (((Fin n × Fin (k - 1)) ⊕ Fin n) → ℝ) →
            Matrix (Fin n) (Fin (k - 1)) ℝ × EuclideanSpace ℝ (Fin n) :=
          fun f => (fun i q => f (Sum.inl (i, q)), WithLp.toLp 2 fun i => f (Sum.inr i))
        have hunRest_meas : Measurable unRest := by
          refine Measurable.prodMk
            (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun q =>
              measurable_pi_apply (Sum.inl (i, q)))
            ((PiLp.continuous_toLp 2 _).measurable.comp
              (measurable_pi_iff.mpr fun i => measurable_pi_apply (Sum.inr i)))
        have hind_final : IndepFun (fun ω => X_bar2 ω m) (fun ω => (X2_tilde ω, e_vec ω)) P := by
          have hcomp := hind_raw.comp (measurable_pi_apply ()) hunRest_meas
          have hL : (unU ∘ fun ω (_ : Unit) => L_bar (fun i => (e_row i ω, W2_row i ω))) =
              fun ω => X_bar2 ω m := by
            ext ω; simp [unU, L_bar, X_bar2, X2_mat]
          have hR : (unRest ∘ fun ω => L_rest (fun i => (e_row i ω, W2_row i ω))) =
              fun ω => (X2_tilde ω, e_vec ω) := by
            funext ω
            apply Prod.ext
            · ext i q
              change L_rest (fun c => (e_row c ω, W2_row c ω)) (Sum.inl (i, q)) =
                (M_1 * X2_mat ω) i q
              rw [Matrix.mul_apply]
              simp [L_rest, X2_mat]
            · ext i
              simp [unRest, L_rest, e_vec]
          rwa [hL, hR] at hcomp
        have hbar_gauss : HasGaussianLaw (fun ω => X_bar2 ω m) P := by
          have hg := hall_gauss.map_fun L_bar
          have heq : (fun ω => L_bar (fun i => (e_row i ω, W2_row i ω))) =
              fun ω => X_bar2 ω m := by ext ω; simp [L_bar, X_bar2, X2_mat]
          rwa [heq] at hg
        have hmem_bar : MemLp (fun ω => X_bar2 ω m) (ENNReal.ofReal r) P :=
          hbar_gauss.memLp (p := ENNReal.ofReal r) ENNReal.ofReal_ne_top
        have hp_ne : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr_pos).ne'
        have hbar_int : Integrable (fun ω => |X_bar2 ω m| ^ r) P := by
          have hn := hmem_bar.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top
          refine Integrable.mono' hn
            (((Finset.measurable_sum Finset.univ fun i _ =>
              (EuclideanSpace.proj (𝕜 := ℝ) m).continuous.measurable.comp
                (hW2_meas i)).const_mul (n : ℝ)⁻¹).abs.pow_const r).aestronglyMeasurable
            (ae_of_all _ fun ω => ?_)
          rw [ENNReal.toReal_ofReal hr_pos.le]
          simp [Real.abs_rpow_of_nonneg (abs_nonneg _)]
        exact ⟨hind_final, hbar_int⟩
      let slope_err_tilde : Ω → Fin (k - 1) → ℝ :=
        fun ω => (((X2_tilde ω)ᵀ * X2_tilde ω)⁻¹ *ᵥ ((X2_tilde ω)ᵀ *ᵥ (e_vec ω).ofLp))
      have hslope_tilde_eq_ae : ∀ᵐ ω ∂P, ∀ m : Fin (k - 1),
          β_hat ω ⟨m.1 + 1, by omega⟩ - β_full ⟨m.1 + 1, by omega⟩ = slope_err_tilde ω m := by
        filter_upwards [hX_rank] with ω hrk m
        obtain ⟨_, hdet_X⟩ := (rank_eq_iff_posDef_and_isUnit (X ω)).mp hrk
        set δ : Fin k → ℝ := fun q => β_hat ω q - β_full q
        set δ₂ : Fin (k - 1) → ℝ := fun q => δ ⟨q.1 + 1, by omega⟩
        have hcanc_inv : ((X ω)ᵀ * X ω)⁻¹ * (X ω)ᵀ * X ω = 1 := by
          rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet_X]
        have hδ_eq : δ = ((X ω)ᵀ * X ω)⁻¹ *ᵥ ((X ω)ᵀ *ᵥ (e_vec ω).ofLp) := by
          ext q
          dsimp [δ, β_hat]
          rw [hY_decomp ω, zero_smul, zero_add, Matrix.mulVec_add, Matrix.mulVec_add,
            Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hcanc_inv, Matrix.one_mulVec,
            Pi.add_apply, add_sub_cancel_left]
        have hcanc_gram : ((X ω)ᵀ * X ω) * ((X ω)ᵀ * X ω)⁻¹ * (X ω)ᵀ = (X ω)ᵀ := by
          rw [Matrix.mul_nonsing_inv _ hdet_X, Matrix.one_mul]
        have hnorm_eq : (X ω)ᵀ *ᵥ ((e_vec ω).ofLp - X ω *ᵥ δ) = 0 := by
          rw [hδ_eq, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
            Matrix.mulVec_mulVec, hcanc_gram, sub_self]
        have hsplit_Xδ : ∀ i : Fin n, (X ω *ᵥ δ) i = δ j₀ + (X2_mat ω *ᵥ δ₂) i := by
          intro i
          let e_fin : Fin 1 ⊕ Fin (k - 1) ≃ Fin k :=
            (finSumFinEquiv).trans (Fin.castOrderIso (by omega)).toEquiv
          simp only [mulVec, dotProduct]
          rw [← Equiv.sum_comp e_fin (fun q => X ω i q * δ q), Fintype.sum_sum_type]
          congr 1
          · have he0 : e_fin (Sum.inl 0) = j₀ := by ext; simp [e_fin, j₀]
            rw [Fin.sum_univ_one, he0]
            change X ω i ⟨0, hk⟩ * δ j₀ = δ j₀
            rw [h_ones ω i, one_mul]
          · refine Finset.sum_congr rfl fun q _ => ?_
            have he_q : e_fin (Sum.inr q) = ⟨q.1 + 1, by omega⟩ := by
              ext; simp [e_fin]; omega
            rw [he_q]
        have hrow0 : ∑ i : Fin n, ((e_vec ω).ofLp i - (X ω *ᵥ δ) i) = 0 := by
          have h0 := congrFun hnorm_eq j₀
          simpa [mulVec, dotProduct, transpose_apply, j₀, h_ones ω] using h0
        have hδ0_val : δ j₀ = (n : ℝ)⁻¹ * ∑ i : Fin n, ((e_vec ω).ofLp i - (X2_mat ω *ᵥ δ₂) i) := by
          simp_rw [hsplit_Xδ] at hrow0
          have hexp : (∑ i : Fin n, ((e_vec ω).ofLp i - (δ j₀ + (X2_mat ω *ᵥ δ₂) i))) =
              (∑ i : Fin n, ((e_vec ω).ofLp i - (X2_mat ω *ᵥ δ₂) i)) - (n : ℝ) * δ j₀ := by
            have hpt_sub : ∀ i : Fin n,
                (e_vec ω).ofLp i - (δ j₀ + (X2_mat ω *ᵥ δ₂) i) =
                  ((e_vec ω).ofLp i - (X2_mat ω *ᵥ δ₂) i) - δ j₀ := fun _ => by ring
            simp_rw [hpt_sub, Finset.sum_sub_distrib, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [hexp] at hrow0
          have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn_pos).ne'
          field_simp [hn_ne]; linarith
        have hM1_v : ∀ (v : Fin n → ℝ) (i : Fin n),
            (M_1 *ᵥ v) i = v i - (n : ℝ)⁻¹ * ∑ r' : Fin n, v r' := by
          intro v i
          dsimp only [M_1]
          rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
          simp [mulVec, dotProduct]
        have hres_M1 : (e_vec ω).ofLp - X ω *ᵥ δ =
            M_1 *ᵥ ((e_vec ω).ofLp - X2_mat ω *ᵥ δ₂) := by
          ext i
          rw [hM1_v]
          simp only [Pi.sub_apply, hsplit_Xδ i, hδ0_val]
          ring
        have hM1_symm : M_1ᵀ = M_1 := by
          dsimp [M_1]; ext r₁ r₂; simp [Matrix.sub_apply, Matrix.one_apply, eq_comm]
        have hM1_idem : M_1 * M_1 = M_1 := by
          let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ => 1
          have hones_sq : J * J = (n : ℝ) • J := by
            ext r₁ r₂; simp [J, Matrix.mul_apply]
          have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn_pos).ne'
          change (1 - (n : ℝ)⁻¹ • J) * (1 - (n : ℝ)⁻¹ • J) = 1 - (n : ℝ)⁻¹ • J
          rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
            Matrix.smul_mul, Matrix.mul_smul, smul_smul, hones_sq, smul_smul]
          ext r₁ r₂
          simp only [J, Matrix.sub_apply, Matrix.smul_apply, of_apply, smul_eq_mul]
          field_simp [hn_ne]; ring
        have htilde_orth : (X2_tilde ω)ᵀ *ᵥ (e_vec ω).ofLp =
            ((X2_tilde ω)ᵀ * X2_tilde ω) *ᵥ δ₂ := by
          ext q
          have hq_row := congrFun hnorm_eq ⟨q.1 + 1, by omega⟩
          have hq_lhs : ((X ω)ᵀ *ᵥ ((e_vec ω).ofLp - X ω *ᵥ δ)) ⟨q.1 + 1, by omega⟩ =
              ((X2_mat ω)ᵀ *ᵥ ((e_vec ω).ofLp - X ω *ᵥ δ)) q := rfl
          rw [hq_lhs, hres_M1] at hq_row
          have hM1_swap : ((X2_mat ω)ᵀ *ᵥ (M_1 *ᵥ ((e_vec ω).ofLp - X2_mat ω *ᵥ δ₂))) q =
              ((X2_tilde ω)ᵀ *ᵥ ((e_vec ω).ofLp - X2_tilde ω *ᵥ δ₂)) q := by
            have h1 : (X2_tilde ω)ᵀ *ᵥ ((e_vec ω).ofLp - X2_tilde ω *ᵥ δ₂) =
                (X2_mat ω)ᵀ *ᵥ (M_1 *ᵥ ((e_vec ω).ofLp - X2_mat ω *ᵥ δ₂)) := by
              change (M_1 * X2_mat ω)ᵀ *ᵥ ((e_vec ω).ofLp - (M_1 * X2_mat ω) *ᵥ δ₂) =
                (X2_mat ω)ᵀ *ᵥ (M_1 *ᵥ ((e_vec ω).ofLp - X2_mat ω *ᵥ δ₂))
              rw [Matrix.transpose_mul, hM1_symm]
              calc
                ((X2_mat ω)ᵀ * M_1) *ᵥ ((e_vec ω).ofLp - (M_1 * X2_mat ω) *ᵥ δ₂)
                  = (X2_mat ω)ᵀ *ᵥ (M_1 *ᵥ ((e_vec ω).ofLp - M_1 *ᵥ (X2_mat ω *ᵥ δ₂))) := by
                      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
                _ = (X2_mat ω)ᵀ *ᵥ (M_1 *ᵥ (e_vec ω).ofLp - M_1 *ᵥ (M_1 *ᵥ (X2_mat ω *ᵥ δ₂))) := by
                      rw [Matrix.mulVec_sub]
                _ = (X2_mat ω)ᵀ *ᵥ (M_1 *ᵥ (e_vec ω).ofLp - M_1 *ᵥ (X2_mat ω *ᵥ δ₂)) := by
                      rw [Matrix.mulVec_mulVec (X2_mat ω *ᵥ δ₂) M_1 M_1, hM1_idem]
                _ = (X2_mat ω)ᵀ *ᵥ (M_1 *ᵥ ((e_vec ω).ofLp - X2_mat ω *ᵥ δ₂)) := by
                      rw [← Matrix.mulVec_sub]
            rw [h1]
          rw [hM1_swap, Matrix.mulVec_sub, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hq_row
          rw [← Matrix.mulVec_mulVec]
          exact hq_row
        have hdet_tilde : IsUnit ((X2_tilde ω)ᵀ * X2_tilde ω).det := by
          have hpd_t : ((X2_tilde ω)ᵀ * X2_tilde ω).PosDef := by
            rw [Matrix.posDef_iff_dotProduct_mulVec]
            refine ⟨?_, fun c hc => ?_⟩
            · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
                Matrix.transpose_mul, Matrix.transpose_transpose]
            · simp only [star_trivial]
              have hdot : c ⬝ᵥ (((X2_tilde ω)ᵀ * X2_tilde ω) *ᵥ c) =
                  ∑ i : Fin n, ((X2_tilde ω *ᵥ c) i) ^ 2 := by
                rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
                simp [dotProduct, sq]
              rw [hdot]
              have hne0 : X2_tilde ω *ᵥ c ≠ 0 := by
                intro h0
                set c0 : ℝ := -((n : ℝ)⁻¹ * ∑ i : Fin n, (X2_mat ω *ᵥ c) i)
                let c_full : Fin k → ℝ := fun q =>
                  if h : q.1 = 0 then c0 else c ⟨q.1 - 1, by omega⟩
                have hc_full_ne : c_full ≠ 0 := by
                  obtain ⟨q₀, hq₀⟩ := Function.ne_iff.mp hc
                  intro hf0
                  have hval := congrFun hf0 ⟨q₀.1 + 1, by omega⟩
                  have hne0_q : ¬ (q₀.1 + 1 = 0) := by omega
                  simp only [c_full, dite_eq_right hne0_q, Nat.add_sub_cancel, Pi.zero_apply] at hval
                  exact hq₀ hval
                have hXcf : X ω *ᵥ c_full = X2_tilde ω *ᵥ c := by
                  ext i
                  let e_fin : Fin 1 ⊕ Fin (k - 1) ≃ Fin k :=
                    (finSumFinEquiv).trans (Fin.castOrderIso (by omega)).toEquiv
                  have hsum_cf : (X ω *ᵥ c_full) i = c0 + (X2_mat ω *ᵥ c) i := by
                    simp only [mulVec, dotProduct]
                    rw [← Equiv.sum_comp e_fin (fun q => X ω i q * c_full q), Fintype.sum_sum_type]
                    congr 1
                    · have he0 : e_fin (Sum.inl 0) = ⟨0, by omega⟩ := by ext; simp [e_fin]
                      simp [he0, h_ones ω i, c_full]
                    · refine Finset.sum_congr rfl fun q _ => ?_
                      have he_q : e_fin (Sum.inr q) = ⟨q.1 + 1, by omega⟩ := by
                        ext; simp [e_fin]; omega
                      rw [he_q]
                      have hne : ¬ (q.1 + 1 = 0) := by omega
                      simp only [c_full, dite_eq_right hne, Nat.add_sub_cancel,
                        X2_mat, W2_row]
                  rw [hsum_cf]
                  change c0 + (X2_mat ω *ᵥ c) i = ((M_1 * X2_mat ω) *ᵥ c) i
                  rw [← Matrix.mulVec_mulVec, hM1_v]
                  dsimp [c0]; ring
                rw [← hXcf] at h0
                have h0g : ((X ω)ᵀ * X ω) *ᵥ c_full = 0 := by
                  rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
                have hcf0 : c_full = 0 := by
                  have := congrArg (((X ω)ᵀ * X ω)⁻¹ *ᵥ ·) h0g
                  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet_X,
                    Matrix.one_mulVec, Matrix.mulVec_zero] at this
                exact hc_full_ne hcf0
              obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne0
              exact Finset.sum_pos' (fun i _ => sq_nonneg _)
                ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
          exact isUnit_iff_ne_zero.mpr hpd_t.det_pos.ne'
        have hsol : δ₂ = slope_err_tilde ω := by
          dsimp [slope_err_tilde]
          rw [htilde_orth, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet_tilde,
            Matrix.one_mulVec]
        exact congrFun hsol m
      have hint0_eq_ae : ∀ᵐ ω ∂P,
          β_hat ω j₀ - β_full j₀ =
            e_bar ω - ∑ m : Fin (k - 1), X_bar2 ω m * slope_err_tilde ω m := by
        filter_upwards [hX_rank, hslope_tilde_eq_ae] with ω hrk hsl_eq
        obtain ⟨_, hdet_X⟩ := (rank_eq_iff_posDef_and_isUnit (X ω)).mp hrk
        set δ : Fin k → ℝ := fun q => β_hat ω q - β_full q
        have hcanc_inv : ((X ω)ᵀ * X ω)⁻¹ * (X ω)ᵀ * X ω = 1 := by
          rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet_X]
        have hδ_eq : δ = ((X ω)ᵀ * X ω)⁻¹ *ᵥ ((X ω)ᵀ *ᵥ (e_vec ω).ofLp) := by
          ext q; dsimp [δ, β_hat]
          rw [hY_decomp ω, zero_smul, zero_add, Matrix.mulVec_add, Matrix.mulVec_add,
            Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hcanc_inv, Matrix.one_mulVec,
            Pi.add_apply, add_sub_cancel_left]
        have hcanc_gram : ((X ω)ᵀ * X ω) * ((X ω)ᵀ * X ω)⁻¹ * (X ω)ᵀ = (X ω)ᵀ := by
          rw [Matrix.mul_nonsing_inv _ hdet_X, Matrix.one_mul]
        have hrow0 : ((X ω)ᵀ *ᵥ ((e_vec ω).ofLp - X ω *ᵥ δ)) j₀ = 0 := by
          rw [hδ_eq, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
            Matrix.mulVec_mulVec, hcanc_gram, sub_self, Pi.zero_apply]
        have hsum0 : ∑ i : Fin n, ((e_vec ω).ofLp i - (X ω *ᵥ δ) i) = 0 := by
          simpa [mulVec, dotProduct, transpose_apply, j₀, h_ones ω] using hrow0
        have hsplit_Xδ : ∀ i : Fin n,
            (X ω *ᵥ δ) i = δ j₀ + ∑ m : Fin (k - 1), X2_mat ω i m * slope_err_tilde ω m := by
          intro i
          let e_fin : Fin 1 ⊕ Fin (k - 1) ≃ Fin k :=
            (finSumFinEquiv).trans (Fin.castOrderIso (by omega)).toEquiv
          simp only [mulVec, dotProduct]
          rw [← Equiv.sum_comp e_fin (fun q => X ω i q * δ q), Fintype.sum_sum_type]
          congr 1
          · have he0 : e_fin (Sum.inl 0) = j₀ := by ext; simp [e_fin, j₀]
            rw [Fin.sum_univ_one, he0]
            change X ω i ⟨0, hk⟩ * δ j₀ = δ j₀
            rw [h_ones ω i, one_mul]
          · refine Finset.sum_congr rfl fun m _ => ?_
            have he_m : e_fin (Sum.inr m) = ⟨m.1 + 1, by omega⟩ := by ext; simp [e_fin]; omega
            rw [he_m]
            dsimp [δ]
            rw [hsl_eq m]
        simp_rw [hsplit_Xδ] at hsum0
        have hexp : (∑ i : Fin n, ((e_vec ω).ofLp i -
            (δ j₀ + ∑ m : Fin (k - 1), X2_mat ω i m * slope_err_tilde ω m))) =
            (∑ i : Fin n, (e_vec ω).ofLp i) - (n : ℝ) * δ j₀ -
              ∑ m : Fin (k - 1), (∑ i : Fin n, X2_mat ω i m) * slope_err_tilde ω m := by
          simp_rw [sub_add_eq_sub_sub, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => (Finset.sum_mul _ _ _).symm
        rw [hexp] at hsum0
        dsimp [δ, e_bar, X_bar2, e_vec] at hsum0 ⊢
        have hrew : ∑ m : Fin (k - 1), (n : ℝ)⁻¹ * (∑ i : Fin n, X2_mat ω i m) * slope_err_tilde ω m =
            (n : ℝ)⁻¹ * ∑ m : Fin (k - 1), (∑ i : Fin n, X2_mat ω i m) * slope_err_tilde ω m := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => by ring
        rw [hrew]
        have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn_pos).ne'
        field_simp [hn_ne]
        linarith
      have hebar_int : Integrable (fun ω => |e_bar ω| ^ r) P := by
        let L_e : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
          (n : ℝ)⁻¹ • ∑ i : Fin n, EuclideanSpace.proj (𝕜 := ℝ) i
        have heg : HasGaussianLaw e_vec P := he_vec_law.hasGaussianLaw
        have hebar_g : HasGaussianLaw e_bar P := by
          have hg := heg.map_fun L_e
          have heq : (fun ω => L_e (e_vec ω)) = e_bar := by ext ω; simp [L_e, e_bar, e_vec]
          rwa [heq] at hg
        have hmem := hebar_g.memLp (p := ENNReal.ofReal r) ENNReal.ofReal_ne_top
        have hp_ne : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr_pos).ne'
        have hn := hmem.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top
        have hebar_m : Measurable e_bar := by
          have heq : e_bar = L_e ∘ e_vec := by ext ω; simp [L_e, e_bar, e_vec]
          rw [heq]; exact L_e.continuous.measurable.comp he_meas
        refine Integrable.mono' hn ((hebar_m.abs).pow_const r).aestronglyMeasurable
          (ae_of_all _ fun ω => ?_)
        rw [ENNReal.toReal_ofReal hr_pos.le]
        simp [Real.abs_rpow_of_nonneg (abs_nonneg _)]
      have hprod_int : ∀ m : Fin (k - 1),
          Integrable (fun ω => |X_bar2 ω m * slope_err_tilde ω m| ^ r) P := by
        intro m
        obtain ⟨hind_m, hbar_int_m⟩ := hXbar_indep m
        let tilde_map : Matrix (Fin n) (Fin (k - 1)) ℝ × EuclideanSpace ℝ (Fin n) → ℝ :=
          fun p => (((p.1ᵀ * p.1)⁻¹ *ᵥ (p.1ᵀ *ᵥ p.2.ofLp)) m)
        have htilde_meas : Measurable tilde_map := by
          dsimp [tilde_map]
          have hentry_p1 : ∀ (i : Fin n) (q : Fin (k - 1)),
              Measurable (fun p : Matrix (Fin n) (Fin (k - 1)) ℝ × EuclideanSpace ℝ (Fin n) => p.1 i q) :=
            fun i q => (measurable_pi_apply q).comp ((measurable_pi_apply i).comp measurable_fst)
          have h1 : Measurable (fun p : Matrix (Fin n) (Fin (k - 1)) ℝ × EuclideanSpace ℝ (Fin n) =>
              (p.1ᵀ * p.1)⁻¹) :=
            measurable_nonsing_inv.comp (measurable_gram.comp measurable_fst)
          have h2 : Measurable (fun p : Matrix (Fin n) (Fin (k - 1)) ℝ × EuclideanSpace ℝ (Fin n) =>
              p.1ᵀ *ᵥ p.2.ofLp) := by
            refine measurable_pi_iff.mpr fun q => ?_
            simp only [mulVec, dotProduct, transpose_apply]
            exact Finset.measurable_sum Finset.univ fun i _ =>
              (hentry_p1 i q).mul
                ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp measurable_snd)
          simp only [mulVec, dotProduct]
          exact Finset.measurable_sum Finset.univ fun q _ =>
            (((measurable_pi_apply q).comp ((measurable_pi_apply m).comp h1))).mul
              ((measurable_pi_apply q).comp h2)
        have hind_rpow : IndepFun (fun ω => |X_bar2 ω m| ^ r)
            (fun ω => |slope_err_tilde ω m| ^ r) P :=
          hind_m.comp ((measurable_id.abs).pow_const r) ((htilde_meas.abs).pow_const r)
        have hsl_int : Integrable (fun ω => |slope_err_tilde ω m| ^ r) P := by
          refine (hslopes_int m).1.congr ?_
          filter_upwards [hslope_tilde_eq_ae] with ω hω
          rw [hω m]
        have hmul_int := hind_rpow.integrable_mul hbar_int_m hsl_int
        refine hmul_int.congr (ae_of_all _ fun ω => ?_)
        change |X_bar2 ω m| ^ r * |slope_err_tilde ω m| ^ r =
          |X_bar2 ω m * slope_err_tilde ω m| ^ r
        rw [abs_mul (X_bar2 ω m) (slope_err_tilde ω m),
          Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
      have hsum_prod_int : ∀ s : Finset (Fin (k - 1)),
          Integrable (fun ω => (∑ m ∈ s, |X_bar2 ω m * slope_err_tilde ω m|) ^ r) P := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [Real.zero_rpow hr_pos.ne']
        | @insert a s ha ih =>
          have h_each_m : ∀ q : Fin (k - 1),
              Measurable (fun ω => |X_bar2 ω q * slope_err_tilde ω q|) := by
            intro q
            have hxb_m : Measurable (fun ω => X_bar2 ω q) :=
              (Finset.measurable_sum Finset.univ fun i _ =>
                (EuclideanSpace.proj (𝕜 := ℝ) q).continuous.measurable.comp
                  (hW2_meas i)).const_mul _
            have hX2t_m : Measurable X2_tilde := by
              refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun c => ?_
              rw [show (fun ω => X2_tilde ω i c) =
                fun ω => ∑ r' : Fin n, M_1 i r' * W2_row r' ω c from by
                  ext ω; change (M_1 * X2_mat ω) i c = _; rw [Matrix.mul_apply]]
              exact Finset.measurable_sum Finset.univ fun r' _ =>
                measurable_const.mul
                  ((EuclideanSpace.proj (𝕜 := ℝ) c).continuous.measurable.comp (hW2_meas r'))
            have hsl_m : Measurable (fun ω => slope_err_tilde ω q) := by
              dsimp [slope_err_tilde]
              have h1 := measurable_nonsing_inv.comp (measurable_gram.comp hX2t_m)
              have h2 : Measurable (fun ω => (X2_tilde ω)ᵀ *ᵥ (e_vec ω).ofLp) := by
                refine measurable_pi_iff.mpr fun c => ?_
                simp only [mulVec, dotProduct, transpose_apply]
                exact Finset.measurable_sum Finset.univ fun i _ =>
                  (((measurable_pi_apply c).comp ((measurable_pi_apply i).comp hX2t_m))).mul
                    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp he_meas)
              simp only [mulVec, dotProduct]
              exact Finset.measurable_sum Finset.univ fun c _ =>
                (((measurable_pi_apply c).comp ((measurable_pi_apply q).comp h1))).mul
                  ((measurable_pi_apply c).comp h2)
            exact (hxb_m.mul hsl_m).abs
          have hm : Measurable (fun ω => (∑ q ∈ insert a s, |X_bar2 ω q * slope_err_tilde ω q|) ^ r) :=
            (Finset.measurable_sum _ fun q _ => h_each_m q).pow_const r
          refine Integrable.mono' (((hprod_int a).add ih).const_mul ((2 : ℝ) ^ r))
            hm.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
          rw [Real.norm_of_nonneg (by positivity), Finset.sum_insert ha]
          exact add_rpow_le_two_rpow_mul (abs_nonneg _)
            (Finset.sum_nonneg fun _ _ => abs_nonneg _) hr_pos.le
      have hint_j0_diff : Integrable (fun ω => |β_hat ω j₀ - β_full j₀| ^ r) P := by
        refine Integrable.mono'
          ((hebar_int.add (hsum_prod_int Finset.univ)).const_mul ((2 : ℝ) ^ r))
          (((hβ_coord_meas j₀).sub measurable_const).abs.pow_const r).aestronglyMeasurable ?_
        filter_upwards [hint0_eq_ae] with ω h0_eq
        rw [Real.norm_of_nonneg (by positivity), h0_eq]
        have htri : |e_bar ω - ∑ m : Fin (k - 1), X_bar2 ω m * slope_err_tilde ω m| ≤
            |e_bar ω| + ∑ m : Fin (k - 1), |X_bar2 ω m * slope_err_tilde ω m| := by
          have h1 := abs_sub (e_bar ω) (∑ m : Fin (k - 1), X_bar2 ω m * slope_err_tilde ω m)
          have h2 := Finset.abs_sum_le_sum_abs (fun m : Fin (k - 1) => X_bar2 ω m * slope_err_tilde ω m) Finset.univ
          linarith
        exact (Real.rpow_le_rpow (abs_nonneg _) htri hr_pos.le).trans
          (add_rpow_le_two_rpow_mul (abs_nonneg _)
            (Finset.sum_nonneg fun _ _ => abs_nonneg _) hr_pos.le)
      have hint_j0 : Integrable (fun ω => |β_hat ω j₀| ^ r) P := by
        refine Integrable.mono'
          ((hint_j0_diff.add (integrable_const (|β_full j₀| ^ r))).const_mul ((2 : ℝ) ^ r))
          (((hβ_coord_meas j₀).abs).pow_const r).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        have htri : |β_hat ω j₀| ≤ |β_hat ω j₀ - β_full j₀| + |β_full j₀| := by
          simpa using abs_add_le (β_hat ω j₀ - β_full j₀) (β_full j₀)
        exact (Real.rpow_le_rpow (abs_nonneg _) htri hr_pos.le).trans
          (add_rpow_le_two_rpow_mul (abs_nonneg _) (abs_nonneg _) hr_pos.le)
      intro j
      by_cases hj0 : j.1 = 0
      · have hje : j = j₀ := Fin.ext hj0
        rwa [hje]
      · let m : Fin (k - 1) := ⟨j.1 - 1, by omega⟩
        have hje : j = ⟨m.1 + 1, by omega⟩ := by
          apply Fin.ext
          show j.1 = j.1 - 1 + 1
          omega
        rw [hje]
        exact (hslopes_int m).2

end Hansen_METRICS.Ch05


