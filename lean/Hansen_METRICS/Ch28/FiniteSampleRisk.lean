import Hansen_METRICS.Ch03.LeastSquaresAlgebra
import Hansen_PSE.Ch15.DefsAndFixedWeight
import Mathlib.Probability.Independence.Integration

/-! # ECON Chapter 28: Finite-Sample Prediction Risk -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open Hansen_PSE.Common
open scoped ProbabilityTheory Matrix InnerProductSpace BigOperators ENNReal NNReal

noncomputable section

namespace Hansen_METRICS.Ch28

section FixedDesign

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "M" => Matrix (Fin n) (Fin n) ℝ

private lemma isotropic_expected_quadratic (A : M) {e : Ω → E} {sigmaSq : ℝ}
    (hE : MemLp e 2 μ) (hMean : (∫ ω, e ω ∂μ) = 0)
    (hCov : covMatrix e μ = sigmaSq • (1 : M)) :
    (∫ ω, ⟪e ω, Matrix.toEuclideanCLM (𝕜 := ℝ) A (e ω)⟫_ℝ ∂μ) =
      sigmaSq * A.trace := by
  have h := (Hansen_PSE.Ch15.result_15_2_weighted_bias_variance_weight A (0 : E) hE).2
  simp only [sub_zero] at h
  rw [h, hMean, inner_zero_left, zero_add, hCov, Matrix.mul_smul, mul_one,
    Matrix.trace_smul, smul_eq_mul]

private lemma expected_linear_norm_sq (A : M) {e : Ω → E} {sigmaSq : ℝ}
    (hE : MemLp e 2 μ) (hMean : (∫ ω, e ω ∂μ) = 0)
    (hCov : covMatrix e μ = sigmaSq • (1 : M)) :
    (∫ ω, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A (e ω)‖ ^ 2 ∂μ) =
      sigmaSq * (Aᵀ * A).trace := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have adjoint_mul : Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ * A) = L.adjoint.comp L := by
    change Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ * A) = star L * L
    rw [map_mul, show Aᵀ = star A by rw [Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial], map_star]
  calc
    _ = ∫ ω, ⟪e ω, Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ * A) (e ω)⟫_ℝ ∂μ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun ω => ?_
      rw [adjoint_mul]
      change ‖L (e ω)‖ ^ 2 = ⟪e ω, L.adjoint (L (e ω))⟫_ℝ
      rw [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
    _ = _ := isotropic_expected_quadratic (Aᵀ * A) hE hMean hCov

private lemma expected_affine_norm_sq (A : M) (b : E) {e : Ω → E} {sigmaSq : ℝ}
    (hE : MemLp e 2 μ) (hMean : (∫ ω, e ω ∂μ) = 0)
    (hCov : covMatrix e μ = sigmaSq • (1 : M)) :
    (∫ ω, ‖b + Matrix.toEuclideanCLM (𝕜 := ℝ) A (e ω)‖ ^ 2 ∂μ) =
      ‖b‖ ^ 2 + sigmaSq * (Aᵀ * A).trace := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let w := L ∘ e
  have hW2 : MemLp w 2 μ := L.comp_memLp' hE
  have hWI := hW2.integrable (by norm_num)
  have hW0 : (∫ ω, w ω ∂μ) = 0 := by
    change (∫ ω, L (e ω) ∂μ) = 0
    rw [L.integral_comp_comm (hE.integrable (by norm_num)), hMean, map_zero]
  let C := innerSL ℝ b
  have hLI : Integrable (fun ω => 2 * C (w ω)) μ := (C.integrable_comp hWI).const_mul 2
  have hNI := hW2.integrable_norm_pow' (p := 2)
  have hCross : (∫ ω, C (w ω) ∂μ) = 0 := by rw [C.integral_comp_comm hWI, hW0, map_zero]
  change (∫ ω, ‖b + w ω‖ ^ 2 ∂μ) = _
  simp_rw [norm_add_sq_real]
  change (∫ ω, (‖b‖ ^ 2 + 2 * C (w ω)) + ‖w ω‖ ^ 2 ∂μ) = _
  have hSum := integral_add ((integrable_const (‖b‖ ^ 2)).add hLI) hNI
  simp only [Pi.add_apply] at hSum
  rw [hSum, integral_add (integrable_const (‖b‖ ^ 2)) hLI, integral_const,
    probReal_univ, one_smul, integral_const_mul, hCross, mul_zero, add_zero]
  exact congrArg (‖b‖ ^ 2 + ·) (expected_linear_norm_sq A hE hMean hCov)

omit [IsProbabilityMeasure μ] in
private lemma integrable_inner_of_two {f g : Ω → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω => ⟪f ω, g ω⟫_ℝ) μ :=
  (hf.norm.integrable_mul hg.norm).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (Eventually.of_forall fun _ω => abs_real_inner_le_norm _ _)

/-- ECON Theorem 28.2.
For fixed-design least squares with an independent replicate response, the
expected Gaussian prediction and in-sample deviance differ by twice the dimension. -/
theorem theorem_28_2 {k : ℕ}
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : (Xᵀ * X).PosDef) (β : Fin k → ℝ)
    {e eNew : Ω → E} (hE : MemLp e 2 μ) (hMean : (∫ ω, e ω ∂μ) = 0)
    {sigmaSq : ℝ} (hSigma : 0 < sigmaSq) (hCov : covMatrix e μ = sigmaSq • (1 : M))
    (hIndependent : eNew ⟂ᵢ[μ] e) (hCopy : IdentDistrib e eNew μ μ) :
    let m : E := WithLp.toLp 2 (X *ᵥ β)
    let Y := fun ω => m + e ω
    let YNew := fun ω => m + eNew ω
    let fitted := fun ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (Ch03.hat X) (Y ω)
    let N := (n : ℝ) * Real.log (2 * Real.pi * sigmaSq)
    let T := N + (∫ ω, ‖YNew ω - fitted ω‖ ^ 2 ∂μ) / sigmaSq
    let deviance := fun ω => N + ‖Y ω - fitted ω‖ ^ 2 / sigmaSq
    T = N + (n : ℝ) + (k : ℝ) ∧
    Integrable deviance μ ∧ (∫ ω, deviance ω ∂μ) = N + (n : ℝ) - (k : ℝ) := by
  let H := Ch03.hat X
  let R := Ch03.annih X
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) H
  let LR := Matrix.toEuclideanCLM (𝕜 := ℝ) R
  let m : E := WithLp.toLp 2 (X *ᵥ β)
  let Y := fun ω => m + e ω
  let YNew := fun ω => m + eNew ω
  let fitted := fun ω => L (Y ω)
  let N := (n : ℝ) * Real.log (2 * Real.pi * sigmaSq)
  have hHatM : L m = m := by
    unfold m L H
    rw [Matrix.toEuclideanCLM_toLp, Matrix.mulVec_mulVec, Ch03.hat_mul_self_design hX]
  have hResidual (ω : Ω) : Y ω - fitted ω = LR (e ω) := by
    simp only [Y, fitted, map_add, hHatM, add_sub_add_left_eq_sub]
    have hNorm : LR = 1 - L := by
      simp only [LR, R, Ch03.annih, map_sub, map_one, L, H]
    rw [hNorm]
    rfl
  have hNew (ω : Ω) : YNew ω - fitted ω = eNew ω - L (e ω) := by
    simp only [YNew, fitted, Y, map_add, hHatM, add_sub_add_left_eq_sub]
  have hTrain : (∫ ω, ‖Y ω - fitted ω‖ ^ 2 ∂μ) = sigmaSq * ((n : ℝ) - (k : ℝ)) := by
    simp_rw [hResidual]
    rw [show (∫ ω, ‖LR (e ω)‖ ^ 2 ∂μ) = sigmaSq * (Rᵀ * R).trace from
      expected_linear_norm_sq R hE hMean hCov]
    rw [show Rᵀ = R from Ch03.annih_transpose X,
      show R * R = R from Ch03.annih_idempotent hX]
    simp [R, Ch03.annih, Matrix.trace_sub, Matrix.trace_one, Ch03.hat_trace hX]
  have hTrainInt : Integrable (fun ω => ‖Y ω - fitted ω‖ ^ 2) μ := by
    simp_rw [hResidual]
    exact (LR.comp_memLp' hE).integrable_norm_pow' (p := 2)
  have hHat : (∫ ω, ‖L (e ω)‖ ^ 2 ∂μ) = sigmaSq * (k : ℝ) := by
    rw [show (∫ ω, ‖L (e ω)‖ ^ 2 ∂μ) = sigmaSq * (Hᵀ * H).trace from
      expected_linear_norm_sq H hE hMean hCov]
    rw [show Hᵀ = H from Ch03.hat_transpose X, show H * H = H from Ch03.hat_idempotent hX,
      show H.trace = (k : ℝ) from by simpa [H] using Ch03.hat_trace hX]
  have hReplicate : (∫ ω, ‖eNew ω‖ ^ 2 ∂μ) = sigmaSq * (n : ℝ) := by
    calc
      _ = ∫ ω, ‖e ω‖ ^ 2 ∂μ :=
        ((hCopy.comp (continuous_norm.pow 2).measurable).integral_eq).symm
      _ = _ := by
        have h := expected_linear_norm_sq (1 : M) hE hMean hCov
        simpa only [map_one, one_apply_eq_self, Matrix.transpose_one, one_mul,
          Matrix.trace_one, Fintype.card_fin] using h
  have hHat2 : MemLp (L ∘ e) 2 μ := L.comp_memLp' hE
  have hNew2 : MemLp eNew 2 μ := hCopy.memLp_snd hE
  have hCross : (∫ ω, ⟪eNew ω, L (e ω)⟫_ℝ ∂μ) = 0 := by
    have hInd : eNew ⟂ᵢ[μ] (L ∘ e) := hIndependent.comp measurable_id L.continuous.measurable
    let B : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
    have h := hInd.integral_bilin (hNew2.integrable (by norm_num)) (hHat2.integrable (by norm_num)) B
    change (∫ ω, ⟪eNew ω, L (e ω)⟫_ℝ ∂μ) =
      ⟪(∫ ω, eNew ω ∂μ), (∫ ω, L (e ω) ∂μ)⟫_ℝ at h
    rw [h, hCopy.integral_eq.symm, hMean, inner_zero_left]
  have hTest : (∫ ω, ‖YNew ω - fitted ω‖ ^ 2 ∂μ) = sigmaSq * ((n : ℝ) + (k : ℝ)) := by
    simp_rw [hNew, norm_sub_sq_real]
    have hC := (integrable_inner_of_two hNew2 hHat2).const_mul 2
    have hN := hNew2.integrable_norm_pow' (p := 2)
    have hSum := integral_add (hN.sub hC) (hHat2.integrable_norm_pow' (p := 2))
    simp only [Pi.sub_apply, Function.comp_apply] at hSum
    have hDiff := integral_sub hN hC
    simp only [Function.comp_apply] at hDiff
    rw [hSum, hDiff]
    rw [integral_const_mul, hCross, mul_zero, sub_zero, hReplicate, hHat]
    ring
  change N + (∫ ω, ‖YNew ω - fitted ω‖ ^ 2 ∂μ) / sigmaSq = N + (n : ℝ) + (k : ℝ) ∧
    Integrable (fun ω => N + ‖Y ω - fitted ω‖ ^ 2 / sigmaSq) μ ∧
    (∫ ω, N + ‖Y ω - fitted ω‖ ^ 2 / sigmaSq ∂μ) = N + (n : ℝ) - (k : ℝ)
  refine ⟨?_, (integrable_const N).add (hTrainInt.div_const sigmaSq), ?_⟩
  · rw [hTest]
    field_simp [hSigma.ne']
    ring
  · rw [integral_add (integrable_const N) (hTrainInt.div_const sigmaSq),
      integral_const, probReal_univ, one_smul]
    simp_rw [div_eq_mul_inv, integral_mul_const, hTrain]
    field_simp [hSigma.ne']
    ring

/-- ECON Theorem 28.3.
The known-variance Gaussian AIC is unbiased for the replicate prediction deviance. -/
theorem theorem_28_3 {k : ℕ}
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : (Xᵀ * X).PosDef) (β : Fin k → ℝ)
    {e eNew : Ω → E} (hE : MemLp e 2 μ) (hMean : (∫ ω, e ω ∂μ) = 0)
    {sigmaSq : ℝ} (hSigma : 0 < sigmaSq) (hCov : covMatrix e μ = sigmaSq • (1 : M))
    (hIndependent : eNew ⟂ᵢ[μ] e) (hCopy : IdentDistrib e eNew μ μ) :
    let m : E := WithLp.toLp 2 (X *ᵥ β)
    let Y := fun ω => m + e ω
    let YNew := fun ω => m + eNew ω
    let fitted := fun ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (Ch03.hat X) (Y ω)
    let N := (n : ℝ) * Real.log (2 * Real.pi * sigmaSq)
    let deviance := fun ω => N + ‖Y ω - fitted ω‖ ^ 2 / sigmaSq
    (∫ ω, deviance ω + 2 * (k : ℝ) ∂μ) =
      N + (∫ ω, ‖YNew ω - fitted ω‖ ^ 2 ∂μ) / sigmaSq := by
  obtain ⟨hPred, hDevInt, hDev⟩ :=
    theorem_28_2 hX β hE hMean hSigma hCov hIndependent hCopy
  dsimp only
  rw [integral_add hDevInt (integrable_const (2 * (k : ℝ))), integral_const, probReal_univ,
    one_smul, hPred, hDev]
  ring

/-- ECON Theorem 28.5.
For a fixed linear smoother and an unbiased noise-variance estimate,
the Mallows correction gives an unbiased prediction-risk estimate. -/
theorem theorem_28_5 (A : M) (m : E) {e : Ω → E} (hE : MemLp e 2 μ)
    (hMean : (∫ ω, e ω ∂μ) = 0) (sigmaSq : ℝ) (hCov : covMatrix e μ = sigmaSq • (1 : M))
    (s : Ω → ℝ) (hS : Integrable s μ) (hSM : (∫ ω, s ω ∂μ) = sigmaSq) :
    let Y := fun ω => m + e ω
    let fitted := fun ω => Matrix.toEuclideanCLM (𝕜 := ℝ) A (Y ω)
    (∫ ω, ‖Y ω - fitted ω‖ ^ 2 + 2 * s ω * A.trace - (n : ℝ) * s ω ∂μ) =
      ∫ ω, ‖fitted ω - m‖ ^ 2 ∂μ := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let L' := Matrix.toEuclideanCLM (𝕜 := ℝ) (1 - A)
  let b := L m - m
  let Y := fun ω => m + e ω
  let fitted := fun ω => L (Y ω)
  have hFit (ω : Ω) : fitted ω - m = b + L (e ω) := by
    simp only [fitted, Y, map_add, b]
    abel
  have hRes (ω : Ω) : Y ω - fitted ω = -b + L' (e ω) := by
    have hSplit : L' = 1 - L := by simp only [L', map_sub, map_one, L]
    rw [hSplit]
    simp only [fitted, Y, map_add, b, sub_apply, one_apply_eq_self]
    abel
  have hTrain : (∫ ω, ‖Y ω - fitted ω‖ ^ 2 ∂μ) =
      ‖b‖ ^ 2 + sigmaSq * ((1 - A)ᵀ * (1 - A)).trace := by
    simp_rw [hRes]
    rw [expected_affine_norm_sq (1 - A) (-b) hE hMean hCov, norm_neg]
  have hRisk : (∫ ω, ‖fitted ω - m‖ ^ 2 ∂μ) = ‖b‖ ^ 2 + sigmaSq * (Aᵀ * A).trace := by
    simp_rw [hFit]
    exact expected_affine_norm_sq A b hE hMean hCov
  have hRI : Integrable (fun ω => ‖Y ω - fitted ω‖ ^ 2) μ := by
    simp_rw [hRes]
    have h : MemLp (fun ω => -b + L' (e ω)) 2 μ :=
      (memLp_const (-b)).add (L'.comp_memLp' hE)
    exact h.integrable_norm_pow' (p := 2)
  have hC : Integrable (fun ω => 2 * s ω * A.trace) μ := (hS.const_mul 2).mul_const A.trace
  have hN : Integrable (fun ω => (n : ℝ) * s ω) μ := hS.const_mul _
  have hTrace : ((1 - A)ᵀ * (1 - A)).trace = (n : ℝ) - 2 * A.trace + (Aᵀ * A).trace := by
    have hMatrix : (1 - A)ᵀ * (1 - A) = 1 - A - Aᵀ + Aᵀ * A := by
      rw [Matrix.transpose_sub, Matrix.transpose_one]
      noncomm_ring
    rw [hMatrix, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_one,
      Matrix.trace_transpose, Fintype.card_fin]
    ring
  change (∫ ω, ‖Y ω - fitted ω‖ ^ 2 + 2 * s ω * A.trace - (n : ℝ) * s ω ∂μ) =
    ∫ ω, ‖fitted ω - m‖ ^ 2 ∂μ
  have hDiff := integral_sub (hRI.add hC) hN
  simp only [Pi.add_apply] at hDiff
  rw [hDiff, integral_add hRI hC, integral_mul_const,
    integral_const_mul, integral_const_mul, hSM, hTrain, hRisk, hTrace]
  ring

end FixedDesign

/-- ECON Theorem 28.3.
Misspecified-mean form: for any conditional mean `m` (not necessarily in the column
space of `X`), the known-variance AIC is still unbiased for the replicate target `T`. -/
theorem theorem_28_3_misspecified {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n k : ℕ}
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : (Xᵀ * X).PosDef) (m : EuclideanSpace ℝ (Fin n))
    {e eNew : Ω → EuclideanSpace ℝ (Fin n)} (hE : MemLp e 2 μ) (hMean : (∫ ω, e ω ∂μ) = 0)
    {sigmaSq : ℝ} (hSigma : 0 < sigmaSq)
    (hCov : covMatrix e μ = sigmaSq • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hIndependent : eNew ⟂ᵢ[μ] e) (hCopy : IdentDistrib e eNew μ μ) :
    let Y := fun ω => m + e ω
    let YNew := fun ω => m + eNew ω
    let fitted := fun ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (Ch03.hat X) (Y ω)
    let N := (n : ℝ) * Real.log (2 * Real.pi * sigmaSq)
    let deviance := fun ω => N + ‖Y ω - fitted ω‖ ^ 2 / sigmaSq
    Integrable deviance μ ∧
    (∫ ω, deviance ω + 2 * (k : ℝ) ∂μ) =
      N + (∫ ω, ‖YNew ω - fitted ω‖ ^ 2 ∂μ) / sigmaSq := by
  intro Y YNew fitted N deviance
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) (Ch03.hat X)
  let w := fun ω => fitted ω - m
  have hY : MemLp Y 2 μ := (memLp_const m).add hE
  have hFitted : MemLp fitted 2 μ := L.comp_memLp' hY
  have hW : MemLp w 2 μ := hFitted.sub (memLp_const m)
  have hNew2 : MemLp eNew 2 μ := hCopy.memLp_snd hE
  have hRI : Integrable (fun ω => ‖Y ω - fitted ω‖ ^ 2) μ :=
    (hY.sub hFitted).integrable_norm_pow' (p := 2)
  have hDevInt : Integrable deviance μ := (integrable_const N).add (hRI.div_const sigmaSq)
  -- `E‖e‖² = n σ²`
  have hNormE : (∫ ω, ‖e ω‖ ^ 2 ∂μ) = sigmaSq * n := by
    have h := (Hansen_PSE.Ch15.result_15_2_weighted_bias_variance_weight
      (1 : Matrix (Fin n) (Fin n) ℝ) (0 : EuclideanSpace ℝ (Fin n)) hE).2
    simp only [sub_zero, hMean, map_one, one_apply_eq_self,
      real_inner_self_eq_norm_sq, inner_zero_left, zero_add, hCov, one_mul,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at h
    exact h
  have hNormNew : (∫ ω, ‖eNew ω‖ ^ 2 ∂μ) = sigmaSq * n :=
    ((hCopy.comp (continuous_norm.pow 2).measurable).integral_eq).symm.trans hNormE
  -- Mallows identity with `A = hat X`, `σ̃² ≡ σ²`
  have hM := theorem_28_5 (Ch03.hat X) m hE hMean sigmaSq hCov (fun _ => sigmaSq)
    (integrable_const _) (by simp)
  dsimp only at hM
  have hTr : (Ch03.hat X).trace = (k : ℝ) := by simpa using Ch03.hat_trace hX
  rw [hTr] at hM
  have hDiff := integral_sub (hRI.add (integrable_const (2 * sigmaSq * (k : ℝ))))
    (integrable_const ((n : ℝ) * sigmaSq))
  simp only [Pi.add_apply] at hDiff
  rw [hDiff, integral_add hRI (integrable_const _), integral_const, integral_const,
    probReal_univ, one_smul, one_smul] at hM
  -- cross term vanishes by independence
  have hCross : (∫ ω, ⟪eNew ω, w ω⟫_ℝ ∂μ) = 0 := by
    have hf : Measurable (fun y : EuclideanSpace ℝ (Fin n) => L (m + y) - m) :=
      ((L.continuous.comp (continuous_const.add continuous_id)).sub continuous_const).measurable
    have hInd : eNew ⟂ᵢ[μ] w := hIndependent.comp measurable_id hf
    let B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ
    have h := hInd.integral_bilin (hNew2.integrable (by norm_num)) (hW.integrable (by norm_num)) B
    change (∫ ω, ⟪eNew ω, w ω⟫_ℝ ∂μ) = ⟪(∫ ω, eNew ω ∂μ), (∫ ω, w ω ∂μ)⟫_ℝ at h
    rw [h, hCopy.integral_eq.symm, hMean, inner_zero_left]
  have hInnerInt : Integrable (fun ω => ⟪eNew ω, w ω⟫_ℝ) μ :=
    (hNew2.norm.integrable_mul hW.norm).mono'
      (hNew2.aestronglyMeasurable.inner hW.aestronglyMeasurable)
      (Eventually.of_forall fun _ω => abs_real_inner_le_norm _ _)
  have hTestPt (ω : Ω) : YNew ω - fitted ω = eNew ω - w ω := by
    simp only [YNew, w]
    abel
  have hTest : (∫ ω, ‖YNew ω - fitted ω‖ ^ 2 ∂μ) =
      sigmaSq * n + ∫ ω, ‖w ω‖ ^ 2 ∂μ := by
    simp_rw [hTestPt, norm_sub_sq_real]
    have hC := hInnerInt.const_mul 2
    have hN := hNew2.integrable_norm_pow' (p := 2)
    have hSum := integral_add (hN.sub hC) (hW.integrable_norm_pow' (p := 2))
    simp only [Pi.sub_apply] at hSum
    have hD := integral_sub hN hC
    rw [hSum, hD, integral_const_mul, hCross, mul_zero, sub_zero, hNormNew]
  refine ⟨hDevInt, ?_⟩
  rw [integral_add hDevInt (integrable_const _), integral_const, probReal_univ, one_smul]
  change (∫ ω, N + ‖Y ω - fitted ω‖ ^ 2 / sigmaSq ∂μ) + 2 * (k : ℝ) = _
  rw [integral_add (integrable_const N) (hRI.div_const sigmaSq), integral_const,
    probReal_univ, one_smul, integral_div, hTest]
  have hM' : (∫ ω, ‖w ω‖ ^ 2 ∂μ) =
      (∫ ω, ‖Y ω - fitted ω‖ ^ 2 ∂μ) + 2 * sigmaSq * (k : ℝ) - (n : ℝ) * sigmaSq := hM.symm
  rw [hM']
  field_simp
  ring

end Hansen_METRICS.Ch28
