import Hansen_METRICS.AppA
import Hansen_METRICS.Ch03
import Hansen_METRICS.Ch07
import Hansen_METRICS.Ch08
import Hansen_METRICS.Ch11
import Hansen_METRICS.Ch12.TwoSLSAndAsymptotics
import Hansen_PSE.Common.NoncentralChiSq
import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
ECON Chapter 13, Part 1: Linear GMM, Efficiency, Two-Step Estimation, Wald Tests, and Constrained GMM.

Formalizes Sections 13.1-13.18:
* `theorem_13_1` (`Theorem 13.1`)
* `theorem_13_2` (`Theorem 13.2`)
* `theorem_13_3` (`Theorem 13.3`)
* `theorem_13_4` (`Theorem 13.4`)
* `theorem_13_5` (`Theorem 13.5`)
* `theorem_13_6` (`Theorem 13.6`)
* `theorem_13_7` (`Theorem 13.7`)
* `theorem_13_8` (`Theorem 13.8`)
* `result_13_15_closed_form_linearly_constrained` (`Result (13.15 closed-form linearly constrained GMM estimator)`)
* `theorem_13_9` (`Theorem 13.9`)
* `result_13_15_efficient_linearly_constrained_gmm` (`Result (13.15 efficient linearly constrained GMM estimator)`)
* `theorem_13_10` (`Theorem 13.10`)
* `theorem_13_11` (`Theorem 13.11`)
* `result_13_17_equivalence_efficient_constrained_gmm` (`Result (13.17 equivalence of efficient constrained GMM and EMD in linear regression)`)
* `result_13_18_unconstrained_multivariate_gmm_equals` (`Result (13.18 unconstrained multivariate GMM equals least squares)`)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal NNReal Topology RealInnerProductSpace Matrix.Norms.Frobenius MatrixOrder

namespace Hansen_METRICS.Ch13

open Hansen_PSE.Common

/-! ### Shared Linear and Constrained GMM Definitions -/

/-- ECON Definition (13.4 linear IV sample moment equations).
Deterministic sample moment average `ḡ_n(β) = n⁻¹ Z' (Y - X β)` (13.4). -/
def gmmSampleMomentMat {n k ℓ : ℕ}
    (X : Matrix (Fin n) (Fin k) ℝ) (Z : Matrix (Fin n) (Fin ℓ) ℝ)
    (Y : Fin n → ℝ) (β : Fin k → ℝ) : Fin ℓ → ℝ :=
  (n : ℝ)⁻¹ • (Zᵀ *ᵥ (Y - X *ᵥ β))

/-- ECON Definition (13.4 GMM criterion function).
Deterministic linear-IV GMM criterion `J(β) = n ḡ_n(β)' W ḡ_n(β)`. -/
def gmmCriterionMat {n k ℓ : ℕ}
    (X : Matrix (Fin n) (Fin k) ℝ) (Z : Matrix (Fin n) (Fin ℓ) ℝ)
    (Y : Fin n → ℝ) (W : Matrix (Fin ℓ) (Fin ℓ) ℝ) (β : Fin k → ℝ) : ℝ :=
  (n : ℝ) * (gmmSampleMomentMat X Z Y β ⬝ᵥ (W *ᵥ gmmSampleMomentMat X Z Y β))

/-- ECON Definition 13.1.
Closed-form linear GMM estimator `gmmLin X Z Y W = (X' Z W Z' X)⁻¹ (X' Z W Z' Y)` (13.6). -/
def gmmLinMat {n k ℓ : ℕ}
    (X : Matrix (Fin n) (Fin k) ℝ) (Z : Matrix (Fin n) (Fin ℓ) ℝ)
    (Y : Fin n → ℝ) (W : Matrix (Fin ℓ) (Fin ℓ) ℝ) : Fin k → ℝ :=
  (Xᵀ * Z * W * Zᵀ * X)⁻¹ *ᵥ ((Xᵀ * Z * W * Zᵀ) *ᵥ Y)

/-- ECON Theorem 13.3.
GMM sandwich asymptotic covariance matrix
`sandwich Q W Ω = (Q' W Q)⁻¹ (Q' W Ω W Q) (Q' W Q)⁻¹` (13.7). -/
def gmmSandwich {k ℓ : ℕ}
    (Q : Matrix (Fin ℓ) (Fin k) ℝ) (W Ω : Matrix (Fin ℓ) (Fin ℓ) ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  (Qᵀ * W * Q)⁻¹ * (Qᵀ * W * Ω * W * Q) * (Qᵀ * W * Q)⁻¹

/-- ECON Theorem 13.4.
Efficient GMM asymptotic covariance matrix `(Q' Ω⁻¹ Q)⁻¹`. -/
def gmmEffVar {k ℓ : ℕ}
    (Q : Matrix (Fin ℓ) (Fin k) ℝ) (Ω : Matrix (Fin ℓ) (Fin ℓ) ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  (Qᵀ * Ω⁻¹ * Q)⁻¹

/-- ECON Definition (13.4 linear IV sample moment equations).
Sample-process linear IV moment vector `ḡ_n(β) = n⁻¹ ∑_{i < n} (Y_i - ⟪X_i, β⟫) Z_i`. -/
def gmmSampleMoment {Ω : Type*} {k ℓ : ℕ}
    (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ))
    (β : EuclideanSpace ℝ (Fin k)) (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin ℓ) :=
  (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, (Y i ω - ⟪X i ω, β⟫) • Z i ω

/-- ECON Definition (13.4 GMM criterion function).
Sample-process linear IV GMM criterion `J_n(β) = n ḡ_n(β)' Ŵ_n ḡ_n(β)`. -/
def gmmCriterion {Ω : Type*} {k ℓ : ℕ}
    (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ))
    (What : ℕ → Ω → Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (β : EuclideanSpace ℝ (Fin k)) (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ) * ((gmmSampleMoment Y X Z β n ω).ofLp ⬝ᵥ
    (What n ω *ᵥ (gmmSampleMoment Y X Z β n ω).ofLp))

/-- ECON Definition 13.1.
Sample-process linear GMM estimator
`β̂_gmm = (Q̂_{XZ} Ŵ_n Q̂_{ZX})⁻¹ Q̂_{XZ} Ŵ_n Q̂_{ZY}`. -/
def gmmEstimator {Ω : Type*} {k ℓ : ℕ}
    (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ))
    (What : ℕ → Ω → Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin k) :=
  let QXZ := Ch12.sampleCrossMat X Z n ω
  let QZX := Ch12.sampleCrossMat Z X n ω
  let QZY := Ch07.sampleCross Z Y n ω
  WithLp.toLp 2 (((QXZ * What n ω * QZX)⁻¹ * QXZ * What n ω) *ᵥ QZY.ofLp)

/-- ECON Definition (13.10 two-step GMM and weight matrix estimators).
Uncentered sample moment covariance estimator `Ω̂_n = n⁻¹ ∑_{i < n} Z_i Z_i' (Y_i - ⟪X_i, β̃_n⟫)²` (13.8). -/
def gmmOmegaHat {Ω : Type*} {k ℓ : ℕ}
    (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ))
    (β_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (n : ℕ) (ω : Ω) : Matrix (Fin ℓ) (Fin ℓ) ℝ :=
  (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
    (Y i ω - ⟪X i ω, β_tilde n ω⟫) ^ 2 • Matrix.of fun a b => Z i ω a * Z i ω b

/-- ECON Definition (13.10 two-step GMM and weight matrix estimators).
Centered sample moment covariance estimator
`Ω̂*_n = n⁻¹ ∑_{i < n} (g̃_i - ḡ_n)(g̃_i - ḡ_n)'` (13.9). -/
def gmmOmegaHatCentered {Ω : Type*} {k ℓ : ℕ}
    (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ))
    (β_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (n : ℕ) (ω : Ω) : Matrix (Fin ℓ) (Fin ℓ) ℝ :=
  let gbar := gmmSampleMoment Y X Z (β_tilde n ω) n ω
  (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
    let gi := (Y i ω - ⟪X i ω, β_tilde n ω⟫) • Z i ω - gbar
    Matrix.of fun a b => gi a * gi b

/-- ECON Definition (13.12 GMM covariance matrix estimators and standard errors).
Sandwich GMM asymptotic covariance matrix estimator `V̂_β` (13.10). -/
def gmmVarHat {Ω : Type*} {k ℓ : ℕ}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ))
    (What Ωhat : ℕ → Ω → Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (n : ℕ) (ω : Ω) : Matrix (Fin k) (Fin k) ℝ :=
  gmmSandwich (Ch12.sampleCrossMat Z X n ω) (What n ω) (Ωhat n ω)

/-- ECON Definition (13.12 GMM covariance matrix estimators and standard errors).
Efficient GMM asymptotic covariance matrix estimator `V̂_β = (Q̂' Ω̂⁻¹ Q̂)⁻¹` (13.11). -/
def gmmVarHatEff {Ω : Type*} {k ℓ : ℕ}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ))
    (Ωhat : ℕ → Ω → Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (n : ℕ) (ω : Ω) : Matrix (Fin k) (Fin k) ℝ :=
  gmmEffVar (Ch12.sampleCrossMat Z X n ω) (Ωhat n ω)

/-- ECON Definition (13.14 GMM Wald statistic).
Plug-in delta-method GMM covariance estimator `V̂_θ = R̂' V̂_β R̂`. -/
def gmmVarHatTheta {Ω : Type*} {k q : ℕ}
    (β_hat : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (Vhat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ)
    (r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q))
    (n : ℕ) (ω : Ω) : Matrix (Fin q) (Fin q) ℝ :=
  (Ch07.gradTransposed r (β_hat n ω))ᵀ * Vhat n ω * Ch07.gradTransposed r (β_hat n ω)

/-- ECON Definition (13.14 GMM Wald statistic).
GMM Wald test statistic `W_n = n (r(β̂_gmm) - θ₀)' V̂_θ⁻¹ (r(β̂_gmm) - θ₀)`. -/
def gmmWaldStatistic {Ω : Type*} {k q : ℕ}
    (β_hat : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (Vhat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ)
    (r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q))
    (θ₀ : EuclideanSpace ℝ (Fin q))
    (n : ℕ) (ω : Ω) : ℝ :=
  let diff := (r (β_hat n ω) - θ₀).ofLp
  (n : ℝ) * (diff ⬝ᵥ ((gmmVarHatTheta β_hat Vhat r n ω)⁻¹ *ᵥ diff))

/-- ECON Definition (13.15 linearly constrained GMM estimator).
Closed-form linearly constrained GMM estimator (13.16):
`β̂_cgmm = β̂_gmm - (X' Z W Z' X)⁻¹ R (R' (X' Z W Z' X)⁻¹ R)⁻¹ (R' β̂_gmm - c)`. -/
def cgmmLinMat {n k ℓ q : ℕ}
    (X : Matrix (Fin n) (Fin k) ℝ) (Z : Matrix (Fin n) (Fin ℓ) ℝ)
    (Y : Fin n → ℝ) (W : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (R : Matrix (Fin k) (Fin q) ℝ) (c : Fin q → ℝ) : Fin k → ℝ :=
  Ch08.mdBeta (Xᵀ * Z * W * Zᵀ * X) R c (gmmLinMat X Z Y W)

/-- ECON Definition (13.15 linearly constrained GMM estimator).
Sample-process linearly constrained GMM estimator (13.16). -/
def cgmmEstimator {Ω : Type*} {k ℓ q : ℕ}
    (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ))
    (What : ℕ → Ω → Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (R : Matrix (Fin k) (Fin q) ℝ) (c : Fin q → ℝ)
    (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (Ch08.mdBeta
    (Ch12.sampleCrossMat X Z n ω * What n ω * Ch12.sampleCrossMat Z X n ω)
    R c (gmmEstimator Y X Z What n ω).ofLp)

/-- ECON Result (13.15 efficient linearly constrained GMM estimator).
Sample-process efficient linearly constrained GMM estimator (13.19):
`β̂_cgmm = β̂_gmm - V̂_β R (R' V̂_β R)⁻¹ (R' β̂_gmm - c)`. -/
def cgmmEffEstimator {Ω : Type*} {k ℓ q : ℕ}
    (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ))
    (Ωhat : ℕ → Ω → Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (R : Matrix (Fin k) (Fin q) ℝ) (c : Fin q → ℝ)
    (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (Ch08.emdBeta (gmmVarHatEff X Z Ωhat n ω) R c
    (gmmEstimator Y X Z (fun m ω' => (Ωhat m ω')⁻¹) n ω).ofLp)

/-- ECON Theorem 13.9.
Four-term constrained GMM asymptotic covariance matrix `V_cgmm` (13.18). -/
def cgmmAsympVar {k ℓ q : ℕ}
    (Q : Matrix (Fin ℓ) (Fin k) ℝ) (W Ω : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (R : Matrix (Fin k) (Fin q) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  let V := gmmSandwich Q W Ω
  let M := (Qᵀ * W * Q)⁻¹
  let H := (Rᵀ * M * R)⁻¹
  V - M * R * H * Rᵀ * V - V * R * H * Rᵀ * M +
    M * R * H * Rᵀ * V * R * H * Rᵀ * M

/-- ECON Theorem 13.10.
Efficient constrained GMM asymptotic covariance matrix
`V_cgmm = V_β - V_β R (R' V_β R)⁻¹ R' V_β` (13.20). -/
def cgmmEffAsympVar {k ℓ q : ℕ}
    (Q : Matrix (Fin ℓ) (Fin k) ℝ) (Ω : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (R : Matrix (Fin k) (Fin q) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Ch08.emdAsympVar (gmmEffVar Q Ω) R

/-! ### Internal Matrix, Measurability, and Convergence Helpers -/

private lemma mulVec_dotProduct_transpose {d₁ d₂ : ℕ}
    (A : Matrix (Fin d₁) (Fin d₂) ℝ) (u : Fin d₂ → ℝ) (v : Fin d₁ → ℝ) :
    (A *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (Aᵀ *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma dotProduct_mulVec_symm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsSymm) (u v : Fin d → ℝ) :
    u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
  rw [dotProduct_comm, mulVec_dotProduct_transpose, hA.eq]

private lemma isSymm_of_posDef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    A.IsSymm := by
  rw [Matrix.IsSymm, ← conjTranspose_eq_transpose_of_trivial]
  exact hA.isHermitian

private lemma posDef_quad {d₁ d₂ : ℕ} {W : Matrix (Fin d₁) (Fin d₁) ℝ}
    {A : Matrix (Fin d₁) (Fin d₂) ℝ} (hW : W.PosDef) (hA : Function.Injective A.mulVec) :
    (Aᵀ * W * A).PosDef := by
  have h := hW.conjTranspose_mul_mul_same hA
  rwa [conjTranspose_eq_transpose_of_trivial] at h

private lemma continuous_matMul_ch13 {a b c : ℕ} :
    Continuous (fun p : Matrix (Fin a) (Fin b) ℝ × Matrix (Fin b) (Fin c) ℝ => p.1 * p.2) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [Matrix.mul_apply]
  refine continuous_finsetSum Finset.univ fun m _ => ?_
  fun_prop

private lemma tendstoInMeasure_matMul_ch13 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a b c : ℕ} {A : ℕ → Ω → Matrix (Fin a) (Fin b) ℝ} {B : ℕ → Ω → Matrix (Fin b) (Fin c) ℝ}
    {A₀ : Matrix (Fin a) (Fin b) ℝ} {B₀ : Matrix (Fin b) (Fin c) ℝ}
    (hA : TendstoInMeasure P A atTop (fun _ => A₀))
    (hB : TendstoInMeasure P B atTop (fun _ => B₀)) :
    TendstoInMeasure P (fun n ω => A n ω * B n ω) atTop (fun _ => A₀ * B₀) := by
  have hm := tendstoInMeasure_comp_continuousAt_const
    (h := fun p : Matrix (Fin a) (Fin b) ℝ × Matrix (Fin b) (Fin c) ℝ => p.1 * p.2)
    continuous_matMul_ch13.continuousAt (tendstoInMeasure_prodMk_const hA hB)
  exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)

private lemma aemeasurable_mat_entry {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m k : ℕ} {M : Ω → Matrix (Fin m) (Fin k) ℝ} (hM : AEMeasurable M P)
    (a : Fin m) (b : Fin k) :
    AEMeasurable (fun ω => M ω a b) P :=
  (measurable_pi_apply (X := fun _ : Fin k => ℝ) b).comp_aemeasurable
    ((measurable_pi_apply (X := fun _ : Fin m => Fin k → ℝ) a).comp_aemeasurable hM)

private lemma aemeasurable_mat_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d₁ d₂ d₃ : ℕ} {A : Ω → Matrix (Fin d₁) (Fin d₂) ℝ} {B : Ω → Matrix (Fin d₂) (Fin d₃) ℝ}
    (hA : AEMeasurable A P) (hB : AEMeasurable B P) :
    AEMeasurable (fun ω => A ω * B ω) P := by
  refine AEMeasurable.of_eval fun i => AEMeasurable.of_eval fun j => ?_
  simp only [Matrix.mul_apply]
  exact Finset.aemeasurable_fun_sum Finset.univ fun c _ =>
    (aemeasurable_mat_entry hA i c).mul (aemeasurable_mat_entry hB c j)

private lemma aemeasurable_mat_inv {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {M : Ω → Matrix (Fin d) (Fin d) ℝ} (hM : AEMeasurable M P) :
    AEMeasurable (fun ω => (M ω)⁻¹) P := by
  let vecToMat : EuclideanSpace ℝ (Fin d × Fin d) → Matrix (Fin d) (Fin d) ℝ :=
    fun v => Matrix.of fun a b => v (a, b)
  have hvm_cont : Continuous vecToMat :=
    continuous_pi fun a => continuous_pi fun b => PiLp.continuous_apply 2 _ (a, b)
  let M_vec : Ω → EuclideanSpace ℝ (Fin d × Fin d) :=
    fun ω => WithLp.toLp 2 fun p => M ω p.1 p.2
  have hM_vec : AEMeasurable M_vec P :=
    (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
      (AEMeasurable.of_eval fun p => aemeasurable_mat_entry hM p.1 p.2)
  refine AEMeasurable.of_eval fun a => AEMeasurable.of_eval fun b => ?_
  have hinv_meas : Measurable (fun v : EuclideanSpace ℝ (Fin d × Fin d) => (vecToMat v)⁻¹ a b) := by
    have heq : (fun v : EuclideanSpace ℝ (Fin d × Fin d) => (vecToMat v)⁻¹ a b) =
        fun v => ((vecToMat v).det)⁻¹ * (vecToMat v).adjugate a b := by
      ext v; simp [Matrix.inv_def, Ring.inverse_eq_inv]
    rw [heq]
    exact hvm_cont.matrix_det.measurable.inv.mul
      (((continuous_apply b).comp ((continuous_apply a).comp hvm_cont.matrix_adjugate)).measurable)
  have hcomp : (fun ω => (M ω)⁻¹ a b) = (fun v => (vecToMat v)⁻¹ a b) ∘ M_vec := by
    ext ω
    dsimp only [Function.comp_apply]
    have h1 : vecToMat (M_vec ω) = M ω := by ext r s; rfl
    rw [h1]
  rw [hcomp]
  exact hinv_meas.comp_aemeasurable hM_vec

private lemma aemeasurable_sampleCrossMat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m p : ℕ} {U : ℕ → Ω → EuclideanSpace ℝ (Fin m)} {V : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hU : ∀ i, AEMeasurable (U i) P) (hV : ∀ i, AEMeasurable (V i) P) (n : ℕ) :
    AEMeasurable (Ch12.sampleCrossMat U V n) P := by
  refine AEMeasurable.of_eval fun a => AEMeasurable.of_eval fun b => ?_
  simp only [Ch12.sampleCrossMat, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
  exact (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ =>
    ((PiLp.continuous_apply 2 _ a).measurable.comp_aemeasurable (hU i)).mul
      ((PiLp.continuous_apply 2 _ b).measurable.comp_aemeasurable (hV i))).const_mul _

private lemma popCrossMat_transpose_ch13 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m p : ℕ}
    (U₀ : Ω → EuclideanSpace ℝ (Fin m)) (V₀ : Ω → EuclideanSpace ℝ (Fin p)) :
    (Ch12.popCrossMat P U₀ V₀)ᵀ = Ch12.popCrossMat P V₀ U₀ := by
  ext a b
  simp only [Ch12.popCrossMat, Matrix.transpose_apply, Matrix.of_apply]
  exact integral_congr_ae (ae_of_all P fun _ => mul_comm _ _)

private lemma euclideanSpace_sum_apply_ch13 {ι : Type*} {d : ℕ} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d)) (a : Fin d) :
    (∑ i ∈ s, f i).ofLp a = ∑ i ∈ s, (f i).ofLp a := by
  simp

private lemma gmmSampleMoment_eq_sampleCross {Ω : Type*} {k ℓ : ℕ}
    (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ))
    (β : EuclideanSpace ℝ (Fin k)) (n : ℕ) (ω : Ω) :
    (gmmSampleMoment Y X Z β n ω).ofLp =
      (Ch07.sampleCross Z Y n ω).ofLp - Ch12.sampleCrossMat Z X n ω *ᵥ β.ofLp := by
  ext c
  have hsc1 := euclideanSpace_sum_apply_ch13 (Finset.range n)
    (fun i => (Y i ω - ⟪X i ω, β⟫) • Z i ω) c
  have hsc2 := euclideanSpace_sum_apply_ch13 (Finset.range n)
    (fun i => Y i ω • Z i ω) c
  simp only [gmmSampleMoment, Ch07.sampleCross, Pi.sub_apply]
  rw [PiLp.smul_apply, PiLp.smul_apply, hsc1, hsc2]
  simp only [Ch12.sampleCrossMat, PiLp.smul_apply, Matrix.mulVec, dotProduct,
    Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul, Finset.mul_sum,
    Finset.sum_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : ∑ b : Fin k, (n : ℝ)⁻¹ * (Z i ω c * X i ω b) * β b =
      (n : ℝ)⁻¹ * ((∑ b : Fin k, β b * X i ω b) * Z i ω c) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [h2]; ring

/-- ECON Theorem 13.8.
Asymptotic tail-probability convergence `P.real {ω | c < T_n ω} → α` for any test statistic
converging in distribution to `chiSquared d` (`[NeZero d]`) at critical value
`α = 1 - cdf (chiSquared d) c`. -/
theorem tendsto_probReal_gt_of_tendstoInDistribution_chiSquared
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {T : ℕ → Ω → ℝ}
    (hT : TendstoInDistribution T atTop (id : ℝ → ℝ) (fun _ => P)
      (StatLean.MultipleTesting.chiSquared d))
    {c α : ℝ} (hα : α = 1 - ProbabilityTheory.cdf (StatLean.MultipleTesting.chiSquared d) c) :
    Tendsto (fun n => P.real {ω | c < T n ω}) atTop (𝓝 α) := by
  set χ : Measure ℝ := StatLean.MultipleTesting.chiSquared d
  have h1 : ∀ n, IsProbabilityMeasure (P.map (T n)) :=
    fun n => isProbabilityMeasure_map_of_aemeasurable (hT.forall_aemeasurable n)
  have h0 : IsProbabilityMeasure (χ.map (id : ℝ → ℝ)) :=
    isProbabilityMeasure_map_of_aemeasurable hT.aemeasurable_limit
  have hnull_c : (χ.map (id : ℝ → ℝ)) {c} = 0 := by
    rw [Measure.map_id]
    change (ProbabilityTheory.gammaMeasure ((d : ℝ) / 2) (1 / 2)) {c} = 0
    rw [ProbabilityTheory.gammaMeasure, withDensity_apply _ (measurableSet_singleton c),
      Measure.restrict_eq_zero.mpr (measure_singleton c)]
    simp
  have hfr : (((⟨χ.map id, h0⟩ : ProbabilityMeasure ℝ) : Measure ℝ)) (frontier (Iic c)) = 0 := by
    change (χ.map id) (frontier (Iic c)) = 0
    rwa [frontier_Iic]
  have hport := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hT.tendsto hfr
  have ht_le : Tendsto (fun n => P.real {ω | T n ω ≤ c}) atTop (𝓝 ((χ.map id).real (Iic c))) := by
    have hfin : (((⟨χ.map id, h0⟩ : ProbabilityMeasure ℝ) : Measure ℝ)) (Iic c) ≠ ⊤ :=
      measure_ne_top _ _
    have hreal : Tendsto
        (fun n => ((((⟨P.map (T n), h1 n⟩ : ProbabilityMeasure ℝ) : Measure ℝ)) (Iic c)).toReal)
        atTop (𝓝 ((χ.map id).real (Iic c))) := by
      simpa [Measure.real, Function.comp_def] using (ENNReal.tendsto_toReal hfin).comp hport
    refine hreal.congr fun n => ?_
    change ((P.map (T n)) (Iic c)).toReal = P.real {ω | T n ω ≤ c}
    rw [Measure.map_apply_of_aemeasurable (hT.forall_aemeasurable n) measurableSet_Iic,
      ← measureReal_def]
    rfl
  rw [Measure.map_id, ← ProbabilityTheory.cdf_eq_real χ c] at ht_le
  have ht_gt : Tendsto (fun n => 1 - P.real {ω | T n ω ≤ c})
      atTop (𝓝 (1 - ProbabilityTheory.cdf χ c)) :=
    tendsto_const_nhds.sub ht_le
  rw [← hα] at ht_gt
  refine ht_gt.congr fun n => ?_
  have hT_aem : AEMeasurable (T n) P := hT.forall_aemeasurable n
  have hnm : NullMeasurableSet {ω | T n ω ≤ c} P := hT_aem.nullMeasurable measurableSet_Iic
  have hcompl : {ω | c < T n ω} = {ω | T n ω ≤ c}ᶜ := by ext ω; simp [not_le]
  rw [hcompl, probReal_compl_eq_one_sub₀ hnm]

/-- ECON Theorem 13.5.
Positive definite matrix square root properties via `CFC.sqrt`: if `Ω.PosDef`, then
`(CFC.sqrt Ω).PosDef`, `(CFC.sqrt Ω).IsSymm`, `CFC.sqrt Ω * CFC.sqrt Ω = Ω`, and
`(CFC.sqrt Ω)⁻¹ * (CFC.sqrt Ω)⁻¹ = Ω⁻¹`. -/
theorem posDef_sqrt_props {ℓ : ℕ} {Ω : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hΩ : Ω.PosDef) :
    (CFC.sqrt Ω).PosDef ∧
      (CFC.sqrt Ω).IsSymm ∧
      CFC.sqrt Ω * CFC.sqrt Ω = Ω ∧
      (CFC.sqrt Ω)⁻¹ * (CFC.sqrt Ω)⁻¹ = Ω⁻¹ := by
  have hR_pd : (CFC.sqrt Ω).PosDef := Matrix.IsStrictlyPositive.posDef
    ((CStarAlgebra.isStrictlyPositive_iff_isStrictlyPositive_sqrt_and_eq_sqrt_mul_sqrt.mp
      hΩ.isStrictlyPositive).1)
  have hR_symm : (CFC.sqrt Ω).IsSymm := isSymm_of_posDef hR_pd
  have hRR : CFC.sqrt Ω * CFC.sqrt Ω = Ω := CFC.sqrt_mul_sqrt_self Ω hΩ.posSemidef.nonneg
  have hRinv : (CFC.sqrt Ω)⁻¹ * (CFC.sqrt Ω)⁻¹ = Ω⁻¹ := by
    rw [← Matrix.mul_inv_rev, hRR]
  exact ⟨hR_pd, hR_symm, hRR, hRinv⟩

/-! ### Theorem 13.1 (Linear GMM Estimator and Global Quadratic Optimality) -/

/-- ECON Theorem 13.1.
In the linear IV model with positive definite weight matrix `W` and full-column-rank sample
cross-product `Zᵀ * X` (`Function.Injective (Zᵀ * X).mulVec`):
1. `(Xᵀ * Z * W * Zᵀ * X).PosDef`.
2. Orthogonal quadratic decomposition: for every `β : Fin k → ℝ`,
   `gmmCriterionMat X Z Y W β = gmmCriterionMat X Z Y W (gmmLinMat X Z Y W) + n⁻¹ * ((β - gmmLinMat X Z Y W) ⬝ᵥ ((Xᵀ * Z * W * Zᵀ * X) *ᵥ (β - gmmLinMat X Z Y W)))`.
3. `gmmLinMat X Z Y W` is the unique global minimizer of `gmmCriterionMat X Z Y W`. -/
theorem theorem_13_1 {n k ℓ : ℕ}
    (X : Matrix (Fin n) (Fin k) ℝ) (Z : Matrix (Fin n) (Fin ℓ) ℝ)
    (Y : Fin n → ℝ) (W : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (hW : W.PosDef) (hinj : Function.Injective (Zᵀ * X).mulVec) :
    let βhat := gmmLinMat X Z Y W
    let M := Xᵀ * Z * W * Zᵀ * X
    M.PosDef ∧
      (∀ β : Fin k → ℝ,
        gmmCriterionMat X Z Y W β =
          gmmCriterionMat X Z Y W βhat + (n : ℝ)⁻¹ * ((β - βhat) ⬝ᵥ (M *ᵥ (β - βhat)))) ∧
      (∀ β : Fin k → ℝ, gmmCriterionMat X Z Y W βhat ≤ gmmCriterionMat X Z Y W β) ∧
      (∀ β : Fin k → ℝ,
        gmmCriterionMat X Z Y W β = gmmCriterionMat X Z Y W βhat ↔ β = βhat) := by
  intro βhat M
  have hW_symm : W.IsSymm := isSymm_of_posDef hW
  have hM_eq : M = (Zᵀ * X)ᵀ * W * (Zᵀ * X) := by
    dsimp [M]; simp [Matrix.transpose_mul, Matrix.mul_assoc]
  have hM_pd : M.PosDef := by
    rw [hM_eq]; exact posDef_quad hW hinj
  have hM_det : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM_pd.isUnit
  have hfoc : (Xᵀ * Z * W) *ᵥ (Zᵀ *ᵥ (Y - X *ᵥ βhat)) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_sub]
    have h1 : (Xᵀ * Z * W) *ᵥ ((Zᵀ * X) *ᵥ βhat) = M *ᵥ βhat := by
      dsimp [M]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have h2 : M *ᵥ βhat = (Xᵀ * Z * W) *ᵥ (Zᵀ *ᵥ Y) := by
      dsimp [βhat, gmmLinMat]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM_det, Matrix.one_mulVec,
        ← Matrix.mulVec_mulVec]
    rw [h1, h2, sub_self]
  have hdecomp : ∀ β : Fin k → ℝ,
      gmmCriterionMat X Z Y W β =
        gmmCriterionMat X Z Y W βhat + (n : ℝ)⁻¹ * ((β - βhat) ⬝ᵥ (M *ᵥ (β - βhat))) := by
    intro β
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp [gmmCriterionMat, gmmSampleMomentMat]
    · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
      set r_hat : Fin ℓ → ℝ := Zᵀ *ᵥ (Y - X *ᵥ βhat)
      set d : Fin k → ℝ := β - βhat
      have hr_β : Zᵀ *ᵥ (Y - X *ᵥ β) = r_hat - (Zᵀ * X) *ᵥ d := by
        have hsub : Y - X *ᵥ β = (Y - X *ᵥ βhat) - X *ᵥ d := by
          dsimp [d]; rw [Matrix.mulVec_sub]; abel
        rw [hsub, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
      have hcrit : ∀ b : Fin k → ℝ,
          gmmCriterionMat X Z Y W b =
            (n : ℝ)⁻¹ * ((Zᵀ *ᵥ (Y - X *ᵥ b)) ⬝ᵥ (W *ᵥ (Zᵀ *ᵥ (Y - X *ᵥ b)))) := by
        intro b
        dsimp [gmmCriterionMat, gmmSampleMomentMat]
        rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        field_simp [hn0]
      rw [hcrit β, hcrit βhat, hr_β]
      have hcross1 : ((Zᵀ * X) *ᵥ d) ⬝ᵥ (W *ᵥ r_hat) = 0 := by
        rw [mulVec_dotProduct_transpose]
        have htr : (Zᵀ * X)ᵀ = Xᵀ * Z := by simp [Matrix.transpose_mul]
        have hfoc' : (Xᵀ * Z) *ᵥ (W *ᵥ r_hat) = 0 := by
          rw [Matrix.mulVec_mulVec]; exact hfoc
        rw [htr, hfoc', dotProduct_zero]
      have hcross2 : r_hat ⬝ᵥ (W *ᵥ ((Zᵀ * X) *ᵥ d)) = 0 := by
        rw [dotProduct_mulVec_symm hW_symm, hcross1]
      have hquad_d : ((Zᵀ * X) *ᵥ d) ⬝ᵥ (W *ᵥ ((Zᵀ * X) *ᵥ d)) = d ⬝ᵥ (M *ᵥ d) := by
        rw [mulVec_dotProduct_transpose, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        dsimp [M]
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      rw [Matrix.mulVec_sub W, sub_dotProduct, dotProduct_sub, dotProduct_sub,
        hcross1, hcross2, hquad_d]
      ring
  have hmin : ∀ β : Fin k → ℝ, gmmCriterionMat X Z Y W βhat ≤ gmmCriterionMat X Z Y W β := by
    intro β
    rw [hdecomp β]
    have hnn1 : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
    have hnn2 : 0 ≤ (β - βhat) ⬝ᵥ (M *ᵥ (β - βhat)) := by
      simpa [star_trivial] using hM_pd.posSemidef.dotProduct_mulVec_nonneg (β - βhat)
    linarith [mul_nonneg hnn1 hnn2]
  refine ⟨hM_pd, hdecomp, hmin, fun β => ?_⟩
  constructor
  · intro heq
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have h0 : Zᵀ * X = 0 := by ext a b; simp [Matrix.mul_apply]
      have hmul : (Zᵀ * X) *ᵥ β = (Zᵀ * X) *ᵥ βhat := by rw [h0]; simp
      exact hinj hmul
    · have hn_inv_pos : 0 < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hn_pos)
      rw [hdecomp β] at heq
      have hprod0 : (n : ℝ)⁻¹ * ((β - βhat) ⬝ᵥ (M *ᵥ (β - βhat))) = 0 := by linarith
      have hquad0 : (β - βhat) ⬝ᵥ (M *ᵥ (β - βhat)) = 0 :=
        (mul_eq_zero.mp hprod0).resolve_left hn_inv_pos.ne'
      by_contra hne
      have hp : 0 < (β - βhat) ⬝ᵥ (M *ᵥ (β - βhat)) := by
        simpa [star_trivial] using hM_pd.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
      linarith
  · intro hβ
    rw [hβ]

/-! ### Theorem 13.2 (2SLS and Just-Identified IV Specializations) -/

/-- ECON Theorem 13.2.
Specializations of the closed-form linear GMM estimator `gmmLinMat`:
1. When `W = (Zᵀ * Z)⁻¹` (under `IsUnit (Zᵀ * Z).det` and
   `IsUnit (Xᵀ * Z * (Zᵀ * Z)⁻¹ * Zᵀ * X).det`), `gmmLinMat X Z Y (Zᵀ * Z)⁻¹ = Ch12.twoSLSMat X Z Y`.
2. In the just-identified case `ℓ = k`, if `IsUnit W.det` and `IsUnit (Zᵀ * X).det`, then
   `IsUnit (Xᵀ * Z * W * Zᵀ * X).det` and `gmmLinMat X Z Y W = Ch12.ivMat X Z Y`
   (`= (Zᵀ * X)⁻¹ *ᵥ (Zᵀ *ᵥ Y)`). -/
theorem theorem_13_2 :
    (∀ {n k ℓ : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (Z : Matrix (Fin n) (Fin ℓ) ℝ) (Y : Fin n → ℝ),
      IsUnit (Zᵀ * Z).det →
      IsUnit (Xᵀ * Z * (Zᵀ * Z)⁻¹ * Zᵀ * X).det →
      gmmLinMat X Z Y (Zᵀ * Z)⁻¹ = Ch12.twoSLSMat X Z Y) ∧
    (∀ {n k : ℕ} (X Z : Matrix (Fin n) (Fin k) ℝ) (Y : Fin n → ℝ) (W : Matrix (Fin k) (Fin k) ℝ),
      IsUnit W.det →
      IsUnit (Zᵀ * X).det →
      IsUnit (Xᵀ * Z * W * Zᵀ * X).det ∧
        gmmLinMat X Z Y W = Ch12.ivMat X Z Y) := by
  refine ⟨fun X Z Y _ _ => rfl, fun X Z Y W hW hZX => ?_⟩
  have hXZ_eq : Xᵀ * Z = (Zᵀ * X)ᵀ := by simp [Matrix.transpose_mul]
  have hXZ : IsUnit (Xᵀ * Z).det := by rw [hXZ_eq, Matrix.det_transpose]; exact hZX
  have hM : IsUnit (Xᵀ * Z * W * Zᵀ * X).det := by
    have hassoc : Xᵀ * Z * W * Zᵀ * X = (Xᵀ * Z) * W * (Zᵀ * X) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, Matrix.det_mul, Matrix.det_mul]
    exact (hXZ.mul hW).mul hZX
  refine ⟨hM, ?_⟩
  have hmul : (Xᵀ * Z * W * Zᵀ * X) *ᵥ Ch12.ivMat X Z Y = (Xᵀ * Z * W * Zᵀ) *ᵥ Y := by
    dsimp [Ch12.ivMat]
    have ha : (Xᵀ * Z * W * Zᵀ * X) *ᵥ ((Zᵀ * X)⁻¹ *ᵥ (Zᵀ *ᵥ Y)) =
        (Xᵀ * Z * W) *ᵥ (((Zᵀ * X) * (Zᵀ * X)⁻¹) *ᵥ (Zᵀ *ᵥ Y)) := by
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [ha, Matrix.mul_nonsing_inv _ hZX, Matrix.one_mulVec, Matrix.mulVec_mulVec]
  dsimp [gmmLinMat]
  rw [← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM, Matrix.one_mulVec]

/-! ### Theorem 13.3 (Asymptotic Distribution of Linear GMM Estimator) -/

private lemma posDef_gmmSandwich {k ℓ : ℕ}
    {Q : Matrix (Fin ℓ) (Fin k) ℝ} {W Ω : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hQ : Function.Injective Q.mulVec) (hW : W.PosDef) (hΩ : Ω.PosDef) :
    (Qᵀ * W * Q).PosDef ∧ (gmmSandwich Q W Ω).PosDef := by
  have hM_pd : (Qᵀ * W * Q).PosDef := posDef_quad hW hQ
  have hM_det : IsUnit (Qᵀ * W * Q).det := (Matrix.isUnit_iff_isUnit_det _).mp hM_pd.isUnit
  have hW_symm : W.IsSymm := isSymm_of_posDef hW
  have hMinv_symm : ((Qᵀ * W * Q)⁻¹).IsSymm := isSymm_of_posDef hM_pd.inv
  set G : Matrix (Fin k) (Fin ℓ) ℝ := (Qᵀ * W * Q)⁻¹ * Qᵀ * W
  have hGQ : G * Q = 1 := by
    dsimp [G]
    have ha : (Qᵀ * W * Q)⁻¹ * Qᵀ * W * Q = (Qᵀ * W * Q)⁻¹ * (Qᵀ * W * Q) := by
      simp only [Matrix.mul_assoc]
    rw [ha, Matrix.nonsing_inv_mul _ hM_det]
  have hinj_GT : Function.Injective Gᵀ.mulVec := by
    intro u v huv
    have hsub : Gᵀ *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    have h1 : Qᵀ *ᵥ (Gᵀ *ᵥ (u - v)) = 0 := by rw [hsub, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hGQ, Matrix.transpose_one,
      Matrix.one_mulVec] at h1
    exact sub_eq_zero.mp h1
  have hpd := posDef_quad hΩ hinj_GT
  rw [Matrix.transpose_transpose] at hpd
  have hGT : Gᵀ = W * Q * (Qᵀ * W * Q)⁻¹ := by
    dsimp [G]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hW_symm.eq, hMinv_symm.eq,
      Matrix.transpose_transpose, ← Matrix.mul_assoc]
  have hV_eq : G * Ω * Gᵀ = gmmSandwich Q W Ω := by
    rw [hGT]
    dsimp [G, gmmSandwich]
    simp only [Matrix.mul_assoc]
  rw [hV_eq] at hpd
  exact ⟨hM_pd, hpd⟩

/-- ECON Theorem 13.3.
Asymptotic Distribution of the Linear GMM Estimator: under `Ch12.Assumption12_2 P Y X Z β` and
weight matrices `What_n →p W` with `W.PosDef` (including fixed `What_n = fun _ => W`):
1. `(Qᵀ * W * Q).PosDef` and `(gmmSandwich Q W Ω).PosDef`.
2. `gmmEstimator Y X Z What` is consistent (`→p β`) and a.e.-measurable for each `n`.
3. `√n • (gmmEstimator Y X Z What n ω - β) →d N(0, gmmSandwich Q W Ω)`, where `Q = E[Z X']`
   and `Ω = E[Z Z' e²]`. -/
theorem theorem_13_3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k ℓ : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)} {β : EuclideanSpace ℝ (Fin k)}
    (h : Ch12.Assumption12_2 P Y X Z β)
    {What : ℕ → Ω → Matrix (Fin ℓ) (Fin ℓ) ℝ} {W : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hW_aem : ∀ n, AEMeasurable (What n) P)
    (hW_inm : TendstoInMeasure P What atTop (fun _ => W))
    (hW_pd : W.PosDef) :
    let Q := Ch12.popCrossMat P (Z 0) (X 0)
    let Ω_mat := Ch12.scoreCov2SLS P (Y 0) (X 0) (Z 0) β
    (Qᵀ * W * Q).PosDef ∧
      (gmmSandwich Q W Ω_mat).PosDef ∧
      (∀ n, AEMeasurable (gmmEstimator Y X Z What n) P) ∧
      TendstoInMeasure P (gmmEstimator Y X Z What) atTop (fun _ => β) ∧
      (∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
        {Y_lim : Ω' → EuclideanSpace ℝ (Fin k)},
        HasLaw Y_lim (multivariateGaussian 0 (gmmSandwich Q W Ω_mat)) P' →
        TendstoInDistribution
          (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (gmmEstimator Y X Z What n ω - β))
          atTop Y_lim (fun _ => P) P') := by
  intro Q Ω_mat
  have h1 := h.toAssumption12_1
  obtain ⟨_, _, hQXZ_inm, hQZX_inm, hQZY_inm, hQZe_inm, _, _, _⟩ := Ch12.theorem_12_1 h1
  have hQ_inj : Function.Injective Q.mulVec :=
    (Ch07.matrix_rank_eq_iff_injective_mulVec Q).mp h.rank_QZX
  obtain ⟨hM_pd, hV_pd⟩ := posDef_gmmSandwich hQ_inj hW_pd h.posDef_Ω
  have hQXZ_eq : Ch12.popCrossMat P (X 0) (Z 0) = Qᵀ :=
    (popCrossMat_transpose_ch13 P (Z 0) (X 0)).symm
  rw [hQXZ_eq] at hQXZ_inm
  set M := Qᵀ * W * Q
  have hM_det : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM_pd.isUnit
  let Mhat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ :=
    fun n ω => Ch12.sampleCrossMat X Z n ω * What n ω * Ch12.sampleCrossMat Z X n ω
  have hMhat_inm : TendstoInMeasure P Mhat atTop (fun _ => M) :=
    tendstoInMeasure_matMul_ch13 (tendstoInMeasure_matMul_ch13 hQXZ_inm hW_inm) hQZX_inm
  have hMinv_inm : TendstoInMeasure P (fun n ω => (Mhat n ω)⁻¹) atTop (fun _ => M⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
      (Ch07.continuousAt_inv_of_posDef hM_pd) hMhat_inm
  let Ghat : ℕ → Ω → Matrix (Fin k) (Fin ℓ) ℝ :=
    fun n ω => (Mhat n ω)⁻¹ * Ch12.sampleCrossMat X Z n ω * What n ω
  set G : Matrix (Fin k) (Fin ℓ) ℝ := M⁻¹ * Qᵀ * W
  have hGhat_inm : TendstoInMeasure P Ghat atTop (fun _ => G) :=
    tendstoInMeasure_matMul_ch13 (tendstoInMeasure_matMul_ch13 hMinv_inm hQXZ_inm) hW_inm
  -- Measurability of Ghat and gmmEstimator
  have hY_aem : ∀ i, AEMeasurable (Y i) P :=
    fun i => ((h.ident i).comp measurable_fst).aemeasurable_fst
  have hX_aem : ∀ i, AEMeasurable (X i) P :=
    fun i => ((h.ident i).comp (measurable_fst.comp measurable_snd)).aemeasurable_fst
  have hZ_aem : ∀ i, AEMeasurable (Z i) P :=
    fun i => ((h.ident i).comp (measurable_snd.comp measurable_snd)).aemeasurable_fst
  have hGhat_aem : ∀ n, AEMeasurable (Ghat n) P := fun n => by
    have hXZ_aem := aemeasurable_sampleCrossMat hX_aem hZ_aem n
    have hZX_aem := aemeasurable_sampleCrossMat hZ_aem hX_aem n
    have hM_aem := aemeasurable_mat_mul (aemeasurable_mat_mul hXZ_aem (hW_aem n)) hZX_aem
    exact aemeasurable_mat_mul (aemeasurable_mat_mul (aemeasurable_mat_inv hM_aem) hXZ_aem)
      (hW_aem n)
  let matToVec : Matrix (Fin k) (Fin ℓ) ℝ → EuclideanSpace ℝ (Fin k × Fin ℓ) :=
    fun A => WithLp.toLp 2 fun p => A p.1 p.2
  have hB_inm : TendstoInMeasure P (fun n ω => matToVec (Ghat n ω)) atTop (fun _ => matToVec G) := by
    rw [tendstoInMeasure_euclideanSpace_iff_coord]
    intro p
    exact (Ch07.tendstoInMeasure_matrix_iff_entry.mp hGhat_inm) p.1 p.2
  have hB_aem : ∀ n, AEMeasurable (fun ω => matToVec (Ghat n ω)) P := fun n =>
    (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
      (AEMeasurable.of_eval fun p => aemeasurable_mat_entry (hGhat_aem n) p.1 p.2)
  let action : EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin k × Fin ℓ) →
      EuclideanSpace ℝ (Fin k) :=
    fun p => WithLp.toLp 2 ((Matrix.of fun a b => p.2 (a, b)) *ᵥ p.1.ofLp)
  have hact_cont : Continuous action := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => ?_)
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    exact continuous_finsetSum Finset.univ fun b _ =>
      ((PiLp.continuous_apply 2 _ (a, b)).comp continuous_snd).mul
        ((PiLp.continuous_apply 2 _ b).comp continuous_fst)
  have hZY_aem : ∀ n, AEMeasurable (Ch07.sampleCross Z Y n) P := fun n =>
    (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ =>
      (hY_aem i).smul (hZ_aem i)).const_smul (n : ℝ)⁻¹
  have hgmm_aem : ∀ n, AEMeasurable (gmmEstimator Y X Z What n) P := fun n =>
    (hact_cont.measurable.comp_aemeasurable ((hZY_aem n).prodMk (hB_aem n))).congr
      (ae_of_all P fun ω => by
        ext a; simp [gmmEstimator, Ghat, Mhat, action, matToVec, Matrix.mulVec, dotProduct])
  -- Consistency gmmEstimator →p β
  have hZY_decomp : ∀ n ω, (Ch07.sampleCross Z Y n ω).ofLp =
      Ch12.sampleCrossMat Z X n ω *ᵥ β.ofLp +
        (Ch07.sampleCross Z (Ch12.structError Y X β) n ω).ofLp := by
    intro n ω
    have hg := gmmSampleMoment_eq_sampleCross Y X Z β n ω
    have hgm : gmmSampleMoment Y X Z β n ω = Ch07.sampleCross Z (Ch12.structError Y X β) n ω := rfl
    rw [hgm] at hg
    ext c
    have hc := congrFun hg c
    simp only [Pi.sub_apply, Pi.add_apply] at hc ⊢
    linarith
  have hQZY_pop : (Ch07.popCross P (Z 0) (Y 0)).ofLp = Q *ᵥ β.ofLp := by
    ext c
    have hex := h.exog c
    have hZY_int : Integrable (fun ω => Z 0 ω c * Y 0 ω) P :=
      (h1.memLp_Z.eval_piLp c).integrable_mul h1.memLp_Y₁
    have hZX_int : ∀ b : Fin k, Integrable (fun ω => Z 0 ω c * X 0 ω b) P :=
      fun b => (h1.memLp_Z.eval_piLp c).integrable_mul (h1.memLp_X.eval_piLp b)
    have hsum_int : Integrable (fun ω => ∑ b : Fin k, β b * (Z 0 ω c * X 0 ω b)) P :=
      integrable_finsetSum Finset.univ fun b _ => (hZX_int b).const_mul (β b)
    have hpt : (fun ω => Z 0 ω c * (Y 0 ω - ⟪X 0 ω, β⟫)) =
        fun ω => Z 0 ω c * Y 0 ω - ∑ b : Fin k, β b * (Z 0 ω c * X 0 ω b) := by
      ext ω
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_sub, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [hpt, integral_sub hZY_int hsum_int,
      integral_finsetSum Finset.univ fun b _ => (hZX_int b).const_mul (β b)] at hex
    have h2_eq : (∑ b : Fin k, ∫ ω, β b * (Z 0 ω c * X 0 ω b) ∂P) =
        ∑ b : Fin k, (∫ ω, Z 0 ω c * X 0 ω b ∂P) * β b := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [integral_const_mul, mul_comm]
    rw [h2_eq] at hex
    dsimp [Ch07.popCross, Q, Ch12.popCrossMat, Matrix.mulVec, dotProduct]
    linarith [hex]
  have hgmm_inm : TendstoInMeasure P (gmmEstimator Y X Z What) atTop (fun _ => β) := by
    have hm := tendstoInMeasure_comp_continuousAt_const (h := action) hact_cont.continuousAt
      (tendstoInMeasure_prodMk_const hQZY_inm hB_inm)
    have hlim_β : action (Ch07.popCross P (Z 0) (Y 0), matToVec G) = β := by
      ext a
      have hGQ : G * Q = 1 := by
        dsimp [G, M]
        have ha : (Qᵀ * W * Q)⁻¹ * Qᵀ * W * Q = (Qᵀ * W * Q)⁻¹ * (Qᵀ * W * Q) := by
          simp only [Matrix.mul_assoc]
        rw [ha, Matrix.nonsing_inv_mul _ hM_det]
      have hmat : (Matrix.of fun r s => matToVec G (r, s)) = G := by ext r s; rfl
      dsimp only [action]
      rw [hmat, hQZY_pop, Matrix.mulVec_mulVec, hGQ, Matrix.one_mulVec]
    rw [hlim_β] at hm
    exact hm.congr (fun n => Eventually.of_forall fun ω => by
      ext a; simp [gmmEstimator, Ghat, Mhat, action, matToVec, Matrix.mulVec, dotProduct])
      (Eventually.of_forall fun _ => rfl)
  refine ⟨hM_pd, hV_pd, hgmm_aem, hgmm_inm, fun {Ω'} _ {P'} _ {Y_lim} hY_lim => ?_⟩
  -- Asymptotic normality via score CLT + Slutsky
  let P_sc : Measure (EuclideanSpace ℝ (Fin ℓ)) := multivariateGaussian 0 Ω_mat
  have hU_law : HasLaw (id : EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin ℓ)) P_sc P_sc :=
    ⟨aemeasurable_id, Measure.map_id⟩
  let S : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ) :=
    fun n ω => (Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, Ch12.structError Y X β i ω • Z i ω
  have hS_clt : TendstoInDistribution S atTop id (fun _ => P) P_sc :=
    (Ch12.theorem_12_2.{_, 0, 0} h).2.2.1 hU_law
  have hprod_clt := hS_clt.continuous_comp_prodMk_of_tendstoInMeasure_const hact_cont hB_inm hB_aem
  let R_rem : ℕ → Ω → EuclideanSpace ℝ (Fin k) := fun n ω =>
    Real.sqrt (n : ℝ) • (gmmEstimator Y X Z What n ω - β) -
      action (S n ω, matToVec (Ghat n ω))
  have hdet_M_inm : TendstoInMeasure P (fun n ω => (Mhat n ω).det) atTop (fun _ => M.det) :=
    tendstoInMeasure_comp_continuousAt_const (h := Matrix.det)
      continuous_id.matrix_det.continuousAt hMhat_inm
  have hR_inm : TendstoInMeasure P R_rem atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hbad := (tendstoInMeasure_iff_norm.mp hdet_M_inm) (M.det / 2) (half_pos hM_pd.det_pos)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbad
      (fun _ => zero_le) fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hempty : {ω : Ω | ε ≤ ‖R_rem 0 ω - 0‖} = ∅ := by
        ext ω; simp [R_rem, S, action, matToVec, hε.not_ge]
      rw [hempty, measure_empty]; exact zero_le
    · refine measure_mono fun ω hω => ?_
      by_contra hlt
      have hclose : |(Mhat n ω).det - M.det| < M.det / 2 := by
        simpa [Real.norm_eq_abs] using not_le.mp hlt
      have hdet_pos : 0 < (Mhat n ω).det := by linarith [(abs_lt.mp hclose).1, hM_pd.det_pos]
      have hdet_u : IsUnit (Mhat n ω).det := Ne.isUnit hdet_pos.ne'
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
      have hdiff_β : gmmEstimator Y X Z What n ω - β =
          WithLp.toLp 2 (Ghat n ω *ᵥ (Ch07.sampleCross Z (Ch12.structError Y X β) n ω).ofLp) := by
        ext a
        simp only [gmmEstimator, Ghat, Mhat, PiLp.sub_apply]
        change (Ghat n ω *ᵥ (Ch07.sampleCross Z Y n ω).ofLp) a - β a = _
        have hG_ZX : Ghat n ω * Ch12.sampleCrossMat Z X n ω = 1 := by
          dsimp [Ghat, Mhat]
          have ha : (Mhat n ω)⁻¹ * Ch12.sampleCrossMat X Z n ω * What n ω *
              Ch12.sampleCrossMat Z X n ω = (Mhat n ω)⁻¹ * Mhat n ω := by
            dsimp [Mhat]; simp only [Matrix.mul_assoc]
          rw [ha, Matrix.nonsing_inv_mul _ hdet_u]
        rw [hZY_decomp n ω, Matrix.mulVec_add, Matrix.mulVec_mulVec, hG_ZX, Matrix.one_mulVec,
          Pi.add_apply, add_sub_cancel_left]
      have hsqrt_scale : Real.sqrt (n : ℝ) • Ch07.sampleCross Z (Ch12.structError Y X β) n ω =
          S n ω := by
        ext c
        have hsc := euclideanSpace_sum_apply_ch13 (Finset.range n)
          (fun i => Ch12.structError Y X β i ω • Z i ω) c
        simp only [Ch07.sampleCross, S, PiLp.smul_apply, hsc, smul_eq_mul]
        have hp : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
        have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
          Real.mul_self_sqrt (Nat.cast_nonneg n)
        have hsq : Real.sqrt (n : ℝ) * (n : ℝ)⁻¹ = (Real.sqrt (n : ℝ))⁻¹ := by
          field_simp [hn0, hp.ne']
          linarith
        rw [← mul_assoc, hsq]
      have hR0 : R_rem n ω = 0 := by
        dsimp [R_rem]
        rw [hdiff_β, ← hsqrt_scale]
        ext a
        simp only [action, matToVec, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
          Matrix.of_apply, Matrix.mulVec, dotProduct]
        change Real.sqrt (n : ℝ) *
            (∑ c : Fin ℓ, Ghat n ω a c * Ch07.sampleCross Z (Ch12.structError Y X β) n ω c) -
            ∑ c : Fin ℓ, Ghat n ω a c *
              (Real.sqrt (n : ℝ) * Ch07.sampleCross Z (Ch12.structError Y X β) n ω c) = 0
        rw [Finset.mul_sum]
        have hs : (∑ c : Fin ℓ, Real.sqrt (n : ℝ) *
            (Ghat n ω a c * Ch07.sampleCross Z (Ch12.structError Y X β) n ω c)) =
            ∑ c : Fin ℓ, Ghat n ω a c *
              (Real.sqrt (n : ℝ) * Ch07.sampleCross Z (Ch12.structError Y X β) n ω c) :=
          Finset.sum_congr rfl fun c _ => by ring
        rw [hs, sub_self]
      simp [hR0, hε.not_ge] at hω
  have hR_aem : ∀ n, AEMeasurable (R_rem n) P := fun n =>
    (((hgmm_aem n).sub_const β).const_smul (Real.sqrt (n : ℝ))).sub
      (hprod_clt.forall_aemeasurable n)
  have hsum_clt := hprod_clt.add_of_tendstoInMeasure_const hR_inm hR_aem
  have hlhs_eq : (fun n => (fun ω => action (S n ω, matToVec (Ghat n ω))) + R_rem n) =
      fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (gmmEstimator Y X Z What n ω - β) := by
    ext n ω a; simp [R_rem]
  rw [hlhs_eq] at hsum_clt
  let L : EuclideanSpace ℝ (Fin ℓ) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    ProbabilityTheory.matrixToEuclideanCLMRect G
  have hlim_eq : (fun w : EuclideanSpace ℝ (Fin ℓ) => action (id w, matToVec G) + 0) = L := by
    ext w a
    simp only [action, matToVec, L, id_eq, add_zero, ProbabilityTheory.ofLp_matrixToEuclideanCLMRect]
    rfl
  rw [hlim_eq] at hsum_clt
  have hW_symm : W.IsSymm := isSymm_of_posDef hW_pd
  have hMinv_symm : (M⁻¹).IsSymm := isSymm_of_posDef hM_pd.inv
  have hG_tr : Gᵀ = W * Q * M⁻¹ := by
    dsimp [G]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hW_symm.eq, hMinv_symm.eq,
      Matrix.transpose_transpose, ← Matrix.mul_assoc]
  have hV_eq : G * Ω_mat * Gᵀ = gmmSandwich Q W Ω_mat := by
    rw [hG_tr]
    dsimp [G, gmmSandwich, M]
    simp only [Matrix.mul_assoc]
  have hmap_law : P_sc.map L = P'.map Y_lim := by
    dsimp [P_sc]
    rw [multivariateGaussian_map_clm L 0 h.posDef_Ω.posSemidef, map_zero,
      clmToMatrix_matrixToEuclideanCLMRect, hV_eq, hY_lim.map_eq]
  have : IsProbabilityMeasure (P_sc.map L) :=
    isProbabilityMeasure_map_of_aemeasurable hsum_clt.aemeasurable_limit
  have : IsProbabilityMeasure (P'.map Y_lim) :=
    isProbabilityMeasure_map_of_aemeasurable hY_lim.aemeasurable
  refine ⟨hsum_clt.forall_aemeasurable, hY_lim.aemeasurable, ?_⟩
  have hpt : (⟨P_sc.map L, inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin k))) =
      ⟨P'.map Y_lim, inferInstance⟩ := Subtype.ext hmap_law
  rw [← hpt]
  exact hsum_clt.tendsto

/-- ECON Theorem 13.3.
Scale invariance of the sample linear GMM estimator: replacing the weight matrix `What n ω` by
`c n • What n ω` with `c n ≠ 0` leaves `gmmEstimator` unchanged. -/
theorem theorem_13_3_gmmEstimator_smul {Ω : Type*} {k ℓ : ℕ}
    (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ))
    (What : ℕ → Ω → Matrix (Fin ℓ) (Fin ℓ) ℝ) (c : ℕ → ℝ) (hc : ∀ n, c n ≠ 0)
    (n : ℕ) (ω : Ω) :
    gmmEstimator Y X Z (fun m ω' => c m • What m ω') n ω = gmmEstimator Y X Z What n ω := by
  simp only [gmmEstimator, Matrix.mul_smul, Matrix.smul_mul, Ch07.matrix_smul_inv (hc n),
    smul_smul, mul_inv_cancel₀ (hc n), one_smul]

/-- ECON Theorem 13.3.
Rescaled-weight version of `theorem_13_3` (weights with `c_n Ŵ →p W > 0`): if
`c n • What n →p W` with `W.PosDef` for nonzero scalars `c n`, then `gmmEstimator Y X Z What`
is consistent and `√n • (gmmEstimator Y X Z What n ω - β) →d N(0, gmmSandwich Q W Ω)`. -/
theorem theorem_13_3_rescaled {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {k ℓ : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)} {β : EuclideanSpace ℝ (Fin k)}
    (h : Ch12.Assumption12_2 P Y X Z β)
    {What : ℕ → Ω → Matrix (Fin ℓ) (Fin ℓ) ℝ} {W : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (c : ℕ → ℝ) (hc : ∀ n, c n ≠ 0)
    (hW_aem : ∀ n, AEMeasurable (What n) P)
    (hW_inm : TendstoInMeasure P (fun n ω => c n • What n ω) atTop (fun _ => W))
    (hW_pd : W.PosDef) :
    let Q := Ch12.popCrossMat P (Z 0) (X 0)
    let Ω_mat := Ch12.scoreCov2SLS P (Y 0) (X 0) (Z 0) β
    TendstoInMeasure P (gmmEstimator Y X Z What) atTop (fun _ => β) ∧
      (∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
        {Y_lim : Ω' → EuclideanSpace ℝ (Fin k)},
        HasLaw Y_lim (multivariateGaussian 0 (gmmSandwich Q W Ω_mat)) P' →
        TendstoInDistribution
          (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (gmmEstimator Y X Z What n ω - β))
          atTop Y_lim (fun _ => P) P') := by
  intro Q Ω_mat
  have heq : gmmEstimator Y X Z (fun m ω' => c m • What m ω') = gmmEstimator Y X Z What :=
    funext fun n => funext fun ω => theorem_13_3_gmmEstimator_smul Y X Z What c hc n ω
  have haem : ∀ n, AEMeasurable (fun ω => c n • What n ω) P :=
    fun n => (hW_aem n).const_smul (c n)
  refine ⟨?_, fun hY => ?_⟩
  · have h1 := (theorem_13_3.{_, 0} h haem hW_inm hW_pd).2.2.2.1
    rwa [heq] at h1
  · have h1 := (theorem_13_3 h haem hW_inm hW_pd).2.2.2.2 hY
    rwa [heq] at h1

/-! ### Theorem 13.4 (Asymptotic Distribution of Efficient GMM) -/

/-- ECON Theorem 13.4.
Asymptotic Distribution of GMM with Efficient Weight Matrix: under `Ch12.Assumption12_2 P Y X Z β`
and weight matrices `What_n →p Ω⁻¹` (including fixed `What_n = fun _ => Ω⁻¹`), the sandwich
covariance simplifies to `gmmEffVar Q Ω = (Qᵀ * Ω⁻¹ * Q)⁻¹`, which is positive definite, and
`√n • (gmmEstimator Y X Z What n ω - β) →d N(0, (Qᵀ * Ω⁻¹ * Q)⁻¹)`. -/
theorem theorem_13_4 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k ℓ : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)} {β : EuclideanSpace ℝ (Fin k)}
    (h : Ch12.Assumption12_2 P Y X Z β)
    {What : ℕ → Ω → Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hW_aem : ∀ n, AEMeasurable (What n) P)
    (hW_inm : TendstoInMeasure P What atTop
      (fun _ => (Ch12.scoreCov2SLS P (Y 0) (X 0) (Z 0) β)⁻¹)) :
    let Q := Ch12.popCrossMat P (Z 0) (X 0)
    let Ω_mat := Ch12.scoreCov2SLS P (Y 0) (X 0) (Z 0) β
    gmmSandwich Q Ω_mat⁻¹ Ω_mat = gmmEffVar Q Ω_mat ∧
      (gmmEffVar Q Ω_mat).PosDef ∧
      TendstoInMeasure P (gmmEstimator Y X Z What) atTop (fun _ => β) ∧
      (∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
        {Y_lim : Ω' → EuclideanSpace ℝ (Fin k)},
        HasLaw Y_lim (multivariateGaussian 0 (gmmEffVar Q Ω_mat)) P' →
        TendstoInDistribution
          (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (gmmEstimator Y X Z What n ω - β))
          atTop Y_lim (fun _ => P) P') := by
  intro Q Ω_mat
  obtain ⟨hK_pd, _, _, hgmm_inm, hgmm_clt⟩ := theorem_13_3 h hW_aem hW_inm h.posDef_Ω.inv
  have hΩ_det : IsUnit Ω_mat.det := (Matrix.isUnit_iff_isUnit_det _).mp h.posDef_Ω.isUnit
  have hK_det : IsUnit (Qᵀ * Ω_mat⁻¹ * Q).det := (Matrix.isUnit_iff_isUnit_det _).mp hK_pd.isUnit
  have hsw : gmmSandwich Q Ω_mat⁻¹ Ω_mat = gmmEffVar Q Ω_mat := by
    dsimp [gmmSandwich, gmmEffVar]
    have hmid : Qᵀ * Ω_mat⁻¹ * Ω_mat * Ω_mat⁻¹ * Q = Qᵀ * Ω_mat⁻¹ * Q := by
      calc Qᵀ * Ω_mat⁻¹ * Ω_mat * Ω_mat⁻¹ * Q
          = Qᵀ * (Ω_mat⁻¹ * Ω_mat) * Ω_mat⁻¹ * Q := by simp only [Matrix.mul_assoc]
        _ = Qᵀ * Ω_mat⁻¹ * Q := by rw [Matrix.nonsing_inv_mul _ hΩ_det, Matrix.mul_one]
    rw [hmid, Matrix.nonsing_inv_mul _ hK_det, Matrix.one_mul]
  refine ⟨hsw, hK_pd.inv, hgmm_inm, fun hY => ?_⟩
  rw [← hsw] at hY
  exact hgmm_clt hY

/-! ### Theorem 13.5 (Loewner Optimality, Equality, and Strictness of Efficient GMM) -/

/-- ECON Theorem 13.5.
Optimality of Efficient GMM: for `Q : Matrix (Fin ℓ) (Fin k) ℝ` with injective `Q.mulVec` and
positive definite `W, Ω : Matrix (Fin ℓ) (Fin ℓ) ℝ`:
1. Weak Loewner optimality: `(gmmSandwich Q W Ω - gmmEffVar Q Ω).PosSemidef`
   (equivalently `gmmEffVar Q Ω ≤ gmmSandwich Q W Ω`).
2. Equality characterization: `gmmSandwich Q W Ω = gmmEffVar Q Ω` holds if and only if there
   exists an invertible `C : Matrix (Fin k) (Fin k) ℝ` (`IsUnit C.det`) such that
   `Qᵀ * W = C * Qᵀ * Ω⁻¹`.
3. Strict positive definiteness: `(gmmSandwich Q W Ω - gmmEffVar Q Ω).PosDef` holds if and only if
   `LinearMap.range (Ω * W * Q).mulVecLin ⊓ LinearMap.range Q.mulVecLin = ⊥`, which requires
   `2 * k ≤ ℓ`. -/
theorem theorem_13_5 {k ℓ : ℕ}
    (Q : Matrix (Fin ℓ) (Fin k) ℝ) (W Ω : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (hΩ : Ω.PosDef) (hW : W.PosDef) (hQ : Function.Injective Q.mulVec) :
    ((gmmSandwich Q W Ω - gmmEffVar Q Ω).PosSemidef ∧
      gmmEffVar Q Ω ≤ gmmSandwich Q W Ω) ∧
    (gmmSandwich Q W Ω = gmmEffVar Q Ω ↔
      ∃ C : Matrix (Fin k) (Fin k) ℝ, IsUnit C.det ∧ Qᵀ * W = C * Qᵀ * Ω⁻¹) ∧
    ((gmmSandwich Q W Ω - gmmEffVar Q Ω).PosDef ↔
      LinearMap.range (Ω * W * Q).mulVecLin ⊓ LinearMap.range Q.mulVecLin = ⊥) ∧
    (LinearMap.range (Ω * W * Q).mulVecLin ⊓ LinearMap.range Q.mulVecLin = ⊥ → 2 * k ≤ ℓ) := by
  obtain ⟨hR_pd, hR_symm, hRR, hRinv_sq⟩ := posDef_sqrt_props hΩ
  set R := CFC.sqrt Ω
  have hR_det : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR_pd.isUnit
  have hRinv_det : IsUnit R⁻¹.det := (Matrix.isUnit_iff_isUnit_det R⁻¹).mp hR_pd.inv.isUnit
  have hRinv_symm : (R⁻¹).IsSymm := isSymm_of_posDef hR_pd.inv
  have hW_symm : W.IsSymm := isSymm_of_posDef hW
  have hΩinv_symm : (Ω⁻¹).IsSymm := isSymm_of_posDef hΩ.inv
  have hΩ_det : IsUnit Ω.det := (Matrix.isUnit_iff_isUnit_det Ω).mp hΩ.isUnit
  have hW_det : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hW.isUnit
  set M_W := Qᵀ * W * Q
  set M_0 := Qᵀ * Ω⁻¹ * Q
  have hMW_pd : M_W.PosDef := posDef_quad hW hQ
  have hM0_pd : M_0.PosDef := posDef_quad hΩ.inv hQ
  have hMW_det : IsUnit M_W.det := (Matrix.isUnit_iff_isUnit_det _).mp hMW_pd.isUnit
  have hM0_det : IsUnit M_0.det := (Matrix.isUnit_iff_isUnit_det _).mp hM0_pd.isUnit
  have hMWinv_det : IsUnit M_W⁻¹.det := (Matrix.isUnit_iff_isUnit_det _).mp hMW_pd.inv.isUnit
  have hM0inv_det : IsUnit M_0⁻¹.det := (Matrix.isUnit_iff_isUnit_det _).mp hM0_pd.inv.isUnit
  have hMWinv_symm : (M_W⁻¹).IsSymm := isSymm_of_posDef hMW_pd.inv
  have hM0inv_symm : (M_0⁻¹).IsSymm := isSymm_of_posDef hM0_pd.inv
  -- Residual-Gram factorization: Δ = (M_H * F)ᵀ * (M_H * F)
  set F : Matrix (Fin ℓ) (Fin k) ℝ := R * W * Q * M_W⁻¹
  set H : Matrix (Fin ℓ) (Fin k) ℝ := R⁻¹ * Q
  set P_H : Matrix (Fin ℓ) (Fin ℓ) ℝ := H * M_0⁻¹ * Hᵀ
  set M_H : Matrix (Fin ℓ) (Fin ℓ) ℝ := 1 - P_H
  have hHT : Hᵀ = Qᵀ * R⁻¹ := by
    dsimp [H]; rw [Matrix.transpose_mul, hRinv_symm.eq]
  have hHTH : Hᵀ * H = M_0 := by
    rw [hHT]; dsimp [H, M_0]
    calc (Qᵀ * R⁻¹) * (R⁻¹ * Q)
        = Qᵀ * (R⁻¹ * R⁻¹) * Q := by simp only [Matrix.mul_assoc]
      _ = Qᵀ * Ω⁻¹ * Q := by rw [hRinv_sq]
  have hFT : Fᵀ = M_W⁻¹ * Qᵀ * W * R := by
    dsimp [F]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
      hMWinv_symm.eq, hW_symm.eq, hR_symm.eq]
    simp only [Matrix.mul_assoc]
  have hFTH : Fᵀ * H = 1 := by
    rw [hFT]; dsimp [H]
    have ha : M_W⁻¹ * Qᵀ * W * R * (R⁻¹ * Q) = M_W⁻¹ * (Qᵀ * W * (R * R⁻¹) * Q) := by
      simp only [Matrix.mul_assoc]
    rw [ha, Matrix.mul_nonsing_inv R hR_det, Matrix.mul_one, Matrix.nonsing_inv_mul _ hMW_det]
  have hHTF : Hᵀ * F = 1 := by
    have ht := congrArg Matrix.transpose hFTH
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at ht
  have hFTF : Fᵀ * F = gmmSandwich Q W Ω := by
    rw [hFT]; dsimp [F, gmmSandwich, M_W]
    calc (M_W⁻¹ * Qᵀ * W * R) * (R * W * Q * M_W⁻¹)
        = M_W⁻¹ * (Qᵀ * W * (R * R) * W * Q) * M_W⁻¹ := by simp only [Matrix.mul_assoc]
      _ = M_W⁻¹ * (Qᵀ * W * Ω * W * Q) * M_W⁻¹ := by rw [hRR]
  have hPH_symm : P_Hᵀ = P_H := by
    dsimp only [P_H]
    rw [Matrix.transpose_mul (H * M_0⁻¹) Hᵀ, Matrix.transpose_mul H M_0⁻¹,
      Matrix.transpose_transpose H, hM0inv_symm.eq, ← Matrix.mul_assoc]
  have hMH_symm : M_Hᵀ = M_H := by
    change (1 - P_H)ᵀ = 1 - P_H
    rw [Matrix.transpose_sub, Matrix.transpose_one, hPH_symm]
  have hPH_idem : P_H * P_H = P_H := by
    change (H * M_0⁻¹ * Hᵀ) * (H * M_0⁻¹ * Hᵀ) = H * M_0⁻¹ * Hᵀ
    calc (H * M_0⁻¹ * Hᵀ) * (H * M_0⁻¹ * Hᵀ)
        = H * M_0⁻¹ * (Hᵀ * H) * M_0⁻¹ * Hᵀ := by simp only [Matrix.mul_assoc]
      _ = H * (M_0⁻¹ * M_0) * M_0⁻¹ * Hᵀ := by rw [hHTH]; simp only [Matrix.mul_assoc]
      _ = H * M_0⁻¹ * Hᵀ := by rw [Matrix.nonsing_inv_mul _ hM0_det, Matrix.mul_one]
  have hMH_idem : M_H * M_H = M_H := by
    change (1 - P_H) * (1 - P_H) = 1 - P_H
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hPH_idem, sub_self, sub_zero]
  have hGram : (M_H * F)ᵀ * (M_H * F) = gmmSandwich Q W Ω - gmmEffVar Q Ω := by
    calc (M_H * F)ᵀ * (M_H * F)
        = Fᵀ * (M_Hᵀ * M_H) * F := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = Fᵀ * M_H * F := by rw [hMH_symm, hMH_idem]
      _ = Fᵀ * F - (Fᵀ * H) * M_0⁻¹ * (Hᵀ * F) := by
          change Fᵀ * (1 - H * M_0⁻¹ * Hᵀ) * F = _
          rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
          simp only [Matrix.mul_assoc]
      _ = gmmSandwich Q W Ω - gmmEffVar Q Ω := by
          rw [hFTF, hFTH, hHTF, Matrix.one_mul, Matrix.mul_one]
          rfl
  -- 1. PosSemidef and Loewner order
  have hpsd : (gmmSandwich Q W Ω - gmmEffVar Q Ω).PosSemidef := by
    rw [← hGram]
    have hp := Matrix.PosDef.one.posSemidef.conjTranspose_mul_mul_same (M_H * F)
    simpa [conjTranspose_eq_transpose_of_trivial] using hp
  have hle : gmmEffVar Q Ω ≤ gmmSandwich Q W Ω := Matrix.le_iff.mpr hpsd
  -- Helper: M_H *ᵥ y = 0 ↔ ∃ w, y = H *ᵥ w
  have hMH_ker : ∀ y : Fin ℓ → ℝ, M_H *ᵥ y = 0 ↔ ∃ w : Fin k → ℝ, y = H *ᵥ w := by
    intro y
    constructor
    · intro hy
      refine ⟨M_0⁻¹ *ᵥ (Hᵀ *ᵥ y), ?_⟩
      change (1 - H * M_0⁻¹ * Hᵀ) *ᵥ y = 0 at hy
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hy
      conv_lhs => rw [hy]
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    · rintro ⟨w, rfl⟩
      change (1 - H * M_0⁻¹ * Hᵀ) *ᵥ (H *ᵥ w) = 0
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      have hPH_Hw : (H * M_0⁻¹ * Hᵀ) *ᵥ (H *ᵥ w) = H *ᵥ w := by
        calc (H * M_0⁻¹ * Hᵀ) *ᵥ (H *ᵥ w)
            = (H * M_0⁻¹ * (Hᵀ * H)) *ᵥ w := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = (H * (M_0⁻¹ * M_0)) *ᵥ w := by rw [hHTH, Matrix.mul_assoc]
          _ = H *ᵥ w := by rw [Matrix.nonsing_inv_mul _ hM0_det, Matrix.mul_one]
      rw [hPH_Hw, sub_self]
  -- 2. Equality characterization
  have heq_iff : gmmSandwich Q W Ω = gmmEffVar Q Ω ↔
      ∃ C : Matrix (Fin k) (Fin k) ℝ, IsUnit C.det ∧ Qᵀ * W = C * Qᵀ * Ω⁻¹ := by
    constructor
    · intro heq
      have hG0 : (M_H * F)ᵀ * (M_H * F) = 0 := by rw [hGram, heq, sub_self]
      have hMHF0 : M_H * F = 0 := by
        ext i j
        let ej : Fin k → ℝ := fun s => if s = j then 1 else 0
        have hsq0 : ((M_H * F) *ᵥ ej) ⬝ᵥ ((M_H * F) *ᵥ ej) = 0 := by
          calc ((M_H * F) *ᵥ ej) ⬝ᵥ ((M_H * F) *ᵥ ej)
              = ej ⬝ᵥ (((M_H * F)ᵀ * (M_H * F)) *ᵥ ej) := by
                rw [mulVec_dotProduct_transpose, Matrix.mulVec_mulVec]
            _ = 0 := by rw [hG0, Matrix.zero_mulVec, dotProduct_zero]
        have hi_le : (((M_H * F) *ᵥ ej) i) ^ 2 ≤ ((M_H * F) *ᵥ ej) ⬝ᵥ ((M_H * F) *ᵥ ej) := by
          simp only [dotProduct, sq]
          exact Finset.single_le_sum (fun r _ => mul_self_nonneg _) (Finset.mem_univ i)
        rw [hsq0] at hi_le
        have hval0 : ((M_H * F) *ᵥ ej) i = 0 :=
          sq_eq_zero_iff.mp (le_antisymm hi_le (sq_nonneg _))
        have hej_col : ((M_H * F) *ᵥ ej) i = (M_H * F) i j := by
          simp [Matrix.mulVec, dotProduct, ej]
        rwa [← hej_col]
      have hF_eq : F = H * M_0⁻¹ := by
        change (1 - H * M_0⁻¹ * Hᵀ) * F = 0 at hMHF0
        rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hMHF0
        calc F = H * M_0⁻¹ * Hᵀ * F := hMHF0
          _ = H * M_0⁻¹ * (Hᵀ * F) := by simp only [Matrix.mul_assoc]
          _ = H * M_0⁻¹ := by rw [hHTF, Matrix.mul_one]
      have hRF : R * F = Ω * W * Q * M_W⁻¹ := by
        change R * (R * W * Q * M_W⁻¹) = _
        calc R * (R * W * Q * M_W⁻¹)
            = (R * R) * W * Q * M_W⁻¹ := by simp only [Matrix.mul_assoc]
          _ = Ω * W * Q * M_W⁻¹ := by rw [hRR]
      have hRH : R * (H * M_0⁻¹) = Q * M_0⁻¹ := by
        change R * (R⁻¹ * Q * M_0⁻¹) = _
        calc R * (R⁻¹ * Q * M_0⁻¹)
            = (R * R⁻¹) * Q * M_0⁻¹ := by simp only [Matrix.mul_assoc]
          _ = Q * M_0⁻¹ := by rw [Matrix.mul_nonsing_inv R hR_det, Matrix.one_mul]
      have hΩWQ : Ω * W * Q = Q * (M_0⁻¹ * M_W) := by
        have h1 : Ω * W * Q * M_W⁻¹ = Q * M_0⁻¹ := by rw [← hRF, hF_eq, hRH]
        calc Ω * W * Q
            = (Ω * W * Q) * (M_W⁻¹ * M_W) := by
              rw [Matrix.nonsing_inv_mul _ hMW_det, Matrix.mul_one]
          _ = (Ω * W * Q * M_W⁻¹) * M_W := by simp only [Matrix.mul_assoc]
          _ = Q * (M_0⁻¹ * M_W) := by rw [h1, Matrix.mul_assoc]
      have hWQ : W * Q = Ω⁻¹ * Q * (M_0⁻¹ * M_W) := by
        calc W * Q
            = (Ω⁻¹ * Ω) * W * Q := by rw [Matrix.nonsing_inv_mul _ hΩ_det, Matrix.one_mul]
          _ = Ω⁻¹ * (Ω * W * Q) := by simp only [Matrix.mul_assoc]
          _ = Ω⁻¹ * Q * (M_0⁻¹ * M_W) := by rw [hΩWQ]; simp only [Matrix.mul_assoc]
      set C : Matrix (Fin k) (Fin k) ℝ := (M_0⁻¹ * M_W)ᵀ
      have hC_det : IsUnit C.det := by
        dsimp [C]
        rw [Matrix.det_transpose, Matrix.det_mul]
        exact hM0inv_det.mul hMW_det
      refine ⟨C, hC_det, ?_⟩
      have htr := congrArg Matrix.transpose hWQ
      rw [Matrix.transpose_mul, hW_symm.eq] at htr
      rw [htr, Matrix.transpose_mul (Ω⁻¹ * Q) (M_0⁻¹ * M_W), Matrix.transpose_mul Ω⁻¹ Q,
        hΩinv_symm.eq, Matrix.mul_assoc]
    · rintro ⟨C, hC_det, hC_eq⟩
      have hCT_det : IsUnit Cᵀ.det := by rwa [Matrix.det_transpose]
      have hWQ : W * Q = Ω⁻¹ * Q * Cᵀ := by
        have htr := congrArg Matrix.transpose hC_eq
        rw [Matrix.transpose_mul, hW_symm.eq, Matrix.transpose_mul, Matrix.transpose_mul,
          hΩinv_symm.eq, Matrix.transpose_transpose] at htr
        simpa only [Matrix.mul_assoc] using htr
      have hMW_C : M_W = C * M_0 := by
        dsimp [M_W, M_0]
        rw [hC_eq]; simp only [Matrix.mul_assoc]
      have hMWinv_C : M_W⁻¹ = M_0⁻¹ * C⁻¹ := by
        rw [hMW_C, Matrix.mul_inv_rev]
      have hMWinv_CT : M_W⁻¹ = (Cᵀ)⁻¹ * M_0⁻¹ := by
        have ht := congrArg Matrix.transpose hMWinv_C
        rw [hMWinv_symm.eq, Matrix.transpose_mul, hM0inv_symm.eq, Matrix.transpose_nonsing_inv] at ht
        exact ht
      have hmeat : Qᵀ * W * Ω * W * Q = C * M_0 * Cᵀ := by
        calc Qᵀ * W * Ω * W * Q
            = (Qᵀ * W) * Ω * (W * Q) := by simp only [Matrix.mul_assoc]
          _ = (C * Qᵀ * Ω⁻¹) * Ω * (Ω⁻¹ * Q * Cᵀ) := by rw [hC_eq, hWQ]
          _ = C * (Qᵀ * (Ω⁻¹ * Ω) * Ω⁻¹ * Q) * Cᵀ := by simp only [Matrix.mul_assoc]
          _ = C * M_0 * Cᵀ := by
              rw [Matrix.nonsing_inv_mul _ hΩ_det, Matrix.mul_one]
      change M_W⁻¹ * (Qᵀ * W * Ω * W * Q) * M_W⁻¹ = M_0⁻¹
      have hstep_lr : M_W⁻¹ * (Qᵀ * W * Ω * W * Q) * M_W⁻¹ =
          (M_0⁻¹ * C⁻¹) * (C * M_0 * Cᵀ) * ((Cᵀ)⁻¹ * M_0⁻¹) :=
        congrArg₂ (· * ·) (congrArg₂ (· * ·) hMWinv_C hmeat) hMWinv_CT
      calc M_W⁻¹ * (Qᵀ * W * Ω * W * Q) * M_W⁻¹
          = (M_0⁻¹ * C⁻¹) * (C * M_0 * Cᵀ) * ((Cᵀ)⁻¹ * M_0⁻¹) := hstep_lr
        _ = M_0⁻¹ * (C⁻¹ * C) * M_0 * (Cᵀ * (Cᵀ)⁻¹) * M_0⁻¹ := by simp only [Matrix.mul_assoc]
        _ = M_0⁻¹ := by
            rw [Matrix.nonsing_inv_mul C hC_det, Matrix.mul_nonsing_inv Cᵀ hCT_det,
              Matrix.mul_one, Matrix.mul_one, Matrix.nonsing_inv_mul _ hM0_det, Matrix.one_mul]
  -- 3. Injectivity of (Ω * W * Q).mulVec and strictness iff
  have hΩWQ_inj : Function.Injective (Ω * W * Q).mulVec := by
    intro u v huv
    have h0 : (Ω * W * Q) *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    have h1 : (W⁻¹ * Ω⁻¹) *ᵥ ((Ω * W * Q) *ᵥ (u - v)) = 0 := by rw [h0, Matrix.mulVec_zero]
    have h2 : (W⁻¹ * Ω⁻¹) * (Ω * W * Q) = Q := by
      calc (W⁻¹ * Ω⁻¹) * (Ω * W * Q)
          = W⁻¹ * (Ω⁻¹ * Ω) * W * Q := by simp only [Matrix.mul_assoc]
        _ = (W⁻¹ * W) * Q := by
            rw [Matrix.nonsing_inv_mul _ hΩ_det, Matrix.mul_one, Matrix.mul_assoc]
        _ = Q := by rw [Matrix.nonsing_inv_mul _ hW_det, Matrix.one_mul]
    rw [Matrix.mulVec_mulVec, h2] at h1
    exact sub_eq_zero.mp (hQ (h1.trans (Matrix.mulVec_zero Q).symm))
  have hpd_iff : (gmmSandwich Q W Ω - gmmEffVar Q Ω).PosDef ↔
      LinearMap.range (Ω * W * Q).mulVecLin ⊓ LinearMap.range Q.mulVecLin = ⊥ := by
    rw [← hGram]
    have hgram_pd_iff : ((M_H * F)ᵀ * (M_H * F)).PosDef ↔ Function.Injective (M_H * F).mulVec := by
      constructor
      · intro hpd u v huv
        have hsub : (M_H * F) *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
        by_contra hne
        have hp : 0 < (u - v) ⬝ᵥ (((M_H * F)ᵀ * (M_H * F)) *ᵥ (u - v)) := by
          simpa [star_trivial] using hpd.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
        rw [← Matrix.mulVec_mulVec, hsub, Matrix.mulVec_zero, dotProduct_zero] at hp
        exact lt_irrefl 0 hp
      · intro hinj
        have hp := posDef_quad Matrix.PosDef.one hinj
        rwa [Matrix.mul_one] at hp
    rw [hgram_pd_iff]
    constructor
    · intro hinj
      rw [Submodule.eq_bot_iff]
      intro z hz
      rcases hz with ⟨⟨u, rfl⟩, ⟨w, hw⟩⟩
      change (Ω * W * Q) *ᵥ u = 0
      change Q *ᵥ w = (Ω * W * Q) *ᵥ u at hw
      let v : Fin k → ℝ := M_W *ᵥ u
      have hu_v : M_W⁻¹ *ᵥ v = u := by
        dsimp [v]; rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hMW_det, Matrix.one_mulVec]
      have hFv : F *ᵥ v = H *ᵥ w := by
        have hFL : F *ᵥ v = (R * W * Q) *ᵥ u := by
          change (R * W * Q * M_W⁻¹) *ᵥ v = _
          rw [← Matrix.mulVec_mulVec, hu_v]
        rw [hFL]
        change (R * W * Q) *ᵥ u = (R⁻¹ * Q) *ᵥ w
        have hmulR : R *ᵥ ((R * W * Q) *ᵥ u) = R *ᵥ ((R⁻¹ * Q) *ᵥ w) := by
          have hl : R * (R * W * Q) = Ω * W * Q := by
            calc R * (R * W * Q) = (R * R) * W * Q := by simp only [Matrix.mul_assoc]
              _ = Ω * W * Q := by rw [hRR]
          have hr : R * (R⁻¹ * Q) = Q := by
            rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv R hR_det, Matrix.one_mul]
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hl, hr, hw]
        have hinv : ∀ a b : Fin ℓ → ℝ, R *ᵥ a = R *ᵥ b → a = b := fun a b hab => by
          calc a = (R⁻¹ * R) *ᵥ a := by rw [Matrix.nonsing_inv_mul R hR_det, Matrix.one_mulVec]
            _ = R⁻¹ *ᵥ (R *ᵥ a) := (Matrix.mulVec_mulVec _ _ _).symm
            _ = R⁻¹ *ᵥ (R *ᵥ b) := by rw [hab]
            _ = (R⁻¹ * R) *ᵥ b := Matrix.mulVec_mulVec _ _ _
            _ = b := by rw [Matrix.nonsing_inv_mul R hR_det, Matrix.one_mulVec]
        exact hinv _ _ hmulR
      have hMHFv : (M_H * F) *ᵥ v = 0 := by
        rw [← Matrix.mulVec_mulVec, hFv]
        exact (hMH_ker (H *ᵥ w)).mpr ⟨w, rfl⟩
      have hv0 : v = 0 := hinj (hMHFv.trans (Matrix.mulVec_zero _).symm)
      have hu0 : u = 0 := by rw [← hu_v, hv0, Matrix.mulVec_zero]
      rw [hu0, Matrix.mulVec_zero]
    · intro hbot u₁ u₂ huv
      set v := u₁ - u₂
      have hv0_mhf : (M_H * F) *ᵥ v = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
      rw [← Matrix.mulVec_mulVec] at hv0_mhf
      obtain ⟨w, hw⟩ := (hMH_ker (F *ᵥ v)).mp hv0_mhf
      set u : Fin k → ℝ := M_W⁻¹ *ᵥ v
      have hΩWQu : (Ω * W * Q) *ᵥ u = Q *ᵥ w := by
        have hRFv : R *ᵥ (F *ᵥ v) = R *ᵥ (H *ᵥ w) := congrArg (R *ᵥ ·) hw
        have hl : R *ᵥ (F *ᵥ v) = (Ω * W * Q) *ᵥ u := by
          have hFu : F *ᵥ v = (R * W * Q) *ᵥ u := by
            change (R * W * Q * M_W⁻¹) *ᵥ v = (R * W * Q) *ᵥ (M_W⁻¹ *ᵥ v)
            rw [Matrix.mulVec_mulVec]
          rw [hFu, Matrix.mulVec_mulVec]
          congr 1
          calc R * (R * W * Q) = (R * R) * W * Q := by simp only [Matrix.mul_assoc]
            _ = Ω * W * Q := by rw [hRR]
        have hr : R *ᵥ (H *ᵥ w) = Q *ᵥ w := by
          change R *ᵥ ((R⁻¹ * Q) *ᵥ w) = Q *ᵥ w
          rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv R hR_det,
            Matrix.one_mul]
        rwa [hl, hr] at hRFv
      have hmem : (Ω * W * Q) *ᵥ u ∈
          LinearMap.range (Ω * W * Q).mulVecLin ⊓ LinearMap.range Q.mulVecLin :=
        ⟨⟨u, rfl⟩, ⟨w, hΩWQu.symm⟩⟩
      rw [hbot, Submodule.mem_bot] at hmem
      have hu0 : u = 0 := hΩWQ_inj (hmem.trans (Matrix.mulVec_zero _).symm)
      have hv0 : v = 0 := by
        calc v = (M_W * M_W⁻¹) *ᵥ v := by rw [Matrix.mul_nonsing_inv _ hMW_det, Matrix.one_mulVec]
          _ = M_W *ᵥ u := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hu0, Matrix.mulVec_zero]
      exact sub_eq_zero.mp hv0
  -- 4. Dimension bound 2 * k ≤ ℓ from disjoint k-dimensional ranges in ℝ^ℓ
  have hdim_2k : LinearMap.range (Ω * W * Q).mulVecLin ⊓ LinearMap.range Q.mulVecLin = ⊥ →
      2 * k ≤ ℓ := by
    intro hbot
    let S₁ := LinearMap.range (Ω * W * Q).mulVecLin
    let S₂ := LinearMap.range Q.mulVecLin
    have hd1 : Module.finrank ℝ S₁ = k := by
      have hrr := LinearMap.finrank_range_add_finrank_ker (Ω * W * Q).mulVecLin
      rw [Module.finrank_fin_fun] at hrr
      have hk0 : Module.finrank ℝ (LinearMap.ker (Ω * W * Q).mulVecLin) = 0 := by
        rw [Submodule.finrank_eq_zero, LinearMap.ker_eq_bot]; exact hΩWQ_inj
      dsimp [S₁]; omega
    have hd2 : Module.finrank ℝ S₂ = k := by
      have hrr := LinearMap.finrank_range_add_finrank_ker Q.mulVecLin
      rw [Module.finrank_fin_fun] at hrr
      have hk0 : Module.finrank ℝ (LinearMap.ker Q.mulVecLin) = 0 := by
        rw [Submodule.finrank_eq_zero, LinearMap.ker_eq_bot]; exact hQ
      dsimp [S₂]; omega
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq S₁ S₂
    rw [hbot, finrank_bot, add_zero, hd1, hd2] at hsup
    have hle_ℓ : Module.finrank ℝ ↥(S₁ ⊔ S₂) ≤ ℓ := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (S₁ ⊔ S₂)
    omega
  exact ⟨⟨hpsd, hle⟩, heq_iff, hpd_iff, hdim_2k⟩

/-! ### Theorem 13.6 (Efficiency of 2SLS Under Conditional Homoskedasticity) -/

/-- ECON Theorem 13.6.
Efficiency of 2SLS Under Conditional Homoskedasticity: under `Ch12.Assumption12_2 P Y X Z β`,
`Measurable (Z 0)`, and `P[e_0² | σ(Z 0)] =ᵐ[P] σ²`:
1. `Ω = σ² • E[Z Z']`, and hence `gmmSandwich Q (E[Z Z'])⁻¹ Ω = gmmEffVar Q Ω`.
2. `Ch12.asympVar2SLS P (Y 0) (X 0) (Z 0) β = gmmEffVar Q Ω`.
3. `√n • (Ch12.twoSLSEstimator Y X Z n ω - β) →d N(0, gmmEffVar Q Ω)`. -/
theorem theorem_13_6 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k ℓ : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)} {β : EuclideanSpace ℝ (Fin k)}
    (h : Ch12.Assumption12_2 P Y X Z β)
    {σ2 : ℝ} (hZ0_meas : Measurable (Z 0))
    (hhomo : P[fun ω => (Ch12.structError Y X β 0 ω) ^ 2 |
      MeasurableSpace.comap (Z 0) inferInstance] =ᵐ[P] (fun _ => σ2)) :
    let Q := Ch12.popCrossMat P (Z 0) (X 0)
    let QZZ := Ch12.popCrossMat P (Z 0) (Z 0)
    let Ω_mat := Ch12.scoreCov2SLS P (Y 0) (X 0) (Z 0) β
    Ω_mat = σ2 • QZZ ∧
      gmmSandwich Q QZZ⁻¹ Ω_mat = gmmEffVar Q Ω_mat ∧
      Ch12.asympVar2SLS P (Y 0) (X 0) (Z 0) β = gmmEffVar Q Ω_mat ∧
      (∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
        {Y_lim : Ω' → EuclideanSpace ℝ (Fin k)},
        HasLaw Y_lim (multivariateGaussian 0 (gmmEffVar Q Ω_mat)) P' →
        TendstoInDistribution
          (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (Ch12.twoSLSEstimator Y X Z n ω - β))
          atTop Y_lim (fun _ => P) P') := by
  intro Q QZZ Ω_mat
  have h12 := Ch12.theorem_12_2.{_, 0, _} h
  obtain ⟨hpop_var, hscore_eq, hV_homo⟩ := h12.2.2.2.2 hZ0_meas hhomo
  change Ω_mat = σ2 • QZZ at hscore_eq
  have hsw_eq : gmmSandwich Q QZZ⁻¹ Ω_mat = gmmEffVar Q Ω_mat := by
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
    · have hk0 : k = 0 := by
        have hrk : Q.rank = k := h.rank_QZX
        have hle : Q.rank ≤ 0 := by
          simpa [Module.finrank_fin_fun] using Matrix.rank_le_card_height Q
        omega
      subst hk0
      ext a; exact Fin.elim0 a
    · have hσ2_pos : 0 < σ2 := by
        let u₀ : Fin ℓ → ℝ := fun q => if q = ⟨0, hℓ⟩ then 1 else 0
        have hu₀_ne : u₀ ≠ 0 := fun hc =>
          (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [u₀] using congrFun hc ⟨0, hℓ⟩)
        have hΩ_pos : 0 < u₀ ⬝ᵥ (Ω_mat *ᵥ u₀) := by
          simpa [star_trivial] using h.posDef_Ω.dotProduct_mulVec_pos hu₀_ne
        have hZ_pos : 0 < u₀ ⬝ᵥ (QZZ *ᵥ u₀) := by
          simpa [star_trivial] using h.posDef_QZZ.dotProduct_mulVec_pos hu₀_ne
        rw [hscore_eq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hΩ_pos
        exact pos_of_mul_pos_left hΩ_pos hZ_pos.le
      have hσ2_ne : σ2 ≠ 0 := hσ2_pos.ne'
      have hQ_inj : Function.Injective Q.mulVec :=
        (Ch07.matrix_rank_eq_iff_injective_mulVec Q).mp h.rank_QZX
      have hM_pd : (Qᵀ * QZZ⁻¹ * Q).PosDef := posDef_quad h.posDef_QZZ.inv hQ_inj
      have hM_det : IsUnit (Qᵀ * QZZ⁻¹ * Q).det := (Matrix.isUnit_iff_isUnit_det _).mp hM_pd.isUnit
      have hQZZ_det : IsUnit QZZ.det := (Matrix.isUnit_iff_isUnit_det _).mp h.posDef_QZZ.isUnit
      dsimp [gmmSandwich, gmmEffVar]
      rw [hscore_eq, Ch07.matrix_smul_inv hσ2_ne]
      have hmid1 : Qᵀ * QZZ⁻¹ * (σ2 • QZZ) * QZZ⁻¹ * Q = σ2 • (Qᵀ * QZZ⁻¹ * Q) := by
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
        congr 1
        calc Qᵀ * QZZ⁻¹ * QZZ * QZZ⁻¹ * Q
            = Qᵀ * (QZZ⁻¹ * QZZ) * QZZ⁻¹ * Q := by simp only [Matrix.mul_assoc]
          _ = Qᵀ * QZZ⁻¹ * Q := by rw [Matrix.nonsing_inv_mul _ hQZZ_det, Matrix.mul_one]
      have hmid2 : (Qᵀ * (σ2⁻¹ • QZZ⁻¹) * Q)⁻¹ = σ2 • (Qᵀ * QZZ⁻¹ * Q)⁻¹ := by
        rw [Matrix.mul_smul, Matrix.smul_mul, Ch07.matrix_smul_inv (inv_ne_zero hσ2_ne), inv_inv]
      rw [hmid1, hmid2, Matrix.mul_smul, Matrix.smul_mul, Matrix.nonsing_inv_mul _ hM_det,
        Matrix.one_mul]
  have hasymp_eq : Ch12.asympVar2SLS P (Y 0) (X 0) (Z 0) β = gmmEffVar Q Ω_mat := by
    have h1 : Ch12.asympVar2SLS P (Y 0) (X 0) (Z 0) β = gmmSandwich Q QZZ⁻¹ Ω_mat := by
      dsimp [Ch12.asympVar2SLS, gmmSandwich, Q, QZZ, Ω_mat]
      rw [popCrossMat_transpose_ch13 P (Z 0) (X 0)]
    rw [h1, hsw_eq]
  refine ⟨hscore_eq, hsw_eq, hasymp_eq, fun hY => ?_⟩
  rw [← hasymp_eq] at hY
  exact h12.2.2.2.1 hY

/-! ### Theorem 13.7 (Two-Step Efficient GMM and Residual Covariance Consistency) -/

/-- ECON Theorem 13.7.
General residual-plug-in consistency and a.e.-measurability for both uncentered `gmmOmegaHat` (13.8)
and centered `gmmOmegaHatCentered` (13.9) evaluated at any consistent preliminary estimator
`β_tilde →p β` under `Ch12.Assumption12_2 P Y X Z β`. -/
theorem gmmOmegaHat_consistent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k ℓ : ℕ}
    {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)} {β : EuclideanSpace ℝ (Fin k)}
    (h : Ch12.Assumption12_2 P Y X Z β)
    {β_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (hβ_aem : ∀ n, AEMeasurable (β_tilde n) P)
    (hβ_inm : TendstoInMeasure P β_tilde atTop (fun _ => β)) :
    let Ω_mat := Ch12.scoreCov2SLS P (Y 0) (X 0) (Z 0) β
    (∀ n, AEMeasurable (gmmOmegaHat Y X Z β_tilde n) P) ∧
      (∀ n, AEMeasurable (gmmOmegaHatCentered Y X Z β_tilde n) P) ∧
      TendstoInMeasure P (gmmOmegaHat Y X Z β_tilde) atTop (fun _ => Ω_mat) ∧
      TendstoInMeasure P (gmmOmegaHatCentered Y X Z β_tilde) atTop (fun _ => Ω_mat) := by
  intro Ω_mat
  have h1 := h.toAssumption12_1
  obtain ⟨_, _, _, hQZX_inm, _, hQZe_inm, _, _, _⟩ := Ch12.theorem_12_1 h1
  have hY_aem : ∀ i, AEMeasurable (Y i) P :=
    fun i => ((h.ident i).comp measurable_fst).aemeasurable_fst
  have hX_aem : ∀ i, AEMeasurable (X i) P :=
    fun i => ((h.ident i).comp (measurable_fst.comp measurable_snd)).aemeasurable_fst
  have hZ_aem : ∀ i, AEMeasurable (Z i) P :=
    fun i => ((h.ident i).comp (measurable_snd.comp measurable_snd)).aemeasurable_fst
  -- Measurability of residuals, sample moments, Ω̂, and Ω̂*
  have hres_aem : ∀ n i, AEMeasurable (fun ω => Y i ω - ⟪X i ω, β_tilde n ω⟫) P := fun n i =>
    (hY_aem i).sub <| Finset.aemeasurable_fun_sum Finset.univ fun c _ =>
      ((PiLp.continuous_apply 2 _ c).measurable.comp_aemeasurable (hβ_aem n)).mul
        ((PiLp.continuous_apply 2 _ c).measurable.comp_aemeasurable (hX_aem i))
  have hΩ_aem : ∀ n, AEMeasurable (gmmOmegaHat Y X Z β_tilde n) P := fun n => by
    refine AEMeasurable.of_eval fun a => AEMeasurable.of_eval fun b => ?_
    simp only [gmmOmegaHat, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
    exact (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ =>
      ((hres_aem n i).pow_const 2).mul
        (((PiLp.continuous_apply 2 _ a).measurable.comp_aemeasurable (hZ_aem i)).mul
          ((PiLp.continuous_apply 2 _ b).measurable.comp_aemeasurable (hZ_aem i)))).const_mul _
  have hgbar_aem : ∀ n, AEMeasurable (fun ω => gmmSampleMoment Y X Z (β_tilde n ω) n ω) P :=
    fun n => (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ =>
      (hres_aem n i).smul (hZ_aem i)).const_smul (n : ℝ)⁻¹
  have hΩc_aem : ∀ n, AEMeasurable (gmmOmegaHatCentered Y X Z β_tilde n) P := fun n => by
    refine AEMeasurable.of_eval fun a => AEMeasurable.of_eval fun b => ?_
    simp only [gmmOmegaHatCentered, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
    refine (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ => ?_).const_mul _
    have hgi : ∀ r : Fin ℓ, AEMeasurable
        (fun ω => ((Y i ω - ⟪X i ω, β_tilde n ω⟫) • Z i ω -
          gmmSampleMoment Y X Z (β_tilde n ω) n ω) r) P := fun r =>
      ((PiLp.continuous_apply 2 _ r).measurable.comp_aemeasurable
        (((hres_aem n i).smul (hZ_aem i)).sub (hgbar_aem n)))
    exact (hgi a).mul (hgi b)
  -- Fourth-moment envelopes from Assumption 12.2
  have he4 : MemLp (Ch12.structError Y X β 0) 4 P := by
    have hinner : MemLp (fun ω => ⟪X 0 ω, β⟫) 4 P := by
      have heq : (fun ω => ⟪X 0 ω, β⟫) = fun ω => ∑ a : Fin k, β a * X 0 ω a := by
        ext ω; simp [PiLp.inner_apply]
      rw [heq]
      exact memLp_finsetSum Finset.univ fun a _ => (h.memLp_X.eval_piLp a).const_mul (β a)
    exact h.memLp_Y₁.sub hinner
  have hZ4 : Integrable (fun ω => ‖Z 0 ω‖ ^ 4) P := by
    simpa using h.memLp_Z.integrable_norm_rpow (by norm_num) (by norm_num)
  have hX4 : Integrable (fun ω => ‖X 0 ω‖ ^ 4) P := by
    simpa using h.memLp_X.integrable_norm_rpow (by norm_num) (by norm_num)
  have he4_int : Integrable (fun ω => |Ch12.structError Y X β 0 ω| ^ 4) P := by
    have hr := he4.integrable_norm_rpow (by norm_num) (by norm_num)
    simpa [Real.norm_eq_abs] using hr
  have hentry : ∀ a b : Fin ℓ,
      Integrable (fun ω => Z 0 ω a * Z 0 ω b * (Ch12.structError Y X β 0 ω) ^ 2) P :=
    (Ch12.theorem_12_2.{_, 0, 0} h).2.1
  have he_abs_aem : AEStronglyMeasurable (fun ω => |Ch12.structError Y X β 0 ω|) P := by
    simpa [Real.norm_eq_abs] using he4.aestronglyMeasurable.norm
  have hZ2Xe_int : Integrable (fun ω => ‖Z 0 ω‖ ^ 2 * ‖X 0 ω‖ * |Ch12.structError Y X β 0 ω|) P := by
    refine ((hZ4.add hX4).add he4_int).mono'
      (((h.memLp_Z.aestronglyMeasurable.norm.pow 2).mul h.memLp_X.aestronglyMeasurable.norm).mul
        he_abs_aem)
      (ae_of_all P fun ω => ?_)
    dsimp only [Pi.add_apply]
    set u := ‖Z 0 ω‖; set v := ‖X 0 ω‖; set w := |Ch12.structError Y X β 0 ω|
    have hu : 0 ≤ u := norm_nonneg _; have hv : 0 ≤ v := norm_nonneg _; have hw : 0 ≤ w := abs_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith [sq_nonneg (u ^ 2 - v * w), sq_nonneg (v ^ 2 - w ^ 2),
      (by positivity : 0 ≤ v ^ 4), (by positivity : 0 ≤ w ^ 4)]
  have hZ2X2_int : Integrable (fun ω => ‖Z 0 ω‖ ^ 2 * ‖X 0 ω‖ ^ 2) P := by
    refine (hZ4.add hX4).mono'
      ((h.memLp_Z.aestronglyMeasurable.norm.pow 2).mul
        (h.memLp_X.aestronglyMeasurable.norm.pow 2))
      (ae_of_all P fun ω => ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    nlinarith [sq_nonneg (‖Z 0 ω‖ ^ 2 - ‖X 0 ω‖ ^ 2)]
  -- Helper WLLN on i.i.d. triples
  have hwlln_triple : ∀ {g : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin ℓ) → ℝ},
      Measurable g → Integrable (fun ω => g (Y 0 ω, X 0 ω, Z 0 ω)) P →
      TendstoInMeasure P
        (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (Y i ω, X i ω, Z i ω))
        atTop (fun _ => ∫ ω, g (Y 0 ω, X 0 ω, Z 0 ω) ∂P) := fun {g} hg_m hg_i =>
    Hansen_PSE.Ch07.theorem_7_4 (h.indep.comp (fun _ => g) (fun _ => hg_m))
      (fun i => (h.ident i).comp hg_m) hg_i
  have hinner_cont : Continuous (fun x : EuclideanSpace ℝ (Fin k) => ⟪x, β⟫) := by
    have heq : (fun x : EuclideanSpace ℝ (Fin k) => ⟪x, β⟫) =
        fun x => ∑ a : Fin k, β a * x a := by ext x; simp [PiLp.inner_apply]
    rw [heq]
    exact continuous_finsetSum Finset.univ fun a _ =>
      continuous_const.mul (PiLp.continuous_apply 2 _ a)
  let Δ_norm : ℕ → Ω → ℝ := fun n ω => ‖β_tilde n ω - β‖
  have hΔ_inm : TendstoInMeasure P Δ_norm atTop (fun _ => 0) := by
    have hm := tendstoInMeasure_comp_continuousAt_const
      (h := fun v : EuclideanSpace ℝ (Fin k) => ‖v - β‖)
      (continuous_id.sub continuous_const).norm.continuousAt hβ_inm
    simpa [Δ_norm] using hm
  let Z2XeAvg : ℕ → Ω → ℝ := fun n ω =>
    (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ‖Z i ω‖ ^ 2 * ‖X i ω‖ * |Ch12.structError Y X β i ω|
  have hZ2Xe_wlln : TendstoInMeasure P Z2XeAvg atTop
      (fun _ => ∫ ω, ‖Z 0 ω‖ ^ 2 * ‖X 0 ω‖ * |Ch12.structError Y X β 0 ω| ∂P) := by
    have hm : Measurable (fun t : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin ℓ) =>
        ‖t.2.2‖ ^ 2 * ‖t.2.1‖ * |t.1 - ⟪t.2.1, β⟫|) :=
      ((((continuous_snd.comp continuous_snd).norm.pow 2).mul
        ((continuous_fst.comp continuous_snd).norm)).mul
        ((continuous_fst.sub (hinner_cont.comp (continuous_fst.comp continuous_snd))).abs)).measurable
    exact (hwlln_triple hm hZ2Xe_int).congr (fun _ => Eventually.of_forall fun _ => rfl)
      (Eventually.of_forall fun _ => rfl)
  let Z2X2Avg : ℕ → Ω → ℝ := fun n ω =>
    (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ‖Z i ω‖ ^ 2 * ‖X i ω‖ ^ 2
  have hZ2X2_wlln : TendstoInMeasure P Z2X2Avg atTop
      (fun _ => ∫ ω, ‖Z 0 ω‖ ^ 2 * ‖X 0 ω‖ ^ 2 ∂P) := by
    have hm : Measurable (fun t : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin ℓ) =>
        ‖t.2.2‖ ^ 2 * ‖t.2.1‖ ^ 2) :=
      (((continuous_snd.comp continuous_snd).norm.pow 2).mul
        ((continuous_fst.comp continuous_snd).norm.pow 2)).measurable
    exact (hwlln_triple hm hZ2X2_int).congr (fun _ => Eventually.of_forall fun _ => rfl)
      (Eventually.of_forall fun _ => rfl)
  let majΩ : ℕ → Ω → ℝ := fun n ω =>
    2 * Δ_norm n ω * Z2XeAvg n ω + (Δ_norm n ω) ^ 2 * Z2X2Avg n ω
  have hmajΩ_inm : TendstoInMeasure P majΩ atTop (fun _ => 0) := by
    let comb : ℝ × (ℝ × ℝ) → ℝ := fun p => 2 * p.1 * p.2.1 + p.1 ^ 2 * p.2.2
    have hcomb_cont : Continuous comb :=
      ((continuous_const.mul continuous_fst).mul (continuous_fst.comp continuous_snd)).add
        ((continuous_fst.pow 2).mul (continuous_snd.comp continuous_snd))
    have hm := tendstoInMeasure_comp_continuousAt_const (h := comb) hcomb_cont.continuousAt
      (tendstoInMeasure_prodMk_const hΔ_inm (tendstoInMeasure_prodMk_const hZ2Xe_wlln hZ2X2_wlln))
    have h0 : comb (0, (∫ ω, ‖Z 0 ω‖ ^ 2 * ‖X 0 ω‖ * |Ch12.structError Y X β 0 ω| ∂P,
        ∫ ω, ‖Z 0 ω‖ ^ 2 * ‖X 0 ω‖ ^ 2 ∂P)) = 0 := by simp [comb]
    rw [h0] at hm
    exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
  -- Uncentered Ω̂ →p Ω_mat
  have hΩ_inm : TendstoInMeasure P (gmmOmegaHat Y X Z β_tilde) atTop (fun _ => Ω_mat) := by
    rw [Ch07.tendstoInMeasure_matrix_iff_entry]
    intro a b
    let Ω_true : ℕ → Ω → ℝ := fun n ω =>
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z i ω a * Z i ω b * (Ch12.structError Y X β i ω) ^ 2
    have hΩ_wlln : TendstoInMeasure P Ω_true atTop (fun _ => Ω_mat a b) := by
      have hm : Measurable (fun t : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin ℓ) =>
          t.2.2 a * t.2.2 b * (t.1 - ⟪t.2.1, β⟫) ^ 2) :=
        ((((PiLp.continuous_apply 2 _ a).comp (continuous_snd.comp continuous_snd)).mul
          ((PiLp.continuous_apply 2 _ b).comp (continuous_snd.comp continuous_snd))).mul
          ((continuous_fst.sub (hinner_cont.comp (continuous_fst.comp continuous_snd))).pow 2)).measurable
      exact (hwlln_triple hm (hentry a b)).congr (fun _ => Eventually.of_forall fun _ => rfl)
        (Eventually.of_forall fun _ => rfl)
    have hrem_inm : TendstoInMeasure P
        (fun n ω => gmmOmegaHat Y X Z β_tilde n ω a b - Ω_true n ω) atTop (fun _ => 0) := by
      rw [tendstoInMeasure_iff_norm]
      intro ε hε
      have hb := (tendstoInMeasure_iff_norm.mp hmajΩ_inm) ε hε
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
        (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
      have hle : |gmmOmegaHat Y X Z β_tilde n ω a b - Ω_true n ω| ≤ majΩ n ω := by
        simp only [gmmOmegaHat, Ω_true, majΩ, Z2XeAvg, Z2X2Avg, Δ_norm,
          Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
        rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)),
          ← Finset.sum_sub_distrib]
        have hstep1 : |∑ i ∈ Finset.range n,
            ((Y i ω - ⟪X i ω, β_tilde n ω⟫) ^ 2 * (Z i ω a * Z i ω b) -
              Z i ω a * Z i ω b * (Ch12.structError Y X β i ω) ^ 2)| ≤
            ∑ i ∈ Finset.range n,
              (2 * ‖β_tilde n ω - β‖ *
                  (‖Z i ω‖ ^ 2 * ‖X i ω‖ * |Ch12.structError Y X β i ω|) +
                ‖β_tilde n ω - β‖ ^ 2 * (‖Z i ω‖ ^ 2 * ‖X i ω‖ ^ 2)) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          have hZ_ab : |Z i ω a * Z i ω b| ≤ ‖Z i ω‖ ^ 2 := by
            rw [abs_mul, sq]
            exact mul_le_mul (PiLp.norm_apply_le (Z i ω) a) (PiLp.norm_apply_le (Z i ω) b)
              (abs_nonneg _) (norm_nonneg _)
          have hres : Y i ω - ⟪X i ω, β_tilde n ω⟫ =
              Ch12.structError Y X β i ω - ⟪X i ω, β_tilde n ω - β⟫ := by
            simp only [Ch12.structError, inner_sub_right]; ring
          set ei := Ch12.structError Y X β i ω
          set d := ⟪X i ω, β_tilde n ω - β⟫
          have hcs : |d| ≤ ‖X i ω‖ * ‖β_tilde n ω - β‖ := abs_real_inner_le_norm _ _
          have hsq_d : d ^ 2 ≤ ‖β_tilde n ω - β‖ ^ 2 * ‖X i ω‖ ^ 2 := by
            have h1_sq : |d| ^ 2 ≤ (‖X i ω‖ * ‖β_tilde n ω - β‖) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg d) hcs 2
            rw [sq_abs] at h1_sq
            linarith [show (‖X i ω‖ * ‖β_tilde n ω - β‖) ^ 2 =
              ‖β_tilde n ω - β‖ ^ 2 * ‖X i ω‖ ^ 2 by ring]
          have hfactor : (Y i ω - ⟪X i ω, β_tilde n ω⟫) ^ 2 * (Z i ω a * Z i ω b) -
              Z i ω a * Z i ω b * ei ^ 2 =
              (Z i ω a * Z i ω b) * (-2 * ei * d + d ^ 2) := by
            rw [hres]; ring
          rw [hfactor, abs_mul]
          have hed : |-2 * ei * d + d ^ 2| ≤
              2 * ‖β_tilde n ω - β‖ * (‖X i ω‖ * |ei|) +
                ‖β_tilde n ω - β‖ ^ 2 * ‖X i ω‖ ^ 2 := by
            have htri : |-2 * ei * d + d ^ 2| ≤ 2 * |ei| * |d| + d ^ 2 := by
              calc |-2 * ei * d + d ^ 2|
                  ≤ |-2 * ei * d| + |d ^ 2| := abs_add_le _ _
                _ = 2 * |ei| * |d| + d ^ 2 := by
                    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
                      abs_of_nonneg (sq_nonneg d)]
            have hm := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 2 * |ei|)
            linarith [show 2 * |ei| * (‖X i ω‖ * ‖β_tilde n ω - β‖) =
              2 * ‖β_tilde n ω - β‖ * (‖X i ω‖ * |ei|) by ring]
          have hmul_le := mul_le_mul hZ_ab hed (abs_nonneg _) (sq_nonneg _)
          linarith [show ‖Z i ω‖ ^ 2 *
              (2 * ‖β_tilde n ω - β‖ * (‖X i ω‖ * |ei|) +
                ‖β_tilde n ω - β‖ ^ 2 * ‖X i ω‖ ^ 2) =
              2 * ‖β_tilde n ω - β‖ * (‖Z i ω‖ ^ 2 * ‖X i ω‖ * |ei|) +
                ‖β_tilde n ω - β‖ ^ 2 * (‖Z i ω‖ ^ 2 * ‖X i ω‖ ^ 2) by ring]
        have hstep2 : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
            (2 * ‖β_tilde n ω - β‖ * (‖Z i ω‖ ^ 2 * ‖X i ω‖ * |Ch12.structError Y X β i ω|) +
              ‖β_tilde n ω - β‖ ^ 2 * (‖Z i ω‖ ^ 2 * ‖X i ω‖ ^ 2)) =
            2 * ‖β_tilde n ω - β‖ *
              ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
                ‖Z i ω‖ ^ 2 * ‖X i ω‖ * |Ch12.structError Y X β i ω|) +
            ‖β_tilde n ω - β‖ ^ 2 *
              ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ‖Z i ω‖ ^ 2 * ‖X i ω‖ ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
        exact (mul_le_mul_of_nonneg_left hstep1 (inv_nonneg.mpr (Nat.cast_nonneg n))).trans
          (le_of_eq hstep2)
      have hmaj_nn : 0 ≤ majΩ n ω := (abs_nonneg _).trans hle
      simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at hω ⊢
      rw [abs_of_nonneg hmaj_nn]
      exact hω.trans hle
    have hsum := tendstoInMeasure_comp_continuousAt_const
      (h := fun p : ℝ × ℝ => p.1 + p.2) (continuous_fst.add continuous_snd).continuousAt
      (tendstoInMeasure_prodMk_const hΩ_wlln hrem_inm)
    rw [add_zero] at hsum
    exact hsum.congr (fun n => Eventually.of_forall fun ω => by dsimp; ring)
      (Eventually.of_forall fun _ => rfl)
  -- Centered Ω̂* = Ω̂ - gbar gbar' for n ≥ 1, and gbar →p 0
  have hgbar_inm : TendstoInMeasure P
      (fun n ω => gmmSampleMoment Y X Z (β_tilde n ω) n ω) atTop (fun _ => 0) := by
    have hΔ_vec : TendstoInMeasure P (fun n ω => β_tilde n ω - β) atTop (fun _ => 0) := by
      have hm := tendstoInMeasure_comp_continuousAt_const
        (h := fun v : EuclideanSpace ℝ (Fin k) => v - β)
        (continuous_id.sub continuous_const).continuousAt hβ_inm
      simpa using hm
    let mvMap : EuclideanSpace ℝ (Fin ℓ) × (Matrix (Fin ℓ) (Fin k) ℝ × EuclideanSpace ℝ (Fin k)) →
        EuclideanSpace ℝ (Fin ℓ) :=
      fun p => WithLp.toLp 2 (p.1.ofLp - p.2.1 *ᵥ p.2.2.ofLp)
    have hmv_cont : Continuous mvMap := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun c => ?_)
      simp only [Pi.sub_apply, Matrix.mulVec, dotProduct]
      exact ((PiLp.continuous_apply 2 _ c).comp continuous_fst).sub
        (continuous_finsetSum Finset.univ fun b _ =>
          (((continuous_apply b).comp ((continuous_apply c).comp
            (continuous_fst.comp continuous_snd))).mul
            ((PiLp.continuous_apply 2 _ b).comp (continuous_snd.comp continuous_snd))))
    have hm := tendstoInMeasure_comp_continuousAt_const (h := mvMap) hmv_cont.continuousAt
      (tendstoInMeasure_prodMk_const hQZe_inm (tendstoInMeasure_prodMk_const hQZX_inm hΔ_vec))
    have h0 : mvMap (0, (Ch12.popCrossMat P (Z 0) (X 0), 0)) = 0 := by ext c; simp [mvMap]
    rw [h0] at hm
    refine hm.congr (fun n => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun _ => rfl)
    ext c
    have h1_g := gmmSampleMoment_eq_sampleCross Y X Z (β_tilde n ω) n ω
    have h2_g := gmmSampleMoment_eq_sampleCross Y X Z β n ω
    have hgm : gmmSampleMoment Y X Z β n ω = Ch07.sampleCross Z (Ch12.structError Y X β) n ω := rfl
    rw [hgm] at h2_g
    have hc1 := congrFun h1_g c
    have hc2 := congrFun h2_g c
    have hmv_sub : (Ch12.sampleCrossMat Z X n ω *ᵥ (β_tilde n ω - β).ofLp) c =
        (Ch12.sampleCrossMat Z X n ω *ᵥ (β_tilde n ω).ofLp) c -
          (Ch12.sampleCrossMat Z X n ω *ᵥ β.ofLp) c := by
      have hs := Matrix.mulVec_sub (Ch12.sampleCrossMat Z X n ω) (β_tilde n ω).ofLp β.ofLp
      exact congrFun hs c
    simp only [mvMap, Pi.sub_apply] at hc1 hc2 ⊢
    linarith
  have hΩc_id : ∀ {n : ℕ}, 1 ≤ n → ∀ ω (a b : Fin ℓ),
      gmmOmegaHatCentered Y X Z β_tilde n ω a b =
        gmmOmegaHat Y X Z β_tilde n ω a b -
          gmmSampleMoment Y X Z (β_tilde n ω) n ω a *
            gmmSampleMoment Y X Z (β_tilde n ω) n ω b := by
    intro n hn ω a b
    have hn_ne_nat : n ≠ 0 := by omega
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_ne_nat
    set gbar := gmmSampleMoment Y X Z (β_tilde n ω) n ω
    have hsum_gi : ∀ r : Fin ℓ,
        (∑ i ∈ Finset.range n, (Y i ω - ⟪X i ω, β_tilde n ω⟫) * Z i ω r) = (n : ℝ) * gbar r := by
      intro r
      have hsc := euclideanSpace_sum_apply_ch13 (Finset.range n)
        (fun i => (Y i ω - ⟪X i ω, β_tilde n ω⟫) • Z i ω) r
      have hg_r : gbar r = (n : ℝ)⁻¹ *
          ∑ i ∈ Finset.range n, (Y i ω - ⟪X i ω, β_tilde n ω⟫) * Z i ω r := by
        change ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, (Y i ω - ⟪X i ω, β_tilde n ω⟫) • Z i ω) r = _
        rw [PiLp.smul_apply, hsc]
        simp [PiLp.smul_apply]
      rw [hg_r]; field_simp [hn0]
    simp only [gmmOmegaHatCentered, gmmOmegaHat, Matrix.smul_apply, Matrix.sum_apply,
      Matrix.of_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    have hexp : (∑ i ∈ Finset.range n,
        ((Y i ω - ⟪X i ω, β_tilde n ω⟫) * Z i ω a - gbar a) *
          ((Y i ω - ⟪X i ω, β_tilde n ω⟫) * Z i ω b - gbar b)) =
        (∑ i ∈ Finset.range n, (Y i ω - ⟪X i ω, β_tilde n ω⟫) ^ 2 * (Z i ω a * Z i ω b)) -
          gbar b * (∑ i ∈ Finset.range n, (Y i ω - ⟪X i ω, β_tilde n ω⟫) * Z i ω a) -
          gbar a * (∑ i ∈ Finset.range n, (Y i ω - ⟪X i ω, β_tilde n ω⟫) * Z i ω b) +
          (n : ℝ) * (gbar a * gbar b) := by
      have h1_s : ∀ i, ((Y i ω - ⟪X i ω, β_tilde n ω⟫) * Z i ω a - gbar a) *
          ((Y i ω - ⟪X i ω, β_tilde n ω⟫) * Z i ω b - gbar b) =
          ((Y i ω - ⟪X i ω, β_tilde n ω⟫) ^ 2 * (Z i ω a * Z i ω b) -
            gbar b * ((Y i ω - ⟪X i ω, β_tilde n ω⟫) * Z i ω a)) -
            gbar a * ((Y i ω - ⟪X i ω, β_tilde n ω⟫) * Z i ω b) + gbar a * gbar b := fun _ => by ring
      simp_rw [h1_s, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    change (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n,
        ((Y i ω - ⟪X i ω, β_tilde n ω⟫) * Z i ω a - gbar a) *
          ((Y i ω - ⟪X i ω, β_tilde n ω⟫) * Z i ω b - gbar b)) = _
    rw [hexp, hsum_gi a, hsum_gi b]
    field_simp [hn0]
    ring
  have hΩc_inm : TendstoInMeasure P (gmmOmegaHatCentered Y X Z β_tilde) atTop (fun _ => Ω_mat) := by
    rw [Ch07.tendstoInMeasure_matrix_iff_entry]
    intro a b
    have hΩ_ab := (Ch07.tendstoInMeasure_matrix_iff_entry.mp hΩ_inm) a b
    have hga : TendstoInMeasure P
        (fun n ω => gmmSampleMoment Y X Z (β_tilde n ω) n ω a) atTop (fun _ => 0) :=
      (tendstoInMeasure_euclideanSpace_iff_coord.mp hgbar_inm) a
    have hgb : TendstoInMeasure P
        (fun n ω => gmmSampleMoment Y X Z (β_tilde n ω) n ω b) atTop (fun _ => 0) :=
      (tendstoInMeasure_euclideanSpace_iff_coord.mp hgbar_inm) b
    let subMul : ℝ × (ℝ × ℝ) → ℝ := fun p => p.1 - p.2.1 * p.2.2
    have hsm_cont : Continuous subMul :=
      continuous_fst.sub ((continuous_fst.comp continuous_snd).mul
        (continuous_snd.comp continuous_snd))
    have hm := tendstoInMeasure_comp_continuousAt_const (h := subMul) hsm_cont.continuousAt
      (tendstoInMeasure_prodMk_const hΩ_ab (tendstoInMeasure_prodMk_const hga hgb))
    have h0 : subMul (Ω_mat a b, (0, 0)) = Ω_mat a b := by simp [subMul]
    rw [h0] at hm
    refine hm.congr' ?_ (Eventually.of_forall fun _ => rfl)
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact Eventually.of_forall fun ω => (hΩc_id hn ω a b).symm
  exact ⟨hΩ_aem, hΩc_aem, hΩ_inm, hΩc_inm⟩

/-- ECON Theorem 13.7.
Two-Step Efficient GMM Estimator: under `Ch12.Assumption12_2 P Y X Z β` with first-step 2SLS
estimator `β̃ = Ch12.twoSLSEstimator Y X Z`, both the uncentered covariance estimator `Ω̂` (13.8)
and centered covariance estimator `Ω̂*` (13.9) converge in probability to `Ω`, and the resulting
two-step GMM estimators with `Ŵ = Ω̂⁻¹` or `Ŵ = Ω̂*⁻¹` are asymptotically normal with efficient
covariance matrix `gmmEffVar Q Ω = (Qᵀ * Ω⁻¹ * Q)⁻¹`. -/
theorem theorem_13_7 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k ℓ : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)} {β : EuclideanSpace ℝ (Fin k)}
    (h : Ch12.Assumption12_2 P Y X Z β) :
    let Q := Ch12.popCrossMat P (Z 0) (X 0)
    let Ω_mat := Ch12.scoreCov2SLS P (Y 0) (X 0) (Z 0) β
    let β_2sls := Ch12.twoSLSEstimator Y X Z
    let Ω_hat := gmmOmegaHat Y X Z β_2sls
    let Ω_hat_star := gmmOmegaHatCentered Y X Z β_2sls
    TendstoInMeasure P Ω_hat atTop (fun _ => Ω_mat) ∧
      TendstoInMeasure P Ω_hat_star atTop (fun _ => Ω_mat) ∧
      (∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
        {Y_lim : Ω' → EuclideanSpace ℝ (Fin k)},
        HasLaw Y_lim (multivariateGaussian 0 (gmmEffVar Q Ω_mat)) P' →
        TendstoInDistribution
          (fun (n : ℕ) ω =>
            Real.sqrt (n : ℝ) •
              (gmmEstimator Y X Z (fun m ω' => (Ω_hat m ω')⁻¹) n ω - β))
          atTop Y_lim (fun _ => P) P') ∧
      (∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
        {Y_lim : Ω' → EuclideanSpace ℝ (Fin k)},
        HasLaw Y_lim (multivariateGaussian 0 (gmmEffVar Q Ω_mat)) P' →
        TendstoInDistribution
          (fun (n : ℕ) ω =>
            Real.sqrt (n : ℝ) •
              (gmmEstimator Y X Z (fun m ω' => (Ω_hat_star m ω')⁻¹) n ω - β))
          atTop Y_lim (fun _ => P) P') := by
  intro Q Ω_mat β_2sls Ω_hat Ω_hat_star
  have hZ_aem : ∀ i, AEMeasurable (Z i) P :=
    fun i => ((h.ident i).comp (measurable_snd.comp measurable_snd)).aemeasurable_fst
  have hZZ_aem : ∀ n, AEMeasurable (Ch12.sampleCrossMat Z Z n) P :=
    fun n => aemeasurable_sampleCrossMat hZ_aem hZ_aem n
  have hZZinv_aem : ∀ n, AEMeasurable (fun ω => (Ch12.sampleCrossMat Z Z n ω)⁻¹) P :=
    fun n => aemeasurable_mat_inv (hZZ_aem n)
  have hQZZ_inm := (Ch12.theorem_12_1 h.toAssumption12_1).2.1
  have hQZZinv_inm : TendstoInMeasure P (fun n ω => (Ch12.sampleCrossMat Z Z n ω)⁻¹) atTop
      (fun _ => (Ch12.popCrossMat P (Z 0) (Z 0))⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
      (Ch07.continuousAt_inv_of_posDef h.posDef_QZZ) hQZZ_inm
  have h2sls_eq : β_2sls = gmmEstimator Y X Z (fun n ω => (Ch12.sampleCrossMat Z Z n ω)⁻¹) := rfl
  obtain ⟨_, _, h2sls_aem, h2sls_inm, _⟩ :=
    theorem_13_3.{_, 0} h hZZinv_aem hQZZinv_inm h.posDef_QZZ.inv
  rw [← h2sls_eq] at h2sls_aem h2sls_inm
  obtain ⟨hΩ_aem, hΩc_aem, hΩ_inm, hΩc_inm⟩ := gmmOmegaHat_consistent h h2sls_aem h2sls_inm
  have hWinv1_inm : TendstoInMeasure P (fun n ω => (Ω_hat n ω)⁻¹) atTop (fun _ => Ω_mat⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
      (Ch07.continuousAt_inv_of_posDef h.posDef_Ω) hΩ_inm
  have hWinv2_inm : TendstoInMeasure P (fun n ω => (Ω_hat_star n ω)⁻¹) atTop (fun _ => Ω_mat⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
      (Ch07.continuousAt_inv_of_posDef h.posDef_Ω) hΩc_inm
  have h4_1 := theorem_13_4 h (fun n => aemeasurable_mat_inv (hΩ_aem n)) hWinv1_inm
  have h4_2 := theorem_13_4 h (fun n => aemeasurable_mat_inv (hΩc_aem n)) hWinv2_inm
  exact ⟨hΩ_inm, hΩc_inm, h4_1.2.2.2, h4_2.2.2.2⟩

/-! ### Theorem 13.8 (GMM Wald Test Asymptotic Chi-Square Limit and Size) -/

private lemma wald_clt_from_gmm_law {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {k ℓ q : ℕ} (hq : 0 < q)
    {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)} {β : EuclideanSpace ℝ (Fin k)}
    (h : Ch12.Assumption12_2 P Y X Z β)
    {What : ℕ → Ω → Matrix (Fin ℓ) (Fin ℓ) ℝ} {W : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hW_aem : ∀ n, AEMeasurable (What n) P)
    (hW_inm : TendstoInMeasure P What atTop (fun _ => W))
    (hW_pd : W.PosDef)
    {Vhat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ}
    (hV_aem : ∀ n, AEMeasurable (Vhat n) P)
    (hV_inm : TendstoInMeasure P Vhat atTop
      (fun _ => gmmSandwich (Ch12.popCrossMat P (Z 0) (X 0)) W
        (Ch12.scoreCov2SLS P (Y 0) (X 0) (Z 0) β)))
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)} (hr_meas : Measurable r)
    (hr : Ch07.Assumption7_3 r β)
    {θ₀ : EuclideanSpace ℝ (Fin q)} (hH₀ : r β = θ₀)
    {Q_lim : Ω' → ℝ} (hQ_lim : HasLaw Q_lim (StatLean.MultipleTesting.chiSquared q) P') :
    TendstoInDistribution (gmmWaldStatistic (gmmEstimator Y X Z What) Vhat r θ₀)
      atTop Q_lim (fun _ => P) P' := by
  set β_hat := gmmEstimator Y X Z What
  set Q := Ch12.popCrossMat P (Z 0) (X 0)
  set Ω_mat := Ch12.scoreCov2SLS P (Y 0) (X 0) (Z 0) β
  set Vβ := gmmSandwich Q W Ω_mat
  set R := Ch07.gradTransposed r β
  set Vθ := Rᵀ * Vβ * R
  obtain ⟨_, hVβ_pd, hβ_aem, hβ_inm, hβ_clt⟩ := theorem_13_3 h hW_aem hW_inm hW_pd
  have hinjR : Function.Injective R.mulVec :=
    (Ch07.matrix_rank_eq_iff_injective_mulVec R).mp hr.rank_eq
  have hVθ_pd : Vθ.PosDef := posDef_quad hVβ_pd hinjR
  let P_β : Measure (EuclideanSpace ℝ (Fin k)) := multivariateGaussian 0 Vβ
  have hξ_law : HasLaw (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) P_β P_β :=
    ⟨aemeasurable_id, Measure.map_id⟩
  let P_θ : Measure (EuclideanSpace ℝ (Fin q)) := multivariateGaussian 0 Vθ
  have hZ_law : HasLaw (id : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)) P_θ P_θ :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hVθ_eq : clmToMatrix (fderiv ℝ r β) * Vβ * (clmToMatrix (fderiv ℝ r β))ᵀ = Vθ := by
    simp [Vθ, R, Ch07.gradTransposed]
  have hZ_law' : HasLaw (id : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q))
      (multivariateGaussian 0
        (clmToMatrix (fderiv ℝ r β) * Vβ * (clmToMatrix (fderiv ℝ r β))ᵀ)) P_θ := by
    rwa [hVθ_eq]
  let Zn : ℕ → Ω → EuclideanSpace ℝ (Fin q) :=
    fun n ω => Real.sqrt (n : ℝ) • (r (β_hat n ω) - θ₀)
  have hZn_clt : TendstoInDistribution Zn atTop id (fun _ => P) P_θ := by
    have hc := Hansen_PSE.Ch08.theorem_8_8_part2 hβ_aem hr_meas hr.differentiableAt.hasFDerivAt
      hVβ_pd.posSemidef hξ_law hZ_law' (hβ_clt hξ_law)
    rwa [hH₀] at hc
  have hR_inm : TendstoInMeasure P (fun n ω => Ch07.gradTransposed r (β_hat n ω)) atTop
      (fun _ => R) := by
    rw [Ch07.tendstoInMeasure_matrix_iff_entry]
    intro a j
    have hcont : ContinuousAt (fun b => clmToMatrix (fderiv ℝ r b) j a) β :=
      (continuous_clmToMatrix_apply j a).continuousAt.comp hr.continuousAt_fderiv
    exact tendstoInMeasure_comp_continuousAt_const
      (h := fun b => clmToMatrix (fderiv ℝ r b) j a) hcont hβ_inm
  have hRT_inm : TendstoInMeasure P (fun n ω => (Ch07.gradTransposed r (β_hat n ω))ᵀ) atTop
      (fun _ => Rᵀ) := by
    rw [Ch07.tendstoInMeasure_matrix_iff_entry]
    intro j a
    exact (Ch07.tendstoInMeasure_matrix_iff_entry.mp hR_inm) a j
  have hVθ_inm : TendstoInMeasure P (gmmVarHatTheta β_hat Vhat r) atTop (fun _ => Vθ) :=
    (tendstoInMeasure_matMul_ch13 (tendstoInMeasure_matMul_ch13 hRT_inm hV_inm) hR_inm).congr
      (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
  have hVθ_inv_inm : TendstoInMeasure P (fun n ω => (gmmVarHatTheta β_hat Vhat r n ω)⁻¹)
      atTop (fun _ => Vθ⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
      (Ch07.continuousAt_inv_of_posDef hVθ_pd) hVθ_inm
  have hRhat_aem : ∀ n, AEMeasurable (fun ω => Ch07.gradTransposed r (β_hat n ω)) P := fun n =>
    AEMeasurable.of_eval fun a => AEMeasurable.of_eval fun j =>
      (measurable_clmToMatrix_fderiv_apply r j a).comp_aemeasurable (hβ_aem n)
  have hRT_aem : ∀ n, AEMeasurable (fun ω => (Ch07.gradTransposed r (β_hat n ω))ᵀ) P := fun n =>
    AEMeasurable.of_eval fun j => AEMeasurable.of_eval fun a =>
      aemeasurable_mat_entry (hRhat_aem n) a j
  have hVθ_inv_aem : ∀ n, AEMeasurable (fun ω => (gmmVarHatTheta β_hat Vhat r n ω)⁻¹) P := fun n =>
    aemeasurable_mat_inv (aemeasurable_mat_mul
      (aemeasurable_mat_mul (hRT_aem n) (hV_aem n)) (hRhat_aem n))
  let matToVec : Matrix (Fin q) (Fin q) ℝ → EuclideanSpace ℝ (Fin q × Fin q) :=
    fun M => WithLp.toLp 2 fun p => M p.1 p.2
  let vecToMat : EuclideanSpace ℝ (Fin q × Fin q) → Matrix (Fin q) (Fin q) ℝ :=
    fun v => Matrix.of fun i j => v (i, j)
  have hB_inm : TendstoInMeasure P (fun n ω => matToVec (gmmVarHatTheta β_hat Vhat r n ω)⁻¹)
      atTop (fun _ => matToVec Vθ⁻¹) := by
    rw [tendstoInMeasure_euclideanSpace_iff_coord]
    intro p
    exact (Ch07.tendstoInMeasure_matrix_iff_entry.mp hVθ_inv_inm) p.1 p.2
  have hB_aem : ∀ n, AEMeasurable (fun ω => matToVec (gmmVarHatTheta β_hat Vhat r n ω)⁻¹) P :=
    fun n => (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
      (AEMeasurable.of_eval fun p => aemeasurable_mat_entry (hVθ_inv_aem n) p.1 p.2)
  let qform : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q × Fin q) → ℝ :=
    fun p => p.1.ofLp ⬝ᵥ ((vecToMat p.2) *ᵥ p.1.ofLp)
  have hqf_cont : Continuous qform := by
    simp only [qform, vecToMat, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
    refine continuous_finsetSum Finset.univ fun i _ =>
      continuous_finsetSum Finset.univ fun j _ => ?_
    exact ((PiLp.continuous_apply 2 _ i).comp continuous_fst).mul
      (((PiLp.continuous_apply 2 _ (i, j)).comp continuous_snd).mul
        ((PiLp.continuous_apply 2 _ j).comp continuous_fst))
  have hqf_clt := hZn_clt.continuous_comp_prodMk_of_tendstoInMeasure_const hqf_cont hB_inm hB_aem
  have hW_eq : (fun n ω => qform (Zn n ω, matToVec (gmmVarHatTheta β_hat Vhat r n ω)⁻¹)) =
      gmmWaldStatistic β_hat Vhat r θ₀ := by
    ext n ω
    simp only [qform, Zn, matToVec, vecToMat, gmmWaldStatistic, dotProduct, Matrix.mulVec,
      Matrix.of_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg n)
    calc (Real.sqrt (n : ℝ) * (r (β_hat n ω) - θ₀) i) *
            ((gmmVarHatTheta β_hat Vhat r n ω)⁻¹ i j *
              (Real.sqrt (n : ℝ) * (r (β_hat n ω) - θ₀) j))
        = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) *
            ((r (β_hat n ω) - θ₀) i *
              ((gmmVarHatTheta β_hat Vhat r n ω)⁻¹ i j * (r (β_hat n ω) - θ₀) j)) := by ring
      _ = (n : ℝ) * ((r (β_hat n ω) - θ₀) i *
            ((gmmVarHatTheta β_hat Vhat r n ω)⁻¹ i j * (r (β_hat n ω) - θ₀) j)) := by rw [hsq]
  rw [hW_eq] at hqf_clt
  dsimp only [id] at hqf_clt
  have hlim_fn : (fun z : EuclideanSpace ℝ (Fin q) => qform (z, matToVec Vθ⁻¹)) =
      fun z => ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) Vθ⁻¹ z⟫ := by
    ext z; rw [Matrix.inner_toEuclideanCLM]; dsimp only [qform, matToVec, vecToMat]; rfl
  rw [hlim_fn] at hqf_clt
  have hchi_law := Hansen_PSE.Ch05.theorem_5_19_hasLaw hq hVθ_pd hZ_law
  dsimp only [id] at hchi_law
  have hdef : Hansen_PSE.Common.chiSquared q = StatLean.MultipleTesting.chiSquared q := rfl
  have hmap_eq : P_θ.map (fun z => ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) Vθ⁻¹ z⟫) = P'.map Q_lim := by
    change P_θ.map (fun z => ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) (Rᵀ * Vβ * R)⁻¹ z⟫) = P'.map Q_lim
    rw [hchi_law.map_eq, hdef, hQ_lim.map_eq]
  have : IsProbabilityMeasure
      (P_θ.map (fun z => ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) Vθ⁻¹ z⟫)) :=
    isProbabilityMeasure_map_of_aemeasurable hqf_clt.aemeasurable_limit
  have : IsProbabilityMeasure (P'.map Q_lim) :=
    isProbabilityMeasure_map_of_aemeasurable hQ_lim.aemeasurable
  refine ⟨hqf_clt.forall_aemeasurable, hQ_lim.aemeasurable, ?_⟩
  have hpt : (⟨P_θ.map (fun z => ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) Vθ⁻¹ z⟫),
      inferInstance⟩ : ProbabilityMeasure ℝ) = ⟨P'.map Q_lim, inferInstance⟩ :=
    Subtype.ext hmap_eq
  rw [← hpt]
  exact hqf_clt.tendsto

private lemma wald_clt_from_gmm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k ℓ q : ℕ} (hq : 0 < q)
    {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)} {β : EuclideanSpace ℝ (Fin k)}
    (h : Ch12.Assumption12_2 P Y X Z β)
    {What : ℕ → Ω → Matrix (Fin ℓ) (Fin ℓ) ℝ} {W : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hW_aem : ∀ n, AEMeasurable (What n) P)
    (hW_inm : TendstoInMeasure P What atTop (fun _ => W))
    (hW_pd : W.PosDef)
    {Vhat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ}
    (hV_aem : ∀ n, AEMeasurable (Vhat n) P)
    (hV_inm : TendstoInMeasure P Vhat atTop
      (fun _ => gmmSandwich (Ch12.popCrossMat P (Z 0) (X 0)) W
        (Ch12.scoreCov2SLS P (Y 0) (X 0) (Z 0) β)))
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)} (hr_meas : Measurable r)
    (hr : Ch07.Assumption7_3 r β)
    {θ₀ : EuclideanSpace ℝ (Fin q)} (hH₀ : r β = θ₀) :
    let β_hat := gmmEstimator Y X Z What
    (∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
      {Q_lim : Ω' → ℝ},
      HasLaw Q_lim (StatLean.MultipleTesting.chiSquared q) P' →
      TendstoInDistribution (gmmWaldStatistic β_hat Vhat r θ₀) atTop Q_lim (fun _ => P) P') ∧
    (∀ {c α : ℝ}, α = 1 - ProbabilityTheory.cdf (StatLean.MultipleTesting.chiSquared q) c →
      Tendsto (fun n => P.real {ω | c < gmmWaldStatistic β_hat Vhat r θ₀ n ω}) atTop (𝓝 α)) := by
  intro β_hat
  refine ⟨fun hQ_lim =>
    wald_clt_from_gmm_law hq h hW_aem hW_inm hW_pd hV_aem hV_inm hr_meas hr hH₀ hQ_lim,
    fun {c α} hα => ?_⟩
  have : NeZero q := ⟨hq.ne'⟩
  have hQ_id : HasLaw (id : ℝ → ℝ) (StatLean.MultipleTesting.chiSquared q)
      (StatLean.MultipleTesting.chiSquared q) := ⟨aemeasurable_id, Measure.map_id⟩
  exact tendsto_probReal_gt_of_tendstoInDistribution_chiSquared
    (wald_clt_from_gmm_law hq h hW_aem hW_inm hW_pd hV_aem hV_inm hr_meas hr hH₀ hQ_id) hα

/-- ECON Theorem 13.8.
GMM Wald Test Asymptotic Distribution and Size: under `0 < q`, `Ch12.Assumption12_2 P Y X Z β`,
`What_n →p W` with `W.PosDef`, Borel-measurable `r : ℝ^k → ℝ^q`, `Ch07.Assumption7_3 r β`, and
`H₀ : r β = θ₀`:
1. Using the sandwich covariance estimator `V̂_β` from (13.10) (evaluated with either uncentered
   `Ω̂(β̂_gmm)` or centered `Ω̂*(β̂_gmm)`), `gmmWaldStatistic →d χ²_q` and
   `P.real {ω | c < W_n ω} → α` for `α = 1 - cdf (chiSquared q) c`.
2. When `W = c₀ • Ω⁻¹` (`c₀ > 0`, efficient or iterated GMM) or `ℓ = k` (just-identified), the
   simplified covariance estimator `V̂_β = (Q̂' Ω̂⁻¹ Q̂)⁻¹` from (13.11) is also consistent for
   `gmmSandwich Q W Ω` and yields the same `χ²_q` limit and asymptotic size `α`. -/
theorem theorem_13_8 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k ℓ q : ℕ} (hq : 0 < q)
    {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)} {β : EuclideanSpace ℝ (Fin k)}
    (h : Ch12.Assumption12_2 P Y X Z β)
    {What : ℕ → Ω → Matrix (Fin ℓ) (Fin ℓ) ℝ} {W : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hW_aem : ∀ n, AEMeasurable (What n) P)
    (hW_inm : TendstoInMeasure P What atTop (fun _ => W))
    (hW_pd : W.PosDef)
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)} (hr_meas : Measurable r)
    (hr : Ch07.Assumption7_3 r β)
    {θ₀ : EuclideanSpace ℝ (Fin q)} (hH₀ : r β = θ₀) :
    let β_hat := gmmEstimator Y X Z What
    let Ω_hat := gmmOmegaHat Y X Z β_hat
    let Ω_hat_c := gmmOmegaHatCentered Y X Z β_hat
    let V_hat := gmmVarHat X Z What Ω_hat
    let V_hat_c := gmmVarHat X Z What Ω_hat_c
    let V_hat_eff := gmmVarHatEff X Z Ω_hat
    ((∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
        {Q_lim : Ω' → ℝ},
        HasLaw Q_lim (StatLean.MultipleTesting.chiSquared q) P' →
        TendstoInDistribution (gmmWaldStatistic β_hat V_hat r θ₀) atTop Q_lim (fun _ => P) P') ∧
      (∀ {c α : ℝ}, α = 1 - ProbabilityTheory.cdf (StatLean.MultipleTesting.chiSquared q) c →
        Tendsto (fun n => P.real {ω | c < gmmWaldStatistic β_hat V_hat r θ₀ n ω}) atTop (𝓝 α))) ∧
    ((∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
        {Q_lim : Ω' → ℝ},
        HasLaw Q_lim (StatLean.MultipleTesting.chiSquared q) P' →
        TendstoInDistribution (gmmWaldStatistic β_hat V_hat_c r θ₀) atTop Q_lim (fun _ => P) P') ∧
      (∀ {c α : ℝ}, α = 1 - ProbabilityTheory.cdf (StatLean.MultipleTesting.chiSquared q) c →
        Tendsto (fun n => P.real {ω | c < gmmWaldStatistic β_hat V_hat_c r θ₀ n ω}) atTop (𝓝 α))) ∧
    (((∃ c₀ : ℝ, 0 < c₀ ∧ W = c₀ • (Ch12.scoreCov2SLS P (Y 0) (X 0) (Z 0) β)⁻¹) ∨ ℓ = k) →
      (∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
        {Q_lim : Ω' → ℝ},
        HasLaw Q_lim (StatLean.MultipleTesting.chiSquared q) P' →
        TendstoInDistribution (gmmWaldStatistic β_hat V_hat_eff r θ₀) atTop Q_lim (fun _ => P) P') ∧
      (∀ {c α : ℝ}, α = 1 - ProbabilityTheory.cdf (StatLean.MultipleTesting.chiSquared q) c →
        Tendsto (fun n => P.real {ω | c < gmmWaldStatistic β_hat V_hat_eff r θ₀ n ω}) atTop (𝓝 α))) := by
  intro β_hat Ω_hat Ω_hat_c V_hat V_hat_c V_hat_eff
  set Q := Ch12.popCrossMat P (Z 0) (X 0)
  set Ω_mat := Ch12.scoreCov2SLS P (Y 0) (X 0) (Z 0) β
  obtain ⟨hM_pd, _, hβ_aem, hβ_inm, _⟩ := theorem_13_3.{_, 0} h hW_aem hW_inm hW_pd
  obtain ⟨hΩ_aem, hΩc_aem, hΩ_inm, hΩc_inm⟩ := gmmOmegaHat_consistent h hβ_aem hβ_inm
  obtain ⟨_, _, hQXZ_inm, hQZX_inm, _, _, _, _, _⟩ := Ch12.theorem_12_1 h.toAssumption12_1
  have hQXZ_eq : Ch12.popCrossMat P (X 0) (Z 0) = Qᵀ :=
    (popCrossMat_transpose_ch13 P (Z 0) (X 0)).symm
  rw [hQXZ_eq] at hQXZ_inm
  have hX_aem : ∀ i, AEMeasurable (X i) P :=
    fun i => ((h.ident i).comp (measurable_fst.comp measurable_snd)).aemeasurable_fst
  have hZ_aem : ∀ i, AEMeasurable (Z i) P :=
    fun i => ((h.ident i).comp (measurable_snd.comp measurable_snd)).aemeasurable_fst
  have hXZ_aem : ∀ n, AEMeasurable (Ch12.sampleCrossMat X Z n) P :=
    fun n => aemeasurable_sampleCrossMat hX_aem hZ_aem n
  have hZX_aem : ∀ n, AEMeasurable (Ch12.sampleCrossMat Z X n) P :=
    fun n => aemeasurable_sampleCrossMat hZ_aem hX_aem n
  have hQT_eq : ∀ n ω, (Ch12.sampleCrossMat Z X n ω)ᵀ = Ch12.sampleCrossMat X Z n ω := fun n ω => by
    ext a b; simp [Ch12.sampleCrossMat, Matrix.sum_apply, mul_comm]
  -- Helper: gmmSandwich Qhat What Ω̃ →p gmmSandwich Q W Ω_mat and AEMeasurable
  have hV_sand : ∀ {Ω_est : ℕ → Ω → Matrix (Fin ℓ) (Fin ℓ) ℝ},
      (∀ n, AEMeasurable (Ω_est n) P) →
      TendstoInMeasure P Ω_est atTop (fun _ => Ω_mat) →
      (∀ n, AEMeasurable (gmmVarHat X Z What Ω_est n) P) ∧
        TendstoInMeasure P (gmmVarHat X Z What Ω_est) atTop (fun _ => gmmSandwich Q W Ω_mat) := by
    intro Ω_est hE_aem hE_inm
    have hbread_inm := tendstoInMeasure_matMul_ch13
      (tendstoInMeasure_matMul_ch13 hQXZ_inm hW_inm) hQZX_inm
    have hbinv_inm := tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
      (Ch07.continuousAt_inv_of_posDef hM_pd) hbread_inm
    have hmeat_inm := tendstoInMeasure_matMul_ch13
      (tendstoInMeasure_matMul_ch13
        (tendstoInMeasure_matMul_ch13
          (tendstoInMeasure_matMul_ch13 hQXZ_inm hW_inm) hE_inm)
        hW_inm) hQZX_inm
    have hV_raw := tendstoInMeasure_matMul_ch13
      (tendstoInMeasure_matMul_ch13 hbinv_inm hmeat_inm) hbinv_inm
    refine ⟨fun n => ?_, hV_raw.congr (fun n => Eventually.of_forall fun ω => by
        simp [gmmVarHat, gmmSandwich, hQT_eq n ω])
      (Eventually.of_forall fun _ => rfl)⟩
    have hb_aem : AEMeasurable (fun ω =>
        (Ch12.sampleCrossMat Z X n ω)ᵀ * What n ω * Ch12.sampleCrossMat Z X n ω) P := by
      have heq : (fun ω => (Ch12.sampleCrossMat Z X n ω)ᵀ * What n ω * Ch12.sampleCrossMat Z X n ω) =
          fun ω => Ch12.sampleCrossMat X Z n ω * What n ω * Ch12.sampleCrossMat Z X n ω :=
        funext fun ω => by rw [hQT_eq n ω]
      rw [heq]
      exact aemeasurable_mat_mul (aemeasurable_mat_mul (hXZ_aem n) (hW_aem n)) (hZX_aem n)
    have hbinv_aem := aemeasurable_mat_inv hb_aem
    have hm_aem : AEMeasurable (fun ω =>
        (Ch12.sampleCrossMat Z X n ω)ᵀ * What n ω * Ω_est n ω * What n ω *
          Ch12.sampleCrossMat Z X n ω) P := by
      have heq : (fun ω => (Ch12.sampleCrossMat Z X n ω)ᵀ * What n ω * Ω_est n ω * What n ω *
          Ch12.sampleCrossMat Z X n ω) =
          fun ω => Ch12.sampleCrossMat X Z n ω * What n ω * Ω_est n ω * What n ω *
            Ch12.sampleCrossMat Z X n ω :=
        funext fun ω => by rw [hQT_eq n ω]
      rw [heq]
      exact aemeasurable_mat_mul
        (aemeasurable_mat_mul
          (aemeasurable_mat_mul
            (aemeasurable_mat_mul (hXZ_aem n) (hW_aem n)) (hE_aem n))
          (hW_aem n))
        (hZX_aem n)
    exact aemeasurable_mat_mul (aemeasurable_mat_mul hbinv_aem hm_aem) hbinv_aem
  obtain ⟨hV1_aem, hV1_inm⟩ := hV_sand hΩ_aem hΩ_inm
  obtain ⟨hV2_aem, hV2_inm⟩ := hV_sand hΩc_aem hΩc_inm
  refine ⟨wald_clt_from_gmm hq h hW_aem hW_inm hW_pd hV1_aem hV1_inm hr_meas hr hH₀,
    wald_clt_from_gmm hq h hW_aem hW_inm hW_pd hV2_aem hV2_inm hr_meas hr hH₀,
    fun hcond => ?_⟩
  -- Part 2: Simplified covariance estimator (13.11) when W = c₀ • Ω⁻¹ or ℓ = k
  have hQ_inj : Function.Injective Q.mulVec :=
    (Ch07.matrix_rank_eq_iff_injective_mulVec Q).mp h.rank_QZX
  have hK_pd : (Qᵀ * Ω_mat⁻¹ * Q).PosDef := posDef_quad h.posDef_Ω.inv hQ_inj
  have hΩinv_inm : TendstoInMeasure P (fun n ω => (Ω_hat n ω)⁻¹) atTop (fun _ => Ω_mat⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
      (Ch07.continuousAt_inv_of_posDef h.posDef_Ω) hΩ_inm
  have hKhat_inm := tendstoInMeasure_matMul_ch13
    (tendstoInMeasure_matMul_ch13 hQXZ_inm hΩinv_inm) hQZX_inm
  have hVeff_raw := tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
    (Ch07.continuousAt_inv_of_posDef hK_pd) hKhat_inm
  have hVeff_inm_eff : TendstoInMeasure P V_hat_eff atTop (fun _ => gmmEffVar Q Ω_mat) :=
    hVeff_raw.congr (fun n => Eventually.of_forall fun ω => by
      simp [V_hat_eff, gmmVarHatEff, gmmEffVar, hQT_eq n ω])
      (Eventually.of_forall fun _ => rfl)
  have hVeff_aem : ∀ n, AEMeasurable (V_hat_eff n) P := fun n => by
    have heq : V_hat_eff n = fun ω =>
        (Ch12.sampleCrossMat X Z n ω * (Ω_hat n ω)⁻¹ * Ch12.sampleCrossMat Z X n ω)⁻¹ := by
      ext ω a b; simp [V_hat_eff, gmmVarHatEff, gmmEffVar, hQT_eq n ω]
    rw [heq]
    exact aemeasurable_mat_inv (aemeasurable_mat_mul
      (aemeasurable_mat_mul (hXZ_aem n) (aemeasurable_mat_inv (hΩ_aem n))) (hZX_aem n))
  have hsw_eq_eff : gmmSandwich Q W Ω_mat = gmmEffVar Q Ω_mat := by
    rcases hcond with ⟨c₀, hc₀_pos, rfl⟩ | hℓk
    · have hc₀_ne : c₀ ≠ 0 := hc₀_pos.ne'
      have hΩ_det : IsUnit Ω_mat.det := (Matrix.isUnit_iff_isUnit_det _).mp h.posDef_Ω.isUnit
      have hK_det : IsUnit (Qᵀ * Ω_mat⁻¹ * Q).det := (Matrix.isUnit_iff_isUnit_det _).mp hK_pd.isUnit
      dsimp [gmmSandwich, gmmEffVar]
      have h1 : (Qᵀ * (c₀ • Ω_mat⁻¹) * Q)⁻¹ = c₀⁻¹ • (Qᵀ * Ω_mat⁻¹ * Q)⁻¹ := by
        rw [Matrix.mul_smul, Matrix.smul_mul, Ch07.matrix_smul_inv hc₀_ne]
      have h2 : Qᵀ * (c₀ • Ω_mat⁻¹) * Ω_mat * (c₀ • Ω_mat⁻¹) * Q =
          (c₀ * c₀) • (Qᵀ * Ω_mat⁻¹ * Q) := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
        congr 1
        calc Qᵀ * Ω_mat⁻¹ * Ω_mat * Ω_mat⁻¹ * Q
            = Qᵀ * (Ω_mat⁻¹ * Ω_mat) * Ω_mat⁻¹ * Q := by simp only [Matrix.mul_assoc]
          _ = Qᵀ * Ω_mat⁻¹ * Q := by rw [Matrix.nonsing_inv_mul _ hΩ_det, Matrix.mul_one]
      rw [h1, h2]
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        Matrix.nonsing_inv_mul _ hK_det, Matrix.one_mul]
      have hc_cancel : c₀⁻¹ * (c₀ * c₀ * c₀⁻¹) = 1 := by field_simp [hc₀_ne]
      rw [hc_cancel, one_smul]
    · subst hℓk
      have hQ_det : IsUnit Q.det := by
        rw [isUnit_iff_ne_zero]
        intro h0
        obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
        exact hv_ne (hQ_inj (hv0.trans (Matrix.mulVec_zero Q).symm))
      have hQT_det : IsUnit Qᵀ.det := by rwa [Matrix.det_transpose]
      have hW_det : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hW_pd.isUnit
      have hinv1 : (Qᵀ * W * Q)⁻¹ = Q⁻¹ * W⁻¹ * (Qᵀ)⁻¹ := by
        rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
      have hinv2 : (Qᵀ * Ω_mat⁻¹ * Q)⁻¹ = Q⁻¹ * Ω_mat * (Qᵀ)⁻¹ := by
        have hΩ_det : IsUnit Ω_mat.det := (Matrix.isUnit_iff_isUnit_det _).mp h.posDef_Ω.isUnit
        have hΩinv_inv : (Ω_mat⁻¹)⁻¹ = Ω_mat :=
          Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul _ hΩ_det)
        rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hΩinv_inv, Matrix.mul_assoc]
      dsimp [gmmSandwich, gmmEffVar]
      rw [hinv1, hinv2]
      calc (Q⁻¹ * W⁻¹ * (Qᵀ)⁻¹) * (Qᵀ * W * Ω_mat * W * Q) * (Q⁻¹ * W⁻¹ * (Qᵀ)⁻¹)
          = Q⁻¹ * W⁻¹ * ((Qᵀ)⁻¹ * Qᵀ) * W * Ω_mat * W * (Q * Q⁻¹) * W⁻¹ * (Qᵀ)⁻¹ := by
            simp only [Matrix.mul_assoc]
        _ = Q⁻¹ * (W⁻¹ * W) * Ω_mat * (W * W⁻¹) * (Qᵀ)⁻¹ := by
            rw [Matrix.nonsing_inv_mul _ hQT_det, Matrix.mul_nonsing_inv _ hQ_det]
            simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = Q⁻¹ * Ω_mat * (Qᵀ)⁻¹ := by
            rw [Matrix.nonsing_inv_mul _ hW_det, Matrix.mul_nonsing_inv _ hW_det,
              Matrix.mul_one, Matrix.mul_one]
  rw [← hsw_eq_eff] at hVeff_inm_eff
  exact wald_clt_from_gmm hq h hW_aem hW_inm hW_pd hVeff_aem hVeff_inm_eff hr_meas hr hH₀

/-! ### Result 13.15 (Closed-Form Linearly Constrained GMM Estimator) -/

/-- ECON Result (13.15 closed-form linearly constrained GMM estimator).
Orthogonal quadratic decomposition of `gmmCriterionMat` around `gmmLinMat` under symmetric `W`
and positive definite `(Xᵀ * Z * W * Zᵀ * X).PosDef`. -/
theorem gmmCriterionMat_decomp_of_posDef {n k ℓ : ℕ}
    (X : Matrix (Fin n) (Fin k) ℝ) (Z : Matrix (Fin n) (Fin ℓ) ℝ)
    (Y : Fin n → ℝ) (W : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (hW : W.IsSymm) (hM : (Xᵀ * Z * W * Zᵀ * X).PosDef) (β : Fin k → ℝ) :
    let βhat := gmmLinMat X Z Y W
    let M := Xᵀ * Z * W * Zᵀ * X
    gmmCriterionMat X Z Y W β =
      gmmCriterionMat X Z Y W βhat + (n : ℝ)⁻¹ * ((β - βhat) ⬝ᵥ (M *ᵥ (β - βhat))) := by
  intro βhat M
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp [gmmCriterionMat, gmmSampleMomentMat]
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have hM_det : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
    have hfoc : (Xᵀ * Z * W) *ᵥ (Zᵀ *ᵥ (Y - X *ᵥ βhat)) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_sub]
      have h1 : (Xᵀ * Z * W) *ᵥ ((Zᵀ * X) *ᵥ βhat) = M *ᵥ βhat := by
        dsimp [M]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      have h2 : M *ᵥ βhat = (Xᵀ * Z * W) *ᵥ (Zᵀ *ᵥ Y) := by
        dsimp [βhat, gmmLinMat]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM_det, Matrix.one_mulVec,
          ← Matrix.mulVec_mulVec]
      rw [h1, h2, sub_self]
    set r_hat : Fin ℓ → ℝ := Zᵀ *ᵥ (Y - X *ᵥ βhat)
    set d : Fin k → ℝ := β - βhat
    have hr_β : Zᵀ *ᵥ (Y - X *ᵥ β) = r_hat - (Zᵀ * X) *ᵥ d := by
      have hsub : Y - X *ᵥ β = (Y - X *ᵥ βhat) - X *ᵥ d := by
        dsimp [d]; rw [Matrix.mulVec_sub]; abel
      rw [hsub, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    have hcrit : ∀ b : Fin k → ℝ,
        gmmCriterionMat X Z Y W b =
          (n : ℝ)⁻¹ * ((Zᵀ *ᵥ (Y - X *ᵥ b)) ⬝ᵥ (W *ᵥ (Zᵀ *ᵥ (Y - X *ᵥ b)))) := by
      intro b
      dsimp [gmmCriterionMat, gmmSampleMomentMat]
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      field_simp [hn0]
    rw [hcrit β, hcrit βhat, hr_β]
    have hcross1 : ((Zᵀ * X) *ᵥ d) ⬝ᵥ (W *ᵥ r_hat) = 0 := by
      rw [mulVec_dotProduct_transpose]
      have htr : (Zᵀ * X)ᵀ = Xᵀ * Z := by simp [Matrix.transpose_mul]
      have hfoc' : (Xᵀ * Z) *ᵥ (W *ᵥ r_hat) = 0 := by
        rw [Matrix.mulVec_mulVec]; exact hfoc
      rw [htr, hfoc', dotProduct_zero]
    have hcross2 : r_hat ⬝ᵥ (W *ᵥ ((Zᵀ * X) *ᵥ d)) = 0 := by
      rw [dotProduct_mulVec_symm hW, hcross1]
    have hquad_d : ((Zᵀ * X) *ᵥ d) ⬝ᵥ (W *ᵥ ((Zᵀ * X) *ᵥ d)) = d ⬝ᵥ (M *ᵥ d) := by
      rw [mulVec_dotProduct_transpose, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      dsimp [M]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [Matrix.mulVec_sub W, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      hcross1, hcross2, hquad_d]
    ring

/-- ECON Result (13.15 closed-form linearly constrained GMM estimator).
Suppose `W.IsSymm`, `M := Xᵀ * Z * W * Zᵀ * X` satisfies `M.PosDef` (e.g., `W.PosDef` and
`Function.Injective (Zᵀ * X).mulVec`), and `Function.Injective R.mulVec`. Let
`βhat := gmmLinMat X Z Y W` and `βc := cgmmLinMat X Z Y W R c` (13.16). Then:
1. `(Rᵀ * M⁻¹ * R).PosDef` and `Rᵀ *ᵥ βc = c`.
2. `gmmCriterionMat X Z Y W βc = gmmCriterionMat X Z Y W βhat + n⁻¹ * ((Rᵀ *ᵥ βhat - c) ⬝ᵥ ((Rᵀ * M⁻¹ * R)⁻¹ *ᵥ (Rᵀ *ᵥ βhat - c)))`.
3. For every feasible `β` with `Rᵀ *ᵥ β = c`,
   `gmmCriterionMat X Z Y W β = gmmCriterionMat X Z Y W βc + n⁻¹ * ((β - βc) ⬝ᵥ (M *ᵥ (β - βc)))`.
4. `βc` is the unique global minimizer of `gmmCriterionMat X Z Y W` on `{β | Rᵀ *ᵥ β = c}`. -/
theorem result_13_15_closed_form_linearly_constrained {n k ℓ q : ℕ}
    (X : Matrix (Fin n) (Fin k) ℝ) (Z : Matrix (Fin n) (Fin ℓ) ℝ)
    (Y : Fin n → ℝ) (W : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (R : Matrix (Fin k) (Fin q) ℝ) (c : Fin q → ℝ)
    (hW : W.IsSymm) (hM : (Xᵀ * Z * W * Zᵀ * X).PosDef)
    (hR : Function.Injective R.mulVec) :
    let βhat := gmmLinMat X Z Y W
    let βc := cgmmLinMat X Z Y W R c
    let M := Xᵀ * Z * W * Zᵀ * X
    (Rᵀ * M⁻¹ * R).PosDef ∧
      Rᵀ *ᵥ βc = c ∧
      gmmCriterionMat X Z Y W βc =
        gmmCriterionMat X Z Y W βhat +
          (n : ℝ)⁻¹ * ((Rᵀ *ᵥ βhat - c) ⬝ᵥ ((Rᵀ * M⁻¹ * R)⁻¹ *ᵥ (Rᵀ *ᵥ βhat - c))) ∧
      (∀ β : Fin k → ℝ, Rᵀ *ᵥ β = c →
        gmmCriterionMat X Z Y W β =
          gmmCriterionMat X Z Y W βc + (n : ℝ)⁻¹ * ((β - βc) ⬝ᵥ (M *ᵥ (β - βc)))) ∧
      (∀ β : Fin k → ℝ, Rᵀ *ᵥ β = c →
        gmmCriterionMat X Z Y W βc ≤ gmmCriterionMat X Z Y W β) ∧
      (∀ β : Fin k → ℝ, Rᵀ *ᵥ β = c →
        (gmmCriterionMat X Z Y W β = gmmCriterionMat X Z Y W βc ↔ β = βc)) := by
  intro βhat βc M
  set H : Matrix (Fin q) (Fin q) ℝ := Rᵀ * M⁻¹ * R
  have hH_pd : H.PosDef := posDef_quad hM.inv hR
  have hM_det : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hH_det : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH_pd.isUnit
  have hM_symm : M.IsSymm := isSymm_of_posDef hM
  have hMinv_symm : (M⁻¹).IsSymm := isSymm_of_posDef hM.inv
  have hHinv_symm : (H⁻¹).IsSymm := isSymm_of_posDef hH_pd.inv
  have hfeas : Rᵀ *ᵥ βc = c := by
    dsimp [βc, cgmmLinMat, Ch08.mdBeta]
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    have ha : Rᵀ * (M⁻¹ * R * H⁻¹) = H * H⁻¹ := by
      dsimp [H]; simp only [Matrix.mul_assoc]
    rw [ha, Matrix.mul_nonsing_inv H hH_det, Matrix.one_mulVec, sub_sub_cancel]
  set δ : Fin q → ℝ := Rᵀ *ᵥ βhat - c
  have hdiff_c : βc - βhat = -((M⁻¹ * R * H⁻¹) *ᵥ δ) := by
    dsimp [βc, cgmmLinMat, Ch08.mdBeta, M, H, δ]
    abel
  have hM_diff : M *ᵥ (βc - βhat) = -((R * H⁻¹) *ᵥ δ) := by
    rw [hdiff_c, Matrix.mulVec_neg, Matrix.mulVec_mulVec]
    congr 1
    have ha : M * (M⁻¹ * R * H⁻¹) = (M * M⁻¹) * R * H⁻¹ := by simp only [Matrix.mul_assoc]
    rw [ha, Matrix.mul_nonsing_inv M hM_det, Matrix.one_mul]
  have hquad_gap : (βc - βhat) ⬝ᵥ (M *ᵥ (βc - βhat)) = δ ⬝ᵥ (H⁻¹ *ᵥ δ) := by
    rw [hM_diff, hdiff_c, neg_dotProduct, dotProduct_neg, neg_neg,
      mulVec_dotProduct_transpose, Matrix.mulVec_mulVec]
    have htr : (M⁻¹ * R * H⁻¹)ᵀ * (R * H⁻¹) = H⁻¹ := by
      rw [Matrix.transpose_mul (M⁻¹ * R) H⁻¹, Matrix.transpose_mul M⁻¹ R,
        hHinv_symm.eq, hMinv_symm.eq]
      calc (H⁻¹ * (Rᵀ * M⁻¹)) * (R * H⁻¹)
          = H⁻¹ * (Rᵀ * M⁻¹ * R) * H⁻¹ := by simp only [Matrix.mul_assoc]
        _ = (H⁻¹ * H) * H⁻¹ := by dsimp [H]
        _ = H⁻¹ := by rw [Matrix.nonsing_inv_mul H hH_det, Matrix.one_mul]
    rw [htr]
  have hJ_βc : gmmCriterionMat X Z Y W βc =
      gmmCriterionMat X Z Y W βhat + (n : ℝ)⁻¹ * (δ ⬝ᵥ (H⁻¹ *ᵥ δ)) := by
    rw [gmmCriterionMat_decomp_of_posDef X Z Y W hW hM βc, hquad_gap]
  have hpyth : ∀ β : Fin k → ℝ, Rᵀ *ᵥ β = c →
      gmmCriterionMat X Z Y W β =
        gmmCriterionMat X Z Y W βc + (n : ℝ)⁻¹ * ((β - βc) ⬝ᵥ (M *ᵥ (β - βc))) := by
    intro β hβ
    rw [gmmCriterionMat_decomp_of_posDef X Z Y W hW hM β,
      gmmCriterionMat_decomp_of_posDef X Z Y W hW hM βc]
    have horth_R : Rᵀ *ᵥ (β - βc) = 0 := by rw [Matrix.mulVec_sub, hβ, hfeas, sub_self]
    have hcross1 : (β - βc) ⬝ᵥ (M *ᵥ (βc - βhat)) = 0 := by
      rw [hM_diff, dotProduct_neg, dotProduct_comm, mulVec_dotProduct_transpose,
        Matrix.transpose_mul, hHinv_symm.eq, ← Matrix.mulVec_mulVec, horth_R,
        Matrix.mulVec_zero, dotProduct_zero, neg_zero]
    have hcross2 : (βc - βhat) ⬝ᵥ (M *ᵥ (β - βc)) = 0 := by
      rw [dotProduct_mulVec_symm hM_symm, hcross1]
    have hsplit : β - βhat = (β - βc) + (βc - βhat) := by abel
    have hq_expand : (β - βhat) ⬝ᵥ (M *ᵥ (β - βhat)) =
        (βc - βhat) ⬝ᵥ (M *ᵥ (βc - βhat)) + (β - βc) ⬝ᵥ (M *ᵥ (β - βc)) := by
      rw [hsplit, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
        hcross1, hcross2]
      ring
    rw [hq_expand]; ring
  have hmin : ∀ β : Fin k → ℝ, Rᵀ *ᵥ β = c →
      gmmCriterionMat X Z Y W βc ≤ gmmCriterionMat X Z Y W β := by
    intro β hβ
    rw [hpyth β hβ]
    have hnn1 : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
    have hnn2 : 0 ≤ (β - βc) ⬝ᵥ (M *ᵥ (β - βc)) := by
      simpa [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg (β - βc)
    linarith [mul_nonneg hnn1 hnn2]
  refine ⟨hH_pd, hfeas, hJ_βc, hpyth, hmin, fun β hβ => ?_⟩
  constructor
  · intro heq
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · ext a; exact Fin.elim0 a
      · exfalso
        have hM0 : M = 0 := by ext a b; rfl
        let u : Fin k → ℝ := fun a => if a = ⟨0, hk_pos⟩ then 1 else 0
        have hu_ne : u ≠ 0 := fun hc =>
          (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [u] using congrFun hc ⟨0, hk_pos⟩)
        have hp : 0 < u ⬝ᵥ (M *ᵥ u) := by
          simpa [star_trivial] using hM.dotProduct_mulVec_pos hu_ne
        rw [hM0, Matrix.zero_mulVec, dotProduct_zero] at hp
        exact lt_irrefl 0 hp
    · have hn_inv_pos : 0 < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hn_pos)
      rw [hpyth β hβ] at heq
      have hprod0 : (n : ℝ)⁻¹ * ((β - βc) ⬝ᵥ (M *ᵥ (β - βc))) = 0 := by linarith
      have hq0 : (β - βc) ⬝ᵥ (M *ᵥ (β - βc)) = 0 :=
        (mul_eq_zero.mp hprod0).resolve_left hn_inv_pos.ne'
      by_contra hne
      have hp : 0 < (β - βc) ⬝ᵥ (M *ᵥ (β - βc)) := by
        simpa [star_trivial] using hM.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
      linarith
  · intro h_eq
    rw [h_eq]

/-! ### Theorem 13.9 (Asymptotic Normality of Linearly Constrained GMM) -/

private lemma tendstoInMeasure_const_ch13 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a b : ℕ} (M₀ : Matrix (Fin a) (Fin b) ℝ) :
    TendstoInMeasure P (fun (_ : ℕ) (_ : Ω) => M₀) atTop (fun _ => M₀) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  simp [hε.not_ge]

/-- ECON Theorem 13.9.
Asymptotic Normality of Linearly Constrained GMM: under `Ch12.Assumption12_2 P Y X Z β`,
`What_n →p W` with `W.PosDef`, and `Ch08.Assumption8_1 R β.ofLp c` (`Function.Injective R.mulVec`
and `Rᵀ *ᵥ β.ofLp = c`):
1. Four-term covariance identity (13.18):
   `Ch08.mdAsympVar (gmmSandwich Q W Ω) (Qᵀ * W * Q) R = cgmmAsympVar Q W Ω R`.
2. `cgmmEstimator Y X Z What R c` is a.e.-measurable for each `n` and consistent (`→p β`).
3. `√n • (cgmmEstimator Y X Z What R c n ω - β) →d N(0, cgmmAsympVar Q W Ω R)`. -/
theorem theorem_13_9 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k ℓ q : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)} {β : EuclideanSpace ℝ (Fin k)}
    (h : Ch12.Assumption12_2 P Y X Z β)
    {What : ℕ → Ω → Matrix (Fin ℓ) (Fin ℓ) ℝ} {W : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hW_aem : ∀ n, AEMeasurable (What n) P)
    (hW_inm : TendstoInMeasure P What atTop (fun _ => W))
    (hW_pd : W.PosDef)
    {R : Matrix (Fin k) (Fin q) ℝ} {c : Fin q → ℝ}
    (h81 : Ch08.Assumption8_1 R β.ofLp c) :
    let Q := Ch12.popCrossMat P (Z 0) (X 0)
    let Ω_mat := Ch12.scoreCov2SLS P (Y 0) (X 0) (Z 0) β
    Ch08.mdAsympVar (gmmSandwich Q W Ω_mat) (Qᵀ * W * Q) R = cgmmAsympVar Q W Ω_mat R ∧
      (∀ n, AEMeasurable (cgmmEstimator Y X Z What R c n) P) ∧
      TendstoInMeasure P (cgmmEstimator Y X Z What R c) atTop (fun _ => β) ∧
      (∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
        {Y_lim : Ω' → EuclideanSpace ℝ (Fin k)},
        HasLaw Y_lim (multivariateGaussian 0 (cgmmAsympVar Q W Ω_mat R)) P' →
        TendstoInDistribution
          (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (cgmmEstimator Y X Z What R c n ω - β))
          atTop Y_lim (fun _ => P) P') := by
  intro Q Ω_mat
  obtain ⟨hM_pd, hV_pd, hgmm_aem, hgmm_inm, hgmm_clt⟩ := theorem_13_3 h hW_aem hW_inm hW_pd
  set M := Qᵀ * W * Q
  set Vβ := gmmSandwich Q W Ω_mat
  have hcov_eq : Ch08.mdAsympVar Vβ M R = cgmmAsympVar Q W Ω_mat R := by
    rw [Ch08.mdAsympVar_eq_four_term (isSymm_of_posDef hM_pd) R]
    rfl
  obtain ⟨_, _, hQXZ_inm, hQZX_inm, _, _, _, _, _⟩ := Ch12.theorem_12_1 h.toAssumption12_1
  have hQXZ_eq : Ch12.popCrossMat P (X 0) (Z 0) = Qᵀ :=
    (popCrossMat_transpose_ch13 P (Z 0) (X 0)).symm
  rw [hQXZ_eq] at hQXZ_inm
  let Mhat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ :=
    fun n ω => Ch12.sampleCrossMat X Z n ω * What n ω * Ch12.sampleCrossMat Z X n ω
  have hMhat_inm : TendstoInMeasure P Mhat atTop (fun _ => M) :=
    tendstoInMeasure_matMul_ch13 (tendstoInMeasure_matMul_ch13 hQXZ_inm hW_inm) hQZX_inm
  have hMinv_inm : TendstoInMeasure P (fun n ω => (Mhat n ω)⁻¹) atTop (fun _ => M⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
      (Ch07.continuousAt_inv_of_posDef hM_pd) hMhat_inm
  have hH_pd : (Rᵀ * M⁻¹ * R).PosDef := posDef_quad hM_pd.inv h81.injective_R
  have hRt : TendstoInMeasure P (fun _ _ => Rᵀ) atTop (fun _ => Rᵀ) :=
    tendstoInMeasure_const_ch13 Rᵀ
  have hR_c : TendstoInMeasure P (fun _ _ => R) atTop (fun _ => R) :=
    tendstoInMeasure_const_ch13 R
  have hHhat_inm : TendstoInMeasure P (fun n ω => Rᵀ * (Mhat n ω)⁻¹ * R) atTop
      (fun _ => Rᵀ * M⁻¹ * R) :=
    tendstoInMeasure_matMul_ch13 (tendstoInMeasure_matMul_ch13 hRt hMinv_inm) hR_c
  have hHinv_inm : TendstoInMeasure P (fun n ω => (Rᵀ * (Mhat n ω)⁻¹ * R)⁻¹) atTop
      (fun _ => (Rᵀ * M⁻¹ * R)⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
      (Ch07.continuousAt_inv_of_posDef hH_pd) hHhat_inm
  let Phat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ := fun n ω => Ch08.mdProj (Mhat n ω) R
  have hPhat_inm : TendstoInMeasure P Phat atTop (fun _ => Ch08.mdProj M R) := by
    have hgain := tendstoInMeasure_matMul_ch13
      (tendstoInMeasure_matMul_ch13
        (tendstoInMeasure_matMul_ch13 hMinv_inm hR_c) hHinv_inm) hRt
    let sub1 : Matrix (Fin k) (Fin k) ℝ → Matrix (Fin k) (Fin k) ℝ := fun A => 1 - A
    have hs_cont : Continuous sub1 :=
      continuous_pi fun a => continuous_pi fun b =>
        continuous_const.sub ((continuous_apply b).comp (continuous_apply a))
    exact (tendstoInMeasure_comp_continuousAt_const (h := sub1) hs_cont.continuousAt hgain).congr
      (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
  -- Measurability of Mhat and Phat
  have hX_aem : ∀ i, AEMeasurable (X i) P :=
    fun i => ((h.ident i).comp (measurable_fst.comp measurable_snd)).aemeasurable_fst
  have hZ_aem : ∀ i, AEMeasurable (Z i) P :=
    fun i => ((h.ident i).comp (measurable_snd.comp measurable_snd)).aemeasurable_fst
  have hPhat_aem : ∀ n, AEMeasurable (Phat n) P := fun n => by
    have hM_aem := aemeasurable_mat_mul
      (aemeasurable_mat_mul (aemeasurable_sampleCrossMat hX_aem hZ_aem n) (hW_aem n))
      (aemeasurable_sampleCrossMat hZ_aem hX_aem n)
    have hMinv_aem := aemeasurable_mat_inv hM_aem
    have hRt_aem : AEMeasurable (fun _ : Ω => Rᵀ) P := aemeasurable_const
    have hR_aem : AEMeasurable (fun _ : Ω => R) P := aemeasurable_const
    have hHinv_aem := aemeasurable_mat_inv
      (aemeasurable_mat_mul (aemeasurable_mat_mul hRt_aem hMinv_aem) hR_aem)
    have hG_aem := aemeasurable_mat_mul
      (aemeasurable_mat_mul (aemeasurable_mat_mul hMinv_aem hR_aem) hHinv_aem)
      hRt_aem
    refine AEMeasurable.of_eval fun a => AEMeasurable.of_eval fun b => ?_
    simp only [Phat, Ch08.mdProj, Matrix.sub_apply]
    exact aemeasurable_const.sub (aemeasurable_mat_entry hG_aem a b)
  -- Action map (v, P) ↦ P *ᵥ v on EuclideanSpace
  let matToVec : Matrix (Fin k) (Fin k) ℝ → EuclideanSpace ℝ (Fin k × Fin k) :=
    fun A => WithLp.toLp 2 fun p => A p.1 p.2
  have hB_inm : TendstoInMeasure P (fun n ω => matToVec (Phat n ω)) atTop
      (fun _ => matToVec (Ch08.mdProj M R)) := by
    rw [tendstoInMeasure_euclideanSpace_iff_coord]
    intro p
    exact (Ch07.tendstoInMeasure_matrix_iff_entry.mp hPhat_inm) p.1 p.2
  have hB_aem : ∀ n, AEMeasurable (fun ω => matToVec (Phat n ω)) P := fun n =>
    (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
      (AEMeasurable.of_eval fun p => aemeasurable_mat_entry (hPhat_aem n) p.1 p.2)
  let actK : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k × Fin k) →
      EuclideanSpace ℝ (Fin k) :=
    fun p => WithLp.toLp 2 ((Matrix.of fun a b => p.2 (a, b)) *ᵥ p.1.ofLp)
  have hactK_cont : Continuous actK := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => ?_)
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    exact continuous_finsetSum Finset.univ fun b _ =>
      ((PiLp.continuous_apply 2 _ (a, b)).comp continuous_snd).mul
        ((PiLp.continuous_apply 2 _ b).comp continuous_fst)
  -- Exact finite-sample representation cgmmEstimator - β = Phat *ᵥ (gmmEstimator - β)
  have hcgmm_diff : ∀ n ω, cgmmEstimator Y X Z What R c n ω - β =
      actK (gmmEstimator Y X Z What n ω - β, matToVec (Phat n ω)) := fun n ω => by
    ext a
    have hex := congrFun (Ch08.mdBeta_sub_eq_mdProj_mulVec (Mhat n ω) R h81.valid
      (gmmEstimator Y X Z What n ω).ofLp) a
    simp only [cgmmEstimator, Mhat, Phat, PiLp.sub_apply, actK, matToVec, Matrix.mulVec,
      dotProduct, Matrix.of_apply] at hex ⊢
    exact hex
  have hcgmm_aem : ∀ n, AEMeasurable (cgmmEstimator Y X Z What R c n) P := fun n => by
    have hd_aem : AEMeasurable (fun ω => cgmmEstimator Y X Z What R c n ω - β) P :=
      (hactK_cont.measurable.comp_aemeasurable
        (((hgmm_aem n).sub_const β).prodMk (hB_aem n))).congr
        (ae_of_all P fun ω => (hcgmm_diff n ω).symm)
    exact (hd_aem.add_const β).congr (ae_of_all P fun ω => sub_add_cancel _ _)
  have hcgmm_inm : TendstoInMeasure P (cgmmEstimator Y X Z What R c) atTop (fun _ => β) := by
    have hd_gmm : TendstoInMeasure P (fun n ω => gmmEstimator Y X Z What n ω - β) atTop
        (fun _ => 0) := by
      have hm := tendstoInMeasure_comp_continuousAt_const
        (h := fun v : EuclideanSpace ℝ (Fin k) => v - β)
        (continuous_id.sub continuous_const).continuousAt hgmm_inm
      simpa using hm
    have hd_c := tendstoInMeasure_comp_continuousAt_const (h := actK) hactK_cont.continuousAt
      (tendstoInMeasure_prodMk_const hd_gmm hB_inm)
    have h0 : actK (0, matToVec (Ch08.mdProj M R)) = 0 := by ext a; simp [actK]
    rw [h0] at hd_c
    have hd_c' : TendstoInMeasure P (fun n ω => cgmmEstimator Y X Z What R c n ω - β) atTop
        (fun _ => 0) :=
      hd_c.congr (fun n => Eventually.of_forall fun ω => (hcgmm_diff n ω).symm)
        (Eventually.of_forall fun _ => rfl)
    have hadd := tendstoInMeasure_comp_continuousAt_const
      (h := fun v : EuclideanSpace ℝ (Fin k) => v + β)
      (continuous_id.add continuous_const).continuousAt hd_c'
    exact hadd.congr (fun n => Eventually.of_forall fun ω => sub_add_cancel _ _)
      (Eventually.of_forall fun _ => zero_add β)
  refine ⟨hcov_eq, hcgmm_aem, hcgmm_inm, fun {Ω'} _ {P'} _ {Y_lim} hY_lim => ?_⟩
  let P_β : Measure (EuclideanSpace ℝ (Fin k)) := multivariateGaussian 0 Vβ
  have hξ : HasLaw (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) P_β P_β :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hclt0 := (hgmm_clt hξ).continuous_comp_prodMk_of_tendstoInMeasure_const
    hactK_cont hB_inm hB_aem
  have hlhs_eq : (fun (n : ℕ) ω =>
      actK (Real.sqrt (n : ℝ) • (gmmEstimator Y X Z What n ω - β), matToVec (Phat n ω))) =
      fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (cgmmEstimator Y X Z What R c n ω - β) := by
    ext n ω a
    have ha := congrArg (fun v : EuclideanSpace ℝ (Fin k) => v a) (hcgmm_diff n ω)
    simp only [actK, matToVec, PiLp.smul_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      smul_eq_mul] at ha ⊢
    rw [ha, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [hlhs_eq] at hclt0
  dsimp only [id] at hclt0
  let L₀ : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    ProbabilityTheory.matrixToEuclideanCLMRect (Ch08.mdProj M R)
  have hfn_eq : (fun z : EuclideanSpace ℝ (Fin k) => actK (z, matToVec (Ch08.mdProj M R))) = L₀ := by
    ext z a
    simp [actK, matToVec, L₀, ProbabilityTheory.ofLp_matrixToEuclideanCLMRect,
      Matrix.mulVec, dotProduct]
  rw [hfn_eq] at hclt0
  have hmap_eq : P_β.map L₀ = P'.map Y_lim := by
    dsimp [P_β]
    rw [multivariateGaussian_map_clm L₀ 0 hV_pd.posSemidef, map_zero,
      clmToMatrix_matrixToEuclideanCLMRect]
    change multivariateGaussian 0 (Ch08.mdAsympVar Vβ M R) = P'.map Y_lim
    rw [hcov_eq, hY_lim.map_eq]
  have : IsProbabilityMeasure (P_β.map L₀) :=
    isProbabilityMeasure_map_of_aemeasurable hclt0.aemeasurable_limit
  have : IsProbabilityMeasure (P'.map Y_lim) :=
    isProbabilityMeasure_map_of_aemeasurable hY_lim.aemeasurable
  refine ⟨hclt0.forall_aemeasurable, hY_lim.aemeasurable, ?_⟩
  have hpt : (⟨P_β.map L₀, inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin k))) =
      ⟨P'.map Y_lim, inferInstance⟩ := Subtype.ext hmap_eq
  rw [← hpt]
  exact hclt0.tendsto

/-! ### Result 13.15 (Efficient Linearly Constrained GMM Estimator) -/

/-- ECON Result (13.15 efficient linearly constrained GMM estimator).
Under `1 ≤ n`, `Ωhat.PosDef`, `Function.Injective (Zᵀ * X).mulVec`, and
`Function.Injective R.mulVec`, setting `Qhat := n⁻¹ • (Zᵀ * X)` and
`Vhat := (Qhatᵀ * Ωhat⁻¹ * Qhat)⁻¹` (13.11):
1. `Vhat.PosDef` and `(Rᵀ * Vhat * R).PosDef`.
2. `(Xᵀ * Z * Ωhat⁻¹ * Zᵀ * X)⁻¹ = (n ^ 2)⁻¹ • Vhat`.
3. `cgmmLinMat X Z Y Ωhat⁻¹ R c = Ch08.emdBeta Vhat R c (gmmLinMat X Z Y Ωhat⁻¹)` (13.19 = 8.25). -/
theorem result_13_15_efficient_linearly_constrained_gmm {n k ℓ q : ℕ} (hn : 1 ≤ n)
    (X : Matrix (Fin n) (Fin k) ℝ) (Z : Matrix (Fin n) (Fin ℓ) ℝ)
    (Y : Fin n → ℝ) (Ωhat : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (R : Matrix (Fin k) (Fin q) ℝ) (c : Fin q → ℝ)
    (hΩ : Ωhat.PosDef) (hinjX : Function.Injective (Zᵀ * X).mulVec)
    (hR : Function.Injective R.mulVec) :
    let Qhat : Matrix (Fin ℓ) (Fin k) ℝ := (n : ℝ)⁻¹ • (Zᵀ * X)
    let Vhat : Matrix (Fin k) (Fin k) ℝ := (Qhatᵀ * Ωhat⁻¹ * Qhat)⁻¹
    Vhat.PosDef ∧
      (Rᵀ * Vhat * R).PosDef ∧
      (Xᵀ * Z * Ωhat⁻¹ * Zᵀ * X)⁻¹ = ((n : ℝ) ^ 2)⁻¹ • Vhat ∧
      cgmmLinMat X Z Y Ωhat⁻¹ R c = Ch08.emdBeta Vhat R c (gmmLinMat X Z Y Ωhat⁻¹) := by
  intro Qhat Vhat
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_inv_ne : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero hn_ne
  have hn2_ne : (n : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hn_ne
  have hn2_inv_ne : ((n : ℝ) ^ 2)⁻¹ ≠ 0 := inv_ne_zero hn2_ne
  have hinjQ : Function.Injective Qhat.mulVec := by
    intro u v huv
    dsimp [Qhat] at huv
    rw [Matrix.smul_mulVec, Matrix.smul_mulVec] at huv
    exact hinjX (smul_right_injective _ hn_inv_ne huv)
  have hK_pd : (Qhatᵀ * Ωhat⁻¹ * Qhat).PosDef := posDef_quad hΩ.inv hinjQ
  have hV_pd : Vhat.PosDef := hK_pd.inv
  have hRV_pd : (Rᵀ * Vhat * R).PosDef := posDef_quad hV_pd hR
  have hM_scale : Qhatᵀ * Ωhat⁻¹ * Qhat = ((n : ℝ) ^ 2)⁻¹ • (Xᵀ * Z * Ωhat⁻¹ * Zᵀ * X) := by
    dsimp [Qhat]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hs : (n : ℝ)⁻¹ * (n : ℝ)⁻¹ = ((n : ℝ) ^ 2)⁻¹ := by field_simp [hn_ne]
    rw [hs]
    simp only [Matrix.mul_assoc]
  have hMinv : (Xᵀ * Z * Ωhat⁻¹ * Zᵀ * X)⁻¹ = ((n : ℝ) ^ 2)⁻¹ • Vhat := by
    have h1 : Vhat = (n : ℝ) ^ 2 • (Xᵀ * Z * Ωhat⁻¹ * Zᵀ * X)⁻¹ := by
      dsimp [Vhat]
      rw [hM_scale, Ch07.matrix_smul_inv hn2_inv_ne, inv_inv]
    rw [h1, smul_smul, inv_mul_cancel₀ hn2_ne, one_smul]
  refine ⟨hV_pd, hRV_pd, hMinv, ?_⟩
  dsimp [cgmmLinMat, Ch08.mdBeta, Ch08.emdBeta]
  rw [hMinv]
  have h1 : (((n : ℝ) ^ 2)⁻¹ • Vhat) * R = ((n : ℝ) ^ 2)⁻¹ • (Vhat * R) :=
    Matrix.smul_mul _ Vhat R
  have h2 : Rᵀ * (((n : ℝ) ^ 2)⁻¹ • Vhat) * R = ((n : ℝ) ^ 2)⁻¹ • (Rᵀ * Vhat * R) := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [h1, h2, Ch07.matrix_smul_inv hn2_inv_ne, inv_inv,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hn2_ne, one_smul]

/-! ### Theorem 13.10 (Efficient Linearly Constrained GMM Asymptotics) -/

private lemma cgmmAsympVar_eff_eq {k ℓ q : ℕ}
    {Q : Matrix (Fin ℓ) (Fin k) ℝ} {Ω_mat : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    {R : Matrix (Fin k) (Fin q) ℝ}
    (hQ : Function.Injective Q.mulVec) (hΩ : Ω_mat.PosDef)
    (hR : Function.Injective R.mulVec) :
    cgmmAsympVar Q Ω_mat⁻¹ Ω_mat R = cgmmEffAsympVar Q Ω_mat R := by
  have hK_pd : (Qᵀ * Ω_mat⁻¹ * Q).PosDef := posDef_quad hΩ.inv hQ
  have hV_pd : (gmmEffVar Q Ω_mat).PosDef := hK_pd.inv
  have hH_pd : (Rᵀ * gmmEffVar Q Ω_mat * R).PosDef := posDef_quad hV_pd hR
  have hH_det : IsUnit (Rᵀ * gmmEffVar Q Ω_mat * R).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hH_pd.isUnit
  have hsw_eff : gmmSandwich Q Ω_mat⁻¹ Ω_mat = gmmEffVar Q Ω_mat := by
    have hΩ_det : IsUnit Ω_mat.det := (Matrix.isUnit_iff_isUnit_det _).mp hΩ.isUnit
    have hK_det : IsUnit (Qᵀ * Ω_mat⁻¹ * Q).det := (Matrix.isUnit_iff_isUnit_det _).mp hK_pd.isUnit
    dsimp [gmmSandwich, gmmEffVar]
    have hmid : Qᵀ * Ω_mat⁻¹ * Ω_mat * Ω_mat⁻¹ * Q = Qᵀ * Ω_mat⁻¹ * Q := by
      calc Qᵀ * Ω_mat⁻¹ * Ω_mat * Ω_mat⁻¹ * Q
          = Qᵀ * (Ω_mat⁻¹ * Ω_mat) * Ω_mat⁻¹ * Q := by simp only [Matrix.mul_assoc]
        _ = Qᵀ * Ω_mat⁻¹ * Q := by rw [Matrix.nonsing_inv_mul _ hΩ_det, Matrix.mul_one]
    rw [hmid, Matrix.nonsing_inv_mul _ hK_det, Matrix.one_mul]
  dsimp [cgmmAsympVar, cgmmEffAsympVar, Ch08.emdAsympVar]
  rw [hsw_eff]
  set V := gmmEffVar Q Ω_mat
  set H := Rᵀ * V * R
  have hfourth : V * R * H⁻¹ * Rᵀ * V * R * H⁻¹ * Rᵀ * V = V * R * H⁻¹ * Rᵀ * V := by
    calc V * R * H⁻¹ * Rᵀ * V * R * H⁻¹ * Rᵀ * V
        = V * R * H⁻¹ * (Rᵀ * V * R) * H⁻¹ * Rᵀ * V := by simp only [Matrix.mul_assoc]
      _ = V * R * (H⁻¹ * H) * H⁻¹ * Rᵀ * V := by dsimp [H]; simp only [Matrix.mul_assoc]
      _ = V * R * H⁻¹ * Rᵀ * V := by rw [Matrix.nonsing_inv_mul H hH_det, Matrix.mul_one]
  change V - V * R * H⁻¹ * Rᵀ * V - V * R * H⁻¹ * Rᵀ * V +
    V * R * H⁻¹ * Rᵀ * V * R * H⁻¹ * Rᵀ * V = V - V * R * H⁻¹ * Rᵀ * V
  rw [hfourth]; abel

/-- ECON Theorem 13.10.
Efficient Linearly Constrained GMM Estimator: under `Ch12.Assumption12_2 P Y X Z β`,
`Ωhat_n →p Ω` (a.e.-measurable), and `Ch08.Assumption8_1 R β.ofLp c`:
1. Specialization identity (13.20): `cgmmAsympVar Q Ω⁻¹ Ω R = cgmmEffAsympVar Q Ω R`.
2. Loewner variance reduction: `(gmmEffVar Q Ω - cgmmEffAsympVar Q Ω R).PosSemidef` and
   `cgmmEffAsympVar Q Ω R ≤ gmmEffVar Q Ω`.
3. Exact finite-sample equality `cgmmEffEstimator Y X Z Ωhat R c n ω = cgmmEstimator Y X Z (fun m ω' => (Ωhat m ω')⁻¹) R c n ω`.
4. Consistency (`cgmmEffEstimator →p β`), a.e.-measurability, and asymptotic normality:
   `√n • (cgmmEffEstimator Y X Z Ωhat R c n ω - β) →d N(0, cgmmEffAsympVar Q Ω R)`. -/
theorem theorem_13_10 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k ℓ q : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)} {β : EuclideanSpace ℝ (Fin k)}
    (h : Ch12.Assumption12_2 P Y X Z β)
    {Ωhat : ℕ → Ω → Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hΩ_aem : ∀ n, AEMeasurable (Ωhat n) P)
    (hΩ_inm : TendstoInMeasure P Ωhat atTop
      (fun _ => Ch12.scoreCov2SLS P (Y 0) (X 0) (Z 0) β))
    {R : Matrix (Fin k) (Fin q) ℝ} {c : Fin q → ℝ}
    (h81 : Ch08.Assumption8_1 R β.ofLp c) :
    let Q := Ch12.popCrossMat P (Z 0) (X 0)
    let Ω_mat := Ch12.scoreCov2SLS P (Y 0) (X 0) (Z 0) β
    cgmmAsympVar Q Ω_mat⁻¹ Ω_mat R = cgmmEffAsympVar Q Ω_mat R ∧
      ((gmmEffVar Q Ω_mat - cgmmEffAsympVar Q Ω_mat R).PosSemidef ∧
        cgmmEffAsympVar Q Ω_mat R ≤ gmmEffVar Q Ω_mat) ∧
      (∀ n ω, cgmmEffEstimator Y X Z Ωhat R c n ω =
        cgmmEstimator Y X Z (fun m ω' => (Ωhat m ω')⁻¹) R c n ω) ∧
      (∀ n, AEMeasurable (cgmmEffEstimator Y X Z Ωhat R c n) P) ∧
      TendstoInMeasure P (cgmmEffEstimator Y X Z Ωhat R c) atTop (fun _ => β) ∧
      (∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
        {Y_lim : Ω' → EuclideanSpace ℝ (Fin k)},
        HasLaw Y_lim (multivariateGaussian 0 (cgmmEffAsympVar Q Ω_mat R)) P' →
        TendstoInDistribution
          (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (cgmmEffEstimator Y X Z Ωhat R c n ω - β))
          atTop Y_lim (fun _ => P) P') := by
  intro Q Ω_mat
  have hQ_inj : Function.Injective Q.mulVec :=
    (Ch07.matrix_rank_eq_iff_injective_mulVec Q).mp h.rank_QZX
  have hK_pd : (Qᵀ * Ω_mat⁻¹ * Q).PosDef := posDef_quad h.posDef_Ω.inv hQ_inj
  have hV_pd : (gmmEffVar Q Ω_mat).PosDef := hK_pd.inv
  have hV_symm : (gmmEffVar Q Ω_mat).IsSymm := isSymm_of_posDef hV_pd
  have hH_pd : (Rᵀ * gmmEffVar Q Ω_mat * R).PosDef := posDef_quad hV_pd h81.injective_R
  have hcov_spec : cgmmAsympVar Q Ω_mat⁻¹ Ω_mat R = cgmmEffAsympVar Q Ω_mat R :=
    cgmmAsympVar_eff_eq hQ_inj h.posDef_Ω h81.injective_R
  -- 2. Loewner variance reduction
  have hpsd_diff : (gmmEffVar Q Ω_mat - cgmmEffAsympVar Q Ω_mat R).PosSemidef := by
    have hdiff : gmmEffVar Q Ω_mat - cgmmEffAsympVar Q Ω_mat R =
        (gmmEffVar Q Ω_mat * R) * (Rᵀ * gmmEffVar Q Ω_mat * R)⁻¹ *
          (gmmEffVar Q Ω_mat * R)ᵀ := by
      dsimp [cgmmEffAsympVar, Ch08.emdAsympVar]
      simp [Matrix.transpose_mul, hV_symm.eq, Matrix.mul_assoc]
    rw [hdiff, ← conjTranspose_eq_transpose_of_trivial]
    exact hH_pd.inv.posSemidef.mul_mul_conjTranspose_same _
  have hle_var : cgmmEffAsympVar Q Ω_mat R ≤ gmmEffVar Q Ω_mat := Matrix.le_iff.mpr hpsd_diff
  -- 3. Pointwise estimator identity
  have hpt_eq : ∀ n ω, cgmmEffEstimator Y X Z Ωhat R c n ω =
      cgmmEstimator Y X Z (fun m ω' => (Ωhat m ω')⁻¹) R c n ω := fun n ω => by
    have hQT : (Ch12.sampleCrossMat Z X n ω)ᵀ = Ch12.sampleCrossMat X Z n ω := by
      ext a b; simp [Ch12.sampleCrossMat, Matrix.sum_apply, mul_comm]
    simp [cgmmEffEstimator, cgmmEstimator, gmmVarHatEff, gmmEffVar,
      Ch08.emdBeta, Ch08.mdBeta, hQT]
  -- 4. Apply Theorem 13.9 with What := Ωhat⁻¹
  have hWinv_aem : ∀ n, AEMeasurable (fun ω => (Ωhat n ω)⁻¹) P :=
    fun n => aemeasurable_mat_inv (hΩ_aem n)
  have hWinv_inm : TendstoInMeasure P (fun n ω => (Ωhat n ω)⁻¹) atTop (fun _ => Ω_mat⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
      (Ch07.continuousAt_inv_of_posDef h.posDef_Ω) hΩ_inm
  obtain ⟨_, hc_aem, hc_inm, hc_clt⟩ :=
    theorem_13_9 h hWinv_aem hWinv_inm h.posDef_Ω.inv h81
  have hfn_eq : cgmmEffEstimator Y X Z Ωhat R c =
      cgmmEstimator Y X Z (fun m ω' => (Ωhat m ω')⁻¹) R c :=
    funext fun n => funext fun ω => hpt_eq n ω
  rw [← hfn_eq] at hc_aem hc_inm
  refine ⟨hcov_spec, ⟨hpsd_diff, hle_var⟩, hpt_eq, hc_aem, hc_inm, fun hY => ?_⟩
  rw [← hcov_spec] at hY
  exact (hc_clt hY).congr
    (fun n => Eventually.of_forall fun ω => by dsimp only; rw [hpt_eq n ω])
    (Eventually.of_forall fun _ => rfl)

/-! ### Theorem 13.11 (Nonlinearly Constrained GMM) + Reusable Linearization Helpers -/

/-- ECON Theorem 13.11.
Sample-process quadratic decomposition of `gmmCriterion` around `gmmEstimator`: whenever
`(What n ω).IsSymm` and `(Q̂_{XZ} * What n ω * Q̂_{ZX}).PosDef`,
`gmmCriterion Y X Z What b n ω = gmmCriterion Y X Z What β̂_gmm n ω + Ch08.mdCriterion n (Q̂_{XZ} * What n ω * Q̂_{ZX}) β̂_gmm.ofLp b.ofLp`. -/
theorem gmmCriterion_eq_add_mdCriterion {Ω : Type*} {k ℓ : ℕ}
    (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ))
    (What : ℕ → Ω → Matrix (Fin ℓ) (Fin ℓ) ℝ) (n : ℕ) (ω : Ω)
    (hW_symm : (What n ω).IsSymm)
    (hM_pd : (Ch12.sampleCrossMat X Z n ω * What n ω * Ch12.sampleCrossMat Z X n ω).PosDef)
    (b : EuclideanSpace ℝ (Fin k)) :
    let βhat := gmmEstimator Y X Z What n ω
    let Mhat := Ch12.sampleCrossMat X Z n ω * What n ω * Ch12.sampleCrossMat Z X n ω
    gmmCriterion Y X Z What b n ω =
      gmmCriterion Y X Z What βhat n ω + Ch08.mdCriterion n Mhat βhat.ofLp b.ofLp := by
  intro βhat Mhat
  set QXZ := Ch12.sampleCrossMat X Z n ω
  set QZX := Ch12.sampleCrossMat Z X n ω
  set QZY := Ch07.sampleCross Z Y n ω
  have hQT : QZXᵀ = QXZ := by
    ext a c; simp [QZX, QXZ, Ch12.sampleCrossMat, Matrix.sum_apply, mul_comm]
  have hM_det : IsUnit Mhat.det := (Matrix.isUnit_iff_isUnit_det Mhat).mp hM_pd.isUnit
  set r_hat : Fin ℓ → ℝ := (gmmSampleMoment Y X Z βhat n ω).ofLp
  have hfoc : (QXZ * What n ω) *ᵥ r_hat = 0 := by
    dsimp [r_hat]
    rw [gmmSampleMoment_eq_sampleCross, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    have h1 : (QXZ * What n ω * QZX) *ᵥ βhat.ofLp = (QXZ * What n ω) *ᵥ QZY.ofLp := by
      dsimp [βhat, gmmEstimator]
      rw [Matrix.mulVec_mulVec]
      have ha : (QXZ * What n ω * QZX) * (Mhat⁻¹ * QXZ * What n ω) =
          (Mhat * Mhat⁻¹) * QXZ * What n ω := by
        dsimp [Mhat, QXZ, QZX]; simp only [Matrix.mul_assoc]
      rw [ha, Matrix.mul_nonsing_inv Mhat hM_det, Matrix.one_mul]
    rw [h1, sub_self]
  set d : Fin k → ℝ := b.ofLp - βhat.ofLp
  have hmom_b : (gmmSampleMoment Y X Z b n ω).ofLp = r_hat - QZX *ᵥ d := by
    dsimp [r_hat, d]
    rw [gmmSampleMoment_eq_sampleCross, gmmSampleMoment_eq_sampleCross, Matrix.mulVec_sub]
    abel
  have hcross1 : (QZX *ᵥ d) ⬝ᵥ (What n ω *ᵥ r_hat) = 0 := by
    rw [mulVec_dotProduct_transpose, hQT, Matrix.mulVec_mulVec, hfoc, dotProduct_zero]
  have hcross2 : r_hat ⬝ᵥ (What n ω *ᵥ (QZX *ᵥ d)) = 0 := by
    rw [dotProduct_mulVec_symm hW_symm, hcross1]
  have hquad_d : (QZX *ᵥ d) ⬝ᵥ (What n ω *ᵥ (QZX *ᵥ d)) = d ⬝ᵥ (Mhat *ᵥ d) := by
    rw [mulVec_dotProduct_transpose, hQT, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hsym_d : (βhat.ofLp - b.ofLp) ⬝ᵥ (Mhat *ᵥ (βhat.ofLp - b.ofLp)) = d ⬝ᵥ (Mhat *ᵥ d) := by
    have hneg : βhat.ofLp - b.ofLp = -d := by dsimp [d]; abel
    rw [hneg, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
  dsimp [gmmCriterion, Ch08.mdCriterion]
  rw [hmom_b, hsym_d, Matrix.mulVec_sub (What n ω), sub_dotProduct, dotProduct_sub,
    dotProduct_sub, hcross1, hcross2, hquad_d]
  ring

private lemma surjective_iff_injective_gradTransposed_ch13 {k q : ℕ}
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)} {x : EuclideanSpace ℝ (Fin k)} :
    Function.Surjective (fderiv ℝ r x) ↔
      Function.Injective (Ch07.gradTransposed r x).mulVec := by
  set L := fderiv ℝ r x
  set A := clmToMatrix L
  have hLA : ∀ u : EuclideanSpace ℝ (Fin k), (L u).ofLp = A *ᵥ u.ofLp := by
    intro u
    conv_lhs => rw [← matrixToEuclideanCLMRect_clmToMatrix L]
    rw [ProbabilityTheory.ofLp_matrixToEuclideanCLMRect]
  change Function.Surjective L ↔ Function.Injective Aᵀ.mulVec
  constructor
  · intro hsurj u v huv
    have h0 : Aᵀ *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    obtain ⟨w, hw⟩ := hsurj (WithLp.toLp 2 (u - v))
    have hAw : A *ᵥ w.ofLp = u - v := by
      have h1 := hLA w; rw [hw] at h1; exact h1.symm
    have hnorm0 : (u - v) ⬝ᵥ (u - v) = 0 := by
      calc (u - v) ⬝ᵥ (u - v)
          = (u - v) ⬝ᵥ (A *ᵥ w.ofLp) := by rw [hAw]
        _ = (Aᵀ *ᵥ (u - v)) ⬝ᵥ w.ofLp := by
            rw [dotProduct_comm, mulVec_dotProduct_transpose, dotProduct_comm]
        _ = 0 := by rw [h0, zero_dotProduct]
    ext j
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => mul_self_nonneg ((u - v) s))).mp
      hnorm0 j (Finset.mem_univ j)
    exact sub_eq_zero.mp (mul_self_eq_zero.mp hj0)
  · intro hinj y
    have hAA_pd : (A * Aᵀ).PosDef := by
      have hp := posDef_quad Matrix.PosDef.one hinj
      rwa [Matrix.transpose_transpose, Matrix.mul_one] at hp
    have hdet : IsUnit (A * Aᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hAA_pd.isUnit
    let w : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (Aᵀ *ᵥ ((A * Aᵀ)⁻¹ *ᵥ y.ofLp))
    refine ⟨w, ?_⟩
    ext j
    have hw_eq := congrFun (hLA w) j
    rw [hw_eq]
    dsimp [w]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mulVec]

private lemma quadForm_abs_le_frobenius_ch13 {k : ℕ}
    (A : Matrix (Fin k) (Fin k) ℝ) (u : EuclideanSpace ℝ (Fin k)) :
    |u.ofLp ⬝ᵥ (A *ᵥ u.ofLp)| ≤ ‖A‖ * ‖u‖ ^ 2 := by
  have hu_sq : ∑ b : Fin k, |u b| ^ 2 = ‖u‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp only [Real.norm_eq_abs]
  have hrow_le : ∀ a : Fin k,
      ∑ b : Fin k, |A a b| * |u b| ≤ Real.sqrt (∑ b : Fin k, |A a b| ^ 2) * ‖u‖ := by
    intro a
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) Finset.univ
      (fun b => |A a b|) (fun b => |u b|)
    rw [hu_sq] at h1
    have hnn1 : 0 ≤ ∑ b : Fin k, |A a b| * |u b| :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have hs := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq hnn1, Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.sqrt_sq (norm_nonneg u)] at hs
  have hcs_outer := Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) Finset.univ
    (fun a : Fin k => |u a|) (fun a : Fin k => Real.sqrt (∑ b : Fin k, |A a b| ^ 2))
  have hA_sq : ∑ a : Fin k, (Real.sqrt (∑ b : Fin k, |A a b| ^ 2)) ^ 2 = ‖A‖ ^ 2 := by
    have h1 : ∑ a : Fin k, (Real.sqrt (∑ b : Fin k, |A a b| ^ 2)) ^ 2 =
        ∑ a : Fin k, ∑ b : Fin k, ‖A a b‖ ^ 2 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      simp only [Real.norm_eq_abs]
    rw [h1, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    simp_rw [Real.rpow_two]
    exact (Real.sq_sqrt
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
  rw [hu_sq, hA_sq] at hcs_outer
  have houter_le : (∑ a : Fin k, |u a| * Real.sqrt (∑ b : Fin k, |A a b| ^ 2)) ≤ ‖u‖ * ‖A‖ := by
    have hnn : 0 ≤ ∑ a : Fin k, |u a| * Real.sqrt (∑ b : Fin k, |A a b| ^ 2) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
    have hs := Real.sqrt_le_sqrt hcs_outer
    rwa [Real.sqrt_sq hnn, ← mul_pow,
      Real.sqrt_sq (mul_nonneg (norm_nonneg u) (norm_nonneg A))] at hs
  calc |u.ofLp ⬝ᵥ (A *ᵥ u.ofLp)|
      ≤ ∑ a : Fin k, |u a * (A *ᵥ u.ofLp) a| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : Fin k, |u a| * |(A *ᵥ u.ofLp) a| :=
        Finset.sum_congr rfl fun _ _ => abs_mul _ _
    _ ≤ ∑ a : Fin k, |u a| * (∑ b : Fin k, |A a b| * |u b|) := by
        refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        calc |∑ b : Fin k, A a b * u b|
            ≤ ∑ b : Fin k, |A a b * u b| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ b : Fin k, |A a b| * |u b| := Finset.sum_congr rfl fun _ _ => abs_mul _ _
    _ ≤ ∑ a : Fin k, |u a| * (Real.sqrt (∑ b : Fin k, |A a b| ^ 2) * ‖u‖) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hrow_le a) (abs_nonneg _)
    _ = (∑ a : Fin k, |u a| * Real.sqrt (∑ b : Fin k, |A a b| ^ 2)) * ‖u‖ := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ (‖u‖ * ‖A‖) * ‖u‖ := mul_le_mul_of_nonneg_right houter_le (norm_nonneg u)
    _ = ‖A‖ * ‖u‖ ^ 2 := by ring

private lemma exists_posDef_lower_eigenbound_ch13 {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.PosDef) :
    ∃ lam0 : ℝ, 0 < lam0 ∧ ∀ u : EuclideanSpace ℝ (Fin k),
      lam0 * ‖u‖ ^ 2 ≤ u.ofLp ⬝ᵥ (M *ᵥ u.ofLp) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨1, zero_lt_one, fun u => ?_⟩
    have hu0 : u = 0 := Subsingleton.elim _ _
    simp [hu0]
  · let qf : EuclideanSpace ℝ (Fin k) → ℝ := fun u => u.ofLp ⬝ᵥ (M *ᵥ u.ofLp)
    have hqf_cont : Continuous qf := by
      simp only [qf, dotProduct, Matrix.mulVec]
      exact continuous_finsetSum Finset.univ fun a _ =>
        (PiLp.continuous_apply 2 _ a).mul
          (continuous_finsetSum Finset.univ fun b _ =>
            continuous_const.mul (PiLp.continuous_apply 2 _ b))
    let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1
    have hS_ne : S.Nonempty := ⟨EuclideanSpace.single ⟨0, hk⟩ 1, by simp [S]⟩
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
      (isCompact_sphere 0 1).exists_isMinOn hS_ne hqf_cont.continuousOn
    have hu₀_norm : ‖u₀‖ = 1 := by simpa [S] using hu₀_mem
    have hu₀_ne : u₀.ofLp ≠ 0 := by
      intro h0
      have : u₀ = 0 := by ext a; exact congrFun h0 a
      simp [this] at hu₀_norm
    have hlam_pos : 0 < qf u₀ := by
      simpa [qf, star_trivial] using hM.dotProduct_mulVec_pos hu₀_ne
    refine ⟨qf u₀, hlam_pos, fun u => ?_⟩
    by_cases hu : u = 0
    · simp [hu, qf]
    · have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
      let v : EuclideanSpace ℝ (Fin k) := (‖u‖)⁻¹ • u
      have hv_mem : v ∈ S := by simp [S, v, norm_smul, inv_mul_cancel₀ hun.ne']
      have hmin_v : qf u₀ ≤ qf v := hu₀_min hv_mem
      have hqf_scale : qf v = (‖u‖ ^ 2)⁻¹ * qf u := by
        dsimp [qf, v]
        change ((‖u‖)⁻¹ • u.ofLp) ⬝ᵥ (M *ᵥ ((‖u‖)⁻¹ • u.ofLp)) = _
        rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        ring
      rw [hqf_scale] at hmin_v
      have hsq_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos hun
      calc qf u₀ * ‖u‖ ^ 2
          ≤ ((‖u‖ ^ 2)⁻¹ * qf u) * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right hmin_v hsq_pos.le
        _ = qf u * ((‖u‖ ^ 2)⁻¹ * ‖u‖ ^ 2) := by ring
        _ = qf u := by rw [inv_mul_cancel₀ hsq_pos.ne', mul_one]

private lemma posDef_and_quadForm_sandwich_ch13 {k : ℕ}
    {M₀ M : Matrix (Fin k) (Fin k) ℝ} {lam0 : ℝ}
    (hM_symm : M.IsSymm)
    (hlam_pos : 0 < lam0)
    (hM₀_lb : ∀ u : EuclideanSpace ℝ (Fin k), lam0 * ‖u‖ ^ 2 ≤ u.ofLp ⬝ᵥ (M₀ *ᵥ u.ofLp))
    (hclose : ‖M - M₀‖ ≤ lam0 / 2) :
    M.PosDef ∧
      ∀ u : EuclideanSpace ℝ (Fin k),
        (lam0 / 2) * ‖u‖ ^ 2 ≤ u.ofLp ⬝ᵥ (M *ᵥ u.ofLp) ∧
          u.ofLp ⬝ᵥ (M *ᵥ u.ofLp) ≤ (‖M₀‖ + lam0 / 2) * ‖u‖ ^ 2 := by
  have hM_herm : M.IsHermitian := by
    rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
  have hbounds : ∀ u : EuclideanSpace ℝ (Fin k),
      (lam0 / 2) * ‖u‖ ^ 2 ≤ u.ofLp ⬝ᵥ (M *ᵥ u.ofLp) ∧
        u.ofLp ⬝ᵥ (M *ᵥ u.ofLp) ≤ (‖M₀‖ + lam0 / 2) * ‖u‖ ^ 2 := by
    intro u
    have hsplit : u.ofLp ⬝ᵥ (M *ᵥ u.ofLp) =
        u.ofLp ⬝ᵥ (M₀ *ᵥ u.ofLp) + u.ofLp ⬝ᵥ ((M - M₀) *ᵥ u.ofLp) := by
      rw [Matrix.sub_mulVec, dotProduct_sub, add_sub_cancel]
    have herr := (quadForm_abs_le_frobenius_ch13 (M - M₀) u).trans
      (mul_le_mul_of_nonneg_right hclose (sq_nonneg ‖u‖))
    have hM₀_ub := (le_abs_self _).trans (quadForm_abs_le_frobenius_ch13 M₀ u)
    have hlb := hM₀_lb u
    obtain ⟨h1, h2⟩ := abs_le.mp herr
    constructor <;> linarith
  refine ⟨Matrix.PosDef.of_dotProduct_mulVec_pos hM_herm fun x hx => ?_, hbounds⟩
  let u : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 x
  have hu_ne : u ≠ 0 := fun h0 => hx (funext fun a => congrArg (fun v => v a) h0)
  have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
  rw [star_trivial]
  exact lt_of_lt_of_le (mul_pos (half_pos hlam_pos) hu_pos) (hbounds u).1

private lemma lagrange_kkt_elimination_ch13 {k q : ℕ}
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)}
    {β bhat x₀ : EuclideanSpace ℝ (Fin k)}
    {M₀ : Matrix (Fin k) (Fin k) ℝ} {R : Matrix (Fin k) (Fin q) ℝ} {n : ℕ}
    (hn : 1 ≤ n)
    (hM₀ : M₀.PosDef)
    (hx₀_feas : r x₀ = 0)
    (hx₀_min : ∀ b : EuclideanSpace ℝ (Fin k), r b = 0 →
      Ch08.mdCriterion n M₀ bhat.ofLp x₀.ofLp ≤ Ch08.mdCriterion n M₀ bhat.ofLp b.ofLp)
    (hr_strict : HasStrictFDerivAt r (fderiv ℝ r x₀) x₀)
    (hr_surj : Function.Surjective (fderiv ℝ r x₀))
    (hHR_unit : IsUnit (Rᵀ * M₀⁻¹ * Ch07.gradTransposed r x₀)) :
    let R_x₀ := Ch07.gradTransposed r x₀
    let H_n := Rᵀ * M₀⁻¹ * R_x₀
    (x₀ - bhat).ofLp =
      -((M₀⁻¹ * R_x₀ * H_n⁻¹ * Rᵀ) *ᵥ (bhat - β).ofLp) +
        (M₀⁻¹ * R_x₀ * H_n⁻¹) *ᵥ (Rᵀ *ᵥ (x₀ - β).ofLp) := by
  dsimp only
  set Dr_x₀ := fderiv ℝ r x₀
  set R_x₀ := Ch07.gradTransposed r x₀
  set H_n := Rᵀ * M₀⁻¹ * R_x₀
  have hM₀_symm : M₀ᵀ = M₀ := (isSymm_of_posDef hM₀).eq
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let L_M : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    ProbabilityTheory.matrixToEuclideanCLMRect M₀
  let φ : EuclideanSpace ℝ (Fin k) → ℝ := fun b => ⟪b - bhat, L_M (b - bhat)⟫
  have hmd_eq_φ : ∀ b : EuclideanSpace ℝ (Fin k),
      Ch08.mdCriterion n M₀ bhat.ofLp b.ofLp = (n : ℝ) * φ b := by
    intro b
    dsimp [Ch08.mdCriterion, φ, L_M]
    congr 1
    rw [PiLp.inner_apply]
    simp only [ProbabilityTheory.ofLp_matrixToEuclideanCLMRect, PiLp.sub_apply]
    have hneg : bhat.ofLp - b.ofLp = -(b.ofLp - bhat.ofLp) := by abel
    rw [hneg, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
    simp only [dotProduct, Matrix.mulVec, Pi.sub_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hextr : IsLocalExtrOn φ {x | r x = r x₀} x₀ := by
    refine Or.inl (eventually_nhdsWithin_of_forall fun b hb => ?_)
    have hb0 : r b = 0 := hb.trans hx₀_feas
    have hle := hx₀_min b hb0
    rw [hmd_eq_φ x₀, hmd_eq_φ b] at hle
    exact le_of_mul_le_mul_left hle hn_pos
  have hf₁ : HasStrictFDerivAt (fun b => b - bhat) (ContinuousLinearMap.id ℝ _) x₀ :=
    (hasStrictFDerivAt_id x₀).sub_const bhat
  have hf₂ : HasStrictFDerivAt (fun b => L_M (b - bhat))
      (L_M.comp (ContinuousLinearMap.id ℝ _)) x₀ :=
    L_M.hasStrictFDerivAt.comp x₀ hf₁
  have hφ_strict := hf₁.inner ℝ hf₂
  obtain ⟨Λ, Λ₀, hΛ_ne, hΛ_eq⟩ :=
    hextr.exists_linear_map_of_hasStrictFDerivAt hr_strict hφ_strict
  have hΛ₀_ne : Λ₀ ≠ 0 := by
    intro h0
    apply hΛ_ne
    refine Prod.ext ?_ h0
    ext y
    obtain ⟨x, rfl⟩ := hr_surj y
    simpa [h0] using hΛ_eq x
  let μ : Fin q → ℝ := fun j => -(Λ (EuclideanSpace.single j 1)) / (2 * Λ₀)
  have hfoc : M₀ *ᵥ (x₀ - bhat).ofLp = R_x₀ *ᵥ μ := by
    ext i
    let e_i : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single i 1
    have h1 := hΛ_eq e_i
    have hφ'_ei : ((fderivInnerCLM ℝ (x₀ - bhat, L_M (x₀ - bhat))).comp
        ((ContinuousLinearMap.id ℝ _).prod (L_M.comp (ContinuousLinearMap.id ℝ _)))) e_i =
        2 * (M₀ *ᵥ (x₀ - bhat).ofLp) i := by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply]
      have ht1 : ⟪x₀ - bhat, L_M e_i⟫ = (M₀ *ᵥ (x₀ - bhat).ofLp) i := by
        rw [PiLp.inner_apply]
        simp only [L_M, e_i, ProbabilityTheory.ofLp_matrixToEuclideanCLMRect, Matrix.mulVec,
          dotProduct, PiLp.single_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hcol : (∑ x : Fin k, M₀ a x * if x = i then (1 : ℝ) else 0) = M₀ a i := by simp
        rw [hcol]
        have hsym := congrArg (fun A => A i a) hM₀_symm
        simp only [Matrix.transpose_apply] at hsym
        rw [hsym, mul_comm]
      have ht2 : ⟪e_i, L_M (x₀ - bhat)⟫ = (M₀ *ᵥ (x₀ - bhat).ofLp) i := by
        rw [PiLp.inner_apply]
        simp only [L_M, e_i, ProbabilityTheory.ofLp_matrixToEuclideanCLMRect, Matrix.mulVec,
          dotProduct, PiLp.single_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
        rw [Finset.sum_eq_single i]
        · simp
        · intro a _ ha; simp [ha]
        · intro hnc; exact False.elim (hnc (Finset.mem_univ _))
      rw [ht1, ht2]; ring
    have hDr_basis : Dr_x₀ e_i =
        ∑ j : Fin q, clmToMatrix Dr_x₀ j i • EuclideanSpace.single j (1 : ℝ) := by
      ext j
      rw [euclideanSpace_sum_apply_ch13 Finset.univ _, Finset.sum_eq_single j]
      · simp [clmToMatrix_apply, e_i]
      · intro s _ hs; simp [hs.symm]
      · intro hnc; exact False.elim (hnc (Finset.mem_univ _))
    have hΛ_ei : Λ (Dr_x₀ e_i) = ∑ j : Fin q, R_x₀ i j * Λ (EuclideanSpace.single j 1) := by
      rw [hDr_basis, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul]; rfl
    rw [hφ'_ei, smul_eq_mul] at h1
    have h2Λ₀ : 2 * Λ₀ ≠ 0 := mul_ne_zero two_ne_zero hΛ₀_ne
    have hsum_μ : (R_x₀ *ᵥ μ) i = -(Λ (Dr_x₀ e_i)) / (2 * Λ₀) := by
      rw [hΛ_ei]
      simp only [Matrix.mulVec, dotProduct, μ]
      have hpull : ∑ x : Fin q, R_x₀ i x * (-Λ (EuclideanSpace.single x 1) / (2 * Λ₀)) =
          (∑ x : Fin q, -(R_x₀ i x * Λ (EuclideanSpace.single x 1))) / (2 * Λ₀) := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hpull, Finset.sum_neg_distrib, neg_div]
    rw [hsum_μ]
    field_simp [h2Λ₀]; linarith
  have hM₀_unit : IsUnit M₀.det := (Matrix.isUnit_iff_isUnit_det M₀).mp hM₀.isUnit
  have hH_unit : IsUnit H_n.det := (Matrix.isUnit_iff_isUnit_det H_n).mp hHR_unit
  have hdiff_bhat : (x₀ - bhat).ofLp = (M₀⁻¹ * R_x₀) *ᵥ μ := by
    have h1 : M₀⁻¹ *ᵥ (M₀ *ᵥ (x₀ - bhat).ofLp) = (x₀ - bhat).ofLp := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M₀ hM₀_unit, Matrix.one_mulVec]
    rw [← h1, hfoc, Matrix.mulVec_mulVec]
  have hsplit_β : (x₀ - bhat).ofLp = (x₀ - β).ofLp - (bhat - β).ofLp := by ext a; simp
  have hH_μ : H_n *ᵥ μ = Rᵀ *ᵥ (x₀ - β).ofLp - Rᵀ *ᵥ (bhat - β).ofLp := by
    calc H_n *ᵥ μ
        = Rᵀ *ᵥ ((M₀⁻¹ * R_x₀) *ᵥ μ) := by dsimp [H_n]; rw [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = Rᵀ *ᵥ ((x₀ - β).ofLp - (bhat - β).ofLp) := by rw [← hdiff_bhat, hsplit_β]
      _ = Rᵀ *ᵥ (x₀ - β).ofLp - Rᵀ *ᵥ (bhat - β).ofLp := Matrix.mulVec_sub _ _ _
  have hμ_eq : μ = H_n⁻¹ *ᵥ (Rᵀ *ᵥ (x₀ - β).ofLp - Rᵀ *ᵥ (bhat - β).ofLp) := by
    have h1 : H_n⁻¹ *ᵥ (H_n *ᵥ μ) = μ := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul H_n hH_unit, Matrix.one_mulVec]
    rw [← h1, hH_μ]
  rw [hdiff_bhat, hμ_eq, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  ext a
  simp only [Matrix.mulVec_mulVec, Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Matrix.mul_assoc]
  ring

/-- ECON Theorem 13.11.
First-order asymptotic linearization of nonlinearly constrained GMM (reused in `Theorem 13.11` and
`Theorem 13.12`): under `Ch12.Assumption12_2 P Y X Z β`, symmetric `What_n →p W` (`W.PosDef`),
`r β = 0`, `ContDiffAt ℝ 1 r β`, and `Function.Surjective (fderiv ℝ r β)`, any a.e.-measurable
constrained minimizer sequence `β_cgmm` of `gmmCriterion Y X Z What` on `{b | r b = 0}` satisfies:
1. `β_cgmm →p β`,
2. `√n • (β_cgmm - β_gmm) + (M⁻¹ R (Rᵀ M⁻¹ R)⁻¹ Rᵀ) √n • (β_gmm - β) →p 0`, and
3. `√n • (β_cgmm - β) - mdProj M R (√n • (β_gmm - β)) →p 0`. -/
theorem nonlinear_cgmm_linearization {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k ℓ q : ℕ}
    {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)} {β : EuclideanSpace ℝ (Fin k)}
    (h : Ch12.Assumption12_2 P Y X Z β)
    {What : ℕ → Ω → Matrix (Fin ℓ) (Fin ℓ) ℝ} {W : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hW_aem : ∀ n, AEMeasurable (What n) P)
    (hW_symm : ∀ n ω, (What n ω).IsSymm)
    (hW_inm : TendstoInMeasure P What atTop (fun _ => W))
    (hW_pd : W.PosDef)
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)}
    (hr_zero : r β = 0) (hr_cd : ContDiffAt ℝ 1 r β)
    (hr_surj : Function.Surjective (fderiv ℝ r β))
    {β_cgmm : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (_h_aem : ∀ n, AEMeasurable (β_cgmm n) P)
    (h_feas : ∀ n ω, r (β_cgmm n ω) = 0)
    (h_min : ∀ n ω (b : EuclideanSpace ℝ (Fin k)), r b = 0 →
      gmmCriterion Y X Z What (β_cgmm n ω) n ω ≤ gmmCriterion Y X Z What b n ω) :
    let Q := Ch12.popCrossMat P (Z 0) (X 0)
    let M := Qᵀ * W * Q
    let R := Ch07.gradTransposed r β
    let H := Rᵀ * M⁻¹ * R
    let β_gmm := gmmEstimator Y X Z What
    TendstoInMeasure P β_cgmm atTop (fun _ => β) ∧
      TendstoInMeasure P
        (fun (n : ℕ) ω =>
          Real.sqrt (n : ℝ) • (β_cgmm n ω - β_gmm n ω) +
            WithLp.toLp 2
              ((M⁻¹ * R * H⁻¹ * Rᵀ) *ᵥ (Real.sqrt (n : ℝ) • (β_gmm n ω - β)).ofLp))
        atTop (fun _ => 0) ∧
      TendstoInMeasure P
        (fun (n : ℕ) ω =>
          Real.sqrt (n : ℝ) • (β_cgmm n ω - β) -
            WithLp.toLp 2
              (Ch08.mdProj M R *ᵥ (Real.sqrt (n : ℝ) • (β_gmm n ω - β)).ofLp))
        atTop (fun _ => 0) := by
  intro Q M R H β_gmm
  set Ω_mat := Ch12.scoreCov2SLS P (Y 0) (X 0) (Z 0) β
  set Dr := fderiv ℝ r β
  obtain ⟨hM_pd, _, hgmm_aem, hgmm_inm, hgmm_clt⟩ := theorem_13_3 h hW_aem hW_inm hW_pd
  have hR_inj : Function.Injective R.mulVec :=
    surjective_iff_injective_gradTransposed_ch13.mp hr_surj
  obtain ⟨_, _, hQXZ_inm, hQZX_inm, _, _, _, _, _⟩ := Ch12.theorem_12_1 h.toAssumption12_1
  have hQXZ_eq : Ch12.popCrossMat P (X 0) (Z 0) = Qᵀ :=
    (popCrossMat_transpose_ch13 P (Z 0) (X 0)).symm
  rw [hQXZ_eq] at hQXZ_inm
  let Mhat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ :=
    fun n ω => Ch12.sampleCrossMat X Z n ω * What n ω * Ch12.sampleCrossMat Z X n ω
  have hMhat_inm : TendstoInMeasure P Mhat atTop (fun _ => M) :=
    tendstoInMeasure_matMul_ch13 (tendstoInMeasure_matMul_ch13 hQXZ_inm hW_inm) hQZX_inm
  have hMhat_symm : ∀ n ω, (Mhat n ω).IsSymm := fun n ω => by
    have hQT : (Ch12.sampleCrossMat Z X n ω)ᵀ = Ch12.sampleCrossMat X Z n ω := by
      ext a c; simp [Ch12.sampleCrossMat, Matrix.sum_apply, mul_comm]
    have hXT : (Ch12.sampleCrossMat X Z n ω)ᵀ = Ch12.sampleCrossMat Z X n ω := by
      rw [← hQT, Matrix.transpose_transpose]
    rw [Matrix.IsSymm]
    dsimp [Mhat]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hQT, hXT, (hW_symm n ω).eq, Matrix.mul_assoc]
  -- Step 1: Compactness-free quadratic sandwich, consistency β_cgmm →p β, and √n-tightness
  obtain ⟨lam0, hlam_pos, hM_lb⟩ := exists_posDef_lower_eigenbound_ch13 hM_pd
  have hM_bad : Tendsto (fun n => P {ω | lam0 / 2 ≤ ‖Mhat n ω - M‖}) atTop (𝓝 0) :=
    (tendstoInMeasure_iff_norm.mp hMhat_inm) (lam0 / 2) (half_pos hlam_pos)
  set C_κ : ℝ := 1 + Real.sqrt ((‖M‖ + lam0 / 2) / (lam0 / 2))
  have hCκ_pos : 0 < C_κ := by
    have hnn : 0 ≤ Real.sqrt ((‖M‖ + lam0 / 2) / (lam0 / 2)) := Real.sqrt_nonneg _
    dsimp [C_κ]; linarith
  have hbound_on_good : ∀ {n : ℕ} {ω : Ω}, 1 ≤ n → ‖Mhat n ω - M‖ < lam0 / 2 →
      ‖β_cgmm n ω - β‖ ≤ C_κ * ‖β_gmm n ω - β‖ := by
    intro n ω hn hclose
    obtain ⟨hM_pd_ω, hsw⟩ := posDef_and_quadForm_sandwich_ch13
      (hMhat_symm n ω) hlam_pos hM_lb hclose.le
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hJ_le := h_min n ω β hr_zero
    rw [gmmCriterion_eq_add_mdCriterion Y X Z What n ω (hW_symm n ω) hM_pd_ω (β_cgmm n ω),
      gmmCriterion_eq_add_mdCriterion Y X Z What n ω (hW_symm n ω) hM_pd_ω β] at hJ_le
    have hmd_le : Ch08.mdCriterion n (Mhat n ω) (β_gmm n ω).ofLp (β_cgmm n ω).ofLp ≤
        Ch08.mdCriterion n (Mhat n ω) (β_gmm n ω).ofLp β.ofLp := by linarith
    dsimp only [Ch08.mdCriterion] at hmd_le
    have hq_le : ((β_gmm n ω).ofLp - (β_cgmm n ω).ofLp) ⬝ᵥ
        (Mhat n ω *ᵥ ((β_gmm n ω).ofLp - (β_cgmm n ω).ofLp)) ≤
        ((β_gmm n ω).ofLp - β.ofLp) ⬝ᵥ (Mhat n ω *ᵥ ((β_gmm n ω).ofLp - β.ofLp)) :=
      le_of_mul_le_mul_left hmd_le hn_pos
    have hlb := (hsw (β_gmm n ω - β_cgmm n ω)).1
    have hub := (hsw (β_gmm n ω - β)).2
    have hsq_le : ‖β_gmm n ω - β_cgmm n ω‖ ^ 2 ≤
        ((‖M‖ + lam0 / 2) / (lam0 / 2)) * ‖β_gmm n ω - β‖ ^ 2 := by
      have hhalf_pos : 0 < lam0 / 2 := half_pos hlam_pos
      rw [div_mul_eq_mul_div, le_div_iff₀ hhalf_pos]
      have h1 : (lam0 / 2) * ‖β_gmm n ω - β_cgmm n ω‖ ^ 2 ≤
          (‖M‖ + lam0 / 2) * ‖β_gmm n ω - β‖ ^ 2 := by
        simpa using hlb.trans (hq_le.trans hub)
      linarith
    have hnorm_le : ‖β_gmm n ω - β_cgmm n ω‖ ≤
        Real.sqrt ((‖M‖ + lam0 / 2) / (lam0 / 2)) * ‖β_gmm n ω - β‖ := by
      have h1 := Real.sqrt_le_sqrt hsq_le
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (norm_nonneg _)] at h1
    calc ‖β_cgmm n ω - β‖
        = ‖(β_cgmm n ω - β_gmm n ω) + (β_gmm n ω - β)‖ := by congr 1; abel
      _ ≤ ‖β_cgmm n ω - β_gmm n ω‖ + ‖β_gmm n ω - β‖ := norm_add_le _ _
      _ = ‖β_gmm n ω - β_cgmm n ω‖ + ‖β_gmm n ω - β‖ := by rw [norm_sub_rev]
      _ ≤ Real.sqrt ((‖M‖ + lam0 / 2) / (lam0 / 2)) * ‖β_gmm n ω - β‖ + ‖β_gmm n ω - β‖ := by
          linarith
      _ = C_κ * ‖β_gmm n ω - β‖ := by dsimp [C_κ]; ring
  have hβc_inm : TendstoInMeasure P β_cgmm atTop (fun _ => β) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hgmm_tail := (tendstoInMeasure_iff_norm.mp hgmm_inm) (ε / C_κ) (div_pos hε hCκ_pos)
    have hsum_zero : Tendsto
        (fun n => P {ω | lam0 / 2 ≤ ‖Mhat n ω - M‖} +
          P {ω | ε / C_κ ≤ ‖β_gmm n ω - β‖}) atTop (𝓝 0) := by
      simpa using Tendsto.add hM_bad hgmm_tail
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_zero
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine (measure_mono ?_).trans (measure_union_le _ _)
    intro ω hω
    by_cases hM_ω : lam0 / 2 ≤ ‖Mhat n ω - M‖
    · exact Or.inl hM_ω
    · refine Or.inr ?_
      have hb := hbound_on_good hn (not_le.mp hM_ω)
      have hε_le : ε ≤ ‖β_gmm n ω - β‖ * C_κ := by
        rw [mul_comm]
        exact (show ε ≤ ‖β_cgmm n ω - β‖ from hω).trans hb
      exact (div_le_iff₀ hCκ_pos).mpr hε_le
  -- √n-tightness of β_cgmm - β and β_gmm - β
  let P_lim : Measure (EuclideanSpace ℝ (Fin k)) :=
    multivariateGaussian 0 (gmmSandwich Q W Ω_mat)
  have hξ_law : HasLaw (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) P_lim P_lim :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hgmm_tight : BoundedInProbability (fun _ : ℕ => P)
      (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (β_gmm n ω - β)) atTop 1 :=
    Hansen_PSE.Ch08.result_8_14_distributional_convergence_implies (hgmm_clt hξ_law)
  have hcgmm_tight_ev : ∀ {η_r : ℝ}, 0 < η_r →
      ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ᶠ (n : ℕ) in atTop,
        P {ω | M₁ < ‖Real.sqrt (n : ℝ) • (β_cgmm n ω - β)‖} ≤ ENNReal.ofReal η_r := by
    intro η_r hη_r
    have hη4 : 0 < η_r / 4 := by linarith
    have hη2 : 0 < η_r / 2 := half_pos hη_r
    obtain ⟨M₀, hM₀_nn, hls⟩ := hgmm_tight (η_r / 4) hη4
    have hlt_24 : ENNReal.ofReal (η_r / 4) < ENNReal.ofReal (η_r / 2) :=
      (ENNReal.ofReal_lt_ofReal_iff hη2).mpr (by linarith)
    have hgmm_ev : ∀ᶠ (n : ℕ) in atTop,
        P {ω | M₀ < ‖Real.sqrt (n : ℝ) • (β_gmm n ω - β)‖} < ENNReal.ofReal (η_r / 2) :=
      (eventually_lt_of_limsup_lt (hls.trans_lt hlt_24)).mono fun _ hn => by simpa using hn
    have hM_ev : ∀ᶠ (n : ℕ) in atTop,
        P {ω | lam0 / 2 ≤ ‖Mhat n ω - M‖} < ENNReal.ofReal (η_r / 2) :=
      hM_bad.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη2))
    refine ⟨C_κ * M₀, mul_nonneg hCκ_pos.le hM₀_nn, ?_⟩
    filter_upwards [eventually_ge_atTop 1, hgmm_ev, hM_ev] with n hn h1 h2
    have hsub : {ω | C_κ * M₀ < ‖Real.sqrt (n : ℝ) • (β_cgmm n ω - β)‖} ⊆
        {ω | lam0 / 2 ≤ ‖Mhat n ω - M‖} ∪
          {ω | M₀ < ‖Real.sqrt (n : ℝ) • (β_gmm n ω - β)‖} := by
      intro ω hω
      by_cases hM_ω : lam0 / 2 ≤ ‖Mhat n ω - M‖
      · exact Or.inl hM_ω
      · refine Or.inr ?_
        have hb := hbound_on_good hn (not_le.mp hM_ω)
        have hsn_nn : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
        have hmul_b : ‖Real.sqrt (n : ℝ) • (β_cgmm n ω - β)‖ ≤
            C_κ * ‖Real.sqrt (n : ℝ) • (β_gmm n ω - β)‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hsn_nn]
          calc Real.sqrt (n : ℝ) * ‖β_cgmm n ω - β‖
              ≤ Real.sqrt (n : ℝ) * (C_κ * ‖β_gmm n ω - β‖) :=
                mul_le_mul_of_nonneg_left hb hsn_nn
            _ = C_κ * (Real.sqrt (n : ℝ) * ‖β_gmm n ω - β‖) := by ring
        exact lt_of_mul_lt_mul_left (hω.trans_le hmul_b) hCκ_pos.le
    calc P {ω | C_κ * M₀ < ‖Real.sqrt (n : ℝ) • (β_cgmm n ω - β)‖}
        ≤ P {ω | lam0 / 2 ≤ ‖Mhat n ω - M‖} +
            P {ω | M₀ < ‖Real.sqrt (n : ℝ) • (β_gmm n ω - β)‖} :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal (η_r / 2) + ENNReal.ofReal (η_r / 2) := add_le_add h2.le h1.le
      _ = ENNReal.ofReal η_r := by rw [← ENNReal.ofReal_add hη2.le hη2.le, add_halves]
  -- Step 2: Fréchet linearization Dr (√n (β_cgmm - β)) →p 0
  have hDr_inm : TendstoInMeasure P
      (fun (n : ℕ) ω => Dr (Real.sqrt (n : ℝ) • (β_cgmm n ω - β))) atTop (fun _ => 0) := by
    have hfderiv : HasFDerivAt r Dr β := (hr_cd.differentiableAt (by norm_num)).hasFDerivAt
    have hlittle := hfderiv.isLittleO
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    refine ENNReal.tendsto_atTop_zero.mpr fun η hη => ?_
    rcases eq_or_ne η ⊤ with rfl | hη_top
    · exact ⟨0, fun _ _ => le_top⟩
    have hη_pos : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hη_top
    have hη2_pos : 0 < η.toReal / 2 := half_pos hη_pos
    have hη2 : (0 : ℝ≥0∞) < ENNReal.ofReal (η.toReal / 2) := ENNReal.ofReal_pos.mpr hη2_pos
    obtain ⟨M₁, _, hM₁_ev⟩ := hcgmm_tight_ev hη2_pos
    set M₂ : ℝ := M₁ + 1
    have hM₂_pos : 0 < M₂ := by dsimp [M₂]; linarith
    have hc_pos : 0 < ε / M₂ := div_pos hε hM₂_pos
    obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.mem_nhds_iff.mp (hlittle.bound hc_pos)
    have hcons_ev := ((tendstoInMeasure_iff_norm.mp hβc_inm) δ₀ hδ₀_pos).eventually
      (gt_mem_nhds hη2)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hM₁_ev.and hcons_ev)
    refine ⟨N₁, fun n hn => ?_⟩
    obtain ⟨htight_n, hcons_n⟩ := hN₁ n hn
    have hsub : {ω | ε ≤ ‖Dr (Real.sqrt (n : ℝ) • (β_cgmm n ω - β)) - 0‖} ⊆
        {ω | M₁ < ‖Real.sqrt (n : ℝ) • (β_cgmm n ω - β)‖} ∪
          {ω | δ₀ ≤ ‖β_cgmm n ω - β‖} := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred, not_or, not_lt, not_le] at hnot
      obtain ⟨ht_ω, hd_ω⟩ := hnot
      have hmem_ball : β_cgmm n ω ∈ Metric.ball β δ₀ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hd_ω
      have hrem_le : ‖r (β_cgmm n ω) - r β - Dr (β_cgmm n ω - β)‖ ≤
          (ε / M₂) * ‖β_cgmm n ω - β‖ := hδ₀_sub hmem_ball
      have hDr_eq : Dr (β_cgmm n ω - β) = -(r (β_cgmm n ω) - r β - Dr (β_cgmm n ω - β)) := by
        rw [h_feas n ω, hr_zero, sub_self, zero_sub, neg_neg]
      have hDr_bound : ‖Dr (β_cgmm n ω - β)‖ ≤ (ε / M₂) * ‖β_cgmm n ω - β‖ := by
        rw [hDr_eq, norm_neg]; exact hrem_le
      have hsn_nn : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
      have hscaled_le : ‖Dr (Real.sqrt (n : ℝ) • (β_cgmm n ω - β))‖ ≤ (ε / M₂) * M₁ := by
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hsn_nn]
        calc Real.sqrt (n : ℝ) * ‖Dr (β_cgmm n ω - β)‖
            ≤ Real.sqrt (n : ℝ) * ((ε / M₂) * ‖β_cgmm n ω - β‖) :=
              mul_le_mul_of_nonneg_left hDr_bound hsn_nn
          _ = (ε / M₂) * ‖Real.sqrt (n : ℝ) • (β_cgmm n ω - β)‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hsn_nn]; ring
          _ ≤ (ε / M₂) * M₁ := mul_le_mul_of_nonneg_left ht_ω hc_pos.le
      have hlt_ε : (ε / M₂) * M₁ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hM₂_pos]; dsimp [M₂]; linarith
      have hge_ε : ε ≤ ‖Dr (Real.sqrt (n : ℝ) • (β_cgmm n ω - β))‖ := by simpa using hω
      linarith
    calc P {ω | ε ≤ ‖Dr (Real.sqrt (n : ℝ) • (β_cgmm n ω - β)) - 0‖}
        ≤ P {ω | M₁ < ‖Real.sqrt (n : ℝ) • (β_cgmm n ω - β)‖} +
            P {ω | δ₀ ≤ ‖β_cgmm n ω - β‖} :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal (η.toReal / 2) + ENNReal.ofReal (η.toReal / 2) :=
          add_le_add htight_n hcons_n.le
      _ = ENNReal.ofReal η.toReal := by
          rw [← ENNReal.ofReal_add hη2_pos.le hη2_pos.le, add_halves]
      _ ≤ η := ENNReal.ofReal_toReal_le
  -- Step 3: Local C¹ + LICQ neighborhood and Lagrange KKT elimination
  have hcont_fderiv : ContinuousAt (fderiv ℝ r) β := hr_cd.continuousAt_fderiv (by norm_num)
  have hev_cd : ∀ᶠ x in 𝓝 β, ContDiffAt ℝ 1 r x := hr_cd.eventually (by simp)
  have hRR_pos : 0 < (Rᵀ * R).det := by
    have hp := posDef_quad Matrix.PosDef.one hR_inj
    rw [Matrix.mul_one] at hp
    exact hp.det_pos
  have hRR_cont : ContinuousAt
      (fun x : EuclideanSpace ℝ (Fin k) =>
        ((Ch07.gradTransposed r x)ᵀ * Ch07.gradTransposed r x).det) β := by
    have hmat_cont : ContinuousAt (fun x => Ch07.gradTransposed r x) β :=
      continuousAt_pi.mpr fun a => continuousAt_pi.mpr fun j =>
        (continuous_clmToMatrix_apply j a).continuousAt.comp hcont_fderiv
    have hmatT_cont : ContinuousAt (fun x => (Ch07.gradTransposed r x)ᵀ) β :=
      continuousAt_pi.mpr fun j => continuousAt_pi.mpr fun a =>
        (continuous_clmToMatrix_apply j a).continuousAt.comp hcont_fderiv
    have hmul_cont : ContinuousAt
        (fun x => (Ch07.gradTransposed r x)ᵀ * Ch07.gradTransposed r x) β := by
      refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
      simp only [Matrix.mul_apply]
      exact tendsto_finsetSum Finset.univ fun c _ =>
        ((((continuous_apply c).comp
          (continuous_apply (A := fun _ : Fin q => Fin k → ℝ) i)).continuousAt.comp hmatT_cont).mul
        (((continuous_apply j).comp
          (continuous_apply (A := fun _ : Fin k => Fin q → ℝ) c)).continuousAt.comp hmat_cont))
    exact continuous_id.matrix_det.continuousAt.comp hmul_cont
  have hev_licq : ∀ᶠ x in 𝓝 β, Function.Surjective (fderiv ℝ r x) := by
    refine (hRR_cont.eventually (lt_mem_nhds hRR_pos)).mono fun x hx => ?_
    rw [surjective_iff_injective_gradTransposed_ch13]
    intro u v huv
    have h0 : Ch07.gradTransposed r x *ᵥ (u - v) = 0 := by
      rw [Matrix.mulVec_sub, huv, sub_self]
    have hprod0 : ((Ch07.gradTransposed r x)ᵀ * Ch07.gradTransposed r x) *ᵥ (u - v) = 0 := by
      rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
    have hdet_u : IsUnit ((Ch07.gradTransposed r x)ᵀ * Ch07.gradTransposed r x).det :=
      Ne.isUnit hx.ne'
    have huv0 : u - v = 0 := by
      calc u - v
          = (((Ch07.gradTransposed r x)ᵀ * Ch07.gradTransposed r x)⁻¹ *
              ((Ch07.gradTransposed r x)ᵀ * Ch07.gradTransposed r x)) *ᵥ (u - v) := by
              rw [Matrix.nonsing_inv_mul _ hdet_u, Matrix.one_mulVec]
        _ = ((Ch07.gradTransposed r x)ᵀ * Ch07.gradTransposed r x)⁻¹ *ᵥ
              (((Ch07.gradTransposed r x)ᵀ * Ch07.gradTransposed r x) *ᵥ (u - v)) :=
              (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hprod0, Matrix.mulVec_zero]
    exact sub_eq_zero.mp huv0
  obtain ⟨δ₁, hδ₁_pos, hδ₁_ball⟩ := Metric.mem_nhds_iff.mp (hev_cd.and hev_licq)
  let Rhat : ℕ → Ω → Matrix (Fin k) (Fin q) ℝ := fun n ω => Ch07.gradTransposed r (β_cgmm n ω)
  have hRhat_inm : TendstoInMeasure P Rhat atTop (fun _ => R) := by
    rw [Ch07.tendstoInMeasure_matrix_iff_entry]
    intro a j
    exact tendstoInMeasure_comp_continuousAt_const
      (h := fun x => clmToMatrix (fderiv ℝ r x) j a)
      ((continuous_clmToMatrix_apply j a).continuousAt.comp hcont_fderiv) hβc_inm
  let Hhat : ℕ → Ω → Matrix (Fin q) (Fin q) ℝ := fun n ω => Rᵀ * (Mhat n ω)⁻¹ * Rhat n ω
  have hH_pd : H.PosDef := posDef_quad hM_pd.inv hR_inj
  have hMinv_inm : TendstoInMeasure P (fun n ω => (Mhat n ω)⁻¹) atTop (fun _ => M⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
      (Ch07.continuousAt_inv_of_posDef hM_pd) hMhat_inm
  have hRt_inm : TendstoInMeasure P (fun _ _ => Rᵀ) atTop (fun _ => Rᵀ) :=
    tendstoInMeasure_const_ch13 Rᵀ
  have hHhat_inm : TendstoInMeasure P Hhat atTop (fun _ => H) :=
    tendstoInMeasure_matMul_ch13 (tendstoInMeasure_matMul_ch13 hRt_inm hMinv_inm) hRhat_inm
  have hHinv_inm : TendstoInMeasure P (fun n ω => (Hhat n ω)⁻¹) atTop (fun _ => H⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
      (Ch07.continuousAt_inv_of_posDef hH_pd) hHhat_inm
  let Ghat : ℕ → Ω → Matrix (Fin k) (Fin q) ℝ :=
    fun n ω => (Mhat n ω)⁻¹ * Rhat n ω * (Hhat n ω)⁻¹
  set G₀ : Matrix (Fin k) (Fin q) ℝ := M⁻¹ * R * H⁻¹
  have hGhat_inm : TendstoInMeasure P Ghat atTop (fun _ => G₀) :=
    tendstoInMeasure_matMul_ch13 (tendstoInMeasure_matMul_ch13 hMinv_inm hRhat_inm) hHinv_inm
  let Khat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ := fun n ω => Ghat n ω * Rᵀ
  set K₀ : Matrix (Fin k) (Fin k) ℝ := M⁻¹ * R * H⁻¹ * Rᵀ
  have hKhat_inm : TendstoInMeasure P Khat atTop (fun _ => K₀) :=
    tendstoInMeasure_matMul_ch13 hGhat_inm hRt_inm
  -- Step 4: Combine KKT elimination + (K̂_n - K₀) √n(β_gmm - β) →p 0
  let linRem : ℕ → Ω → EuclideanSpace ℝ (Fin k) := fun n ω =>
    WithLp.toLp 2 (Ghat n ω *ᵥ (Dr (Real.sqrt (n : ℝ) • (β_cgmm n ω - β))).ofLp)
  have hlinRem_inm : TendstoInMeasure P linRem atTop (fun _ => 0) := by
    let actMap : Matrix (Fin k) (Fin q) ℝ × EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin k) :=
      fun p => WithLp.toLp 2 (p.1 *ᵥ p.2.ofLp)
    have hact_cont : Continuous actMap := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => ?_)
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum Finset.univ fun j _ =>
        (((continuous_apply j).comp ((continuous_apply a).comp continuous_fst)).mul
          ((PiLp.continuous_apply 2 _ j).comp continuous_snd))
    have hm := tendstoInMeasure_comp_continuousAt_const (h := actMap) hact_cont.continuousAt
      (tendstoInMeasure_prodMk_const hGhat_inm hDr_inm)
    have h0 : actMap (G₀, 0) = 0 := by ext a; simp [actMap]
    rw [h0] at hm
    exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
  -- (K̂_n - K₀) *ᵥ (√n (β_gmm - β)) →p 0 via Frobenius norm bound + hgmm_tight
  let matDiffRem : ℕ → Ω → EuclideanSpace ℝ (Fin k) := fun n ω =>
    WithLp.toLp 2 (((Khat n ω - K₀) *ᵥ (Real.sqrt (n : ℝ) • (β_gmm n ω - β)).ofLp))
  have hmatDiff_inm : TendstoInMeasure P matDiffRem atTop (fun _ => 0) := by
    have hfrob_mv : ∀ (A : Matrix (Fin k) (Fin k) ℝ) (v : EuclideanSpace ℝ (Fin k)),
        ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ≤ ‖A‖ * ‖v‖ := fun A v => by
      have hv_sq : ∑ b : Fin k, |v b| ^ 2 = ‖v‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]; simp only [Real.norm_eq_abs]
      have hA_sq : ∑ a : Fin k, ∑ b : Fin k, |A a b| ^ 2 = ‖A‖ ^ 2 := by
        have h1 : (∑ a : Fin k, ∑ b : Fin k, |A a b| ^ 2) =
            ∑ a : Fin k, ∑ b : Fin k, ‖A a b‖ ^ 2 := by simp only [Real.norm_eq_abs]
        rw [h1, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
        simp_rw [Real.rpow_two]
        exact (Real.sq_sqrt
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
      have hsq : ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ^ 2 ≤ (‖A‖ * ‖v‖) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        simp only [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
        calc ∑ a : Fin k, |∑ b : Fin k, A a b * v b| ^ 2
            ≤ ∑ a : Fin k, (∑ b : Fin k, |A a b| * |v b|) ^ 2 := by
              refine Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (abs_nonneg _) ?_ 2
              calc |∑ b : Fin k, A a b * v b|
                  ≤ ∑ b : Fin k, |A a b * v b| := Finset.abs_sum_le_sum_abs _ _
                _ = ∑ b : Fin k, |A a b| * |v b| := Finset.sum_congr rfl fun _ _ => abs_mul _ _
          _ ≤ ∑ a : Fin k, (∑ b : Fin k, |A a b| ^ 2) * (∑ b : Fin k, |v b| ^ 2) :=
              Finset.sum_le_sum fun a _ => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
          _ = (∑ a : Fin k, ∑ b : Fin k, |A a b| ^ 2) * (∑ b : Fin k, |v b| ^ 2) :=
              (Finset.sum_mul _ _ _).symm
          _ = (‖A‖ * ‖v‖) ^ 2 := by rw [hA_sq, hv_sq, mul_pow]
      have hs := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _),
        Real.sqrt_sq (mul_nonneg (norm_nonneg A) (norm_nonneg v))] at hs
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    refine ENNReal.tendsto_atTop_zero.mpr fun η hη => ?_
    rcases eq_or_ne η ⊤ with rfl | hη_top
    · exact ⟨0, fun _ _ => le_top⟩
    have hη_pos : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hη_top
    have hη2_pos : 0 < η.toReal / 2 := half_pos hη_pos
    have hη4_pos : 0 < η.toReal / 4 := by linarith
    obtain ⟨M₀, _, hls⟩ := hgmm_tight (η.toReal / 4) hη4_pos
    have hlt_24 : ENNReal.ofReal (η.toReal / 4) < ENNReal.ofReal (η.toReal / 2) :=
      (ENNReal.ofReal_lt_ofReal_iff hη2_pos).mpr (by linarith)
    have hgmm_ev : ∀ᶠ (n : ℕ) in atTop,
        P {ω | M₀ < ‖Real.sqrt (n : ℝ) • (β_gmm n ω - β)‖} < ENNReal.ofReal (η.toReal / 2) :=
      (eventually_lt_of_limsup_lt (hls.trans_lt hlt_24)).mono fun _ hn => by simpa using hn
    set M₂ : ℝ := max M₀ 0 + 1
    have hM₂_pos : 0 < M₂ := by dsimp [M₂]; positivity
    have hK_ev := ((tendstoInMeasure_iff_norm.mp hKhat_inm) (ε / M₂) (div_pos hε hM₂_pos)).eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη2_pos))
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hgmm_ev.and hK_ev)
    refine ⟨N₀, fun n hn => ?_⟩
    obtain ⟨ht_n, hK_n⟩ := hN₀ n hn
    have hsub : {ω | ε ≤ ‖matDiffRem n ω - 0‖} ⊆
        {ω | M₀ < ‖Real.sqrt (n : ℝ) • (β_gmm n ω - β)‖} ∪
          {ω | ε / M₂ ≤ ‖Khat n ω - K₀‖} := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred, not_or, not_lt, not_le] at hnot
      obtain ⟨hv_le, hK_lt⟩ := hnot
      have h1 := hfrob_mv (Khat n ω - K₀) (Real.sqrt (n : ℝ) • (β_gmm n ω - β))
      have hv_lt_M₂ : ‖Real.sqrt (n : ℝ) • (β_gmm n ω - β)‖ < M₂ := by
        dsimp [M₂]; linarith [le_max_left M₀ 0]
      have hprod_lt : ‖Khat n ω - K₀‖ * ‖Real.sqrt (n : ℝ) • (β_gmm n ω - β)‖ < ε := by
        calc ‖Khat n ω - K₀‖ * ‖Real.sqrt (n : ℝ) • (β_gmm n ω - β)‖
            ≤ (ε / M₂) * ‖Real.sqrt (n : ℝ) • (β_gmm n ω - β)‖ :=
              mul_le_mul_of_nonneg_right hK_lt.le (norm_nonneg _)
          _ < (ε / M₂) * M₂ := mul_lt_mul_of_pos_left hv_lt_M₂ (div_pos hε hM₂_pos)
          _ = ε := div_mul_cancel₀ ε hM₂_pos.ne'
      have hge : ε ≤ ‖matDiffRem n ω‖ := by simpa using hω
      linarith
    calc P {ω | ε ≤ ‖matDiffRem n ω - 0‖}
        ≤ P {ω | M₀ < ‖Real.sqrt (n : ℝ) • (β_gmm n ω - β)‖} +
            P {ω | ε / M₂ ≤ ‖Khat n ω - K₀‖} :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal (η.toReal / 2) + ENNReal.ofReal (η.toReal / 2) :=
          add_le_add ht_n.le hK_n.le
      _ = ENNReal.ofReal η.toReal := by
          rw [← ENNReal.ofReal_add hη2_pos.le hη2_pos.le, add_halves]
      _ ≤ η := ENNReal.ofReal_toReal_le
  -- Exact KKT remainder →p 0 on {1 ≤ n, ‖Mhat - M‖ < lam0/2, β_cgmm ∈ B(β, δ₁), det Hhat > det H / 2}
  let kktRem : ℕ → Ω → EuclideanSpace ℝ (Fin k) := fun n ω =>
    Real.sqrt (n : ℝ) • (β_cgmm n ω - β_gmm n ω) +
      WithLp.toLp 2 (Khat n ω *ᵥ (Real.sqrt (n : ℝ) • (β_gmm n ω - β)).ofLp) -
      linRem n ω
  have hHdet_inm : TendstoInMeasure P (fun n ω => (Hhat n ω).det) atTop (fun _ => H.det) :=
    tendstoInMeasure_comp_continuousAt_const (h := Matrix.det)
      continuous_id.matrix_det.continuousAt hHhat_inm
  have hkktRem_inm : TendstoInMeasure P kktRem atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hb1 := hM_bad
    have hb2 := (tendstoInMeasure_iff_norm.mp hβc_inm) δ₁ hδ₁_pos
    have hb3 := (tendstoInMeasure_iff_norm.mp hHdet_inm) (H.det / 2) (half_pos hH_pd.det_pos)
    have hb_sum : Tendsto
        (fun n => (P {ω | lam0 / 2 ≤ ‖Mhat n ω - M‖} + P {ω | δ₁ ≤ ‖β_cgmm n ω - β‖}) +
          P {ω | H.det / 2 ≤ ‖(Hhat n ω).det - H.det‖}) atTop (𝓝 0) := by
      simpa using Tendsto.add (Tendsto.add hb1 hb2) hb3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb_sum
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hsub : {ω | ε ≤ ‖kktRem n ω - 0‖} ⊆
        ({ω | lam0 / 2 ≤ ‖Mhat n ω - M‖} ∪ {ω | δ₁ ≤ ‖β_cgmm n ω - β‖}) ∪
          {ω | H.det / 2 ≤ ‖(Hhat n ω).det - H.det‖} := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred, not_or, not_le] at hnot
      obtain ⟨⟨hM_ω, hδ_ω⟩, hH_ω⟩ := hnot
      have hM_pd_ω : (Mhat n ω).PosDef :=
        (posDef_and_quadForm_sandwich_ch13 (hMhat_symm n ω) hlam_pos hM_lb hM_ω.le).1
      have hmem_δ₁ : β_cgmm n ω ∈ Metric.ball β δ₁ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hδ_ω
      obtain ⟨hcd_ω, hsurj_ω⟩ := hδ₁_ball hmem_δ₁
      have hstrict_ω : HasStrictFDerivAt r (fderiv ℝ r (β_cgmm n ω)) (β_cgmm n ω) :=
        hcd_ω.hasStrictFDerivAt one_ne_zero
      have hH_pos_ω : 0 < (Hhat n ω).det := by
        have habs : |(Hhat n ω).det - H.det| < H.det / 2 := by
          simpa [Real.norm_eq_abs] using hH_ω
        linarith [(abs_lt.mp habs).1, hH_pd.det_pos]
      have hH_unit_ω : IsUnit (Hhat n ω) :=
        (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hH_pos_ω.ne')
      have hmd_min_ω : ∀ b : EuclideanSpace ℝ (Fin k), r b = 0 →
          Ch08.mdCriterion n (Mhat n ω) (β_gmm n ω).ofLp (β_cgmm n ω).ofLp ≤
            Ch08.mdCriterion n (Mhat n ω) (β_gmm n ω).ofLp b.ofLp := by
        intro b hb
        have hJ := h_min n ω b hb
        rw [gmmCriterion_eq_add_mdCriterion Y X Z What n ω (hW_symm n ω) hM_pd_ω (β_cgmm n ω),
          gmmCriterion_eq_add_mdCriterion Y X Z What n ω (hW_symm n ω) hM_pd_ω b] at hJ
        linarith
      have hkkt := lagrange_kkt_elimination_ch13 (β := β) (R := R) hn hM_pd_ω (h_feas n ω)
        hmd_min_ω hstrict_ω hsurj_ω hH_unit_ω
      have hDr_mulVec : ∀ u : EuclideanSpace ℝ (Fin k), (Dr u).ofLp = Rᵀ *ᵥ u.ofLp := by
        intro u
        have hRT : Rᵀ = clmToMatrix Dr := by simp [R, Ch07.gradTransposed]; rfl
        rw [hRT]
        conv_lhs => rw [← matrixToEuclideanCLMRect_clmToMatrix Dr]
        rw [ProbabilityTheory.ofLp_matrixToEuclideanCLMRect]
      have hzero_ω : kktRem n ω = 0 := by
        ext a
        have ha := congrFun hkkt a
        simp only [kktRem, linRem, Khat, Ghat, Hhat, Rhat, PiLp.sub_apply, PiLp.add_apply,
          PiLp.smul_apply, PiLp.zero_apply, WithLp.ofLp_smul, map_smul,
          hDr_mulVec (β_cgmm n ω - β), Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        dsimp only at ha
        simp only [PiLp.sub_apply, Pi.add_apply, Pi.neg_apply, Matrix.mul_assoc] at ha ⊢
        rw [ha]; ring
      simp [hzero_ω, hε.not_ge] at hω
    exact (measure_mono hsub).trans
      ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
  -- Combine kktRem + linRem - matDiffRem →p 0
  let diffLin : ℕ → Ω → EuclideanSpace ℝ (Fin k) := fun n ω =>
    Real.sqrt (n : ℝ) • (β_cgmm n ω - β_gmm n ω) +
      WithLp.toLp 2 (K₀ *ᵥ (Real.sqrt (n : ℝ) • (β_gmm n ω - β)).ofLp)
  have hdiffLin_inm : TendstoInMeasure P diffLin atTop (fun _ => 0) := by
    let comb3 : EuclideanSpace ℝ (Fin k) ×
        (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) → EuclideanSpace ℝ (Fin k) :=
      fun p => p.1 + p.2.1 - p.2.2
    have hc_cont : Continuous comb3 :=
      (continuous_fst.add (continuous_fst.comp continuous_snd)).sub
        (continuous_snd.comp continuous_snd)
    have hm := tendstoInMeasure_comp_continuousAt_const (h := comb3) hc_cont.continuousAt
      (tendstoInMeasure_prodMk_const hkktRem_inm
        (tendstoInMeasure_prodMk_const hlinRem_inm hmatDiff_inm))
    have h0 : comb3 (0, (0, 0)) = 0 := by simp [comb3]
    rw [h0] at hm
    refine hm.congr (fun n => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun _ => rfl)
    ext a
    simp only [comb3, kktRem, linRem, matDiffRem, diffLin, PiLp.add_apply, PiLp.sub_apply,
      Matrix.sub_mulVec, Pi.sub_apply]
    ring
  have hprojLin_inm : TendstoInMeasure P
      (fun (n : ℕ) ω =>
        Real.sqrt (n : ℝ) • (β_cgmm n ω - β) -
          WithLp.toLp 2 (Ch08.mdProj M R *ᵥ (Real.sqrt (n : ℝ) • (β_gmm n ω - β)).ofLp))
      atTop (fun _ => 0) := by
    refine hdiffLin_inm.congr (fun n => Eventually.of_forall fun ω => ?_)
      (Eventually.of_forall fun _ => rfl)
    ext a
    simp only [diffLin, K₀, Ch08.mdProj, H, Matrix.sub_mulVec, Matrix.one_mulVec,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  exact ⟨hβc_inm, hdiffLin_inm, hprojLin_inm⟩

private lemma nonlinear_cgmm_clt_law {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {k ℓ q : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)} {β : EuclideanSpace ℝ (Fin k)}
    (h : Ch12.Assumption12_2 P Y X Z β)
    {What : ℕ → Ω → Matrix (Fin ℓ) (Fin ℓ) ℝ} {W : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hW_aem : ∀ n, AEMeasurable (What n) P)
    (hW_inm : TendstoInMeasure P What atTop (fun _ => W))
    (hW_pd : W.PosDef)
    {R : Matrix (Fin k) (Fin q) ℝ}
    {β_cgmm : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h_aem : ∀ n, AEMeasurable (β_cgmm n) P)
    (hproj_inm : TendstoInMeasure P
      (fun (n : ℕ) ω =>
        Real.sqrt (n : ℝ) • (β_cgmm n ω - β) -
          WithLp.toLp 2
            (Ch08.mdProj ((Ch12.popCrossMat P (Z 0) (X 0))ᵀ * W *
              Ch12.popCrossMat P (Z 0) (X 0)) R *ᵥ
              (Real.sqrt (n : ℝ) • (gmmEstimator Y X Z What n ω - β)).ofLp))
      atTop (fun _ => 0))
    {Y_lim : Ω' → EuclideanSpace ℝ (Fin k)}
    (hY_lim : HasLaw Y_lim
      (multivariateGaussian 0
        (cgmmAsympVar (Ch12.popCrossMat P (Z 0) (X 0)) W
          (Ch12.scoreCov2SLS P (Y 0) (X 0) (Z 0) β) R)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (β_cgmm n ω - β))
      atTop Y_lim (fun _ => P) P' := by
  set Q := Ch12.popCrossMat P (Z 0) (X 0)
  set Ω_mat := Ch12.scoreCov2SLS P (Y 0) (X 0) (Z 0) β
  set M := Qᵀ * W * Q
  set Vβ := gmmSandwich Q W Ω_mat
  obtain ⟨hM_pd, hV_pd, hgmm_aem, _, hgmm_clt⟩ := theorem_13_3 h hW_aem hW_inm hW_pd
  have hcov_eq : Ch08.mdAsympVar Vβ M R = cgmmAsympVar Q W Ω_mat R := by
    rw [Ch08.mdAsympVar_eq_four_term (isSymm_of_posDef hM_pd) R]; rfl
  let P_β : Measure (EuclideanSpace ℝ (Fin k)) := multivariateGaussian 0 Vβ
  have hξ : HasLaw (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) P_β P_β :=
    ⟨aemeasurable_id, Measure.map_id⟩
  let L₀ : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    ProbabilityTheory.matrixToEuclideanCLMRect (Ch08.mdProj M R)
  have hmain : TendstoInDistribution
      (fun (n : ℕ) ω => L₀ (Real.sqrt (n : ℝ) • (gmmEstimator Y X Z What n ω - β)))
      atTop L₀ (fun _ => P) P_β :=
    (hgmm_clt hξ).continuous_comp L₀.continuous
  let rem : ℕ → Ω → EuclideanSpace ℝ (Fin k) := fun n ω =>
    Real.sqrt (n : ℝ) • (β_cgmm n ω - β) -
      L₀ (Real.sqrt (n : ℝ) • (gmmEstimator Y X Z What n ω - β))
  have hrem_inm : TendstoInMeasure P rem atTop (fun _ => 0) :=
    hproj_inm.congr
      (fun n => Eventually.of_forall fun ω => by
        ext a; simp [rem, L₀, ProbabilityTheory.ofLp_matrixToEuclideanCLMRect,
          Matrix.mulVec_smul, Matrix.mulVec_sub])
      (Eventually.of_forall fun _ => rfl)
  have hrem_aem : ∀ n, AEMeasurable (rem n) P := fun n =>
    (((h_aem n).sub_const β).const_smul (Real.sqrt (n : ℝ))).sub
      (L₀.continuous.measurable.comp_aemeasurable
        (((hgmm_aem n).sub_const β).const_smul (Real.sqrt (n : ℝ))))
  have htot := hmain.add_of_tendstoInMeasure_const hrem_inm hrem_aem
  have hlhs : (fun (n : ℕ) => (fun ω =>
      L₀ (Real.sqrt (n : ℝ) • (gmmEstimator Y X Z What n ω - β))) + rem n) =
      fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (β_cgmm n ω - β) := by
    ext n ω a; simp [rem]
  have hrhs : (fun z : EuclideanSpace ℝ (Fin k) => L₀ z + 0) = L₀ := by ext z a; simp
  rw [hlhs, hrhs] at htot
  have hmap_eq : P_β.map L₀ = P'.map Y_lim := by
    dsimp [P_β]
    rw [multivariateGaussian_map_clm L₀ 0 hV_pd.posSemidef, map_zero,
      clmToMatrix_matrixToEuclideanCLMRect]
    change multivariateGaussian 0 (Ch08.mdAsympVar Vβ M R) = P'.map Y_lim
    rw [hcov_eq, hY_lim.map_eq]
  have : IsProbabilityMeasure (P_β.map L₀) :=
    isProbabilityMeasure_map_of_aemeasurable htot.aemeasurable_limit
  have : IsProbabilityMeasure (P'.map Y_lim) :=
    isProbabilityMeasure_map_of_aemeasurable hY_lim.aemeasurable
  refine ⟨htot.forall_aemeasurable, hY_lim.aemeasurable, ?_⟩
  have hpt : (⟨P_β.map L₀, inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin k))) =
      ⟨P'.map Y_lim, inferInstance⟩ := Subtype.ext hmap_eq
  rw [← hpt]
  exact htot.tendsto

/-- ECON Theorem 13.11.
Nonlinearly Constrained GMM Estimator: under `Ch12.Assumption12_2 P Y X Z β`, symmetric a.e.-measurable
weight matrices `What_n →p W` (`W.PosDef`), and `Ch08.Assumption8_3 r β`, setting
`R := Ch07.gradTransposed r β`:
1. Any a.e.-measurable nonlinearly constrained GMM estimator sequence `β_cgmm` solving (13.23)
   (`r (β_cgmm n ω) = 0` and minimizing `gmmCriterion Y X Z What` on `{b | r b = 0}`) is consistent
   (`β_cgmm →p β`) and satisfies
   `√n • (β_cgmm n ω - β) →d N(0, cgmmAsympVar Q W Ω R)` (13.18).
2. When `W = Ω⁻¹` (e.g., `What_n = Ωhat_n⁻¹` with symmetric `Ωhat_n →p Ω`), the limiting covariance
   equals `cgmmEffAsympVar Q Ω R = V_β - V_β R (Rᵀ V_β R)⁻¹ Rᵀ V_β` (13.20). -/
theorem theorem_13_11 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k ℓ q : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)} {β : EuclideanSpace ℝ (Fin k)}
    (h : Ch12.Assumption12_2 P Y X Z β)
    {What : ℕ → Ω → Matrix (Fin ℓ) (Fin ℓ) ℝ} {W : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hW_aem : ∀ n, AEMeasurable (What n) P)
    (hW_symm : ∀ n ω, (What n ω).IsSymm)
    (hW_inm : TendstoInMeasure P What atTop (fun _ => W))
    (hW_pd : W.PosDef)
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)}
    (h83 : Ch08.Assumption8_3 r β)
    {β_cgmm : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h_aem : ∀ n, AEMeasurable (β_cgmm n) P)
    (h_feas : ∀ n ω, r (β_cgmm n ω) = 0)
    (h_min : ∀ n ω (b : EuclideanSpace ℝ (Fin k)), r b = 0 →
      gmmCriterion Y X Z What (β_cgmm n ω) n ω ≤ gmmCriterion Y X Z What b n ω) :
    let Q := Ch12.popCrossMat P (Z 0) (X 0)
    let Ω_mat := Ch12.scoreCov2SLS P (Y 0) (X 0) (Z 0) β
    let R := Ch07.gradTransposed r β
    TendstoInMeasure P β_cgmm atTop (fun _ => β) ∧
      (∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
        {Y_lim : Ω' → EuclideanSpace ℝ (Fin k)},
        HasLaw Y_lim (multivariateGaussian 0 (cgmmAsympVar Q W Ω_mat R)) P' →
        TendstoInDistribution
          (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (β_cgmm n ω - β))
          atTop Y_lim (fun _ => P) P') ∧
      (W = Ω_mat⁻¹ →
        ∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
          {Y_lim : Ω' → EuclideanSpace ℝ (Fin k)},
          HasLaw Y_lim (multivariateGaussian 0 (cgmmEffAsympVar Q Ω_mat R)) P' →
          TendstoInDistribution
            (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (β_cgmm n ω - β))
            atTop Y_lim (fun _ => P) P') := by
  intro Q Ω_mat R
  obtain ⟨hβc_inm, _, hproj_inm⟩ := nonlinear_cgmm_linearization h hW_aem hW_symm hW_inm hW_pd
    h83.zero_at h83.contDiffAt h83.surjective_fderiv h_aem h_feas h_min
  refine ⟨hβc_inm, fun hY => nonlinear_cgmm_clt_law h hW_aem hW_inm hW_pd h_aem hproj_inm hY,
    fun hW_eff {Ω'} _ {P'} _ {Y_lim} hY_lim => ?_⟩
  have hQ_inj : Function.Injective Q.mulVec :=
    (Ch07.matrix_rank_eq_iff_injective_mulVec Q).mp h.rank_QZX
  have hR_inj : Function.Injective R.mulVec :=
    surjective_iff_injective_gradTransposed_ch13.mp h83.surjective_fderiv
  have hspec := cgmmAsympVar_eff_eq hQ_inj h.posDef_Ω hR_inj
  rw [← hW_eff] at hspec
  rw [← hspec] at hY_lim
  exact nonlinear_cgmm_clt_law h hW_aem hW_inm hW_pd h_aem hproj_inm hY_lim

/-- ECON Theorem 13.11.
Version of `theorem_13_11` in which the constrained estimator need only be feasible and an exact
minimizer of `gmmCriterion Y X Z What` on `{b | r b = 0}`, and `What n ω` need only be symmetric,
on measurable events `E n` with `P (E n)ᶜ → 0` (as in the book, where a constrained minimizer
exists only with probability tending to one), instead of at every `n` and every `ω`. -/
theorem theorem_13_11_eventually {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {k ℓ q : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)} {β : EuclideanSpace ℝ (Fin k)}
    (h : Ch12.Assumption12_2 P Y X Z β)
    {What : ℕ → Ω → Matrix (Fin ℓ) (Fin ℓ) ℝ} {W : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hW_aem : ∀ n, AEMeasurable (What n) P)
    (hW_inm : TendstoInMeasure P What atTop (fun _ => W))
    (hW_pd : W.PosDef)
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)}
    (h83 : Ch08.Assumption8_3 r β)
    {β_cgmm : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h_aem : ∀ n, AEMeasurable (β_cgmm n) P)
    {E : ℕ → Set Ω} (hE_meas : ∀ n, MeasurableSet (E n))
    (hE : Tendsto (fun n => P ((E n)ᶜ)) atTop (𝓝 0))
    (hW_symm : ∀ n, ∀ ω ∈ E n, (What n ω).IsSymm)
    (h_feas : ∀ n, ∀ ω ∈ E n, r (β_cgmm n ω) = 0)
    (h_min : ∀ n, ∀ ω ∈ E n, ∀ b : EuclideanSpace ℝ (Fin k), r b = 0 →
      gmmCriterion Y X Z What (β_cgmm n ω) n ω ≤ gmmCriterion Y X Z What b n ω) :
    let Q := Ch12.popCrossMat P (Z 0) (X 0)
    let Ω_mat := Ch12.scoreCov2SLS P (Y 0) (X 0) (Z 0) β
    let R := Ch07.gradTransposed r β
    TendstoInMeasure P β_cgmm atTop (fun _ => β) ∧
      (∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
        {Y_lim : Ω' → EuclideanSpace ℝ (Fin k)},
        HasLaw Y_lim (multivariateGaussian 0 (cgmmAsympVar Q W Ω_mat R)) P' →
        TendstoInDistribution
          (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (β_cgmm n ω - β))
          atTop Y_lim (fun _ => P) P') ∧
      (W = Ω_mat⁻¹ →
        ∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
          {Y_lim : Ω' → EuclideanSpace ℝ (Fin k)},
          HasLaw Y_lim (multivariateGaussian 0 (cgmmEffAsympVar Q Ω_mat R)) P' →
          TendstoInDistribution
            (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (β_cgmm n ω - β))
            atTop Y_lim (fun _ => P) P') := by
  intro Q Ω_mat R
  classical
  let What' : ℕ → Ω → Matrix (Fin ℓ) (Fin ℓ) ℝ := fun n => (E n).indicator (What n)
  let β' : ℕ → Ω → EuclideanSpace ℝ (Fin k) :=
    fun n ω => (E n).indicator (fun ω => β_cgmm n ω - β) ω + β
  have hWeq : ∀ n, ∀ ω ∈ E n, What' n ω = What n ω := fun n ω hω =>
    Set.indicator_of_mem hω _
  have hWne : ∀ n, ∀ ω, ω ∉ E n → What' n ω = 0 := fun n ω hω =>
    Set.indicator_of_notMem hω _
  have hβeq : ∀ n, ∀ ω ∈ E n, β' n ω = β_cgmm n ω := by
    intro n ω hω
    simp only [β', Set.indicator_of_mem hω, sub_add_cancel]
  have hβne : ∀ n, ∀ ω, ω ∉ E n → β' n ω = β := by
    intro n ω hω
    simp only [β', Set.indicator_of_notMem hω, zero_add]
  have hW'_aem : ∀ n, AEMeasurable (What' n) P := fun n =>
    (hW_aem n).indicator (hE_meas n)
  have hW'_symm : ∀ n ω, (What' n ω).IsSymm := by
    intro n ω
    by_cases hω : ω ∈ E n
    · rw [hWeq n ω hω]; exact hW_symm n ω hω
    · rw [hWne n ω hω]; exact Matrix.isSymm_zero
  have hW'_inm : TendstoInMeasure P What' atTop (fun _ => W) :=
    Ch08.theorem_8_10_tendstoInMeasure_of_eqOn_compl hE (fun n ω hω => hWeq n ω hω) hW_inm
  have h_aem' : ∀ n, AEMeasurable (β' n) P := fun n =>
    (((h_aem n).sub_const β).indicator (hE_meas n)).add_const β
  have h_feas' : ∀ n ω, r (β' n ω) = 0 := by
    intro n ω
    by_cases hω : ω ∈ E n
    · rw [hβeq n ω hω]; exact h_feas n ω hω
    · rw [hβne n ω hω]; exact h83.zero_at
  have h_min' : ∀ n ω (b : EuclideanSpace ℝ (Fin k)), r b = 0 →
      gmmCriterion Y X Z What' (β' n ω) n ω ≤ gmmCriterion Y X Z What' b n ω := by
    intro n ω b hb
    by_cases hω : ω ∈ E n
    · have hJ : ∀ b' : EuclideanSpace ℝ (Fin k),
          gmmCriterion Y X Z What' b' n ω = gmmCriterion Y X Z What b' n ω := by
        intro b'
        simp only [gmmCriterion, hWeq n ω hω]
      rw [hJ, hJ, hβeq n ω hω]
      exact h_min n ω hω b hb
    · simp [gmmCriterion, hWne n ω hω]
  have hcons' := (theorem_13_11.{_, 0, 0} h hW'_aem hW'_symm hW'_inm hW_pd h83 h_aem' h_feas'
    h_min').1
  have h0 : TendstoInMeasure P (fun (_ : ℕ) (_ : Ω) => (0 : EuclideanSpace ℝ (Fin k)))
      atTop 0 := by
    intro ε hε
    simp [hε.ne']
  refine ⟨Ch08.theorem_8_10_tendstoInMeasure_of_eqOn_compl hE
    (fun n ω hω => (hβeq n ω hω).symm) hcons', ?_, ?_⟩
  · intro Ω' _ P' _ Y_lim hY
    have h1 := (theorem_13_11.{_, _, 0} h hW'_aem hW'_symm hW'_inm hW_pd h83 h_aem' h_feas'
      h_min').2.1 hY
    refine tendstoInDistribution_of_tendstoInMeasure_sub _ Y_lim h1 ?_ ?_
    · refine Ch08.theorem_8_10_tendstoInMeasure_of_eqOn_compl hE (fun n ω hω => ?_) h0
      simp [hβeq n ω hω]
    · intro n
      exact ((h_aem n).sub_const β).const_smul (Real.sqrt (n : ℝ))
  · intro hW_eff Ω' _ P' _ Y_lim hY
    have h1 := (theorem_13_11.{_, 0, _} h hW'_aem hW'_symm hW'_inm hW_pd h83 h_aem' h_feas'
      h_min').2.2 hW_eff hY
    refine tendstoInDistribution_of_tendstoInMeasure_sub _ Y_lim h1 ?_ ?_
    · refine Ch08.theorem_8_10_tendstoInMeasure_of_eqOn_compl hE (fun n ω hω => ?_) h0
      simp [hβeq n ω hω]
    · intro n
      exact ((h_aem n).sub_const β).const_smul (Real.sqrt (n : ℝ))

/-! ### Result 13.17 (Equivalence of Efficient Constrained GMM and EMD in Linear Regression) -/

/-- ECON Result (13.17 equivalence of efficient constrained GMM and EMD in linear regression).
In the linear regression model (`Z = X`) with `1 ≤ n`, `Function.Injective X.mulVec`, `Ωhat.PosDef`,
and `Function.Injective R.mulVec`, setting `Qhat := n⁻¹ • (Xᵀ * X)` and
`Vhat := (Qhatᵀ * Ωhat⁻¹ * Qhat)⁻¹`:
1. `gmmLinMat X X Y Ωhat⁻¹ = Ch03.olsCoef X Y`.
2. `Vhat = Qhat⁻¹ * Ωhat * Qhat⁻¹` (`V̂_β^{HC0}`).
3. `cgmmLinMat X X Y Ωhat⁻¹ R c = Ch08.emdBeta Vhat R c (Ch03.olsCoef X Y)`. -/
theorem result_13_17_equivalence_efficient_constrained_gmm {n k q : ℕ} (hn : 1 ≤ n)
    (X : Matrix (Fin n) (Fin k) ℝ) (Y : Fin n → ℝ)
    (Ωhat : Matrix (Fin k) (Fin k) ℝ)
    (R : Matrix (Fin k) (Fin q) ℝ) (c : Fin q → ℝ)
    (hX : Function.Injective X.mulVec) (hΩ : Ωhat.PosDef)
    (hR : Function.Injective R.mulVec) :
    let Qhat : Matrix (Fin k) (Fin k) ℝ := (n : ℝ)⁻¹ • (Xᵀ * X)
    let Vhat : Matrix (Fin k) (Fin k) ℝ := (Qhatᵀ * Ωhat⁻¹ * Qhat)⁻¹
    gmmLinMat X X Y Ωhat⁻¹ = Ch03.olsCoef X Y ∧
      Vhat = Qhat⁻¹ * Ωhat * Qhat⁻¹ ∧
      cgmmLinMat X X Y Ωhat⁻¹ R c = Ch08.emdBeta Vhat R c (Ch03.olsCoef X Y) := by
  intro Qhat Vhat
  have hG_pd' : (Xᵀ * X).PosDef := (Ch03.posDef_transpose_mul_self_iff X).mpr hX
  have hG_det : IsUnit (Xᵀ * X).det := (Matrix.isUnit_iff_isUnit_det _).mp hG_pd'.isUnit
  have hinj_XX : Function.Injective (Xᵀ * X).mulVec := by
    intro u v huv
    have h0 : (Xᵀ * X) *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    have h1 : (Xᵀ * X)⁻¹ *ᵥ ((Xᵀ * X) *ᵥ (u - v)) = 0 := by rw [h0, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hG_det, Matrix.one_mulVec] at h1
    exact sub_eq_zero.mp h1
  have hΩ_det : IsUnit Ωhat.det := (Matrix.isUnit_iff_isUnit_det _).mp hΩ.isUnit
  have hΩinv_det : IsUnit (Ωhat⁻¹).det := (Matrix.isUnit_iff_isUnit_det _).mp hΩ.inv.isUnit
  -- 1. gmmLinMat X X Y Ωhat⁻¹ = Ch03.olsCoef X Y
  have hgmm_ols : gmmLinMat X X Y Ωhat⁻¹ = Ch03.olsCoef X Y :=
    (theorem_13_2.2 X X Y Ωhat⁻¹ hΩinv_det hG_det).2
  -- 2. Vhat = Qhat⁻¹ * Ωhat * Qhat⁻¹
  have hQ_symm : Qhatᵀ = Qhat := by
    dsimp [Qhat]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hΩinv_inv : (Ωhat⁻¹)⁻¹ = Ωhat :=
    Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul Ωhat hΩ_det)
  have hV_hc0 : Vhat = Qhat⁻¹ * Ωhat * Qhat⁻¹ := by
    dsimp [Vhat]
    rw [hQ_symm, Matrix.mul_inv_rev, Matrix.mul_inv_rev, hΩinv_inv, Matrix.mul_assoc]
  -- 3. cgmmLinMat = emdBeta
  have heff := (result_13_15_efficient_linearly_constrained_gmm hn X X Y Ωhat R c
    hΩ hinj_XX hR).2.2.2
  rw [hgmm_ols] at heff
  exact ⟨hgmm_ols, hV_hc0, heff⟩

/-! ### Result 13.18 (Unconstrained Multivariate GMM Equals Least Squares) -/

/-- ECON Result (13.18 unconstrained multivariate GMM equals least squares).
For an `m`-equation multivariate regression system over `n` observations with per-observation
regressor matrix `Xbar i : Matrix (Fin m) (Fin kbar) ℝ` and outcome vector `Y i : Fin m → ℝ`,
stacking observations via `finProdFinEquiv : Fin n × Fin m ≃ Fin (n * m)` into `Xstack` and
`Ystack`, suppose `IsUnit (∑ i : Fin n, (Xbar i)ᵀ * Xbar i).det` and `W.PosDef`. Let
`J β := n⁻¹ * ((Xstackᵀ *ᵥ (Ystack - Xstack *ᵥ β)) ⬝ᵥ (W *ᵥ (Xstackᵀ *ᵥ (Ystack - Xstack *ᵥ β))))`.
Then:
1. `Xstackᵀ * Xstack = ∑ i : Fin n, (Xbar i)ᵀ * Xbar i` and
   `Xstackᵀ *ᵥ Ystack = ∑ i : Fin n, (Xbar i)ᵀ *ᵥ Y i`.
2. `gmmLinMat Xstack Xstack Ystack W = (∑ i : Fin n, (Xbar i)ᵀ * Xbar i)⁻¹ *ᵥ (∑ i : Fin n, (Xbar i)ᵀ *ᵥ Y i)`
   and `gmmLinMat Xstack Xstack Ystack W = Ch03.olsCoef Xstack Ystack`, independent of `W`.
3. Calling `β_ols := Ch03.olsCoef Xstack Ystack`, `Xstackᵀ *ᵥ (Ystack - Xstack *ᵥ β_ols) = 0`,
   `J β_ols = 0`, `∀ β, 0 ≤ J β`, and `(1 ≤ n → ∀ β, J β = 0 ↔ β = β_ols)`. -/
theorem result_13_18_unconstrained_multivariate_gmm_equals {n m kbar : ℕ}
    (Xbar : Fin n → Matrix (Fin m) (Fin kbar) ℝ)
    (Y : Fin n → Fin m → ℝ)
    (W : Matrix (Fin kbar) (Fin kbar) ℝ)
    (hX : IsUnit (∑ i : Fin n, (Xbar i)ᵀ * Xbar i).det)
    (hW : W.PosDef) :
    let Xstack : Matrix (Fin (n * m)) (Fin kbar) ℝ :=
      Matrix.of fun p b => Xbar (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 b
    let Ystack : Fin (n * m) → ℝ :=
      fun p => Y (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
    let β_ols : Fin kbar → ℝ := Ch03.olsCoef Xstack Ystack
    let J : (Fin kbar → ℝ) → ℝ := fun β =>
      (n : ℝ)⁻¹ *
        ((Xstackᵀ *ᵥ (Ystack - Xstack *ᵥ β)) ⬝ᵥ (W *ᵥ (Xstackᵀ *ᵥ (Ystack - Xstack *ᵥ β))))
    (Xstackᵀ * Xstack = ∑ i : Fin n, (Xbar i)ᵀ * Xbar i ∧
      Xstackᵀ *ᵥ Ystack = ∑ i : Fin n, (Xbar i)ᵀ *ᵥ Y i) ∧
    (gmmLinMat Xstack Xstack Ystack W =
        (∑ i : Fin n, (Xbar i)ᵀ * Xbar i)⁻¹ *ᵥ (∑ i : Fin n, (Xbar i)ᵀ *ᵥ Y i) ∧
      gmmLinMat Xstack Xstack Ystack W = β_ols) ∧
    (Xstackᵀ *ᵥ (Ystack - Xstack *ᵥ β_ols) = 0 ∧
      J β_ols = 0 ∧
      (∀ β : Fin kbar → ℝ, 0 ≤ J β) ∧
      (1 ≤ n → ∀ β : Fin kbar → ℝ, J β = 0 ↔ β = β_ols)) := by
  intro Xstack Ystack β_ols J
  have hgram_eq : Xstackᵀ * Xstack = ∑ i : Fin n, (Xbar i)ᵀ * Xbar i := by
    ext a b
    simp only [Xstack, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.sum_apply]
    rw [← Equiv.sum_comp finProdFinEquiv]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
  have hcross_eq : Xstackᵀ *ᵥ Ystack = ∑ i : Fin n, (Xbar i)ᵀ *ᵥ Y i := by
    ext a
    simp only [Xstack, Ystack, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.of_apply, Finset.sum_apply]
    rw [← Equiv.sum_comp finProdFinEquiv]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
  have hdet_stack : IsUnit (Xstackᵀ * Xstack).det := by rwa [hgram_eq]
  have hW_det : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hW.isUnit
  have hgmm_ols : gmmLinMat Xstack Xstack Ystack W = β_ols :=
    (theorem_13_2.2 Xstack Xstack Ystack W hW_det hdet_stack).2
  have hols_sum : β_ols =
      (∑ i : Fin n, (Xbar i)ᵀ * Xbar i)⁻¹ *ᵥ (∑ i : Fin n, (Xbar i)ᵀ *ᵥ Y i) := by
    dsimp [β_ols, Ch03.olsCoef]
    rw [hgram_eq, hcross_eq]
  have hmom_ols : Xstackᵀ *ᵥ (Ystack - Xstack *ᵥ β_ols) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    dsimp [β_ols, Ch03.olsCoef]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet_stack, Matrix.one_mulVec, sub_self]
  have hJ_ols : J β_ols = 0 := by
    dsimp [J]; rw [hmom_ols, Matrix.mulVec_zero, zero_dotProduct, mul_zero]
  have hJ_nn : ∀ β : Fin kbar → ℝ, 0 ≤ J β := fun β => by
    dsimp [J]
    have hnn1 : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
    have hnn2 : 0 ≤ (Xstackᵀ *ᵥ (Ystack - Xstack *ᵥ β)) ⬝ᵥ
        (W *ᵥ (Xstackᵀ *ᵥ (Ystack - Xstack *ᵥ β))) := by
      have h0 := hW.posSemidef.dotProduct_mulVec_nonneg (Xstackᵀ *ᵥ (Ystack - Xstack *ᵥ β))
      rwa [star_trivial] at h0
    exact mul_nonneg hnn1 hnn2
  refine ⟨⟨hgram_eq, hcross_eq⟩, ⟨hgmm_ols.trans hols_sum, hgmm_ols⟩,
    ⟨hmom_ols, hJ_ols, hJ_nn, fun hn β => ?_⟩⟩
  constructor
  · intro hJ0
    have hn_inv_pos : 0 < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hn)
    dsimp [J] at hJ0
    have hq0 : (Xstackᵀ *ᵥ (Ystack - Xstack *ᵥ β)) ⬝ᵥ
        (W *ᵥ (Xstackᵀ *ᵥ (Ystack - Xstack *ᵥ β))) = 0 :=
      (mul_eq_zero.mp hJ0).resolve_left hn_inv_pos.ne'
    have hmom_β : Xstackᵀ *ᵥ (Ystack - Xstack *ᵥ β) = 0 := by
      by_contra hne
      have hp := hW.dotProduct_mulVec_pos hne
      rw [star_trivial] at hp
      linarith
    have hsub : (Xstackᵀ * Xstack) *ᵥ (β - β_ols) = 0 := by
      have h1 : Xstackᵀ *ᵥ (Ystack - Xstack *ᵥ β) -
          Xstackᵀ *ᵥ (Ystack - Xstack *ᵥ β_ols) = 0 := by rw [hmom_β, hmom_ols, sub_self]
      rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec] at h1
      have h2 : (Xstackᵀ * Xstack) *ᵥ β_ols - (Xstackᵀ * Xstack) *ᵥ β = 0 := by
        ext a; have ha := congrFun h1 a; simp only [Pi.sub_apply, Pi.zero_apply] at ha ⊢; linarith
      rw [Matrix.mulVec_sub]
      ext a; have ha := congrFun h2 a; simp only [Pi.sub_apply, Pi.zero_apply] at ha ⊢; linarith
    have hdiff0 : β - β_ols = 0 := by
      calc β - β_ols
          = ((Xstackᵀ * Xstack)⁻¹ * (Xstackᵀ * Xstack)) *ᵥ (β - β_ols) := by
              rw [Matrix.nonsing_inv_mul _ hdet_stack, Matrix.one_mulVec]
        _ = (Xstackᵀ * Xstack)⁻¹ *ᵥ ((Xstackᵀ * Xstack) *ᵥ (β - β_ols)) :=
              (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hsub, Matrix.mulVec_zero]
    exact sub_eq_zero.mp hdiff0
  · intro h_eq
    rw [h_eq, hJ_ols]

end Hansen_METRICS.Ch13
