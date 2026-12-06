import Hansen_METRICS.Ch13.LinearAndConstrainedGMM
import Hansen_PSE.Common.UniformLLN
import Hansen_PSE.Ch08.CLTAndContinuousMapping
import StatLean.AsymptoticStatistics.Consistency.UniformConsistency
import StatLean.HypothesisTesting.ForMathlib.NoncentralChiSquared
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
ECON Chapter 13, Part 2: GMM Distance Tests, Hansen J Overidentification Tests, Subset/Endogeneity C Tests, and Nonlinear GMM.

Formalizes Sections 13.19-13.25:
* `theorem_13_12` (`Theorem 13.12`)
* `theorem_13_13` (`Theorem 13.13`)
* `theorem_13_14` (`Theorem 13.14`)
* `theorem_13_15` (`Theorem 13.15`)
* `theorem_13_16` (`Theorem 13.16`)
* `theorem_13_17` (`Theorem 13.17`)
* `proposition_13_1` (`Proposition 13.1`)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal NNReal Topology RealInnerProductSpace Matrix.Norms.Frobenius MatrixOrder

namespace Hansen_METRICS.Ch13

open Hansen_PSE.Common

/-! ### Shared Overidentification, Subset C, and Nonlinear GMM Definitions -/

/-- ECON Definition (13.19 GMM distance statistic).
GMM distance (LR-like) test statistic `D_n = J̃_n(β̂_cgmm) - Ĵ_n(β̂_gmm)` comparing restricted
and unrestricted efficient GMM criteria. -/
def gmmDistanceStatistic {Ω : Type*} {k ℓ : ℕ}
    (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ))
    (Ωhat Ωtilde : ℕ → Ω → Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (β_cgmm : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (n : ℕ) (ω : Ω) : ℝ :=
  gmmCriterion Y X Z (fun m ω' => (Ωtilde m ω')⁻¹) (β_cgmm n ω) n ω -
    gmmCriterion Y X Z (fun m ω' => (Ωhat m ω')⁻¹)
      (gmmEstimator Y X Z (fun m ω' => (Ωhat m ω')⁻¹) n ω) n ω

/-- ECON Definition (13.21 GMM overidentification statistic).
Hansen `J` overidentification test statistic `J_n = J_n(β̂_gmm)` evaluated with criterion
covariance estimator `Ωhat` at efficient GMM estimator `gmmEstimator Y X Z Ωtilde⁻¹`
(covering both two-step `Ωtilde ≠ Ωhat` and common `Ωtilde = Ωhat`). -/
def gmmJStatistic {Ω : Type*} {k ℓ : ℕ}
    (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ))
    (Ωhat Ωtilde : ℕ → Ω → Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  gmmCriterion Y X Z (fun m ω' => (Ωhat m ω')⁻¹)
    (gmmEstimator Y X Z (fun m ω' => (Ωtilde m ω')⁻¹) n ω) n ω

/-- ECON Definition (13.22 GMM subset overidentification statistic).
Subset overidentification `C` statistic `C_n = Ĵ_n - J̃_n` comparing full-instrument `Z` and
subset-instrument `Z_a` efficient GMM criteria. -/
def gmmSubsetCStatistic {Ω : Type*} {k ℓ ℓ_a : ℕ}
    (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ))
    (Z_a : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ_a))
    (Ωhat_full Ωtilde_full : ℕ → Ω → Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (Ωhat_sub Ωtilde_sub : ℕ → Ω → Matrix (Fin ℓ_a) (Fin ℓ_a) ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  gmmJStatistic Y X Z Ωhat_full Ωtilde_full n ω -
    gmmJStatistic Y X Z_a Ωhat_sub Ωtilde_sub n ω

/-- ECON Definition (13.22 GMM subset overidentification statistic).
Block vector concatenation `stackEuclid u v : EuclideanSpace ℝ (Fin (d₁ + d₂))` via `Fin.append`. -/
def stackEuclid {d₁ d₂ : ℕ}
    (u : EuclideanSpace ℝ (Fin d₁)) (v : EuclideanSpace ℝ (Fin d₂)) :
    EuclideanSpace ℝ (Fin (d₁ + d₂)) :=
  WithLp.toLp 2 (Fin.append u.ofLp v.ofLp)

/-- ECON Definition (13.22 GMM subset overidentification statistic).
Leading-block `(ℓ_a + ℓ_b) × ℓ_a` selector matrix `R` satisfying `Rᵀ *ᵥ (stackEuclid z_a z_b) = z_a`. -/
def subInstSelector (ℓ_a ℓ_b : ℕ) : Matrix (Fin (ℓ_a + ℓ_b)) (Fin ℓ_a) ℝ :=
  Matrix.of fun p a => if p = Fin.castAdd ℓ_b a then 1 else 0

/-- ECON Definition (13.25 nonlinear GMM estimator and efficient weight matrix).
Nonlinear sample moment average `ḡ_n(β) = n⁻¹ ∑_{i < n} g(W_i, β)`. -/
def nlGmmSampleMoment {Ω α : Type*} {k ℓ : ℕ}
    (g : α → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin ℓ))
    (W_obs : ℕ → Ω → α) (β : EuclideanSpace ℝ (Fin k)) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin ℓ) :=
  (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, g (W_obs i ω) β

/-- ECON Definition (13.25 nonlinear GMM estimator and efficient weight matrix).
Normalized nonlinear GMM sample criterion `S_n(β) = n⁻¹ J_n(β) = ḡ_n(β)' Ŵ_n ḡ_n(β)`. -/
def nlGmmCriterion {Ω α : Type*} {k ℓ : ℕ}
    (g : α → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin ℓ))
    (W_obs : ℕ → Ω → α) (What : ℕ → Ω → Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (β : EuclideanSpace ℝ (Fin k)) (n : ℕ) (ω : Ω) : ℝ :=
  (nlGmmSampleMoment g W_obs β n ω).ofLp ⬝ᵥ
    (What n ω *ᵥ (nlGmmSampleMoment g W_obs β n ω).ofLp)

/-! ### Internal Idempotent Rank, Coisometry Chi-Square, and Whitened Projection Bridges -/

private lemma mulVec_dotProduct_transpose_p2 {d₁ d₂ : ℕ}
    (A : Matrix (Fin d₁) (Fin d₂) ℝ) (u : Fin d₂ → ℝ) (v : Fin d₁ → ℝ) :
    (A *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (Aᵀ *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma dotProduct_mulVec_symm_p2 {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsSymm) (u v : Fin d → ℝ) :
    u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
  rw [dotProduct_comm, mulVec_dotProduct_transpose_p2, hA.eq]

private lemma isSymm_of_posDef_p2 {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    A.IsSymm := by
  rw [Matrix.IsSymm, ← conjTranspose_eq_transpose_of_trivial]
  exact hA.isHermitian

private lemma posDef_quad_p2 {d₁ d₂ : ℕ} {W : Matrix (Fin d₁) (Fin d₁) ℝ}
    {A : Matrix (Fin d₁) (Fin d₂) ℝ} (hW : W.PosDef) (hA : Function.Injective A.mulVec) :
    (Aᵀ * W * A).PosDef := by
  have h := hW.conjTranspose_mul_mul_same hA
  rwa [conjTranspose_eq_transpose_of_trivial] at h

private lemma continuous_matMul_p2 {a b c : ℕ} :
    Continuous (fun p : Matrix (Fin a) (Fin b) ℝ × Matrix (Fin b) (Fin c) ℝ => p.1 * p.2) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [Matrix.mul_apply]
  refine continuous_finsetSum Finset.univ fun m _ => ?_
  fun_prop

private lemma tendstoInMeasure_matMul_p2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a b c : ℕ} {A : ℕ → Ω → Matrix (Fin a) (Fin b) ℝ} {B : ℕ → Ω → Matrix (Fin b) (Fin c) ℝ}
    {A₀ : Matrix (Fin a) (Fin b) ℝ} {B₀ : Matrix (Fin b) (Fin c) ℝ}
    (hA : TendstoInMeasure P A atTop (fun _ => A₀))
    (hB : TendstoInMeasure P B atTop (fun _ => B₀)) :
    TendstoInMeasure P (fun n ω => A n ω * B n ω) atTop (fun _ => A₀ * B₀) := by
  have hm := tendstoInMeasure_comp_continuousAt_const
    (h := fun p : Matrix (Fin a) (Fin b) ℝ × Matrix (Fin b) (Fin c) ℝ => p.1 * p.2)
    continuous_matMul_p2.continuousAt (tendstoInMeasure_prodMk_const hA hB)
  exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)

private lemma tendstoInMeasure_const_mat_p2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a b : ℕ} (M₀ : Matrix (Fin a) (Fin b) ℝ) :
    TendstoInMeasure P (fun (_ : ℕ) (_ : Ω) => M₀) atTop (fun _ => M₀) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  simp [hε.not_ge]

private lemma aemeasurable_mat_entry_p2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m k : ℕ} {M : Ω → Matrix (Fin m) (Fin k) ℝ} (hM : AEMeasurable M P)
    (a : Fin m) (b : Fin k) :
    AEMeasurable (fun ω => M ω a b) P :=
  (measurable_pi_apply (X := fun _ : Fin k => ℝ) b).comp_aemeasurable
    ((measurable_pi_apply (X := fun _ : Fin m => Fin k → ℝ) a).comp_aemeasurable hM)

private lemma aemeasurable_mat_mul_p2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d₁ d₂ d₃ : ℕ} {A : Ω → Matrix (Fin d₁) (Fin d₂) ℝ} {B : Ω → Matrix (Fin d₂) (Fin d₃) ℝ}
    (hA : AEMeasurable A P) (hB : AEMeasurable B P) :
    AEMeasurable (fun ω => A ω * B ω) P := by
  refine AEMeasurable.of_eval fun i => AEMeasurable.of_eval fun j => ?_
  simp only [Matrix.mul_apply]
  exact Finset.aemeasurable_fun_sum Finset.univ fun c _ =>
    (aemeasurable_mat_entry_p2 hA i c).mul (aemeasurable_mat_entry_p2 hB c j)

private lemma aemeasurable_mat_inv_p2 {Ω : Type*} [MeasurableSpace Ω]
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
      (AEMeasurable.of_eval fun p => aemeasurable_mat_entry_p2 hM p.1 p.2)
  refine AEMeasurable.of_eval fun a => AEMeasurable.of_eval fun b => ?_
  have hinv_meas : Measurable (fun v : EuclideanSpace ℝ (Fin d × Fin d) => (vecToMat v)⁻¹ a b) := by
    have heq : (fun v : EuclideanSpace ℝ (Fin d × Fin d) => (vecToMat v)⁻¹ a b) =
        fun v => ((vecToMat v).det)⁻¹ * (vecToMat v).adjugate a b := by
      ext v; simp [Matrix.inv_def, Ring.inverse_eq_inv]
    rw [heq]
    exact hvm_cont.matrix_det.measurable.inv.mul
      (((continuous_apply b).comp ((continuous_apply a).comp hvm_cont.matrix_adjugate)).measurable)
  have hcomp : (fun ω => (M ω)⁻¹ a b) = (fun v => (vecToMat v)⁻¹ a b) ∘ M_vec := by
    ext ω; dsimp only [Function.comp_apply]
    have h1 : vecToMat (M_vec ω) = M ω := by ext r s; rfl
    rw [h1]
  rw [hcomp]
  exact hinv_meas.comp_aemeasurable hM_vec

private lemma quadForm_abs_le_frobenius_p2 {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    |u.ofLp ⬝ᵥ (A *ᵥ u.ofLp)| ≤ ‖A‖ * ‖u‖ ^ 2 := by
  have hu_sq : ∑ b : Fin d, |u b| ^ 2 = ‖u‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp only [Real.norm_eq_abs]
  have hrow_le : ∀ a : Fin d,
      ∑ b : Fin d, |A a b| * |u b| ≤ Real.sqrt (∑ b : Fin d, |A a b| ^ 2) * ‖u‖ := by
    intro a
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) Finset.univ
      (fun b => |A a b|) (fun b => |u b|)
    rw [hu_sq] at h1
    have hnn1 : 0 ≤ ∑ b : Fin d, |A a b| * |u b| :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have hs := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq hnn1, Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.sqrt_sq (norm_nonneg u)] at hs
  have hcs_outer := Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) Finset.univ
    (fun a : Fin d => |u a|) (fun a : Fin d => Real.sqrt (∑ b : Fin d, |A a b| ^ 2))
  have hA_sq : ∑ a : Fin d, (Real.sqrt (∑ b : Fin d, |A a b| ^ 2)) ^ 2 = ‖A‖ ^ 2 := by
    have h1 : ∑ a : Fin d, (Real.sqrt (∑ b : Fin d, |A a b| ^ 2)) ^ 2 =
        ∑ a : Fin d, ∑ b : Fin d, ‖A a b‖ ^ 2 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      simp only [Real.norm_eq_abs]
    rw [h1, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    simp_rw [Real.rpow_two]
    exact (Real.sq_sqrt
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
  rw [hu_sq, hA_sq] at hcs_outer
  have houter_le : (∑ a : Fin d, |u a| * Real.sqrt (∑ b : Fin d, |A a b| ^ 2)) ≤ ‖u‖ * ‖A‖ := by
    have hnn : 0 ≤ ∑ a : Fin d, |u a| * Real.sqrt (∑ b : Fin d, |A a b| ^ 2) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
    have hs := Real.sqrt_le_sqrt hcs_outer
    rwa [Real.sqrt_sq hnn, ← mul_pow,
      Real.sqrt_sq (mul_nonneg (norm_nonneg u) (norm_nonneg A))] at hs
  calc |u.ofLp ⬝ᵥ (A *ᵥ u.ofLp)|
      ≤ ∑ a : Fin d, |u a * (A *ᵥ u.ofLp) a| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : Fin d, |u a| * |(A *ᵥ u.ofLp) a| :=
        Finset.sum_congr rfl fun _ _ => abs_mul _ _
    _ ≤ ∑ a : Fin d, |u a| * (∑ b : Fin d, |A a b| * |u b|) := by
        refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        calc |∑ b : Fin d, A a b * u b|
            ≤ ∑ b : Fin d, |A a b * u b| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ b : Fin d, |A a b| * |u b| := Finset.sum_congr rfl fun _ _ => abs_mul _ _
    _ ≤ ∑ a : Fin d, |u a| * (Real.sqrt (∑ b : Fin d, |A a b| ^ 2) * ‖u‖) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hrow_le a) (abs_nonneg _)
    _ = (∑ a : Fin d, |u a| * Real.sqrt (∑ b : Fin d, |A a b| ^ 2)) * ‖u‖ := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ (‖u‖ * ‖A‖) * ‖u‖ := mul_le_mul_of_nonneg_right houter_le (norm_nonneg u)
    _ = ‖A‖ * ‖u‖ ^ 2 := by ring

private lemma frobenius_mulVec_norm_le {d₁ d₂ : ℕ}
    (A : Matrix (Fin d₁) (Fin d₂) ℝ) (v : EuclideanSpace ℝ (Fin d₂)) :
    ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ≤ ‖A‖ * ‖v‖ := by
  have hv_sq : ∑ b : Fin d₂, |v b| ^ 2 = ‖v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp only [Real.norm_eq_abs]
  have hA_sq : ∑ a : Fin d₁, ∑ b : Fin d₂, |A a b| ^ 2 = ‖A‖ ^ 2 := by
    have h1 : (∑ a : Fin d₁, ∑ b : Fin d₂, |A a b| ^ 2) =
        ∑ a : Fin d₁, ∑ b : Fin d₂, ‖A a b‖ ^ 2 := by simp only [Real.norm_eq_abs]
    rw [h1, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    simp_rw [Real.rpow_two]
    exact (Real.sq_sqrt
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
  have hsq : ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ^ 2 ≤ (‖A‖ * ‖v‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
    calc ∑ a : Fin d₁, |∑ b : Fin d₂, A a b * v b| ^ 2
        ≤ ∑ a : Fin d₁, (∑ b : Fin d₂, |A a b| * |v b|) ^ 2 := by
          refine Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (abs_nonneg _) ?_ 2
          calc |∑ b : Fin d₂, A a b * v b|
              ≤ ∑ b : Fin d₂, |A a b * v b| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ b : Fin d₂, |A a b| * |v b| := Finset.sum_congr rfl fun _ _ => abs_mul _ _
      _ ≤ ∑ a : Fin d₁, (∑ b : Fin d₂, |A a b| ^ 2) * (∑ b : Fin d₂, |v b| ^ 2) :=
          Finset.sum_le_sum fun _ _ => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ = (∑ a : Fin d₁, ∑ b : Fin d₂, |A a b| ^ 2) * (∑ b : Fin d₂, |v b| ^ 2) :=
          (Finset.sum_mul _ _ _).symm
      _ = (‖A‖ * ‖v‖) ^ 2 := by rw [hA_sq, hv_sq, mul_pow]
  have hs := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (mul_nonneg (norm_nonneg A) (norm_nonneg v))] at hs

private lemma memLp_euclideanSpace_of_coord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {p : ℝ≥0∞} {f : Ω → EuclideanSpace ℝ (Fin d)}
    (hc : ∀ a : Fin d, MemLp (fun ω => f ω a) p P) :
    MemLp f p P := by
  have hsum : MemLp (fun ω => ∑ a : Fin d, (f ω a) • EuclideanSpace.single a (1 : ℝ)) p P :=
    memLp_finsetSum Finset.univ fun a _ =>
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single a (1 : ℝ))).comp_memLp'
        (hc a)
  exact hsum.ae_eq (ae_of_all P fun ω => by ext b; simp [Pi.single_apply])

/-- Rank additivity for mutually orthogonal idempotent matrices: if `A * A = A`, `B * B = B`,
`A * B = 0`, and `B * A = 0`, then `(A + B).rank = A.rank + B.rank`. -/
private lemma idempotent_add_rank {ℓ : ℕ} {A B : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hA : A * A = A) (hB : B * B = B) (hAB : A * B = 0) (hBA : B * A = 0) :
    (A + B).rank = A.rank + B.rank := by
  let S_A := LinearMap.range A.mulVecLin
  let S_B := LinearMap.range B.mulVecLin
  let S_AB := LinearMap.range (A + B).mulVecLin
  have hsup : S_A ⊔ S_B = S_AB := by
    apply le_antisymm
    · rw [sup_le_iff]
      constructor
      · rintro _ ⟨u, rfl⟩
        refine ⟨A *ᵥ u, ?_⟩
        change (A + B) *ᵥ (A *ᵥ u) = A *ᵥ u
        rw [Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hA, hBA,
          Matrix.zero_mulVec, add_zero]
      · rintro _ ⟨u, rfl⟩
        refine ⟨B *ᵥ u, ?_⟩
        change (A + B) *ᵥ (B *ᵥ u) = B *ᵥ u
        rw [Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hAB, hB,
          Matrix.zero_mulVec, zero_add]
    · rintro _ ⟨u, rfl⟩
      change (A + B) *ᵥ u ∈ S_A ⊔ S_B
      rw [Matrix.add_mulVec]
      exact Submodule.add_mem_sup ⟨u, rfl⟩ ⟨u, rfl⟩
  have hinf : S_A ⊓ S_B = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro y ⟨⟨u, rfl⟩, ⟨w, hw⟩⟩
    change A *ᵥ u = 0
    change B *ᵥ w = A *ᵥ u at hw
    calc A *ᵥ u
        = (A * A) *ᵥ u := by rw [hA]
      _ = A *ᵥ (A *ᵥ u) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = A *ᵥ (B *ᵥ w) := by rw [← hw]
      _ = (A * B) *ᵥ w := Matrix.mulVec_mulVec _ _ _
      _ = 0 := by rw [hAB, Matrix.zero_mulVec]
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq S_A S_B
  rw [hsup, hinf, finrank_bot, add_zero] at hdim
  exact hdim

/-- Projection matrix `P_H = H * (Hᵀ * H)⁻¹ * Hᵀ` for injective `H : Matrix (Fin ℓ) (Fin k) ℝ`
is symmetric, idempotent, and has rank `k`, while `1 - P_H` is symmetric, idempotent, and has
rank `ℓ - k`. -/
private lemma proj_matrix_props {ℓ k : ℕ} {H : Matrix (Fin ℓ) (Fin k) ℝ}
    (hH_inj : Function.Injective H.mulVec) :
    let P_H := H * (Hᵀ * H)⁻¹ * Hᵀ
    let M_H := (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) - P_H
    P_H.IsSymm ∧ P_H * P_H = P_H ∧ P_H.rank = k ∧
      M_H.IsSymm ∧ M_H * M_H = M_H ∧ M_H.rank = ℓ - k := by
  intro P_H M_H
  have hG_pd : (Hᵀ * H).PosDef := by
    have hp := posDef_quad_p2 Matrix.PosDef.one hH_inj
    rwa [Matrix.mul_one] at hp
  have hG_det : IsUnit (Hᵀ * H).det := (Matrix.isUnit_iff_isUnit_det _).mp hG_pd.isUnit
  have hGinv_symm : ((Hᵀ * H)⁻¹).IsSymm := isSymm_of_posDef_p2 hG_pd.inv
  have hP_symm : P_H.IsSymm := by
    rw [Matrix.IsSymm]; dsimp only [P_H]
    rw [Matrix.transpose_mul (H * (Hᵀ * H)⁻¹) Hᵀ, Matrix.transpose_mul H (Hᵀ * H)⁻¹,
      Matrix.transpose_transpose H, hGinv_symm.eq, ← Matrix.mul_assoc]
  have hP_idem : P_H * P_H = P_H := by
    dsimp only [P_H]
    calc (H * (Hᵀ * H)⁻¹ * Hᵀ) * (H * (Hᵀ * H)⁻¹ * Hᵀ)
        = H * ((Hᵀ * H)⁻¹ * (Hᵀ * H)) * (Hᵀ * H)⁻¹ * Hᵀ := by simp only [Matrix.mul_assoc]
      _ = H * (Hᵀ * H)⁻¹ * Hᵀ := by rw [Matrix.nonsing_inv_mul _ hG_det, Matrix.mul_one]
  have hP_range : LinearMap.range P_H.mulVecLin = LinearMap.range H.mulVecLin := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      refine ⟨((Hᵀ * H)⁻¹ * Hᵀ) *ᵥ v, ?_⟩
      change H *ᵥ (((Hᵀ * H)⁻¹ * Hᵀ) *ᵥ v) = (H * (Hᵀ * H)⁻¹ * Hᵀ) *ᵥ v
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    · rintro _ ⟨u, rfl⟩
      refine ⟨H *ᵥ u, ?_⟩
      change (H * (Hᵀ * H)⁻¹ * Hᵀ) *ᵥ (H *ᵥ u) = H *ᵥ u
      calc (H * (Hᵀ * H)⁻¹ * Hᵀ) *ᵥ (H *ᵥ u)
          = (H * ((Hᵀ * H)⁻¹ * (Hᵀ * H))) *ᵥ u := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = H *ᵥ u := by rw [Matrix.nonsing_inv_mul _ hG_det, Matrix.mul_one]
  have hH_rk : H.rank = k := (Ch07.matrix_rank_eq_iff_injective_mulVec H).mpr hH_inj
  have hP_rk : P_H.rank = k := by
    change Module.finrank ℝ (LinearMap.range P_H.mulVecLin) = k
    rw [hP_range]; exact hH_rk
  have hM_symm : M_H.IsSymm := by
    rw [Matrix.IsSymm]; dsimp only [M_H]
    rw [Matrix.transpose_sub, Matrix.transpose_one, hP_symm.eq]
  have hM_idem : M_H * M_H = M_H := by
    dsimp only [M_H]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hP_idem, sub_self, sub_zero]
  have hPM : P_H * M_H = 0 := by
    dsimp only [M_H]; rw [Matrix.mul_sub, Matrix.mul_one, hP_idem, sub_self]
  have hMP : M_H * P_H = 0 := by
    dsimp only [M_H]; rw [Matrix.sub_mul, Matrix.one_mul, hP_idem, sub_self]
  have hsum1 : P_H + M_H = 1 := by dsimp only [M_H]; abel
  have hrk1 : (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ).rank = ℓ := by
    simp
  have hadd_rk := idempotent_add_rank hP_idem hM_idem hPM hMP
  rw [hsum1, hrk1, hP_rk] at hadd_rk
  have hk_le : k ≤ ℓ := by omega
  exact ⟨hP_symm, hP_idem, hP_rk, hM_symm, hM_idem, by omega⟩

/-- Pushforward of a standard Gaussian under a coisometry onto a finite-dimensional real inner
product space. -/
private lemma stdGaussian_map_of_coisometry_ch13
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [FiniteDimensional ℝ F]
    (φ : E →L[ℝ] F) (ψ : F →L[ℝ] E) (hψ : ∀ y, ‖ψ y‖ = ‖y‖)
    (hφψ : ∀ y, φ (ψ y) = y) (hφ : ∀ x, ‖φ x‖ ≤ ‖x‖) :
    (ProbabilityTheory.stdGaussian E).map φ = ProbabilityTheory.stdGaussian F := by
  apply Measure.ext_of_charFunDual
  ext L
  have hnorm : ‖L.comp φ‖ = ‖L‖ := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
      exact (L.le_opNorm (φ x)).trans (mul_le_mul_of_nonneg_left (hφ x) (norm_nonneg _))
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
      have h := (L.comp φ).le_opNorm (ψ y)
      rwa [ContinuousLinearMap.comp_apply, hφψ y, hψ y] at h
  rw [MeasureTheory.charFunDual_map, ProbabilityTheory.charFunDual_stdGaussian,
    ProbabilityTheory.charFunDual_stdGaussian, hnorm]

/-- Squared length of the orthogonal projection of `stdGaussian` onto a `d`-dimensional subspace
(`0 < d`) has law `chiSquared d`. -/
private lemma stdGaussian_map_normSq_starProjection_ch13 {ℓ d : ℕ} (hd : 0 < d)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin ℓ))) (hV : Module.finrank ℝ V = d) :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin ℓ))).map
        (fun w => ‖V.starProjection w‖ ^ 2) = StatLean.MultipleTesting.chiSquared d := by
  classical
  let b : OrthonormalBasis (Fin d) ℝ V := (stdOrthonormalBasis ℝ V).reindex (finCongr hV)
  let e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := b.repr
  let φ : EuclideanSpace ℝ (Fin ℓ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (e.toLinearIsometry.toContinuousLinearMap).comp V.orthogonalProjectionOnto
  let ψ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin ℓ) :=
    V.subtypeL.comp (e.symm.toLinearIsometry.toContinuousLinearMap)
  have hφapp : ∀ w, φ w = e (V.orthogonalProjectionOnto w) := fun _ => rfl
  have hψapp : ∀ y, ψ y = ((e.symm y : V) : EuclideanSpace ℝ (Fin ℓ)) := fun _ => rfl
  have hnormφ : ∀ w, ‖φ w‖ = ‖V.starProjection w‖ := fun w => by
    rw [hφapp, e.norm_map]; rfl
  have hψnorm : ∀ y, ‖ψ y‖ = ‖y‖ := fun y => by
    rw [hψapp]
    exact (Submodule.norm_coe (e.symm y)).trans (e.symm.norm_map y)
  have hφψ : ∀ y, φ (ψ y) = y := fun y => by
    rw [hφapp, hψapp, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
      LinearIsometryEquiv.apply_symm_apply]
  have hφle : ∀ w, ‖φ w‖ ≤ ‖w‖ := fun w => by
    have hpy := Submodule.norm_sq_eq_add_norm_sq_starProjection w V
    have h1 : ‖V.starProjection w‖ ^ 2 ≤ ‖w‖ ^ 2 := by nlinarith [sq_nonneg ‖Vᗮ.starProjection w‖]
    rw [hnormφ]
    nlinarith [norm_nonneg (V.starProjection w), norm_nonneg w]
  have hmapφ : (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin ℓ))).map φ =
      ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)) :=
    stdGaussian_map_of_coisometry_ch13 φ ψ hψnorm hφψ hφle
  have hfun : (fun w : EuclideanSpace ℝ (Fin ℓ) => ‖V.starProjection w‖ ^ 2) =
      (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2) ∘ φ := by
    funext w; simp only [Function.comp_apply, hnormφ w]
  rw [hfun, ← Measure.map_map (by fun_prop) φ.continuous.measurable, hmapφ,
    ← ProbabilityTheory.multivariateGaussian_zero_one (ι := Fin d),
    StatLean.HypothesisTesting.map_normSq_multivariateGaussian_of_norm_eq d 0 (by simp)]
  exact StatLean.HypothesisTesting.noncentralChiSquared_zero hd

/-- ECON Theorem 13.14.
Any symmetric idempotent `ℓ × ℓ` real matrix `A` of rank `d > 0` pushes the standard normal
measure `multivariateGaussian 0 1` on `EuclideanSpace ℝ (Fin ℓ)` forward under
`w ↦ w.ofLp ⬝ᵥ (A *ᵥ w.ofLp)` to `StatLean.MultipleTesting.chiSquared d`. -/
theorem stdNormal_quadForm_idempotent_eq_chiSquared {ℓ d : ℕ} (hd : 0 < d)
    {A : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hA_symm : A.IsSymm) (hA_idem : A * A = A)
    (hrank : A.rank = d) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin ℓ)) 1).map
        (fun w => w.ofLp ⬝ᵥ (A *ᵥ w.ofLp)) = StatLean.MultipleTesting.chiSquared d := by
  let L_A : EuclideanSpace ℝ (Fin ℓ) →L[ℝ] EuclideanSpace ℝ (Fin ℓ) :=
    ProbabilityTheory.matrixToEuclideanCLMRect A
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin ℓ)) :=
    LinearMap.range (L_A : EuclideanSpace ℝ (Fin ℓ) →ₗ[ℝ] EuclideanSpace ℝ (Fin ℓ))
  -- finrank V = A.rank = d via WithLp.linearEquiv
  let eLp : EuclideanSpace ℝ (Fin ℓ) ≃ₗ[ℝ] (Fin ℓ → ℝ) := WithLp.linearEquiv 2 ℝ (Fin ℓ → ℝ)
  have hrange_eq : V.map (eLp : EuclideanSpace ℝ (Fin ℓ) →ₗ[ℝ] (Fin ℓ → ℝ)) =
      LinearMap.range A.mulVecLin := by
    ext v
    constructor
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      exact ⟨w.ofLp, rfl⟩
    · rintro ⟨u, rfl⟩
      exact ⟨L_A (eLp.symm u), ⟨eLp.symm u, rfl⟩, rfl⟩
  have hdim_V : Module.finrank ℝ V = d := by
    have h1 := LinearEquiv.finrank_map_eq eLp V
    rw [hrange_eq] at h1
    exact h1.symm.trans hrank
  -- V.starProjection w = L_A w
  have hproj : ∀ w : EuclideanSpace ℝ (Fin ℓ), V.starProjection w = L_A w := fun w => by
    refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (show L_A w ∈ V from ⟨w, rfl⟩) ?_ :
      V.starProjection w = L_A w)
    rintro _ ⟨u, rfl⟩
    rw [PiLp.inner_apply]
    simp only [L_A, ProbabilityTheory.ofLp_matrixToEuclideanCLMRect, PiLp.sub_apply,
      RCLike.inner_apply, conj_trivial]
    change (A *ᵥ u.ofLp) ⬝ᵥ (w.ofLp - A *ᵥ w.ofLp) = 0
    rw [mulVec_dotProduct_transpose_p2, hA_symm.eq, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      hA_idem, sub_self, dotProduct_zero]
  have hqf_eq : (fun w : EuclideanSpace ℝ (Fin ℓ) => w.ofLp ⬝ᵥ (A *ᵥ w.ofLp)) =
      fun w => ‖V.starProjection w‖ ^ 2 := by
    funext w
    rw [hproj w, PiLp.norm_sq_eq_of_L2]
    simp only [L_A, ProbabilityTheory.ofLp_matrixToEuclideanCLMRect, Real.norm_eq_abs, sq_abs]
    have h1 : w.ofLp ⬝ᵥ (A *ᵥ w.ofLp) = (A *ᵥ w.ofLp) ⬝ᵥ (A *ᵥ w.ofLp) := by
      calc w.ofLp ⬝ᵥ (A *ᵥ w.ofLp)
          = w.ofLp ⬝ᵥ ((A * A) *ᵥ w.ofLp) := by rw [hA_idem]
        _ = (A *ᵥ (A *ᵥ w.ofLp)) ⬝ᵥ w.ofLp := by
              rw [← Matrix.mulVec_mulVec, dotProduct_comm]
        _ = (A *ᵥ w.ofLp) ⬝ᵥ (A *ᵥ w.ofLp) := by
              rw [mulVec_dotProduct_transpose_p2, hA_symm.eq]
    rw [h1]
    simp [dotProduct, sq]
  rw [ProbabilityTheory.multivariateGaussian_zero_one, hqf_eq]
  exact stdGaussian_map_normSq_starProjection_ch13 hd V hdim_V

/-- Asymptotic quadratic-form expansion of any efficient GMM criterion: under
`Ch12.Assumption12_2 P Y X Z β`, `Ωtilde →p Ω`, and `Ωhat →p Ω`,
`gmmJStatistic Y X Z Ωhat Ωtilde n ω - S_n ω ⬝ᵥ ((Ω⁻¹ - Ω⁻¹ Q (Qᵀ Ω⁻¹ Q)⁻¹ Qᵀ Ω⁻¹) *ᵥ S_n ω) →p 0`,
where `S_n ω = (√n)⁻¹ • ∑_{i < n} e_i(ω) • Z_i(ω)`. -/
private lemma eff_gmm_criterion_quadForm_approx
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k ℓ : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)} {β : EuclideanSpace ℝ (Fin k)}
    (h : Ch12.Assumption12_2 P Y X Z β)
    {Ωhat Ωtilde : ℕ → Ω → Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hΩhat_inm : TendstoInMeasure P Ωhat atTop
      (fun _ => Ch12.scoreCov2SLS P (Y 0) (X 0) (Z 0) β))
    (hΩtilde_inm : TendstoInMeasure P Ωtilde atTop
      (fun _ => Ch12.scoreCov2SLS P (Y 0) (X 0) (Z 0) β)) :
    let Q := Ch12.popCrossMat P (Z 0) (X 0)
    let Ω_mat := Ch12.scoreCov2SLS P (Y 0) (X 0) (Z 0) β
    let B₀ := Ω_mat⁻¹ - Ω_mat⁻¹ * Q * (Qᵀ * Ω_mat⁻¹ * Q)⁻¹ * Qᵀ * Ω_mat⁻¹
    let S : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ) :=
      fun n ω => (Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, Ch12.structError Y X β i ω • Z i ω
    TendstoInMeasure P
      (fun (n : ℕ) ω => gmmJStatistic Y X Z Ωhat Ωtilde n ω - (S n ω).ofLp ⬝ᵥ (B₀ *ᵥ (S n ω).ofLp))
      atTop (fun _ => 0) := by
  intro Q Ω_mat B₀ S
  have hQ_inj : Function.Injective Q.mulVec :=
    (Ch07.matrix_rank_eq_iff_injective_mulVec Q).mp h.rank_QZX
  have hK_pd : (Qᵀ * Ω_mat⁻¹ * Q).PosDef := posDef_quad_p2 h.posDef_Ω.inv hQ_inj
  have hΩ_symm : Ω_mat.IsSymm := isSymm_of_posDef_p2 h.posDef_Ω
  have hΩinv_symm : (Ω_mat⁻¹).IsSymm := isSymm_of_posDef_p2 h.posDef_Ω.inv
  have hKinv_symm : ((Qᵀ * Ω_mat⁻¹ * Q)⁻¹).IsSymm := isSymm_of_posDef_p2 hK_pd.inv
  have hK_det : IsUnit (Qᵀ * Ω_mat⁻¹ * Q).det := (Matrix.isUnit_iff_isUnit_det _).mp hK_pd.isUnit
  obtain ⟨_, _, hQXZ_inm, hQZX_inm, _, _, _, _, _⟩ := Ch12.theorem_12_1 h.toAssumption12_1
  have hQXZ_eq : Ch12.popCrossMat P (X 0) (Z 0) = Qᵀ := by
    ext a c
    simp only [Ch12.popCrossMat, Q, Matrix.transpose_apply, Matrix.of_apply]
    exact integral_congr_ae (ae_of_all P fun _ => mul_comm _ _)
  rw [hQXZ_eq] at hQXZ_inm
  have hWinv_hat : TendstoInMeasure P (fun n ω => (Ωhat n ω)⁻¹) atTop (fun _ => Ω_mat⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
      (Ch07.continuousAt_inv_of_posDef h.posDef_Ω) hΩhat_inm
  have hWinv_til : TendstoInMeasure P (fun n ω => (Ωtilde n ω)⁻¹) atTop (fun _ => Ω_mat⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
      (Ch07.continuousAt_inv_of_posDef h.posDef_Ω) hΩtilde_inm
  let Mtil : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ :=
    fun n ω => Ch12.sampleCrossMat X Z n ω * (Ωtilde n ω)⁻¹ * Ch12.sampleCrossMat Z X n ω
  have hMtil_inm : TendstoInMeasure P Mtil atTop (fun _ => Qᵀ * Ω_mat⁻¹ * Q) :=
    tendstoInMeasure_matMul_p2 (tendstoInMeasure_matMul_p2 hQXZ_inm hWinv_til) hQZX_inm
  have hMtil_inv_inm : TendstoInMeasure P (fun n ω => (Mtil n ω)⁻¹) atTop
      (fun _ => (Qᵀ * Ω_mat⁻¹ * Q)⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
      (Ch07.continuousAt_inv_of_posDef hK_pd) hMtil_inm
  let Lhat : ℕ → Ω → Matrix (Fin ℓ) (Fin ℓ) ℝ := fun n ω =>
    1 - Ch12.sampleCrossMat Z X n ω * (Mtil n ω)⁻¹ * Ch12.sampleCrossMat X Z n ω * (Ωtilde n ω)⁻¹
  set L₀ : Matrix (Fin ℓ) (Fin ℓ) ℝ := 1 - Q * (Qᵀ * Ω_mat⁻¹ * Q)⁻¹ * Qᵀ * Ω_mat⁻¹
  have hLhat_inm : TendstoInMeasure P Lhat atTop (fun _ => L₀) := by
    have hprod := tendstoInMeasure_matMul_p2
      (tendstoInMeasure_matMul_p2
        (tendstoInMeasure_matMul_p2 hQZX_inm hMtil_inv_inm) hQXZ_inm) hWinv_til
    let sub1 : Matrix (Fin ℓ) (Fin ℓ) ℝ → Matrix (Fin ℓ) (Fin ℓ) ℝ := fun A => 1 - A
    have hs_cont : Continuous sub1 :=
      continuous_pi fun a => continuous_pi fun b =>
        continuous_const.sub ((continuous_apply b).comp (continuous_apply a))
    exact (tendstoInMeasure_comp_continuousAt_const (h := sub1) hs_cont.continuousAt hprod).congr
      (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
  have hLhatT_inm : TendstoInMeasure P (fun n ω => (Lhat n ω)ᵀ) atTop (fun _ => L₀ᵀ) := by
    rw [Ch07.tendstoInMeasure_matrix_iff_entry]
    intro a b
    exact (Ch07.tendstoInMeasure_matrix_iff_entry.mp hLhat_inm) b a
  let Bhat : ℕ → Ω → Matrix (Fin ℓ) (Fin ℓ) ℝ :=
    fun n ω => (Lhat n ω)ᵀ * (Ωhat n ω)⁻¹ * Lhat n ω
  have hB₀_eq : L₀ᵀ * Ω_mat⁻¹ * L₀ = B₀ := by
    set P_proj := Ω_mat⁻¹ * Q * (Qᵀ * Ω_mat⁻¹ * Q)⁻¹ * Qᵀ * Ω_mat⁻¹
    have hL₀T : L₀ᵀ = 1 - Ω_mat⁻¹ * Q * (Qᵀ * Ω_mat⁻¹ * Q)⁻¹ * Qᵀ := by
      dsimp only [L₀]
      rw [Matrix.transpose_sub, Matrix.transpose_one,
        Matrix.transpose_mul (Q * (Qᵀ * Ω_mat⁻¹ * Q)⁻¹ * Qᵀ) Ω_mat⁻¹,
        Matrix.transpose_mul (Q * (Qᵀ * Ω_mat⁻¹ * Q)⁻¹) Qᵀ,
        Matrix.transpose_mul Q (Qᵀ * Ω_mat⁻¹ * Q)⁻¹,
        Matrix.transpose_transpose Q, hΩinv_symm.eq, hKinv_symm.eq]
      simp only [Matrix.mul_assoc]
    have h1 : L₀ᵀ * Ω_mat⁻¹ = Ω_mat⁻¹ - P_proj := by
      rw [hL₀T, Matrix.sub_mul, Matrix.one_mul]
    have h2 : Ω_mat⁻¹ * L₀ = Ω_mat⁻¹ - P_proj := by
      dsimp only [L₀, P_proj]
      rw [Matrix.mul_sub, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    have h3 : P_proj * L₀ = 0 := by
      dsimp only [L₀]
      rw [Matrix.mul_sub, Matrix.mul_one]
      have hfour : P_proj * (Q * (Qᵀ * Ω_mat⁻¹ * Q)⁻¹ * Qᵀ * Ω_mat⁻¹) = P_proj := by
        dsimp only [P_proj]
        calc (Ω_mat⁻¹ * Q * (Qᵀ * Ω_mat⁻¹ * Q)⁻¹ * Qᵀ * Ω_mat⁻¹) *
                (Q * (Qᵀ * Ω_mat⁻¹ * Q)⁻¹ * Qᵀ * Ω_mat⁻¹)
            = Ω_mat⁻¹ * Q * ((Qᵀ * Ω_mat⁻¹ * Q)⁻¹ * (Qᵀ * Ω_mat⁻¹ * Q)) *
                (Qᵀ * Ω_mat⁻¹ * Q)⁻¹ * Qᵀ * Ω_mat⁻¹ := by simp only [Matrix.mul_assoc]
          _ = Ω_mat⁻¹ * Q * (Qᵀ * Ω_mat⁻¹ * Q)⁻¹ * Qᵀ * Ω_mat⁻¹ := by
                rw [Matrix.nonsing_inv_mul _ hK_det, Matrix.mul_one]
      rw [hfour, sub_self]
    rw [h1, Matrix.sub_mul, h2, h3, sub_zero]
  have hBhat_inm : TendstoInMeasure P Bhat atTop (fun _ => B₀) := by
    have hm := tendstoInMeasure_matMul_p2 (tendstoInMeasure_matMul_p2 hLhatT_inm hWinv_hat)
      hLhat_inm
    rwa [hB₀_eq] at hm
  -- Exact representation on {1 ≤ n ∧ (Mtil n ω).det ≠ 0}: gmmJStatistic = S ⬝ᵥ (Bhat *ᵥ S)
  have hexact : ∀ {n : ℕ} {ω : Ω}, 1 ≤ n → (Mtil n ω).det ≠ 0 →
      gmmJStatistic Y X Z Ωhat Ωtilde n ω = (S n ω).ofLp ⬝ᵥ (Bhat n ω *ᵥ (S n ω).ofLp) := by
    intro n ω hn hdet_ne
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hsn_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    have hdet_u : IsUnit (Mtil n ω).det := Ne.isUnit hdet_ne
    set β_til := gmmEstimator Y X Z (fun m ω' => (Ωtilde m ω')⁻¹) n ω
    set QXZ := Ch12.sampleCrossMat X Z n ω
    set QZX := Ch12.sampleCrossMat Z X n ω
    have hmom_β : ∀ b : EuclideanSpace ℝ (Fin k),
        (gmmSampleMoment Y X Z b n ω).ofLp =
          (Ch07.sampleCross Z Y n ω).ofLp - QZX *ᵥ b.ofLp := by
      intro b
      ext c
      have hsum_lp : ∀ f : ℕ → EuclideanSpace ℝ (Fin ℓ),
          (∑ i ∈ Finset.range n, f i).ofLp c = ∑ i ∈ Finset.range n, (f i).ofLp c := by
        intro f; simp
      simp only [gmmSampleMoment, Ch07.sampleCross, Pi.sub_apply]
      rw [PiLp.smul_apply, PiLp.smul_apply, hsum_lp, hsum_lp]
      simp only [QZX, Ch12.sampleCrossMat, PiLp.smul_apply, Matrix.mulVec, dotProduct,
        Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul, Finset.mul_sum,
        Finset.sum_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h2 : ∑ a : Fin k, (n : ℝ)⁻¹ * (Z i ω c * X i ω a) * b a =
          (n : ℝ)⁻¹ * ((∑ a : Fin k, b a * X i ω a) * Z i ω c) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [h2]; ring
    have hZY_split : (Ch07.sampleCross Z Y n ω).ofLp =
        QZX *ᵥ β.ofLp + (gmmSampleMoment Y X Z β n ω).ofLp := by
      ext c
      have hc := congrFun (hmom_β β) c
      simp only [Pi.sub_apply, Pi.add_apply] at hc ⊢
      linarith
    have hβ_diff : β_til.ofLp - β.ofLp =
        ((Mtil n ω)⁻¹ * QXZ * (Ωtilde n ω)⁻¹) *ᵥ (gmmSampleMoment Y X Z β n ω).ofLp := by
      dsimp [β_til, gmmEstimator]
      rw [hZY_split, Matrix.mulVec_add, Matrix.mulVec_mulVec]
      have h1 : ((Mtil n ω)⁻¹ * QXZ * (Ωtilde n ω)⁻¹ * QZX) *ᵥ β.ofLp = β.ofLp := by
        have ha : (Mtil n ω)⁻¹ * QXZ * (Ωtilde n ω)⁻¹ * QZX = (Mtil n ω)⁻¹ * Mtil n ω := by
          dsimp [Mtil, QXZ, QZX]; simp only [Matrix.mul_assoc]
        rw [ha, Matrix.nonsing_inv_mul _ hdet_u, Matrix.one_mulVec]
      rw [h1, add_sub_cancel_left]
    have hmom_til : (gmmSampleMoment Y X Z β_til n ω).ofLp =
        Lhat n ω *ᵥ (gmmSampleMoment Y X Z β n ω).ofLp := by
      have hs : (gmmSampleMoment Y X Z β_til n ω).ofLp =
          (gmmSampleMoment Y X Z β n ω).ofLp - QZX *ᵥ (β_til.ofLp - β.ofLp) := by
        rw [hmom_β β_til, hmom_β β, Matrix.mulVec_sub]; abel
      rw [hs, hβ_diff, Matrix.mulVec_mulVec]
      dsimp [Lhat, QXZ, QZX]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      simp only [Matrix.mul_assoc]
    have hS_scale : Real.sqrt (n : ℝ) • (gmmSampleMoment Y X Z β n ω).ofLp = (S n ω).ofLp := by
      ext c
      simp only [gmmSampleMoment, S, Ch12.structError, Pi.smul_apply, PiLp.smul_apply,
        smul_eq_mul, ← mul_assoc]
      congr 1
      have hsq : (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
        (Real.mul_self_sqrt hn_pos.le).symm
      conv_lhs => enter [2, 1]; rw [hsq]
      field_simp [hsn_ne]
    dsimp [gmmJStatistic, gmmCriterion]
    have hsq_n : (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
      (Real.mul_self_sqrt hn_pos.le).symm
    have hscale_q : (n : ℝ) * ((gmmSampleMoment Y X Z β_til n ω).ofLp ⬝ᵥ
        ((Ωhat n ω)⁻¹ *ᵥ (gmmSampleMoment Y X Z β_til n ω).ofLp)) =
        (Real.sqrt (n : ℝ) • (gmmSampleMoment Y X Z β_til n ω).ofLp) ⬝ᵥ
          ((Ωhat n ω)⁻¹ *ᵥ (Real.sqrt (n : ℝ) • (gmmSampleMoment Y X Z β_til n ω).ofLp)) := by
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, ← hsq_n]
    rw [hscale_q, hmom_til, ← Matrix.mulVec_smul, hS_scale,
      mulVec_dotProduct_transpose_p2, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  -- Score tightness S_n = O_p(1) + determinant positivity + Bhat →p B₀
  let P_sc : Measure (EuclideanSpace ℝ (Fin ℓ)) := multivariateGaussian 0 Ω_mat
  have hU_law : HasLaw (id : EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin ℓ)) P_sc P_sc :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hS_clt := (Ch12.theorem_12_2.{_, 0, 0} h).2.2.1 hU_law
  have hS_tight : BoundedInProbability (fun _ : ℕ => P) S atTop 1 :=
    Hansen_PSE.Ch08.result_8_14_distributional_convergence_implies hS_clt
  have hdet_inm : TendstoInMeasure P (fun n ω => (Mtil n ω).det) atTop
      (fun _ => (Qᵀ * Ω_mat⁻¹ * Q).det) :=
    tendstoInMeasure_comp_continuousAt_const (h := Matrix.det)
      continuous_id.matrix_det.continuousAt hMtil_inm
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  refine ENNReal.tendsto_atTop_zero.mpr fun η hη => ?_
  rcases eq_or_ne η ⊤ with rfl | hη_top
  · exact ⟨0, fun _ _ => le_top⟩
  have hη_pos : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hη_top
  have hη3_pos : 0 < η.toReal / 3 := by linarith
  have hη6_pos : 0 < η.toReal / 6 := by linarith
  obtain ⟨M₀, _, hls⟩ := hS_tight (η.toReal / 6) hη6_pos
  have hlt_63 : ENNReal.ofReal (η.toReal / 6) < ENNReal.ofReal (η.toReal / 3) :=
    (ENNReal.ofReal_lt_ofReal_iff hη3_pos).mpr (by linarith)
  have hS_ev : ∀ᶠ (n : ℕ) in atTop,
      P {ω | M₀ < ‖S n ω‖} < ENNReal.ofReal (η.toReal / 3) :=
    (eventually_lt_of_limsup_lt (hls.trans_lt hlt_63)).mono fun _ hn => by simpa using hn
  have hdet_ev := ((tendstoInMeasure_iff_norm.mp hdet_inm)
    ((Qᵀ * Ω_mat⁻¹ * Q).det / 2) (half_pos hK_pd.det_pos)).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη3_pos))
  set M₂ : ℝ := (max M₀ 0 + 1) ^ 2
  have hM₂_pos : 0 < M₂ := by dsimp [M₂]; positivity
  have hB_ev := ((tendstoInMeasure_iff_norm.mp hBhat_inm) (ε / M₂) (div_pos hε hM₂_pos)).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη3_pos))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((eventually_ge_atTop 1).and (hS_ev.and (hdet_ev.and hB_ev)))
  refine ⟨N₀, fun n hn => ?_⟩
  obtain ⟨hn1, ht_n, hdet_n, hB_n⟩ := hN₀ n hn
  have hsub : {ω | ε ≤ ‖(gmmJStatistic Y X Z Ωhat Ωtilde n ω -
      (S n ω).ofLp ⬝ᵥ (B₀ *ᵥ (S n ω).ofLp)) - 0‖} ⊆
      ({ω | M₀ < ‖S n ω‖} ∪
        {ω | (Qᵀ * Ω_mat⁻¹ * Q).det / 2 ≤ ‖(Mtil n ω).det - (Qᵀ * Ω_mat⁻¹ * Q).det‖}) ∪
        {ω | ε / M₂ ≤ ‖Bhat n ω - B₀‖} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred, not_or, not_lt, not_le] at hnot
    obtain ⟨⟨hS_le, hdet_lt⟩, hB_lt⟩ := hnot
    have hdet_pos_ω : 0 < (Mtil n ω).det := by
      have habs : |(Mtil n ω).det - (Qᵀ * Ω_mat⁻¹ * Q).det| < (Qᵀ * Ω_mat⁻¹ * Q).det / 2 := by
        simpa [Real.norm_eq_abs] using hdet_lt
      linarith [(abs_lt.mp habs).1, hK_pd.det_pos]
    have hex := hexact hn1 hdet_pos_ω.ne'
    have hdiff_eq : gmmJStatistic Y X Z Ωhat Ωtilde n ω -
        (S n ω).ofLp ⬝ᵥ (B₀ *ᵥ (S n ω).ofLp) =
        (S n ω).ofLp ⬝ᵥ ((Bhat n ω - B₀) *ᵥ (S n ω).ofLp) := by
      rw [hex, Matrix.sub_mulVec (Bhat n ω) B₀, dotProduct_sub]
    have hqb := quadForm_abs_le_frobenius_p2 (Bhat n ω - B₀) (S n ω)
    have hS_sq_lt : ‖S n ω‖ ^ 2 < M₂ := by
      dsimp [M₂]
      have h1 : ‖S n ω‖ < max M₀ 0 + 1 := by linarith [le_max_left M₀ 0]
      exact pow_lt_pow_left₀ h1 (norm_nonneg _) two_ne_zero
    have hlt_ε : ‖Bhat n ω - B₀‖ * ‖S n ω‖ ^ 2 < ε := by
      calc ‖Bhat n ω - B₀‖ * ‖S n ω‖ ^ 2
          ≤ (ε / M₂) * ‖S n ω‖ ^ 2 := mul_le_mul_of_nonneg_right hB_lt.le (sq_nonneg _)
        _ < (ε / M₂) * M₂ := mul_lt_mul_of_pos_left hS_sq_lt (div_pos hε hM₂_pos)
        _ = ε := div_mul_cancel₀ ε hM₂_pos.ne'
    have hge_ε : ε ≤ |gmmJStatistic Y X Z Ωhat Ωtilde n ω -
        (S n ω).ofLp ⬝ᵥ (B₀ *ᵥ (S n ω).ofLp)| := by
      simpa [Real.norm_eq_abs] using hω
    rw [hdiff_eq] at hge_ε
    linarith
  calc P {ω | ε ≤ ‖(gmmJStatistic Y X Z Ωhat Ωtilde n ω -
          (S n ω).ofLp ⬝ᵥ (B₀ *ᵥ (S n ω).ofLp)) - 0‖}
      ≤ (P {ω | M₀ < ‖S n ω‖} +
          P {ω | (Qᵀ * Ω_mat⁻¹ * Q).det / 2 ≤ ‖(Mtil n ω).det - (Qᵀ * Ω_mat⁻¹ * Q).det‖}) +
          P {ω | ε / M₂ ≤ ‖Bhat n ω - B₀‖} :=
        (measure_mono hsub).trans
          ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
    _ ≤ (ENNReal.ofReal (η.toReal / 3) + ENNReal.ofReal (η.toReal / 3)) +
          ENNReal.ofReal (η.toReal / 3) :=
        add_le_add (add_le_add ht_n.le hdet_n.le) hB_n.le
    _ = ENNReal.ofReal η.toReal := by
        rw [← ENNReal.ofReal_add hη3_pos.le hη3_pos.le,
          ← ENNReal.ofReal_add (by positivity) hη3_pos.le]
        congr 1; ring
    _ ≤ η := ENNReal.ofReal_toReal_le

/-- Measurability of `gmmCriterion Y X Z (fun m ω' => (Ω_est m ω')⁻¹) (b_seq n ω) n ω`. -/
private lemma aemeasurable_gmmCriterion_inv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k ℓ : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)} {β : EuclideanSpace ℝ (Fin k)}
    (h : Ch12.Assumption12_2 P Y X Z β)
    {Ω_est : ℕ → Ω → Matrix (Fin ℓ) (Fin ℓ) ℝ} (hΩ_aem : ∀ n, AEMeasurable (Ω_est n) P)
    {b_seq : ℕ → Ω → EuclideanSpace ℝ (Fin k)} (hb_aem : ∀ n, AEMeasurable (b_seq n) P)
    (n : ℕ) :
    AEMeasurable
      (fun ω => gmmCriterion Y X Z (fun m ω' => (Ω_est m ω')⁻¹) (b_seq n ω) n ω) P := by
  have hY_aem : ∀ i, AEMeasurable (Y i) P :=
    fun i => ((h.ident i).comp measurable_fst).aemeasurable_fst
  have hX_aem : ∀ i, AEMeasurable (X i) P :=
    fun i => ((h.ident i).comp (measurable_fst.comp measurable_snd)).aemeasurable_fst
  have hZ_aem : ∀ i, AEMeasurable (Z i) P :=
    fun i => ((h.ident i).comp (measurable_snd.comp measurable_snd)).aemeasurable_fst
  have hres_aem : ∀ i, AEMeasurable (fun ω => Y i ω - ⟪X i ω, b_seq n ω⟫) P := fun i =>
    (hY_aem i).sub <| Finset.aemeasurable_fun_sum Finset.univ fun a _ =>
      ((PiLp.continuous_apply 2 _ a).measurable.comp_aemeasurable (hb_aem n)).mul
        ((PiLp.continuous_apply 2 _ a).measurable.comp_aemeasurable (hX_aem i))
  have hgbar_aem : AEMeasurable (fun ω => gmmSampleMoment Y X Z (b_seq n ω) n ω) P :=
    (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ =>
      (hres_aem i).smul (hZ_aem i)).const_smul (n : ℝ)⁻¹
  have hinv_aem := aemeasurable_mat_inv_p2 (hΩ_aem n)
  simp only [gmmCriterion, dotProduct, Matrix.mulVec]
  exact (Finset.aemeasurable_fun_sum Finset.univ fun c _ =>
    ((PiLp.continuous_apply 2 _ c).measurable.comp_aemeasurable hgbar_aem).mul
      (Finset.aemeasurable_fun_sum Finset.univ fun d _ =>
        (aemeasurable_mat_entry_p2 hinv_aem c d).mul
          ((PiLp.continuous_apply 2 _ d).measurable.comp_aemeasurable hgbar_aem))).const_mul _

/-! ### Theorem 13.12 (GMM Distance Test Asymptotic Chi-Square Distribution and Size) -/

private lemma distance_clt_law {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {k ℓ q : ℕ} (hq : 0 < q)
    {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)} {β : EuclideanSpace ℝ (Fin k)}
    (h : Ch12.Assumption12_2 P Y X Z β)
    {Ωhat Ωtilde : ℕ → Ω → Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hΩhat_aem : ∀ n, AEMeasurable (Ωhat n) P)
    (hΩtilde_aem : ∀ n, AEMeasurable (Ωtilde n) P)
    (hΩtilde_symm : ∀ n ω, (Ωtilde n ω).IsSymm)
    (hΩhat_inm : TendstoInMeasure P Ωhat atTop
      (fun _ => Ch12.scoreCov2SLS P (Y 0) (X 0) (Z 0) β))
    (hΩtilde_inm : TendstoInMeasure P Ωtilde atTop
      (fun _ => Ch12.scoreCov2SLS P (Y 0) (X 0) (Z 0) β))
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)}
    (hr_cd : ContDiffAt ℝ 1 r β)
    (hr : Ch07.Assumption7_3 r β)
    {θ₀ : EuclideanSpace ℝ (Fin q)} (hH₀ : r β = θ₀)
    {β_cgmm : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (hc_aem : ∀ n, AEMeasurable (β_cgmm n) P)
    (hc_feas : ∀ n ω, r (β_cgmm n ω) = θ₀)
    (hc_min : ∀ n ω (b : EuclideanSpace ℝ (Fin k)), r b = θ₀ →
      gmmCriterion Y X Z (fun m ω' => (Ωtilde m ω')⁻¹) (β_cgmm n ω) n ω ≤
        gmmCriterion Y X Z (fun m ω' => (Ωtilde m ω')⁻¹) b n ω)
    {Q_lim : Ω' → ℝ} (hQ_lim : HasLaw Q_lim (StatLean.MultipleTesting.chiSquared q) P') :
    TendstoInDistribution (gmmDistanceStatistic Y X Z Ωhat Ωtilde β_cgmm)
      atTop Q_lim (fun _ => P) P' := by
  set Q := Ch12.popCrossMat P (Z 0) (X 0)
  set Ω_mat := Ch12.scoreCov2SLS P (Y 0) (X 0) (Z 0) β
  set Vβ := gmmEffVar Q Ω_mat
  set R := Ch07.gradTransposed r β
  set H := Rᵀ * Vβ * R
  have hQ_inj : Function.Injective Q.mulVec :=
    (Ch07.matrix_rank_eq_iff_injective_mulVec Q).mp h.rank_QZX
  have hR_inj : Function.Injective R.mulVec :=
    (Ch07.matrix_rank_eq_iff_injective_mulVec R).mp hr.rank_eq
  have hK_pd : (Qᵀ * Ω_mat⁻¹ * Q).PosDef := posDef_quad_p2 h.posDef_Ω.inv hQ_inj
  have hVβ_pd : Vβ.PosDef := hK_pd.inv
  have hVβ_symm : Vβ.IsSymm := isSymm_of_posDef_p2 hVβ_pd
  have hH_pd : H.PosDef := posDef_quad_p2 hVβ_pd hR_inj
  have hHinv_symm : (H⁻¹).IsSymm := isSymm_of_posDef_p2 hH_pd.inv
  have hK_det : IsUnit (Qᵀ * Ω_mat⁻¹ * Q).det := (Matrix.isUnit_iff_isUnit_det _).mp hK_pd.isUnit
  have hH_det : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH_pd.isUnit
  -- Shift r₀(b) := r(b) - θ₀ to apply nonlinear_cgmm_linearization
  let r₀ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q) := fun b => r b - θ₀
  have hr₀_zero : r₀ β = 0 := sub_eq_zero.mpr hH₀
  have hr₀_cd : ContDiffAt ℝ 1 r₀ β := hr_cd.sub contDiffAt_const
  have hfderiv_eq : fderiv ℝ r₀ β = fderiv ℝ r β := by
    have hd := hr.differentiableAt.hasFDerivAt.sub_const θ₀
    exact hd.fderiv
  have hgrad_eq : Ch07.gradTransposed r₀ β = R := by
    dsimp [Ch07.gradTransposed, R]; rw [hfderiv_eq]
  have hr₀_surj : Function.Surjective (fderiv ℝ r₀ β) := by
    rw [hfderiv_eq]
    intro y
    set A := clmToMatrix (fderiv ℝ r β)
    have hAA_pd : (A * Aᵀ).PosDef := by
      have hp := posDef_quad_p2 Matrix.PosDef.one hR_inj
      have hRA : R = Aᵀ := rfl
      rw [hRA, Matrix.transpose_transpose, Matrix.mul_one] at hp
      exact hp
    have hAA_det : IsUnit (A * Aᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hAA_pd.isUnit
    let w : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (Aᵀ *ᵥ ((A * Aᵀ)⁻¹ *ᵥ y.ofLp))
    refine ⟨w, ?_⟩
    ext j
    have hLA : ((fderiv ℝ r β) w).ofLp = A *ᵥ w.ofLp := by
      conv_lhs => rw [← matrixToEuclideanCLMRect_clmToMatrix (fderiv ℝ r β)]
      rw [ProbabilityTheory.ofLp_matrixToEuclideanCLMRect]
    rw [congrFun hLA j]
    dsimp [w]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hAA_det,
      Matrix.one_mulVec]
  let Wtil : ℕ → Ω → Matrix (Fin ℓ) (Fin ℓ) ℝ := fun m ω' => (Ωtilde m ω')⁻¹
  have hWtil_aem : ∀ n, AEMeasurable (Wtil n) P := fun n => aemeasurable_mat_inv_p2 (hΩtilde_aem n)
  have hWtil_symm : ∀ n ω, (Wtil n ω).IsSymm := fun n ω => by
    rw [Matrix.IsSymm]; dsimp [Wtil]; rw [Matrix.transpose_nonsing_inv, (hΩtilde_symm n ω).eq]
  have hWtil_inm : TendstoInMeasure P Wtil atTop (fun _ => Ω_mat⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
      (Ch07.continuousAt_inv_of_posDef h.posDef_Ω) hΩtilde_inm
  have hc₀_feas : ∀ n ω, r₀ (β_cgmm n ω) = 0 := fun n ω => sub_eq_zero.mpr (hc_feas n ω)
  have hc₀_min : ∀ n ω (b : EuclideanSpace ℝ (Fin k)), r₀ b = 0 →
      gmmCriterion Y X Z Wtil (β_cgmm n ω) n ω ≤ gmmCriterion Y X Z Wtil b n ω :=
    fun n ω b hb => hc_min n ω b (sub_eq_zero.mp hb)
  obtain ⟨_, hdiffLin_inm, _⟩ := nonlinear_cgmm_linearization h hWtil_aem hWtil_symm hWtil_inm
    h.posDef_Ω.inv hr₀_zero hr₀_cd hr₀_surj hc_aem hc₀_feas hc₀_min
  rw [hgrad_eq] at hdiffLin_inm
  -- Step 1: J̃(β̃_gmm) - Ĵ(β̂_gmm) →p 0 via eff_gmm_criterion_quadForm_approx
  have hJ_til := eff_gmm_criterion_quadForm_approx h hΩtilde_inm hΩtilde_inm
  have hJ_hat := eff_gmm_criterion_quadForm_approx h hΩhat_inm hΩhat_inm
  have hJ_base_diff : TendstoInMeasure P
      (fun (n : ℕ) ω => gmmJStatistic Y X Z Ωtilde Ωtilde n ω -
        gmmJStatistic Y X Z Ωhat Ωhat n ω)
      atTop (fun _ => 0) := by
    have hm := tendstoInMeasure_comp_continuousAt_const
      (h := fun p : ℝ × ℝ => p.1 - p.2)
      (continuous_fst.sub continuous_snd).continuousAt
      (tendstoInMeasure_prodMk_const hJ_til hJ_hat)
    have h0 : (0 : ℝ) - 0 = 0 := sub_zero 0
    rw [h0] at hm
    exact hm.congr (fun n => Eventually.of_forall fun ω => by dsimp; ring)
      (Eventually.of_forall fun _ => rfl)
  -- Step 2: J̃(β_cgmm) - J̃(β̃_gmm) - qf_main →p 0
  set β_til := gmmEstimator Y X Z Wtil
  let Zn : ℕ → Ω → EuclideanSpace ℝ (Fin q) :=
    fun n ω => WithLp.toLp 2 (Rᵀ *ᵥ (Real.sqrt (n : ℝ) • (β_til n ω - β)).ofLp)
  let g_qf : EuclideanSpace ℝ (Fin q) → ℝ := fun z => z.ofLp ⬝ᵥ (H⁻¹ *ᵥ z.ofLp)
  let qf_main : ℕ → Ω → ℝ := fun n ω => g_qf (Zn n ω)
  -- Main term qf_main →d χ²_q via Theorem 13.4 + multivariateGaussian_map_inner_inv_eq_chiSquared
  have h4 := theorem_13_4 h hWtil_aem hWtil_inm
  obtain ⟨_, _, _, hβtil_clt⟩ := h4
  let P_β : Measure (EuclideanSpace ℝ (Fin k)) := multivariateGaussian 0 Vβ
  have hξ : HasLaw (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) P_β P_β :=
    ⟨aemeasurable_id, Measure.map_id⟩
  let L_R : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin q) :=
    ProbabilityTheory.matrixToEuclideanCLMRect Rᵀ
  have hZn_clt : TendstoInDistribution Zn atTop L_R (fun _ => P) P_β :=
    ((hβtil_clt hξ).continuous_comp L_R.continuous).congr
      (fun _ => ae_of_all P fun _ => rfl) (ae_of_all P_β fun _ => rfl)
  have hLR_law : P_β.map L_R = multivariateGaussian 0 H := by
    dsimp [P_β]
    rw [multivariateGaussian_map_clm L_R 0 hVβ_pd.posSemidef, map_zero,
      clmToMatrix_matrixToEuclideanCLMRect, Matrix.transpose_transpose]
  have hg_qf_cont : Continuous g_qf := by
    simp only [g_qf, dotProduct, Matrix.mulVec]
    exact continuous_finsetSum Finset.univ fun i _ =>
      (PiLp.continuous_apply 2 _ i).mul
        (continuous_finsetSum Finset.univ fun j _ =>
          continuous_const.mul (PiLp.continuous_apply 2 _ j))
  have hqf_clt : TendstoInDistribution qf_main atTop (g_qf ∘ L_R) (fun _ => P) P_β :=
    (hZn_clt.continuous_comp hg_qf_cont).congr
      (fun _ => ae_of_all P fun _ => rfl) (ae_of_all P_β fun _ => rfl)
  -- Show J̃(β_cgmm) - J̃(β̃_gmm) - qf_main →p 0
  obtain ⟨_, _, hQXZ_inm, hQZX_inm, _, _, _, _, _⟩ := Ch12.theorem_12_1 h.toAssumption12_1
  have hQXZ_eq : Ch12.popCrossMat P (X 0) (Z 0) = Qᵀ := by
    ext a c
    simp only [Ch12.popCrossMat, Q, Matrix.transpose_apply, Matrix.of_apply]
    exact integral_congr_ae (ae_of_all P fun _ => mul_comm _ _)
  rw [hQXZ_eq] at hQXZ_inm
  let Mtil : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ :=
    fun n ω => Ch12.sampleCrossMat X Z n ω * Wtil n ω * Ch12.sampleCrossMat Z X n ω
  set M₀ : Matrix (Fin k) (Fin k) ℝ := Qᵀ * Ω_mat⁻¹ * Q
  have hMtil_inm : TendstoInMeasure P Mtil atTop (fun _ => M₀) :=
    tendstoInMeasure_matMul_p2 (tendstoInMeasure_matMul_p2 hQXZ_inm hWtil_inm) hQZX_inm
  have hMtil_symm : ∀ n ω, (Mtil n ω).IsSymm := fun n ω => by
    have hQT : (Ch12.sampleCrossMat Z X n ω)ᵀ = Ch12.sampleCrossMat X Z n ω := by
      ext a c; simp [Ch12.sampleCrossMat, Matrix.sum_apply, mul_comm]
    have hXT : (Ch12.sampleCrossMat X Z n ω)ᵀ = Ch12.sampleCrossMat Z X n ω := by
      rw [← hQT, Matrix.transpose_transpose]
    rw [Matrix.IsSymm]; dsimp [Mtil]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hQT, hXT, (hWtil_symm n ω).eq, Matrix.mul_assoc]
  -- Let U_lin n ω := - WithLp.toLp 2 ((Vβ * R * H⁻¹ * Rᵀ) *ᵥ (√n • (β_til - β)).ofLp)
  -- and Δ_n ω := √n • (β_cgmm n ω - β_til n ω), so Δ_n - U_lin →p 0 by hdiffLin_inm!
  let U_lin : ℕ → Ω → EuclideanSpace ℝ (Fin k) := fun n ω =>
    WithLp.toLp 2 (-(((Vβ * R * H⁻¹ * Rᵀ) *ᵥ (Real.sqrt (n : ℝ) • (β_til n ω - β)).ofLp)))
  let Δ_vec : ℕ → Ω → EuclideanSpace ℝ (Fin k) :=
    fun n ω => Real.sqrt (n : ℝ) • (β_cgmm n ω - β_til n ω)
  have hΔU_inm : TendstoInMeasure P (fun n ω => Δ_vec n ω - U_lin n ω) atTop (fun _ => 0) :=
    hdiffLin_inm.congr
      (fun n => Eventually.of_forall fun ω => by
        ext a
        dsimp only [Δ_vec, U_lin, Vβ, gmmEffVar, H, M₀]
        rw [PiLp.add_apply, PiLp.sub_apply]
        exact (sub_neg_eq_add _ _).symm)
      (Eventually.of_forall fun _ => rfl)
  -- Algebraic identity: U_lin ⬝ᵥ (M₀ *ᵥ U_lin) = qf_main
  have hU_qf : ∀ n ω, (U_lin n ω).ofLp ⬝ᵥ (M₀ *ᵥ (U_lin n ω).ofLp) = qf_main n ω := fun n ω => by
    have hRT_smul : Rᵀ *ᵥ (Real.sqrt (n : ℝ) • (β_til n ω - β)).ofLp = (Zn n ω).ofLp := rfl
    have hU_eq : (U_lin n ω).ofLp = -((Vβ * R * H⁻¹) *ᵥ (Zn n ω).ofLp) := by
      change -((Vβ * R * H⁻¹ * Rᵀ) *ᵥ (Real.sqrt (n : ℝ) • (β_til n ω - β)).ofLp) = _
      rw [← hRT_smul, Matrix.mulVec_mulVec]
    rw [hU_eq, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg,
      mulVec_dotProduct_transpose_p2, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hmid : (Vβ * R * H⁻¹)ᵀ * (M₀ * (Vβ * R * H⁻¹)) = H⁻¹ := by
      have hMV : M₀ * Vβ = 1 := Matrix.mul_nonsing_inv M₀ hK_det
      have h1 : M₀ * (Vβ * R * H⁻¹) = R * H⁻¹ := by
        calc M₀ * (Vβ * R * H⁻¹) = (M₀ * Vβ) * R * H⁻¹ := by simp only [Matrix.mul_assoc]
          _ = R * H⁻¹ := by rw [hMV, Matrix.one_mul]
      rw [h1, Matrix.transpose_mul (Vβ * R) H⁻¹, Matrix.transpose_mul Vβ R,
        hHinv_symm.eq, hVβ_symm.eq]
      calc (H⁻¹ * (Rᵀ * Vβ)) * (R * H⁻¹)
          = (H⁻¹ * H) * H⁻¹ := by dsimp [H]; simp only [Matrix.mul_assoc]
        _ = H⁻¹ := by rw [Matrix.nonsing_inv_mul H hH_det, Matrix.one_mul]
    rw [Matrix.mul_assoc, hmid]
  -- Continuous quadratic form on (Δ_vec, Mtil) vs (U_lin, M₀)
  let matToVecK : Matrix (Fin k) (Fin k) ℝ → EuclideanSpace ℝ (Fin k × Fin k) :=
    fun A => WithLp.toLp 2 fun p => A p.1 p.2
  have hMtil_vec_inm : TendstoInMeasure P (fun n ω => matToVecK (Mtil n ω)) atTop
      (fun _ => matToVecK M₀) := by
    rw [tendstoInMeasure_euclideanSpace_iff_coord]
    intro p
    exact (Ch07.tendstoInMeasure_matrix_iff_entry.mp hMtil_inm) p.1 p.2
  -- Show (Δ_vec ⬝ᵥ Mtil *ᵥ Δ_vec) - (U_lin ⬝ᵥ M₀ *ᵥ U_lin) →p 0 via tightness of β_til
  have hβtil_tight : BoundedInProbability (fun _ : ℕ => P)
      (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (β_til n ω - β)) atTop 1 :=
    Hansen_PSE.Ch08.result_8_14_distributional_convergence_implies (hβtil_clt hξ)
  have hqf_diff_inm : TendstoInMeasure P
      (fun n ω => (Δ_vec n ω).ofLp ⬝ᵥ (Mtil n ω *ᵥ (Δ_vec n ω).ofLp) - qf_main n ω)
      atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    refine ENNReal.tendsto_atTop_zero.mpr fun η hη => ?_
    rcases eq_or_ne η ⊤ with rfl | hη_top
    · exact ⟨0, fun _ _ => le_top⟩
    have hη_pos : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hη_top
    have hη3_pos : 0 < η.toReal / 3 := by linarith
    have hη6_pos : 0 < η.toReal / 6 := by linarith
    obtain ⟨M₁, _, hls⟩ := hβtil_tight (η.toReal / 6) hη6_pos
    have hlt_63 : ENNReal.ofReal (η.toReal / 6) < ENNReal.ofReal (η.toReal / 3) :=
      (ENNReal.ofReal_lt_ofReal_iff hη3_pos).mpr (by linarith)
    have hβ_ev : ∀ᶠ (n : ℕ) in atTop,
        P {ω | M₁ < ‖Real.sqrt (n : ℝ) • (β_til n ω - β)‖} < ENNReal.ofReal (η.toReal / 3) :=
      (eventually_lt_of_limsup_lt (hls.trans_lt hlt_63)).mono fun _ hn => by simpa using hn
    set C_U : ℝ := ‖Vβ * R * H⁻¹ * Rᵀ‖ * (max M₁ 0 + 1) + 1
    have hCU_pos : 0 < C_U := by dsimp [C_U]; positivity
    set K_den : ℝ := 4 * (‖M₀‖ + 1) * (C_U + 1) ^ 2
    have hK_pos : 0 < K_den := by dsimp [K_den]; positivity
    set δ_s : ℝ := min 1 (ε / K_den)
    have hδ_pos : 0 < δ_s := lt_min zero_lt_one (div_pos hε hK_pos)
    have hΔ_ev := ((tendstoInMeasure_iff_norm.mp hΔU_inm) δ_s hδ_pos).eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη3_pos))
    have hM_ev := ((tendstoInMeasure_iff_norm.mp hMtil_inm) δ_s hδ_pos).eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη3_pos))
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hβ_ev.and (hΔ_ev.and hM_ev))
    refine ⟨N₀, fun n hn => ?_⟩
    obtain ⟨hb_n, hd_n, hm_n⟩ := hN₀ n hn
    have hsub : {ω | ε ≤ ‖((Δ_vec n ω).ofLp ⬝ᵥ (Mtil n ω *ᵥ (Δ_vec n ω).ofLp) -
        qf_main n ω) - 0‖} ⊆
        ({ω | M₁ < ‖Real.sqrt (n : ℝ) • (β_til n ω - β)‖} ∪
          {ω | δ_s ≤ ‖Δ_vec n ω - U_lin n ω‖}) ∪
          {ω | δ_s ≤ ‖Mtil n ω - M₀‖} := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred, not_or, not_lt, not_le] at hnot
      obtain ⟨⟨hβ_le, hΔ_lt⟩, hM_lt⟩ := hnot
      have hδ_le1 : δ_s ≤ 1 := min_le_left _ _
      have hδ_le_e : δ_s ≤ ε / K_den := min_le_right _ _
      have hU_norm : ‖U_lin n ω‖ < C_U := by
        have h1 : ‖U_lin n ω‖ =
            ‖WithLp.toLp 2 ((Vβ * R * H⁻¹ * Rᵀ) *ᵥ (Real.sqrt (n : ℝ) • (β_til n ω - β)).ofLp)‖ := by
          dsimp only [U_lin]
          have hneg : WithLp.toLp 2
              (-((Vβ * R * H⁻¹ * Rᵀ) *ᵥ (Real.sqrt (n : ℝ) • (β_til n ω - β)).ofLp)) =
              -(WithLp.toLp 2
                ((Vβ * R * H⁻¹ * Rᵀ) *ᵥ (Real.sqrt (n : ℝ) • (β_til n ω - β)).ofLp)) := rfl
          rw [hneg, norm_neg]
        rw [h1]
        have hfb := frobenius_mulVec_norm_le (Vβ * R * H⁻¹ * Rᵀ)
          (Real.sqrt (n : ℝ) • (β_til n ω - β))
        have hβ_lt : ‖Real.sqrt (n : ℝ) • (β_til n ω - β)‖ ≤ max M₁ 0 + 1 := by
          linarith [le_max_left M₁ 0]
        have hm := mul_le_mul_of_nonneg_left hβ_lt (norm_nonneg (Vβ * R * H⁻¹ * Rᵀ))
        dsimp only [C_U]; linarith only [hfb, hm]
      set e_v : EuclideanSpace ℝ (Fin k) := Δ_vec n ω - U_lin n ω
      have he_lt1 : ‖e_v‖ < 1 := hΔ_lt.trans_le hδ_le1
      have hΔ_norm : ‖Δ_vec n ω‖ < C_U + 1 := by
        have hsp : Δ_vec n ω = U_lin n ω + e_v := by dsimp [e_v]; abel
        calc ‖Δ_vec n ω‖ ≤ ‖U_lin n ω‖ + ‖e_v‖ := by rw [hsp]; exact norm_add_le _ _
          _ < C_U + 1 := add_lt_add hU_norm he_lt1
      -- Split Δᵀ Mtil Δ - Uᵀ M₀ U = Δᵀ (Mtil - M₀) Δ + e_vᵀ M₀ Δ + U_linᵀ M₀ e_v
      have hM₀_symm : M₀.IsSymm := isSymm_of_posDef_p2 hK_pd
      have hsplit_qf : (Δ_vec n ω).ofLp ⬝ᵥ (Mtil n ω *ᵥ (Δ_vec n ω).ofLp) - qf_main n ω =
          (Δ_vec n ω).ofLp ⬝ᵥ ((Mtil n ω - M₀) *ᵥ (Δ_vec n ω).ofLp) +
            (e_v.ofLp ⬝ᵥ (M₀ *ᵥ (Δ_vec n ω).ofLp) +
              (U_lin n ω).ofLp ⬝ᵥ (M₀ *ᵥ e_v.ofLp)) := by
        rw [← hU_qf n ω]
        have hΔ_eq : (Δ_vec n ω).ofLp = (U_lin n ω).ofLp + e_v.ofLp := by dsimp [e_v]; abel
        have h1 : (Δ_vec n ω).ofLp ⬝ᵥ (Mtil n ω *ᵥ (Δ_vec n ω).ofLp) =
            (Δ_vec n ω).ofLp ⬝ᵥ ((Mtil n ω - M₀) *ᵥ (Δ_vec n ω).ofLp) +
              (Δ_vec n ω).ofLp ⬝ᵥ (M₀ *ᵥ (Δ_vec n ω).ofLp) := by
          rw [Matrix.sub_mulVec (Mtil n ω) M₀, dotProduct_sub, sub_add_cancel]
        rw [h1]
        conv_lhs => enter [1, 2]; rw [hΔ_eq]
        conv_rhs => enter [2, 1, 2, 2]; rw [hΔ_eq]
        rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
          dotProduct_mulVec_symm_p2 hM₀_symm e_v.ofLp (U_lin n ω).ofLp]
        ring
      have hb1 : |(Δ_vec n ω).ofLp ⬝ᵥ ((Mtil n ω - M₀) *ᵥ (Δ_vec n ω).ofLp)| ≤
          δ_s * (C_U + 1) ^ 2 := by
        have h1 := quadForm_abs_le_frobenius_p2 (Mtil n ω - M₀) (Δ_vec n ω)
        have h2 : ‖Δ_vec n ω‖ ^ 2 ≤ (C_U + 1) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hΔ_norm.le 2
        calc |(Δ_vec n ω).ofLp ⬝ᵥ ((Mtil n ω - M₀) *ᵥ (Δ_vec n ω).ofLp)|
            ≤ ‖Mtil n ω - M₀‖ * ‖Δ_vec n ω‖ ^ 2 := h1
          _ ≤ δ_s * (C_U + 1) ^ 2 :=
              mul_le_mul hM_lt.le h2 (sq_nonneg _) hδ_pos.le
      have hbilin : ∀ u v : EuclideanSpace ℝ (Fin k),
          |u.ofLp ⬝ᵥ (M₀ *ᵥ v.ofLp)| ≤ ‖M₀‖ * ‖u‖ * ‖v‖ := fun u v => by
        have hin : u.ofLp ⬝ᵥ (M₀ *ᵥ v.ofLp) = ⟪u, WithLp.toLp 2 (M₀ *ᵥ v.ofLp)⟫ := by
          rw [PiLp.inner_apply]
          simp only [RCLike.inner_apply, conj_trivial, dotProduct]
          exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
        rw [hin]
        calc |⟪u, WithLp.toLp 2 (M₀ *ᵥ v.ofLp)⟫|
            ≤ ‖u‖ * ‖WithLp.toLp 2 (M₀ *ᵥ v.ofLp)‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖u‖ * (‖M₀‖ * ‖v‖) :=
              mul_le_mul_of_nonneg_left (frobenius_mulVec_norm_le M₀ v) (norm_nonneg u)
          _ = ‖M₀‖ * ‖u‖ * ‖v‖ := by ring
      have hb2 : |e_v.ofLp ⬝ᵥ (M₀ *ᵥ (Δ_vec n ω).ofLp)| ≤ ‖M₀‖ * δ_s * (C_U + 1) := by
        calc |e_v.ofLp ⬝ᵥ (M₀ *ᵥ (Δ_vec n ω).ofLp)|
            ≤ ‖M₀‖ * ‖e_v‖ * ‖Δ_vec n ω‖ := hbilin e_v (Δ_vec n ω)
          _ ≤ ‖M₀‖ * δ_s * (C_U + 1) := by
              have h1 := mul_le_mul_of_nonneg_left hΔ_lt.le (norm_nonneg M₀)
              exact mul_le_mul h1 hΔ_norm.le (norm_nonneg _) (by positivity)
      have hb3 : |(U_lin n ω).ofLp ⬝ᵥ (M₀ *ᵥ e_v.ofLp)| ≤ ‖M₀‖ * δ_s * (C_U + 1) := by
        calc |(U_lin n ω).ofLp ⬝ᵥ (M₀ *ᵥ e_v.ofLp)|
            ≤ ‖M₀‖ * ‖U_lin n ω‖ * ‖e_v‖ := hbilin (U_lin n ω) e_v
          _ ≤ ‖M₀‖ * (C_U + 1) * δ_s := by
              have hU_le : ‖U_lin n ω‖ ≤ C_U + 1 := by linarith
              have h1 := mul_le_mul_of_nonneg_left hU_le (norm_nonneg M₀)
              exact mul_le_mul h1 hΔ_lt.le (norm_nonneg _) (by positivity)
          _ = ‖M₀‖ * δ_s * (C_U + 1) := by ring
      have htot_lt : |(Δ_vec n ω).ofLp ⬝ᵥ (Mtil n ω *ᵥ (Δ_vec n ω).ofLp) - qf_main n ω| < ε := by
        rw [hsplit_qf]
        refine ((abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))).trans_lt ?_
        have hsum_le : δ_s * (C_U + 1) ^ 2 + 2 * (‖M₀‖ * δ_s * (C_U + 1)) <
            δ_s * K_den := by
          dsimp [K_den]
          have hCU1 : 1 ≤ C_U + 1 := by linarith
          have hinner : (C_U + 1) ^ 2 + 2 * (‖M₀‖ * (C_U + 1)) <
              4 * (‖M₀‖ + 1) * (C_U + 1) ^ 2 := by
            have hM_mul : ‖M₀‖ * (C_U + 1) ≤ ‖M₀‖ * (C_U + 1) ^ 2 :=
              mul_le_mul_of_nonneg_left (by nlinarith [hCU1]) (norm_nonneg M₀)
            nlinarith [norm_nonneg M₀, hCU1, hM_mul]
          calc δ_s * (C_U + 1) ^ 2 + 2 * (‖M₀‖ * δ_s * (C_U + 1))
              = δ_s * ((C_U + 1) ^ 2 + 2 * (‖M₀‖ * (C_U + 1))) := by ring
            _ < δ_s * (4 * (‖M₀‖ + 1) * (C_U + 1) ^ 2) :=
              mul_lt_mul_of_pos_left hinner hδ_pos
        have hK_le : δ_s * K_den ≤ ε := by
          calc δ_s * K_den ≤ (ε / K_den) * K_den := mul_le_mul_of_nonneg_right hδ_le_e hK_pos.le
            _ = ε := div_mul_cancel₀ ε hK_pos.ne'
        linarith [hb1, hb2, hb3, hsum_le, hK_le]
      have hge_ε : ε ≤ |(Δ_vec n ω).ofLp ⬝ᵥ (Mtil n ω *ᵥ (Δ_vec n ω).ofLp) - qf_main n ω| := by
        simpa [Real.norm_eq_abs] using hω
      linarith
    calc P {ω | ε ≤ ‖((Δ_vec n ω).ofLp ⬝ᵥ (Mtil n ω *ᵥ (Δ_vec n ω).ofLp) -
            qf_main n ω) - 0‖}
        ≤ (P {ω | M₁ < ‖Real.sqrt (n : ℝ) • (β_til n ω - β)‖} +
            P {ω | δ_s ≤ ‖Δ_vec n ω - U_lin n ω‖}) +
            P {ω | δ_s ≤ ‖Mtil n ω - M₀‖} :=
          (measure_mono hsub).trans
            ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
      _ ≤ (ENNReal.ofReal (η.toReal / 3) + ENNReal.ofReal (η.toReal / 3)) +
            ENNReal.ofReal (η.toReal / 3) := by
          have hd_n' : P {ω | δ_s ≤ ‖Δ_vec n ω - U_lin n ω‖} < ENNReal.ofReal (η.toReal / 3) := by
            simpa only [sub_zero] using hd_n
          exact add_le_add (add_le_add hb_n.le hd_n'.le) hm_n.le
      _ = ENNReal.ofReal η.toReal := by
          rw [← ENNReal.ofReal_add hη3_pos.le hη3_pos.le,
            ← ENNReal.ofReal_add (by positivity) hη3_pos.le]
          congr 1; ring
      _ ≤ η := ENNReal.ofReal_toReal_le
  -- Exact identity on {Mtil.PosDef}: J̃(β_cgmm) - J̃(β̃_gmm) = Δ_vec ⬝ᵥ (Mtil *ᵥ Δ_vec)
  obtain ⟨lam_M, hlamM_pos, hM₀_lb⟩ := (by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨1, zero_lt_one, fun u => by simp [Subsingleton.elim u 0]⟩
    · let qfM : EuclideanSpace ℝ (Fin k) → ℝ := fun u => u.ofLp ⬝ᵥ (M₀ *ᵥ u.ofLp)
      have hcont : Continuous qfM := by
        simp only [qfM, dotProduct, Matrix.mulVec]
        exact continuous_finsetSum Finset.univ fun a _ =>
          (PiLp.continuous_apply 2 _ a).mul
            (continuous_finsetSum Finset.univ fun b _ =>
              continuous_const.mul (PiLp.continuous_apply 2 _ b))
      obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin k)) 1).exists_isMinOn
        ⟨EuclideanSpace.single ⟨0, hk⟩ 1, by simp⟩ hcont.continuousOn
      have hu₀_norm : ‖u₀‖ = 1 := by simpa using hu₀_mem
      have hu₀_ne : u₀.ofLp ≠ 0 := fun h0 => by
        have : u₀ = 0 := by ext a; exact congrFun h0 a
        simp [this] at hu₀_norm
      have hl_pos : 0 < qfM u₀ := by simpa [qfM, star_trivial] using hK_pd.dotProduct_mulVec_pos hu₀_ne
      refine ⟨qfM u₀, hl_pos, fun u => ?_⟩
      by_cases hu : u = 0
      · simp [hu, qfM]
      · have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
        have hmin_v : qfM u₀ ≤ qfM ((‖u‖)⁻¹ • u) :=
          hu₀_min (show (‖u‖)⁻¹ • u ∈ Metric.sphere 0 1 by
            simp [norm_smul, inv_mul_cancel₀ hun.ne'])
        have hsc : qfM ((‖u‖)⁻¹ • u) = (‖u‖ ^ 2)⁻¹ * qfM u := by
          dsimp [qfM]
          change ((‖u‖)⁻¹ • u.ofLp) ⬝ᵥ (M₀ *ᵥ ((‖u‖)⁻¹ • u.ofLp)) = _
          rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
          ring
        rw [hsc] at hmin_v
        have hsq_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos hun
        calc qfM u₀ * ‖u‖ ^ 2 ≤ ((‖u‖ ^ 2)⁻¹ * qfM u) * ‖u‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hmin_v hsq_pos.le
          _ = qfM u := by field_simp [hsq_pos.ne']
    : ∃ lam_M : ℝ, 0 < lam_M ∧ ∀ u : EuclideanSpace ℝ (Fin k),
        lam_M * ‖u‖ ^ 2 ≤ u.ofLp ⬝ᵥ (M₀ *ᵥ u.ofLp))
  have hJ_gap_eq_qf : TendstoInMeasure P
      (fun n ω => (gmmCriterion Y X Z Wtil (β_cgmm n ω) n ω -
        gmmJStatistic Y X Z Ωtilde Ωtilde n ω) -
        (Δ_vec n ω).ofLp ⬝ᵥ (Mtil n ω *ᵥ (Δ_vec n ω).ofLp))
      atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hb := (tendstoInMeasure_iff_norm.mp hMtil_inm) (lam_M / 2) (half_pos hlamM_pos)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
      (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
    by_contra hnot
    have hclose : ‖Mtil n ω - M₀‖ < lam_M / 2 := not_le.mp hnot
    have hM_pd_ω : (Mtil n ω).PosDef := by
      have hherm : (Mtil n ω).IsHermitian := by
        rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
        exact (hMtil_symm n ω).eq
      refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun x hx => ?_
      let u : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 x
      have hu_ne : u ≠ 0 := fun h0 => hx (funext fun a => congrArg (fun v => v a) h0)
      have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
      have herr := (quadForm_abs_le_frobenius_p2 (Mtil n ω - M₀) u).trans
        (mul_le_mul_of_nonneg_right hclose.le hu_pos.le)
      have hsp : u.ofLp ⬝ᵥ (Mtil n ω *ᵥ u.ofLp) =
          u.ofLp ⬝ᵥ (M₀ *ᵥ u.ofLp) + u.ofLp ⬝ᵥ ((Mtil n ω - M₀) *ᵥ u.ofLp) := by
        rw [Matrix.sub_mulVec, dotProduct_sub, add_sub_cancel]
      rw [star_trivial]
      change 0 < u.ofLp ⬝ᵥ (Mtil n ω *ᵥ u.ofLp)
      rw [hsp]
      linarith [hM₀_lb u, (abs_le.mp herr).1, mul_pos (half_pos hlamM_pos) hu_pos]
    have hdecomp := gmmCriterion_eq_add_mdCriterion Y X Z Wtil n ω (hWtil_symm n ω) hM_pd_ω
      (β_cgmm n ω)
    have hmd_eq : Ch08.mdCriterion n (Mtil n ω) (β_til n ω).ofLp (β_cgmm n ω).ofLp =
        (Δ_vec n ω).ofLp ⬝ᵥ (Mtil n ω *ᵥ (Δ_vec n ω).ofLp) := by
      dsimp only [Ch08.mdCriterion, Δ_vec]
      have hneg : (β_til n ω).ofLp - (β_cgmm n ω).ofLp = -((β_cgmm n ω - β_til n ω).ofLp) := by
        ext a; simp
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg n)
      rw [hneg, WithLp.ofLp_smul, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg,
        Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, hsq]
    have hzero : (gmmCriterion Y X Z Wtil (β_cgmm n ω) n ω -
        gmmJStatistic Y X Z Ωtilde Ωtilde n ω) -
        (Δ_vec n ω).ofLp ⬝ᵥ (Mtil n ω *ᵥ (Δ_vec n ω).ofLp) = 0 := by
      dsimp [gmmJStatistic]
      rw [hdecomp, hmd_eq]; ring
    simp [hzero, hε.not_ge] at hω
  -- Combine: D_n - qf_main = [J̃(β_cgmm) - J̃(β̃) - Δᵀ Mtil Δ] + [Δᵀ Mtil Δ - qf_main] + [J̃(β̃) - Ĵ(β̂)] →p 0
  let rem_D : ℕ → Ω → ℝ := fun n ω =>
    gmmDistanceStatistic Y X Z Ωhat Ωtilde β_cgmm n ω - qf_main n ω
  have hrem_D_inm : TendstoInMeasure P rem_D atTop (fun _ => 0) := by
    let add3 : ℝ × (ℝ × ℝ) → ℝ := fun p => p.1 + p.2.1 + p.2.2
    have ha_cont : Continuous add3 :=
      ((continuous_fst).add (continuous_fst.comp continuous_snd)).add
        (continuous_snd.comp continuous_snd)
    have hm := tendstoInMeasure_comp_continuousAt_const (h := add3) ha_cont.continuousAt
      (tendstoInMeasure_prodMk_const hJ_gap_eq_qf
        (tendstoInMeasure_prodMk_const hqf_diff_inm hJ_base_diff))
    have h0 : add3 (0, (0, 0)) = 0 := by simp [add3]
    rw [h0] at hm
    exact hm.congr (fun n => Eventually.of_forall fun ω => by
      dsimp [add3, rem_D, gmmDistanceStatistic, gmmJStatistic, Wtil]; ring)
      (Eventually.of_forall fun _ => rfl)
  have hD_aem : ∀ n, AEMeasurable (gmmDistanceStatistic Y X Z Ωhat Ωtilde β_cgmm n) P := fun n =>
    (aemeasurable_gmmCriterion_inv h hΩtilde_aem hc_aem n).sub
      (aemeasurable_gmmCriterion_inv h hΩhat_aem
        (theorem_13_3.{_, 0} h (fun m => aemeasurable_mat_inv_p2 (hΩhat_aem m))
          (tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
            (Ch07.continuousAt_inv_of_posDef h.posDef_Ω) hΩhat_inm)
          h.posDef_Ω.inv).2.2.1 n)
  have hrem_D_aem : ∀ n, AEMeasurable (rem_D n) P :=
    fun n => (hD_aem n).sub (hqf_clt.forall_aemeasurable n)
  have htot := hqf_clt.add_of_tendstoInMeasure_const hrem_D_inm hrem_D_aem
  have hlhs : (fun n => qf_main n + rem_D n) = gmmDistanceStatistic Y X Z Ωhat Ωtilde β_cgmm := by
    ext n ω; simp [rem_D]
  have hrhs : (fun z : EuclideanSpace ℝ (Fin k) => (g_qf ∘ L_R) z + 0) = g_qf ∘ L_R := by
    ext z; simp
  rw [hlhs, hrhs] at htot
  -- Identify law of g_qf ∘ L_R under P_β with chiSquared q
  have hg_qf_eq : g_qf = fun z => ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) H⁻¹ z⟫ := by
    ext z; rw [Matrix.inner_toEuclideanCLM]
  have hmap_eq : P_β.map (g_qf ∘ L_R) = P'.map Q_lim := by
    rw [← Measure.map_map hg_qf_cont.measurable L_R.continuous.measurable, hLR_law, hg_qf_eq,
      StatLean.HypothesisTesting.multivariateGaussian_map_inner_inv_eq_chiSquared hq hH_pd,
      hQ_lim.map_eq]
  have : IsProbabilityMeasure (P_β.map (g_qf ∘ L_R)) :=
    isProbabilityMeasure_map_of_aemeasurable htot.aemeasurable_limit
  have : IsProbabilityMeasure (P'.map Q_lim) :=
    isProbabilityMeasure_map_of_aemeasurable hQ_lim.aemeasurable
  refine ⟨htot.forall_aemeasurable, hQ_lim.aemeasurable, ?_⟩
  have hpt : (⟨P_β.map (g_qf ∘ L_R), inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨P'.map Q_lim, inferInstance⟩ := Subtype.ext hmap_eq
  rw [← hpt]
  exact htot.tendsto

/-- ECON Theorem 13.12.
GMM Distance Test Asymptotic Chi-Square Distribution and Size: under `0 < q`,
`Ch12.Assumption12_2 P Y X Z β`, consistent efficient covariance estimators `Ωhat_n →p Ω` and
symmetric `Ωtilde_n →p Ω`, `ContDiffAt ℝ 1 r β`, `Ch07.Assumption7_3 r β`, and `H₀ : r β = θ₀`,
for any a.e.-measurable constrained GMM estimator sequence `β_cgmm` minimizing
`gmmCriterion Y X Z Ωtilde⁻¹` on `{b | r b = θ₀}`:
1. `gmmDistanceStatistic Y X Z Ωhat Ωtilde β_cgmm →d chiSquared q`.
2. For `α = 1 - cdf (chiSquared q) c`, `P.real {ω | c < D_n ω} → α` (asymptotic size `α`). -/
theorem theorem_13_12 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k ℓ q : ℕ} (hq : 0 < q)
    {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)} {β : EuclideanSpace ℝ (Fin k)}
    (h : Ch12.Assumption12_2 P Y X Z β)
    {Ωhat Ωtilde : ℕ → Ω → Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hΩhat_aem : ∀ n, AEMeasurable (Ωhat n) P)
    (hΩtilde_aem : ∀ n, AEMeasurable (Ωtilde n) P)
    (hΩtilde_symm : ∀ n ω, (Ωtilde n ω).IsSymm)
    (hΩhat_inm : TendstoInMeasure P Ωhat atTop
      (fun _ => Ch12.scoreCov2SLS P (Y 0) (X 0) (Z 0) β))
    (hΩtilde_inm : TendstoInMeasure P Ωtilde atTop
      (fun _ => Ch12.scoreCov2SLS P (Y 0) (X 0) (Z 0) β))
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)}
    (hr_cd : ContDiffAt ℝ 1 r β)
    (hr : Ch07.Assumption7_3 r β)
    {θ₀ : EuclideanSpace ℝ (Fin q)} (hH₀ : r β = θ₀)
    {β_cgmm : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (hc_aem : ∀ n, AEMeasurable (β_cgmm n) P)
    (hc_feas : ∀ n ω, r (β_cgmm n ω) = θ₀)
    (hc_min : ∀ n ω (b : EuclideanSpace ℝ (Fin k)), r b = θ₀ →
      gmmCriterion Y X Z (fun m ω' => (Ωtilde m ω')⁻¹) (β_cgmm n ω) n ω ≤
        gmmCriterion Y X Z (fun m ω' => (Ωtilde m ω')⁻¹) b n ω) :
    (∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
      {Q_lim : Ω' → ℝ},
      HasLaw Q_lim (StatLean.MultipleTesting.chiSquared q) P' →
      TendstoInDistribution (gmmDistanceStatistic Y X Z Ωhat Ωtilde β_cgmm)
        atTop Q_lim (fun _ => P) P') ∧
    (∀ {c α : ℝ}, α = 1 - ProbabilityTheory.cdf (StatLean.MultipleTesting.chiSquared q) c →
      Tendsto (fun n => P.real {ω | c < gmmDistanceStatistic Y X Z Ωhat Ωtilde β_cgmm n ω})
        atTop (𝓝 α)) := by
  refine ⟨fun hQ => distance_clt_law hq h hΩhat_aem hΩtilde_aem hΩtilde_symm
      hΩhat_inm hΩtilde_inm hr_cd hr hH₀ hc_aem hc_feas hc_min hQ,
    fun {c α} hα => ?_⟩
  have : NeZero q := ⟨hq.ne'⟩
  have hQ_id : HasLaw (id : ℝ → ℝ) (StatLean.MultipleTesting.chiSquared q)
      (StatLean.MultipleTesting.chiSquared q) := ⟨aemeasurable_id, Measure.map_id⟩
  exact tendsto_probReal_gt_of_tendstoInDistribution_chiSquared
    (distance_clt_law hq h hΩhat_aem hΩtilde_aem hΩtilde_symm
      hΩhat_inm hΩtilde_inm hr_cd hr hH₀ hc_aem hc_feas hc_min hQ_id) hα

/-- ECON Theorem 13.12.
GMM distance test with a constrained minimizer that exists only with probability tending to one:
the hypotheses of `theorem_13_12`, except that feasibility `r (β_cgmm n ω) = θ₀`, the constrained
minimization of `gmmCriterion Y X Z Ωtilde⁻¹` on `{b | r b = θ₀}`, and the symmetry of
`Ωtilde n ω` are required only for `ω ∈ A n`, where the `A n` are measurable with
`P (A n)ᶜ → 0`. Then
1. `gmmDistanceStatistic Y X Z Ωhat Ωtilde β_cgmm →d chiSquared q`, and
2. `P.real {ω | c < D_n ω} → α` for `α = 1 - cdf (chiSquared q) c` (asymptotic size `α`). -/
theorem theorem_13_12_eventually {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {k ℓ q : ℕ} (hq : 0 < q)
    {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)} {β : EuclideanSpace ℝ (Fin k)}
    (h : Ch12.Assumption12_2 P Y X Z β)
    {Ωhat Ωtilde : ℕ → Ω → Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hΩhat_aem : ∀ n, AEMeasurable (Ωhat n) P)
    (hΩtilde_aem : ∀ n, AEMeasurable (Ωtilde n) P)
    (hΩhat_inm : TendstoInMeasure P Ωhat atTop
      (fun _ => Ch12.scoreCov2SLS P (Y 0) (X 0) (Z 0) β))
    (hΩtilde_inm : TendstoInMeasure P Ωtilde atTop
      (fun _ => Ch12.scoreCov2SLS P (Y 0) (X 0) (Z 0) β))
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)}
    (hr_cd : ContDiffAt ℝ 1 r β)
    (hr : Ch07.Assumption7_3 r β)
    {θ₀ : EuclideanSpace ℝ (Fin q)} (hH₀ : r β = θ₀)
    {β_cgmm : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (hc_aem : ∀ n, AEMeasurable (β_cgmm n) P)
    {A : ℕ → Set Ω} (hA_meas : ∀ n, MeasurableSet (A n))
    (hA_prob : Tendsto (fun n => P (A n)ᶜ) atTop (𝓝 0))
    (hΩtilde_symm : ∀ n, ∀ ω ∈ A n, (Ωtilde n ω).IsSymm)
    (hc_feas : ∀ n, ∀ ω ∈ A n, r (β_cgmm n ω) = θ₀)
    (hc_min : ∀ n, ∀ ω ∈ A n, ∀ b : EuclideanSpace ℝ (Fin k), r b = θ₀ →
      gmmCriterion Y X Z (fun m ω' => (Ωtilde m ω')⁻¹) (β_cgmm n ω) n ω ≤
        gmmCriterion Y X Z (fun m ω' => (Ωtilde m ω')⁻¹) b n ω) :
    (∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
      {Q_lim : Ω' → ℝ},
      HasLaw Q_lim (StatLean.MultipleTesting.chiSquared q) P' →
      TendstoInDistribution (gmmDistanceStatistic Y X Z Ωhat Ωtilde β_cgmm)
        atTop Q_lim (fun _ => P) P') ∧
    (∀ {c α : ℝ}, α = 1 - ProbabilityTheory.cdf (StatLean.MultipleTesting.chiSquared q) c →
      Tendsto (fun n => P.real {ω | c < gmmDistanceStatistic Y X Z Ωhat Ωtilde β_cgmm n ω})
        atTop (𝓝 α)) := by
  classical
  -- Modified weight (`0` off `A n`) and modified estimator (`β` off `A n`)
  obtain ⟨Ωt', hΩt'⟩ : ∃ f : ℕ → Ω → Matrix (Fin ℓ) (Fin ℓ) ℝ,
      f = fun n => (A n).indicator (Ωtilde n) := ⟨_, rfl⟩
  obtain ⟨βc', hβc'⟩ : ∃ f : ℕ → Ω → EuclideanSpace ℝ (Fin k),
      f = fun n ω => β + (A n).indicator (fun ω' => β_cgmm n ω' - β) ω := ⟨_, rfl⟩
  have hΩt'_on : ∀ n ω, ω ∈ A n → Ωt' n ω = Ωtilde n ω := fun n ω hω => by
    rw [hΩt']; exact Set.indicator_of_mem hω _
  have hΩt'_off : ∀ n ω, ω ∉ A n → Ωt' n ω = 0 := fun n ω hω => by
    rw [hΩt']; exact Set.indicator_of_notMem hω _
  have hβc'_on : ∀ n ω, ω ∈ A n → βc' n ω = β_cgmm n ω := fun n ω hω => by
    rw [hβc']; simp only [Set.indicator_of_mem hω]; abel
  have hβc'_off : ∀ n ω, ω ∉ A n → βc' n ω = β := fun n ω hω => by
    rw [hβc']; simp only [Set.indicator_of_notMem hω, add_zero]
  have hΩt'_aem : ∀ n, AEMeasurable (Ωt' n) P := fun n => by
    rw [hΩt']; exact (hΩtilde_aem n).indicator (hA_meas n)
  have hβc'_aem : ∀ n, AEMeasurable (βc' n) P := fun n => by
    rw [hβc']
    exact aemeasurable_const.add (((hc_aem n).sub aemeasurable_const).indicator (hA_meas n))
  have hΩt'_symm : ∀ n ω, (Ωt' n ω).IsSymm := fun n ω => by
    by_cases hω : ω ∈ A n
    · rw [hΩt'_on n ω hω]; exact hΩtilde_symm n ω hω
    · rw [hΩt'_off n ω hω]; exact Matrix.isSymm_zero
  have hΩt'_inm : TendstoInMeasure P Ωt' atTop
      (fun _ => Ch12.scoreCov2SLS P (Y 0) (X 0) (Z 0) β) := by
    intro ε hε
    have h2 := (hΩtilde_inm ε hε).add hA_prob
    rw [add_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
      (fun _ => zero_le) fun n => ?_
    refine (measure_mono ?_).trans (measure_union_le _ _)
    intro ω hω
    by_cases hωA : ω ∈ A n
    · refine Or.inl ?_
      have he : Ωt' n ω = Ωtilde n ω := hΩt'_on n ω hωA
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rwa [he] at hω
    · exact Or.inr hωA
  have hc'_feas : ∀ n ω, r (βc' n ω) = θ₀ := fun n ω => by
    by_cases hω : ω ∈ A n
    · rw [hβc'_on n ω hω]; exact hc_feas n ω hω
    · rw [hβc'_off n ω hω]; exact hH₀
  have hc'_min : ∀ n ω (b : EuclideanSpace ℝ (Fin k)), r b = θ₀ →
      gmmCriterion Y X Z (fun m ω' => (Ωt' m ω')⁻¹) (βc' n ω) n ω ≤
        gmmCriterion Y X Z (fun m ω' => (Ωt' m ω')⁻¹) b n ω := fun n ω b hb => by
    by_cases hω : ω ∈ A n
    · have hmin := hc_min n ω hω b hb
      simp only [gmmCriterion] at hmin ⊢
      rw [hΩt'_on n ω hω, hβc'_on n ω hω]
      exact hmin
    · simp only [gmmCriterion]
      rw [hΩt'_off n ω hω, Matrix.inv_zero]
      simp
  -- The modified statistic agrees with `D` on `A n`
  have hdiff_on : ∀ n ω, ω ∈ A n →
      gmmDistanceStatistic Y X Z Ωhat Ωtilde β_cgmm n ω =
        gmmDistanceStatistic Y X Z Ωhat Ωt' βc' n ω := fun n ω hω => by
    simp only [gmmDistanceStatistic, gmmCriterion]
    rw [hΩt'_on n ω hω, hβc'_on n ω hω]
  have hsub_inm : TendstoInMeasure P
      (gmmDistanceStatistic Y X Z Ωhat Ωtilde β_cgmm -
        gmmDistanceStatistic Y X Z Ωhat Ωt' βc') atTop 0 := by
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hA_prob
      (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
    intro hωA
    have h0 := hdiff_on n ω hωA
    simp only [Set.mem_ofPred_eq, Pi.sub_apply, Pi.zero_apply, h0, sub_self, edist_self] at hω
    exact absurd hω (not_le.mpr hε)
  have : NeZero q := ⟨hq.ne'⟩
  have hQ_id : HasLaw (id : ℝ → ℝ) (StatLean.MultipleTesting.chiSquared q)
      (StatLean.MultipleTesting.chiSquared q) := ⟨aemeasurable_id, Measure.map_id⟩
  have h12_0 := theorem_13_12.{_, 0} hq h hΩhat_aem hΩt'_aem hΩt'_symm hΩhat_inm hΩt'_inm
    hr_cd hr hH₀ hβc'_aem hc'_feas hc'_min
  have hD_aem : ∀ n, AEMeasurable (gmmDistanceStatistic Y X Z Ωhat Ωtilde β_cgmm n) P := by
    intro n
    have h1 := aemeasurable_gmmCriterion_inv h hΩtilde_aem hc_aem n
    have h2 := aemeasurable_gmmCriterion_inv h hΩt'_aem hβc'_aem n
    have h3 := (h12_0.1 hQ_id).forall_aemeasurable n
    have heq : gmmDistanceStatistic Y X Z Ωhat Ωtilde β_cgmm n = fun ω =>
        gmmDistanceStatistic Y X Z Ωhat Ωt' βc' n ω +
          (gmmCriterion Y X Z (fun m ω' => (Ωtilde m ω')⁻¹) (β_cgmm n ω) n ω -
            gmmCriterion Y X Z (fun m ω' => (Ωt' m ω')⁻¹) (βc' n ω) n ω) := by
      funext ω; simp only [gmmDistanceStatistic]; ring
    rw [heq]
    exact h3.add (h1.sub h2)
  refine ⟨fun hQ => tendstoInDistribution_of_tendstoInMeasure_sub _ _
      ((theorem_13_12 hq h hΩhat_aem hΩt'_aem hΩt'_symm hΩhat_inm hΩt'_inm
        hr_cd hr hH₀ hβc'_aem hc'_feas hc'_min).1 hQ) hsub_inm hD_aem,
    fun {c α} hα => ?_⟩
  exact tendsto_probReal_gt_of_tendstoInDistribution_chiSquared
    (tendstoInDistribution_of_tendstoInMeasure_sub _ _ (h12_0.1 hQ_id) hsub_inm hD_aem) hα

/-! ### Theorem 13.13 (Finite-Sample Non-Negativity and Linear Distance = Wald Equality) -/

/-- ECON Theorem 13.13.
Finite-Sample Properties of the GMM Distance Statistic under a Common Weight Matrix (`Ωtilde = Ωhat`):
1. General deterministic non-negativity: for any criterion `J : Θ → ℝ` and unconstrained global
   minimizer `β_gmm` (`∀ b, J β_gmm ≤ J b`), `0 ≤ J β_cgmm - J β_gmm` for every `β_cgmm`.
2. Linear-hypothesis exact equality (`D = W`): in the linear IV model with `1 ≤ n`, `Ωhat.PosDef`,
   `Function.Injective (Zᵀ * X).mulVec`, and `Function.Injective R.mulVec`, setting
   `Qhat := n⁻¹ • (Zᵀ * X)`, `Vhat := (Qhatᵀ * Ωhat⁻¹ * Qhat)⁻¹` (13.11), `βhat := gmmLinMat X Z Y Ωhat⁻¹`,
   and `βc := Ch08.emdBeta Vhat R c βhat` (13.19),
   `gmmCriterionMat X Z Y Ωhat⁻¹ βc - gmmCriterionMat X Z Y Ωhat⁻¹ βhat = n * ((Rᵀ *ᵥ βhat - c) ⬝ᵥ ((Rᵀ * Vhat * R)⁻¹ *ᵥ (Rᵀ *ᵥ βhat - c)))`. -/
theorem theorem_13_13 :
    (∀ {Θ : Type*} (J : Θ → ℝ) (β_gmm β_cgmm : Θ),
      (∀ b : Θ, J β_gmm ≤ J b) → 0 ≤ J β_cgmm - J β_gmm) ∧
    (∀ {n k ℓ q : ℕ} (_hn : 1 ≤ n)
      (X : Matrix (Fin n) (Fin k) ℝ) (Z : Matrix (Fin n) (Fin ℓ) ℝ) (Y : Fin n → ℝ)
      (Ωhat : Matrix (Fin ℓ) (Fin ℓ) ℝ) (R : Matrix (Fin k) (Fin q) ℝ) (c : Fin q → ℝ),
      Ωhat.PosDef →
      Function.Injective (Zᵀ * X).mulVec →
      Function.Injective R.mulVec →
      let Qhat : Matrix (Fin ℓ) (Fin k) ℝ := (n : ℝ)⁻¹ • (Zᵀ * X)
      let Vhat : Matrix (Fin k) (Fin k) ℝ := (Qhatᵀ * Ωhat⁻¹ * Qhat)⁻¹
      let βhat := gmmLinMat X Z Y Ωhat⁻¹
      let βc := Ch08.emdBeta Vhat R c βhat
      gmmCriterionMat X Z Y Ωhat⁻¹ βc - gmmCriterionMat X Z Y Ωhat⁻¹ βhat =
        (n : ℝ) * ((Rᵀ *ᵥ βhat - c) ⬝ᵥ ((Rᵀ * Vhat * R)⁻¹ *ᵥ (Rᵀ *ᵥ βhat - c)))) := by
  refine ⟨fun J β_gmm β_cgmm hmin => sub_nonneg.mpr (hmin β_cgmm), ?_⟩
  intro n k ℓ q hn X Z Y Ωhat R c hΩ hinjX hR Qhat Vhat βhat βc
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn2_ne : (n : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hn_ne
  have hn2_inv_ne : ((n : ℝ) ^ 2)⁻¹ ≠ 0 := inv_ne_zero hn2_ne
  have hM_pd : (Xᵀ * Z * Ωhat⁻¹ * Zᵀ * X).PosDef := (theorem_13_1 X Z Y Ωhat⁻¹ hΩ.inv hinjX).1
  obtain ⟨_, _, hMinv, hc_eq⟩ :=
    result_13_15_efficient_linearly_constrained_gmm hn X Z Y Ωhat R c hΩ hinjX hR
  have hβc_eq : βc = cgmmLinMat X Z Y Ωhat⁻¹ R c := hc_eq.symm
  have hJ_eq := (result_13_15_closed_form_linearly_constrained X Z Y Ωhat⁻¹ R c
    (isSymm_of_posDef_p2 hΩ.inv) hM_pd hR).2.2.1
  rw [hβc_eq, hJ_eq, add_sub_cancel_left, hMinv]
  have hsc : Rᵀ * (((n : ℝ) ^ 2)⁻¹ • Vhat) * R = ((n : ℝ) ^ 2)⁻¹ • (Rᵀ * Vhat * R) := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [hsc, Ch07.matrix_smul_inv hn2_inv_ne, inv_inv, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, ← mul_assoc]
  have hn_sc : (n : ℝ)⁻¹ * (n : ℝ) ^ 2 = (n : ℝ) := by field_simp [hn_ne]
  rw [hn_sc]

/-- ECON Theorem 13.13.
Finite-sample non-negativity of the GMM distance statistic under a common weight matrix
(`Ωtilde = Ωhat`), stated for the chapter's `gmmDistanceStatistic`: if `(Ωhat n ω).PosDef` and
the sample cross-moment `Q̂_{ZX} = Ch12.sampleCrossMat Z X n ω` has full column rank, then
`0 ≤ gmmDistanceStatistic Y X Z Ωhat Ωhat β_cgmm n ω` for every candidate `β_cgmm`
(no minimization or feasibility of `β_cgmm` is needed, because `gmmEstimator` is the global
minimizer of the common criterion). -/
theorem theorem_13_13_distance_nonneg {Ω : Type*} {k ℓ : ℕ}
    (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ))
    (Ωhat : ℕ → Ω → Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (β_cgmm : ℕ → Ω → EuclideanSpace ℝ (Fin k)) (n : ℕ) (ω : Ω)
    (hΩ_pd : (Ωhat n ω).PosDef)
    (hQ_inj : Function.Injective (Ch12.sampleCrossMat Z X n ω).mulVec) :
    0 ≤ gmmDistanceStatistic Y X Z Ωhat Ωhat β_cgmm n ω := by
  have hQT : (Ch12.sampleCrossMat Z X n ω)ᵀ = Ch12.sampleCrossMat X Z n ω := by
    ext a c; simp [Ch12.sampleCrossMat, Matrix.sum_apply, mul_comm]
  have hΩ_symm : (Ωhat n ω)ᵀ = Ωhat n ω := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact hΩ_pd.isHermitian
  have hW_symm : ((Ωhat n ω)⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hΩ_symm]
  have hM_pd : (Ch12.sampleCrossMat X Z n ω * (Ωhat n ω)⁻¹ *
      Ch12.sampleCrossMat Z X n ω).PosDef := by
    have hpd := hΩ_pd.inv.conjTranspose_mul_mul_same hQ_inj
    rwa [conjTranspose_eq_transpose_of_trivial, hQT] at hpd
  have hdec : gmmCriterion Y X Z (fun m ω' => (Ωhat m ω')⁻¹) (β_cgmm n ω) n ω =
      gmmCriterion Y X Z (fun m ω' => (Ωhat m ω')⁻¹)
          (gmmEstimator Y X Z (fun m ω' => (Ωhat m ω')⁻¹) n ω) n ω +
        Ch08.mdCriterion n
          (Ch12.sampleCrossMat X Z n ω * (Ωhat n ω)⁻¹ * Ch12.sampleCrossMat Z X n ω)
          (gmmEstimator Y X Z (fun m ω' => (Ωhat m ω')⁻¹) n ω).ofLp (β_cgmm n ω).ofLp :=
    gmmCriterion_eq_add_mdCriterion Y X Z (fun m ω' => (Ωhat m ω')⁻¹) n ω hW_symm hM_pd
      (β_cgmm n ω)
  unfold gmmDistanceStatistic
  rw [hdec, add_sub_cancel_left]
  unfold Ch08.mdCriterion
  have hq := hM_pd.posSemidef.dotProduct_mulVec_nonneg
    ((gmmEstimator Y X Z (fun m ω' => (Ωhat m ω')⁻¹) n ω).ofLp - (β_cgmm n ω).ofLp)
  rw [star_trivial] at hq
  exact mul_nonneg (Nat.cast_nonneg n) hq

/-- The finite-sample GMM distance statistic is nonnegative under common weights,
and equals the Wald statistic for linear restrictions in the stated full-rank model. -/
theorem theorem_13_13_common_weight :
    (∀ {Ω α : Type*} {k ℓ : ℕ}
      (g : α → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin ℓ))
      (data : ℕ → Ω → α) (W : ℕ → Ω → Matrix (Fin ℓ) (Fin ℓ) ℝ)
      (n : ℕ) (ω : Ω) (b bc : EuclideanSpace ℝ (Fin k)),
      (∀ x, nlGmmCriterion g data W b n ω ≤ nlGmmCriterion g data W x n ω) →
      0 ≤ (n : ℝ) * (nlGmmCriterion g data W bc n ω - nlGmmCriterion g data W b n ω)) ∧
    (∀ {Ω : Type*} {k ℓ : ℕ}
    (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ))
    (Ωhat : ℕ → Ω → Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (β_cgmm : ℕ → Ω → EuclideanSpace ℝ (Fin k)) (n : ℕ) (ω : Ω)
    (_ : (Ωhat n ω).PosDef)
    (_ : Function.Injective (Ch12.sampleCrossMat Z X n ω).mulVec),
    0 ≤ gmmDistanceStatistic Y X Z Ωhat Ωhat β_cgmm n ω) ∧
    (∀ {n k ℓ q : ℕ} (_hn : 1 ≤ n)
      (X : Matrix (Fin n) (Fin k) ℝ) (Z : Matrix (Fin n) (Fin ℓ) ℝ) (Y : Fin n → ℝ)
      (Ωhat : Matrix (Fin ℓ) (Fin ℓ) ℝ) (R : Matrix (Fin k) (Fin q) ℝ) (c : Fin q → ℝ),
      Ωhat.PosDef →
      Function.Injective (Zᵀ * X).mulVec →
      Function.Injective R.mulVec →
      let Qhat : Matrix (Fin ℓ) (Fin k) ℝ := (n : ℝ)⁻¹ • (Zᵀ * X)
      let Vhat : Matrix (Fin k) (Fin k) ℝ := (Qhatᵀ * Ωhat⁻¹ * Qhat)⁻¹
      let βhat := gmmLinMat X Z Y Ωhat⁻¹
      let βc := Ch08.emdBeta Vhat R c βhat
      gmmCriterionMat X Z Y Ωhat⁻¹ βc - gmmCriterionMat X Z Y Ωhat⁻¹ βhat =
        (n : ℝ) * ((Rᵀ *ᵥ βhat - c) ⬝ᵥ ((Rᵀ * Vhat * R)⁻¹ *ᵥ (Rᵀ *ᵥ βhat - c)))) :=
  ⟨fun _ _ _ _ _ _ _ hmin =>
      mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hmin _)),
    theorem_13_13_distance_nonneg, theorem_13_13.{0}.2⟩

/-! ### Theorem 13.14 (Hansen's Overidentification J Test) -/

private lemma hansen_j_clt_law {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {k ℓ : ℕ} (hkℓ : k < ℓ)
    {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)} {β : EuclideanSpace ℝ (Fin k)}
    (h : Ch12.Assumption12_2 P Y X Z β)
    {Ωhat Ωtilde : ℕ → Ω → Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hΩhat_aem : ∀ n, AEMeasurable (Ωhat n) P)
    (hΩtilde_aem : ∀ n, AEMeasurable (Ωtilde n) P)
    (hΩhat_inm : TendstoInMeasure P Ωhat atTop
      (fun _ => Ch12.scoreCov2SLS P (Y 0) (X 0) (Z 0) β))
    (hΩtilde_inm : TendstoInMeasure P Ωtilde atTop
      (fun _ => Ch12.scoreCov2SLS P (Y 0) (X 0) (Z 0) β))
    {Q_lim : Ω' → ℝ} (hQ_lim : HasLaw Q_lim (StatLean.MultipleTesting.chiSquared (ℓ - k)) P') :
    TendstoInDistribution (gmmJStatistic Y X Z Ωhat Ωtilde) atTop Q_lim (fun _ => P) P' := by
  set Q := Ch12.popCrossMat P (Z 0) (X 0)
  set Ω_mat := Ch12.scoreCov2SLS P (Y 0) (X 0) (Z 0) β
  obtain ⟨hR_pd, hR_symm, hRR, hRinv_sq⟩ := posDef_sqrt_props h.posDef_Ω
  set R_sq := CFC.sqrt Ω_mat
  have hR_det : IsUnit R_sq.det := (Matrix.isUnit_iff_isUnit_det _).mp hR_pd.isUnit
  have hRinv_symm : (R_sq⁻¹).IsSymm := isSymm_of_posDef_p2 hR_pd.inv
  have hQ_inj : Function.Injective Q.mulVec :=
    (Ch07.matrix_rank_eq_iff_injective_mulVec Q).mp h.rank_QZX
  set H : Matrix (Fin ℓ) (Fin k) ℝ := R_sq⁻¹ * Q
  have hH_inj : Function.Injective H.mulVec := by
    intro u v huv
    have h0 : (R_sq⁻¹ * Q) *ᵥ (u - v) = 0 := by
      dsimp [H] at huv; rw [Matrix.mulVec_sub, huv, sub_self]
    have h1 : R_sq *ᵥ ((R_sq⁻¹ * Q) *ᵥ (u - v)) = 0 := by rw [h0, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv R_sq hR_det,
      Matrix.one_mul] at h1
    exact sub_eq_zero.mp (hQ_inj (h1.trans (Matrix.mulVec_zero Q).symm))
  obtain ⟨_, _, _, hMH_symm, hMH_idem, hMH_rk⟩ := proj_matrix_props hH_inj
  set P_H : Matrix (Fin ℓ) (Fin ℓ) ℝ := H * (Hᵀ * H)⁻¹ * Hᵀ
  set M_H : Matrix (Fin ℓ) (Fin ℓ) ℝ := 1 - P_H
  have hHTH : Hᵀ * H = Qᵀ * Ω_mat⁻¹ * Q := by
    dsimp [H]
    rw [Matrix.transpose_mul, hRinv_symm.eq]
    calc (Qᵀ * R_sq⁻¹) * (R_sq⁻¹ * Q)
        = Qᵀ * (R_sq⁻¹ * R_sq⁻¹) * Q := by simp only [Matrix.mul_assoc]
      _ = Qᵀ * Ω_mat⁻¹ * Q := by rw [hRinv_sq]
  set B₀ : Matrix (Fin ℓ) (Fin ℓ) ℝ := Ω_mat⁻¹ - Ω_mat⁻¹ * Q * (Qᵀ * Ω_mat⁻¹ * Q)⁻¹ * Qᵀ * Ω_mat⁻¹
  have hB₀_whitened : R_sq⁻¹ * M_H * R_sq⁻¹ = B₀ := by
    dsimp [M_H, P_H, H, B₀]
    rw [hHTH, Matrix.transpose_mul, hRinv_symm.eq, Matrix.mul_sub, Matrix.mul_one,
      Matrix.sub_mul]
    congr 1
    calc R_sq⁻¹ * ((R_sq⁻¹ * Q) * (Qᵀ * Ω_mat⁻¹ * Q)⁻¹ * (Qᵀ * R_sq⁻¹)) * R_sq⁻¹
        = (R_sq⁻¹ * R_sq⁻¹) * Q * (Qᵀ * Ω_mat⁻¹ * Q)⁻¹ * Qᵀ * (R_sq⁻¹ * R_sq⁻¹) := by
            simp only [Matrix.mul_assoc]
      _ = Ω_mat⁻¹ * Q * (Qᵀ * Ω_mat⁻¹ * Q)⁻¹ * Qᵀ * Ω_mat⁻¹ := by rw [hRinv_sq]
  -- Score CLT S_n →d N(0, Ω_mat), hence U_n := R_sq⁻¹ *ᵥ S_n →d N(0, 1)
  let S : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ) :=
    fun n ω => (Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, Ch12.structError Y X β i ω • Z i ω
  let P_sc : Measure (EuclideanSpace ℝ (Fin ℓ)) := multivariateGaussian 0 Ω_mat
  have hU_id : HasLaw (id : EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin ℓ)) P_sc P_sc :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hS_clt := (Ch12.theorem_12_2.{_, 0, 0} h).2.2.1 hU_id
  let L_wh : EuclideanSpace ℝ (Fin ℓ) →L[ℝ] EuclideanSpace ℝ (Fin ℓ) :=
    ProbabilityTheory.matrixToEuclideanCLMRect R_sq⁻¹
  let g_M : EuclideanSpace ℝ (Fin ℓ) → ℝ := fun u => u.ofLp ⬝ᵥ (M_H *ᵥ u.ofLp)
  have hg_M_cont : Continuous g_M := by
    simp only [g_M, dotProduct, Matrix.mulVec]
    exact continuous_finsetSum Finset.univ fun a _ =>
      (PiLp.continuous_apply 2 _ a).mul
        (continuous_finsetSum Finset.univ fun b _ =>
          continuous_const.mul (PiLp.continuous_apply 2 _ b))
  let gL_wh : EuclideanSpace ℝ (Fin ℓ) → ℝ := g_M ∘ L_wh
  let qf_S : ℕ → Ω → ℝ := fun n ω => gL_wh (S n ω)
  have hgL_cont : Continuous gL_wh := hg_M_cont.comp L_wh.continuous
  have hqf_clt : TendstoInDistribution qf_S atTop (gL_wh ∘ id) (fun _ => P) P_sc :=
    (hS_clt.continuous_comp hgL_cont).congr
      (fun _ => ae_of_all P fun _ => rfl) (ae_of_all P_sc fun _ => rfl)
  have hqf_S_eq : ∀ n ω, qf_S n ω = (S n ω).ofLp ⬝ᵥ (B₀ *ᵥ (S n ω).ofLp) := fun n ω => by
    dsimp only [qf_S, gL_wh, Function.comp_apply, g_M, L_wh]
    simp only [ProbabilityTheory.ofLp_matrixToEuclideanCLMRect]
    rw [mulVec_dotProduct_transpose_p2, hRinv_symm.eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      hB₀_whitened]
  -- Remainder gmmJStatistic - qf_S →p 0
  let rem_J : ℕ → Ω → ℝ := fun n ω => gmmJStatistic Y X Z Ωhat Ωtilde n ω - qf_S n ω
  have hrem_inm : TendstoInMeasure P rem_J atTop (fun _ => 0) :=
    (eff_gmm_criterion_quadForm_approx h hΩhat_inm hΩtilde_inm).congr
      (fun n => Eventually.of_forall fun ω => by dsimp only [rem_J]; rw [hqf_S_eq n ω])
      (Eventually.of_forall fun _ => rfl)
  have hJ_aem : ∀ n, AEMeasurable (gmmJStatistic Y X Z Ωhat Ωtilde n) P := fun n =>
    aemeasurable_gmmCriterion_inv h hΩhat_aem
      (theorem_13_3.{_, 0} h (fun m => aemeasurable_mat_inv_p2 (hΩtilde_aem m))
        (tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
          (Ch07.continuousAt_inv_of_posDef h.posDef_Ω) hΩtilde_inm)
        h.posDef_Ω.inv).2.2.1 n
  have hrem_aem : ∀ n, AEMeasurable (rem_J n) P :=
    fun n => (hJ_aem n).sub (hqf_clt.forall_aemeasurable n)
  have htot := hqf_clt.add_of_tendstoInMeasure_const hrem_inm hrem_aem
  have hlhs : (fun n => qf_S n + rem_J n) = gmmJStatistic Y X Z Ωhat Ωtilde := by
    ext n ω; simp [rem_J]
  have hrhs : (fun z : EuclideanSpace ℝ (Fin ℓ) => ((g_M ∘ L_wh) ∘ id) z + 0) = g_M ∘ L_wh := by
    ext z; simp
  rw [hlhs, hrhs] at htot
  -- Pushforward of P_sc under L_wh is N(0, 1), then under g_M is chiSquared (ℓ - k)
  have hwh_map : P_sc.map L_wh = multivariateGaussian 0 1 := by
    dsimp [P_sc]
    rw [multivariateGaussian_map_clm L_wh 0 h.posDef_Ω.posSemidef, map_zero,
      clmToMatrix_matrixToEuclideanCLMRect, hRinv_symm.eq]
    congr 1
    have hRR' : R_sq * R_sq = Ω_mat := hRR
    calc R_sq⁻¹ * Ω_mat * R_sq⁻¹
        = (R_sq⁻¹ * R_sq) * (R_sq * R_sq⁻¹) := by rw [← hRR']; simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.nonsing_inv_mul R_sq hR_det, Matrix.mul_nonsing_inv R_sq hR_det,
            Matrix.one_mul]
  have hd_pos : 0 < ℓ - k := Nat.sub_pos_of_lt hkℓ
  have hmap_eq : P_sc.map (g_M ∘ L_wh) = P'.map Q_lim := by
    rw [← Measure.map_map hg_M_cont.measurable L_wh.continuous.measurable, hwh_map,
      stdNormal_quadForm_idempotent_eq_chiSquared hd_pos hMH_symm hMH_idem hMH_rk,
      hQ_lim.map_eq]
  have : IsProbabilityMeasure (P_sc.map (g_M ∘ L_wh)) :=
    isProbabilityMeasure_map_of_aemeasurable htot.aemeasurable_limit
  have : IsProbabilityMeasure (P'.map Q_lim) :=
    isProbabilityMeasure_map_of_aemeasurable hQ_lim.aemeasurable
  refine ⟨htot.forall_aemeasurable, hQ_lim.aemeasurable, ?_⟩
  have hpt : (⟨P_sc.map (g_M ∘ L_wh), inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨P'.map Q_lim, inferInstance⟩ := Subtype.ext hmap_eq
  rw [← hpt]
  exact htot.tendsto

/-- ECON Theorem 13.14.
Hansen's Overidentification `J`-Test: under `Ch12.Assumption12_2 P Y X Z β`, strict
overidentification `k < ℓ`, and consistent efficient covariance estimators `Ωhat_n →p Ω` and
`Ωtilde_n →p Ω` (a.e.-measurable):
1. `gmmJStatistic Y X Z Ωhat Ωtilde →d chiSquared (ℓ - k)`.
2. For `α = 1 - cdf (chiSquared (ℓ - k)) c`, `P.real {ω | c < J_n ω} → α` (asymptotic size `α`). -/
theorem theorem_13_14 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k ℓ : ℕ} (hkℓ : k < ℓ)
    {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)} {β : EuclideanSpace ℝ (Fin k)}
    (h : Ch12.Assumption12_2 P Y X Z β)
    {Ωhat Ωtilde : ℕ → Ω → Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hΩhat_aem : ∀ n, AEMeasurable (Ωhat n) P)
    (hΩtilde_aem : ∀ n, AEMeasurable (Ωtilde n) P)
    (hΩhat_inm : TendstoInMeasure P Ωhat atTop
      (fun _ => Ch12.scoreCov2SLS P (Y 0) (X 0) (Z 0) β))
    (hΩtilde_inm : TendstoInMeasure P Ωtilde atTop
      (fun _ => Ch12.scoreCov2SLS P (Y 0) (X 0) (Z 0) β)) :
    (∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
      {Q_lim : Ω' → ℝ},
      HasLaw Q_lim (StatLean.MultipleTesting.chiSquared (ℓ - k)) P' →
      TendstoInDistribution (gmmJStatistic Y X Z Ωhat Ωtilde) atTop Q_lim (fun _ => P) P') ∧
    (∀ {c α : ℝ}, α = 1 - ProbabilityTheory.cdf (StatLean.MultipleTesting.chiSquared (ℓ - k)) c →
      Tendsto (fun n => P.real {ω | c < gmmJStatistic Y X Z Ωhat Ωtilde n ω}) atTop (𝓝 α)) := by
  refine ⟨fun hQ => hansen_j_clt_law hkℓ h hΩhat_aem hΩtilde_aem hΩhat_inm hΩtilde_inm hQ,
    fun {c α} hα => ?_⟩
  have hd_pos : 0 < ℓ - k := Nat.sub_pos_of_lt hkℓ
  have : NeZero (ℓ - k) := ⟨hd_pos.ne'⟩
  have hQ_id : HasLaw (id : ℝ → ℝ) (StatLean.MultipleTesting.chiSquared (ℓ - k))
      (StatLean.MultipleTesting.chiSquared (ℓ - k)) := ⟨aemeasurable_id, Measure.map_id⟩
  exact tendsto_probReal_gt_of_tendstoInDistribution_chiSquared
    (hansen_j_clt_law hkℓ h hΩhat_aem hΩtilde_aem hΩhat_inm hΩtilde_inm hQ_id) hα

/-! ### Theorem 13.15 (Subset Overidentification C Test) -/

/-- Derive subset `Ch12.Assumption12_2` for `Z_a` (`Z = stackEuclid Z_a Z_b`) from full
`Ch12.Assumption12_2` on `Z` and full rank `(popCrossMat P (Z_a 0) (X 0)).rank = k`. -/
private lemma assumption12_2_subset_of_full
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k ℓ_a ℓ_b : ℕ}
    {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z_a : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ_a)}
    {Z_b : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ_b)}
    {β : EuclideanSpace ℝ (Fin k)}
    (h_full : Ch12.Assumption12_2 P Y X (fun i ω => stackEuclid (Z_a i ω) (Z_b i ω)) β)
    (hrank_a : (Ch12.popCrossMat P (Z_a 0) (X 0)).rank = k) :
    Ch12.Assumption12_2 P Y X Z_a β ∧
      (subInstSelector ℓ_a ℓ_b)ᵀ *
          Ch12.popCrossMat P (fun ω => stackEuclid (Z_a 0 ω) (Z_b 0 ω)) (X 0) =
        Ch12.popCrossMat P (Z_a 0) (X 0) ∧
      (subInstSelector ℓ_a ℓ_b)ᵀ *
          Ch12.scoreCov2SLS P (Y 0) (X 0) (fun ω => stackEuclid (Z_a 0 ω) (Z_b 0 ω)) β *
          subInstSelector ℓ_a ℓ_b =
        Ch12.scoreCov2SLS P (Y 0) (X 0) (Z_a 0) β := by
  set Z := fun i ω => stackEuclid (Z_a i ω) (Z_b i ω)
  set R_sel := subInstSelector ℓ_a ℓ_b
  let proj_a : EuclideanSpace ℝ (Fin (ℓ_a + ℓ_b)) → EuclideanSpace ℝ (Fin ℓ_a) :=
    fun z => WithLp.toLp 2 fun a => z (Fin.castAdd ℓ_b a)
  have hproj_cont : Continuous proj_a :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a =>
      PiLp.continuous_apply 2 _ (Fin.castAdd ℓ_b a))
  have hZa_eq : ∀ i ω, Z_a i ω = proj_a (Z i ω) := fun i ω => by
    ext a; simp [proj_a, Z, stackEuclid]
  let map3 : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (ℓ_a + ℓ_b)) →
      ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin ℓ_a) :=
    fun t => (t.1, t.2.1, proj_a t.2.2)
  have hmap3_meas : Measurable map3 :=
    measurable_fst.prodMk
      ((measurable_fst.comp measurable_snd).prodMk
        (hproj_cont.measurable.comp (measurable_snd.comp measurable_snd)))
  have hindep_a : iIndepFun (fun i ω => (Y i ω, X i ω, Z_a i ω)) P := by
    have hc := h_full.indep.comp (fun _ => map3) (fun _ => hmap3_meas)
    convert hc using 1
    ext i ω <;> simp [map3, hZa_eq]
  have hident_a : ∀ i, IdentDistrib (fun ω => (Y i ω, X i ω, Z_a i ω))
      (fun ω => (Y 0 ω, X 0 ω, Z_a 0 ω)) P P := fun i => by
    have hc := (h_full.ident i).comp hmap3_meas
    convert hc using 2 <;> (ext ω <;> simp [map3, hZa_eq])
  have hmemLp_Za : MemLp (Z_a 0) 4 P := by
    refine memLp_euclideanSpace_of_coord fun a => ?_
    exact (h_full.memLp_Z.eval_piLp (Fin.castAdd ℓ_b a)).ae_eq
      (ae_of_all P fun ω => by simp [Z, stackEuclid])
  have hRsel_mul : ∀ v : Fin (ℓ_a + ℓ_b) → ℝ, R_selᵀ *ᵥ v = fun a => v (Fin.castAdd ℓ_b a) := by
    intro v; ext a
    simp [R_sel, subInstSelector, Matrix.mulVec, dotProduct]
  have hRsel_inj : Function.Injective R_sel.mulVec := by
    intro u v huv
    ext a
    have h1 := congrFun huv (Fin.castAdd ℓ_b a)
    simpa [R_sel, subInstSelector, Matrix.mulVec, dotProduct, Fin.castAdd_inj] using h1
  have hQZZ_sub : R_selᵀ * Ch12.popCrossMat P (Z 0) (Z 0) * R_sel =
      Ch12.popCrossMat P (Z_a 0) (Z_a 0) := by
    ext a b
    simp [R_sel, subInstSelector, Ch12.popCrossMat, Matrix.mul_apply, Z, stackEuclid]
  have hQZX_sub : R_selᵀ * Ch12.popCrossMat P (Z 0) (X 0) = Ch12.popCrossMat P (Z_a 0) (X 0) := by
    ext a j
    simp [R_sel, subInstSelector, Ch12.popCrossMat, Matrix.mul_apply, Z, stackEuclid]
  have hΩ_sub : R_selᵀ * Ch12.scoreCov2SLS P (Y 0) (X 0) (Z 0) β * R_sel =
      Ch12.scoreCov2SLS P (Y 0) (X 0) (Z_a 0) β := by
    ext a b
    simp [R_sel, subInstSelector, Ch12.scoreCov2SLS, Matrix.mul_apply, Z, stackEuclid]
  have hpos_QZZ_a : (Ch12.popCrossMat P (Z_a 0) (Z_a 0)).PosDef := by
    rw [← hQZZ_sub]; exact posDef_quad_p2 h_full.posDef_QZZ hRsel_inj
  have hpos_Ω_a : (Ch12.scoreCov2SLS P (Y 0) (X 0) (Z_a 0) β).PosDef := by
    rw [← hΩ_sub]; exact posDef_quad_p2 h_full.posDef_Ω hRsel_inj
  have hexog_a : ∀ a : Fin ℓ_a,
      ∫ ω, Z_a 0 ω a * (Y 0 ω - ⟪X 0 ω, β⟫) ∂P = 0 := fun a => by
    have hex := h_full.exog (Fin.castAdd ℓ_b a)
    simpa [Z, stackEuclid] using hex
  exact ⟨{
    indep := hindep_a
    ident := hident_a
    memLp_Y₁ := h_full.memLp_Y₁
    memLp_X := h_full.memLp_X
    memLp_Z := hmemLp_Za
    posDef_QZZ := hpos_QZZ_a
    rank_QZX := hrank_a
    exog := hexog_a
    posDef_Ω := hpos_Ω_a }, hQZX_sub, hΩ_sub⟩

private lemma subset_c_clt_law {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {k ℓ_a ℓ_b : ℕ} (hℓb : 0 < ℓ_b)
    {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z_a : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ_a)}
    {Z_b : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ_b)}
    {β : EuclideanSpace ℝ (Fin k)}
    (h_full : Ch12.Assumption12_2 P Y X (fun i ω => stackEuclid (Z_a i ω) (Z_b i ω)) β)
    (hrank_a : (Ch12.popCrossMat P (Z_a 0) (X 0)).rank = k)
    {Ωhat_full Ωtilde_full : ℕ → Ω → Matrix (Fin (ℓ_a + ℓ_b)) (Fin (ℓ_a + ℓ_b)) ℝ}
    {Ωhat_sub Ωtilde_sub : ℕ → Ω → Matrix (Fin ℓ_a) (Fin ℓ_a) ℝ}
    (hΩhf_aem : ∀ n, AEMeasurable (Ωhat_full n) P)
    (hΩtf_aem : ∀ n, AEMeasurable (Ωtilde_full n) P)
    (hΩhs_aem : ∀ n, AEMeasurable (Ωhat_sub n) P)
    (hΩts_aem : ∀ n, AEMeasurable (Ωtilde_sub n) P)
    (hΩhf_inm : TendstoInMeasure P Ωhat_full atTop
      (fun _ => Ch12.scoreCov2SLS P (Y 0) (X 0) (fun ω => stackEuclid (Z_a 0 ω) (Z_b 0 ω)) β))
    (hΩtf_inm : TendstoInMeasure P Ωtilde_full atTop
      (fun _ => Ch12.scoreCov2SLS P (Y 0) (X 0) (fun ω => stackEuclid (Z_a 0 ω) (Z_b 0 ω)) β))
    (hΩhs_inm : TendstoInMeasure P Ωhat_sub atTop
      (fun _ => Ch12.scoreCov2SLS P (Y 0) (X 0) (Z_a 0) β))
    (hΩts_inm : TendstoInMeasure P Ωtilde_sub atTop
      (fun _ => Ch12.scoreCov2SLS P (Y 0) (X 0) (Z_a 0) β))
    {Q_lim : Ω' → ℝ} (hQ_lim : HasLaw Q_lim (StatLean.MultipleTesting.chiSquared ℓ_b) P') :
    TendstoInDistribution
      (gmmSubsetCStatistic Y X (fun i ω => stackEuclid (Z_a i ω) (Z_b i ω)) Z_a
        Ωhat_full Ωtilde_full Ωhat_sub Ωtilde_sub)
      atTop Q_lim (fun _ => P) P' := by
  set Z := fun i ω => stackEuclid (Z_a i ω) (Z_b i ω)
  set R_sel := subInstSelector ℓ_a ℓ_b
  obtain ⟨h_sub, hQZX_sub, hΩ_sub⟩ := assumption12_2_subset_of_full h_full hrank_a
  set Q := Ch12.popCrossMat P (Z 0) (X 0)
  set Q_a := Ch12.popCrossMat P (Z_a 0) (X 0)
  set Ω_f := Ch12.scoreCov2SLS P (Y 0) (X 0) (Z 0) β
  set Ω_a := Ch12.scoreCov2SLS P (Y 0) (X 0) (Z_a 0) β
  change R_selᵀ * Q = Q_a at hQZX_sub
  change R_selᵀ * Ω_f * R_sel = Ω_a at hΩ_sub
  -- Opposite-exponent whitening Q_* := R_sq⁻¹ * Q, R_* := R_sq * R_sel
  obtain ⟨hR_pd, hR_symm, hRR, hRinv_sq⟩ := posDef_sqrt_props h_full.posDef_Ω
  set R_sq := CFC.sqrt Ω_f
  have hR_det : IsUnit R_sq.det := (Matrix.isUnit_iff_isUnit_det _).mp hR_pd.isUnit
  have hRinv_symm : (R_sq⁻¹).IsSymm := isSymm_of_posDef_p2 hR_pd.inv
  have hQ_inj : Function.Injective Q.mulVec :=
    (Ch07.matrix_rank_eq_iff_injective_mulVec Q).mp h_full.rank_QZX
  have hQa_inj : Function.Injective Q_a.mulVec :=
    (Ch07.matrix_rank_eq_iff_injective_mulVec Q_a).mp hrank_a
  have hRsel_inj : Function.Injective R_sel.mulVec := by
    intro u v huv
    ext a
    have h1 := congrFun huv (Fin.castAdd ℓ_b a)
    simpa [R_sel, subInstSelector, Matrix.mulVec, dotProduct, Fin.castAdd_inj] using h1
  set Q_st : Matrix (Fin (ℓ_a + ℓ_b)) (Fin k) ℝ := R_sq⁻¹ * Q
  set R_st : Matrix (Fin (ℓ_a + ℓ_b)) (Fin ℓ_a) ℝ := R_sq * R_sel
  have hQst_inj : Function.Injective Q_st.mulVec := by
    intro u v huv
    have h0 : (R_sq⁻¹ * Q) *ᵥ (u - v) = 0 := by
      dsimp [Q_st] at huv; rw [Matrix.mulVec_sub, huv, sub_self]
    have h1 : R_sq *ᵥ ((R_sq⁻¹ * Q) *ᵥ (u - v)) = 0 := by rw [h0, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv R_sq hR_det,
      Matrix.one_mul] at h1
    exact sub_eq_zero.mp (hQ_inj (h1.trans (Matrix.mulVec_zero Q).symm))
  have hRst_inj : Function.Injective R_st.mulVec := by
    intro u v huv
    have h0 : (R_sq * R_sel) *ᵥ (u - v) = 0 := by
      dsimp [R_st] at huv; rw [Matrix.mulVec_sub, huv, sub_self]
    have h1 : R_sq⁻¹ *ᵥ ((R_sq * R_sel) *ᵥ (u - v)) = 0 := by rw [h0, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul R_sq hR_det,
      Matrix.one_mul] at h1
    exact sub_eq_zero.mp (hRsel_inj (h1.trans (Matrix.mulVec_zero R_sel).symm))
  have hRst_gram : R_stᵀ * R_st = Ω_a := by
    dsimp [R_st]
    rw [Matrix.transpose_mul, hR_symm.eq]
    calc (R_selᵀ * R_sq) * (R_sq * R_sel)
        = R_selᵀ * (R_sq * R_sq) * R_sel := by simp only [Matrix.mul_assoc]
      _ = Ω_a := by rw [hRR, hΩ_sub]
  have hRst_Qst : R_stᵀ * Q_st = Q_a := by
    dsimp [R_st, Q_st]
    rw [Matrix.transpose_mul, hR_symm.eq]
    calc (R_selᵀ * R_sq) * (R_sq⁻¹ * Q)
        = R_selᵀ * (R_sq * R_sq⁻¹) * Q := by simp only [Matrix.mul_assoc]
      _ = Q_a := by rw [Matrix.mul_nonsing_inv R_sq hR_det, Matrix.mul_one, hQZX_sub]
  have hQst_gram : Q_stᵀ * Q_st = Qᵀ * Ω_f⁻¹ * Q := by
    dsimp [Q_st]
    rw [Matrix.transpose_mul, hRinv_symm.eq]
    calc (Qᵀ * R_sq⁻¹) * (R_sq⁻¹ * Q)
        = Qᵀ * (R_sq⁻¹ * R_sq⁻¹) * Q := by simp only [Matrix.mul_assoc]
      _ = Qᵀ * Ω_f⁻¹ * Q := by rw [hRinv_sq]
  -- Projections P_Q = Q_* (Q_*ᵀ Q_*)⁻¹ Q_*ᵀ, P_R = R_* (R_*ᵀ R_*)⁻¹ R_*ᵀ, F = P_R Q_*
  obtain ⟨hPQ_symm, hPQ_idem, hPQ_rk, hM₁_symm, hM₁_idem, hM₁_rk⟩ := proj_matrix_props hQst_inj
  obtain ⟨hPR_symm, hPR_idem, hPR_rk, _, _, _⟩ := proj_matrix_props hRst_inj
  set P_Q := Q_st * (Q_stᵀ * Q_st)⁻¹ * Q_stᵀ
  set M₁ := (1 : Matrix (Fin (ℓ_a + ℓ_b)) (Fin (ℓ_a + ℓ_b)) ℝ) - P_Q
  set P_R := R_st * (R_stᵀ * R_st)⁻¹ * R_stᵀ
  set F : Matrix (Fin (ℓ_a + ℓ_b)) (Fin k) ℝ := P_R * Q_st
  have hF_gram : Fᵀ * F = Q_aᵀ * Ω_a⁻¹ * Q_a := by
    dsimp [F]
    rw [Matrix.transpose_mul, hPR_symm.eq]
    calc (Q_stᵀ * P_R) * (P_R * Q_st)
        = Q_stᵀ * (P_R * P_R) * Q_st := by simp only [Matrix.mul_assoc]
      _ = Q_stᵀ * P_R * Q_st := by rw [hPR_idem]
      _ = (R_stᵀ * Q_st)ᵀ * (R_stᵀ * R_st)⁻¹ * (R_stᵀ * Q_st) := by
          dsimp [P_R]
          rw [Matrix.transpose_mul R_stᵀ Q_st, Matrix.transpose_transpose R_st]
          simp only [Matrix.mul_assoc]
      _ = Q_aᵀ * Ω_a⁻¹ * Q_a := by rw [hRst_Qst, hRst_gram]
  have hKa_pd : (Q_aᵀ * Ω_a⁻¹ * Q_a).PosDef := posDef_quad_p2 h_sub.posDef_Ω.inv hQa_inj
  have hKa_det : IsUnit (Q_aᵀ * Ω_a⁻¹ * Q_a).det := (Matrix.isUnit_iff_isUnit_det _).mp hKa_pd.isUnit
  have hF_inj : Function.Injective F.mulVec := by
    intro u v huv
    have hsub : F *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    by_contra hne
    have hp : 0 < (u - v) ⬝ᵥ ((Q_aᵀ * Ω_a⁻¹ * Q_a) *ᵥ (u - v)) := by
      simpa [star_trivial] using hKa_pd.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    rw [← hF_gram, ← Matrix.mulVec_mulVec, hsub, Matrix.mulVec_zero, dotProduct_zero] at hp
    exact lt_irrefl 0 hp
  obtain ⟨hPF_symm, hPF_idem, hPF_rk, _, _, _⟩ := proj_matrix_props hF_inj
  set P_F := F * (Fᵀ * F)⁻¹ * Fᵀ
  set M₂ := P_R - P_F
  set A := M₁ - M₂
  -- Algebraic relations: P_R * P_F = P_F, P_F * P_R = P_F, M₂ idempotent of rank ℓ_a - k
  have hPR_F : P_R * F = F := by
    dsimp [F]; rw [← Matrix.mul_assoc, hPR_idem]
  have hPR_PF : P_R * P_F = P_F := by
    dsimp [P_F]
    calc P_R * (F * (Fᵀ * F)⁻¹ * Fᵀ)
        = (P_R * F) * (Fᵀ * F)⁻¹ * Fᵀ := by simp only [Matrix.mul_assoc]
      _ = P_F := by rw [hPR_F]
  have hPF_PR : P_F * P_R = P_F := by
    have ht := congrArg Matrix.transpose hPR_PF
    rwa [Matrix.transpose_mul, hPR_symm.eq, hPF_symm.eq] at ht
  have hM₂_symm : M₂.IsSymm := by
    rw [Matrix.IsSymm]; dsimp [M₂]; rw [Matrix.transpose_sub, hPR_symm.eq, hPF_symm.eq]
  have hM₂_idem : M₂ * M₂ = M₂ := by
    dsimp [M₂]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hPR_idem, hPR_PF, hPF_PR, hPF_idem]
    abel
  have hM₂_PF : M₂ * P_F = 0 := by
    dsimp [M₂]; rw [Matrix.sub_mul, hPR_PF, hPF_idem, sub_self]
  have hPF_M₂ : P_F * M₂ = 0 := by
    dsimp [M₂]; rw [Matrix.mul_sub, hPF_PR, hPF_idem, sub_self]
  have hM₂_add : M₂ + P_F = P_R := by dsimp [M₂]; abel
  have hM₂_rk_eq := idempotent_add_rank hM₂_idem hPF_idem hM₂_PF hPF_M₂
  rw [hM₂_add, hPR_rk, hPF_rk] at hM₂_rk_eq
  -- Q_*ᵀ * M₂ = 0 ⇒ P_Q * M₂ = 0 ⇒ M₁ * M₂ = M₂, M₂ * M₁ = M₂, A idempotent of rank ℓ_b
  have hQstT_M₂ : Q_stᵀ * M₂ = 0 := by
    dsimp [M₂, P_F]
    have hFT : Fᵀ = Q_stᵀ * P_R := by dsimp [F]; rw [Matrix.transpose_mul, hPR_symm.eq]
    have hQst_F : Q_stᵀ * F = Fᵀ * F := by
      dsimp [F]
      rw [hFT]
      calc Q_stᵀ * (P_R * Q_st)
          = Q_stᵀ * (P_R * P_R) * Q_st := by rw [hPR_idem]; simp only [Matrix.mul_assoc]
        _ = (Q_stᵀ * P_R) * (P_R * Q_st) := by simp only [Matrix.mul_assoc]
    rw [Matrix.mul_sub, ← hFT]
    calc Fᵀ - Q_stᵀ * (F * (Fᵀ * F)⁻¹ * Fᵀ)
        = Fᵀ - ((Q_stᵀ * F) * (Fᵀ * F)⁻¹) * Fᵀ := by simp only [Matrix.mul_assoc]
      _ = Fᵀ - Fᵀ := by
          rw [hQst_F, hF_gram, Matrix.mul_nonsing_inv _ hKa_det, Matrix.one_mul]
      _ = 0 := sub_self Fᵀ
  have hPQ_M₂ : P_Q * M₂ = 0 := by
    dsimp [P_Q]
    calc (Q_st * (Q_stᵀ * Q_st)⁻¹ * Q_stᵀ) * M₂
        = (Q_st * (Q_stᵀ * Q_st)⁻¹) * (Q_stᵀ * M₂) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hQstT_M₂, Matrix.mul_zero]
  have hM₂_PQ : M₂ * P_Q = 0 := by
    have ht := congrArg Matrix.transpose hPQ_M₂
    rwa [Matrix.transpose_mul, Matrix.transpose_zero, hPQ_symm.eq, hM₂_symm.eq] at ht
  have hM₁_M₂ : M₁ * M₂ = M₂ := by
    dsimp [M₁]; rw [Matrix.sub_mul, Matrix.one_mul, hPQ_M₂, sub_zero]
  have hM₂_M₁ : M₂ * M₁ = M₂ := by
    dsimp [M₁]; rw [Matrix.mul_sub, Matrix.mul_one, hM₂_PQ, sub_zero]
  have hA_symm : A.IsSymm := by
    rw [Matrix.IsSymm]; dsimp [A]; rw [Matrix.transpose_sub, hM₁_symm.eq, hM₂_symm.eq]
  have hA_idem : A * A = A := by
    dsimp only [A]
    rw [Matrix.sub_mul M₁ M₂, Matrix.mul_sub M₁ M₁ M₂, Matrix.mul_sub M₂ M₁ M₂,
      hM₁_idem, hM₁_M₂, hM₂_M₁, hM₂_idem]
    abel
  have hA_M₂ : A * M₂ = 0 := by dsimp [A]; rw [Matrix.sub_mul, hM₁_M₂, hM₂_idem, sub_self]
  have hM₂_A : M₂ * A = 0 := by dsimp [A]; rw [Matrix.mul_sub, hM₂_M₁, hM₂_idem, sub_self]
  have hA_add : A + M₂ = M₁ := by dsimp [A]; abel
  have hA_rk_add := idempotent_add_rank hA_idem hM₂_idem hA_M₂ hM₂_A
  rw [hA_add, hM₁_rk] at hA_rk_add
  have hk_le_a : k ≤ ℓ_a := by
    have hle := Matrix.rank_le_card_height Q_a
    simpa [hrank_a, Module.finrank_fin_fun] using hle
  have hA_rk : A.rank = ℓ_b := by omega
  -- Connect B_full - R_sel * B_sub * R_selᵀ with R_sq⁻¹ * A * R_sq⁻¹
  set B_full := Ω_f⁻¹ - Ω_f⁻¹ * Q * (Qᵀ * Ω_f⁻¹ * Q)⁻¹ * Qᵀ * Ω_f⁻¹
  set B_sub := Ω_a⁻¹ - Ω_a⁻¹ * Q_a * (Q_aᵀ * Ω_a⁻¹ * Q_a)⁻¹ * Q_aᵀ * Ω_a⁻¹
  have hM₁_wh : R_sq⁻¹ * M₁ * R_sq⁻¹ = B_full := by
    dsimp [M₁, P_Q, Q_st, B_full]
    rw [hQst_gram, Matrix.transpose_mul, hRinv_symm.eq, Matrix.mul_sub, Matrix.mul_one,
      Matrix.sub_mul]
    congr 1
    calc R_sq⁻¹ * ((R_sq⁻¹ * Q) * (Qᵀ * Ω_f⁻¹ * Q)⁻¹ * (Qᵀ * R_sq⁻¹)) * R_sq⁻¹
        = (R_sq⁻¹ * R_sq⁻¹) * Q * (Qᵀ * Ω_f⁻¹ * Q)⁻¹ * Qᵀ * (R_sq⁻¹ * R_sq⁻¹) := by
            simp only [Matrix.mul_assoc]
      _ = Ω_f⁻¹ * Q * (Qᵀ * Ω_f⁻¹ * Q)⁻¹ * Qᵀ * Ω_f⁻¹ := by rw [hRinv_sq]
  have hM₂_wh : R_sq⁻¹ * M₂ * R_sq⁻¹ = R_sel * B_sub * R_selᵀ := by
    have hRinv_Rst : R_sq⁻¹ * R_st = R_sel := by
      dsimp [R_st]; rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul R_sq hR_det, Matrix.one_mul]
    have hRstT_Rinv : R_stᵀ * R_sq⁻¹ = R_selᵀ := by
      dsimp [R_st]
      rw [Matrix.transpose_mul, hR_symm.eq, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv R_sq hR_det, Matrix.mul_one]
    have h1 : R_sq⁻¹ * P_R * R_sq⁻¹ = R_sel * Ω_a⁻¹ * R_selᵀ := by
      dsimp [P_R]
      rw [hRst_gram]
      calc R_sq⁻¹ * (R_st * Ω_a⁻¹ * R_stᵀ) * R_sq⁻¹
          = (R_sq⁻¹ * R_st) * Ω_a⁻¹ * (R_stᵀ * R_sq⁻¹) := by simp only [Matrix.mul_assoc]
        _ = R_sel * Ω_a⁻¹ * R_selᵀ := by rw [hRinv_Rst, hRstT_Rinv]
    have hRinv_F : R_sq⁻¹ * F = R_sel * Ω_a⁻¹ * Q_a := by
      dsimp [F, P_R]
      rw [hRst_gram]
      calc R_sq⁻¹ * ((R_st * Ω_a⁻¹ * R_stᵀ) * Q_st)
          = (R_sq⁻¹ * R_st) * Ω_a⁻¹ * (R_stᵀ * Q_st) := by simp only [Matrix.mul_assoc]
        _ = R_sel * Ω_a⁻¹ * Q_a := by rw [hRinv_Rst, hRst_Qst]
    have hFT_Rinv : Fᵀ * R_sq⁻¹ = Q_aᵀ * Ω_a⁻¹ * R_selᵀ := by
      have ht := congrArg Matrix.transpose hRinv_F
      have hΩa_inv_symm : (Ω_a⁻¹).IsSymm := isSymm_of_posDef_p2 h_sub.posDef_Ω.inv
      rw [Matrix.transpose_mul R_sq⁻¹ F, hRinv_symm.eq,
        Matrix.transpose_mul (R_sel * Ω_a⁻¹) Q_a, Matrix.transpose_mul R_sel Ω_a⁻¹,
        hΩa_inv_symm.eq] at ht
      simpa only [Matrix.mul_assoc] using ht
    have h2 : R_sq⁻¹ * P_F * R_sq⁻¹ =
        R_sel * Ω_a⁻¹ * Q_a * (Q_aᵀ * Ω_a⁻¹ * Q_a)⁻¹ * Q_aᵀ * Ω_a⁻¹ * R_selᵀ := by
      dsimp [P_F]
      rw [hF_gram]
      calc R_sq⁻¹ * (F * (Q_aᵀ * Ω_a⁻¹ * Q_a)⁻¹ * Fᵀ) * R_sq⁻¹
          = (R_sq⁻¹ * F) * (Q_aᵀ * Ω_a⁻¹ * Q_a)⁻¹ * (Fᵀ * R_sq⁻¹) := by
              simp only [Matrix.mul_assoc]
        _ = R_sel * Ω_a⁻¹ * Q_a * (Q_aᵀ * Ω_a⁻¹ * Q_a)⁻¹ * Q_aᵀ * Ω_a⁻¹ * R_selᵀ := by
              rw [hRinv_F, hFT_Rinv]; simp only [Matrix.mul_assoc]
    dsimp [M₂, B_sub]
    rw [Matrix.mul_sub, Matrix.sub_mul, h1, h2, Matrix.mul_sub, Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
  have hA_wh : R_sq⁻¹ * A * R_sq⁻¹ = B_full - R_sel * B_sub * R_selᵀ := by
    dsimp [A]; rw [Matrix.mul_sub, Matrix.sub_mul, hM₁_wh, hM₂_wh]
  -- Score processes S_full and S_sub = R_selᵀ *ᵥ S_full
  let S_f : ℕ → Ω → EuclideanSpace ℝ (Fin (ℓ_a + ℓ_b)) :=
    fun n ω => (Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, Ch12.structError Y X β i ω • Z i ω
  let S_a : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ_a) :=
    fun n ω => (Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, Ch12.structError Y X β i ω • Z_a i ω
  have hSa_eq : ∀ n ω, (S_a n ω).ofLp = R_selᵀ *ᵥ (S_f n ω).ofLp := fun n ω => by
    ext a
    have hsum_f : ∀ {d : ℕ} (f : ℕ → EuclideanSpace ℝ (Fin d)) (c : Fin d),
        (∑ i ∈ Finset.range n, f i).ofLp c = ∑ i ∈ Finset.range n, (f i).ofLp c := by
      intro d f c; simp
    simp [S_a, S_f, R_sel, subInstSelector, Z, stackEuclid, Matrix.mulVec, dotProduct, hsum_f]
  let P_sc : Measure (EuclideanSpace ℝ (Fin (ℓ_a + ℓ_b))) := multivariateGaussian 0 Ω_f
  have hU_id : HasLaw (id : EuclideanSpace ℝ (Fin (ℓ_a + ℓ_b)) →
      EuclideanSpace ℝ (Fin (ℓ_a + ℓ_b))) P_sc P_sc :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hSf_clt := (Ch12.theorem_12_2.{_, 0, 0} h_full).2.2.1 hU_id
  let L_wh : EuclideanSpace ℝ (Fin (ℓ_a + ℓ_b)) →L[ℝ] EuclideanSpace ℝ (Fin (ℓ_a + ℓ_b)) :=
    ProbabilityTheory.matrixToEuclideanCLMRect R_sq⁻¹
  let g_A : EuclideanSpace ℝ (Fin (ℓ_a + ℓ_b)) → ℝ := fun u => u.ofLp ⬝ᵥ (A *ᵥ u.ofLp)
  have hg_A_cont : Continuous g_A := by
    simp only [g_A, dotProduct, Matrix.mulVec]
    exact continuous_finsetSum Finset.univ fun a _ =>
      (PiLp.continuous_apply 2 _ a).mul
        (continuous_finsetSum Finset.univ fun b _ =>
          continuous_const.mul (PiLp.continuous_apply 2 _ b))
  let gAL_wh : EuclideanSpace ℝ (Fin (ℓ_a + ℓ_b)) → ℝ := g_A ∘ L_wh
  let qf_C : ℕ → Ω → ℝ := fun n ω => gAL_wh (S_f n ω)
  have hgA_L_cont : Continuous gAL_wh := hg_A_cont.comp L_wh.continuous
  have hqf_clt : TendstoInDistribution qf_C atTop (gAL_wh ∘ id) (fun _ => P) P_sc :=
    (hSf_clt.continuous_comp hgA_L_cont).congr
      (fun _ => ae_of_all P fun _ => rfl) (ae_of_all P_sc fun _ => rfl)
  have hqf_C_eq : ∀ n ω, qf_C n ω =
      (S_f n ω).ofLp ⬝ᵥ (B_full *ᵥ (S_f n ω).ofLp) -
        (S_a n ω).ofLp ⬝ᵥ (B_sub *ᵥ (S_a n ω).ofLp) := fun n ω => by
    have hsub_qf : (S_a n ω).ofLp ⬝ᵥ (B_sub *ᵥ (S_a n ω).ofLp) =
        (S_f n ω).ofLp ⬝ᵥ ((R_sel * B_sub * R_selᵀ) *ᵥ (S_f n ω).ofLp) := by
      rw [hSa_eq n ω, mulVec_dotProduct_transpose_p2, Matrix.transpose_transpose,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [hsub_qf]
    dsimp only [qf_C, gAL_wh, Function.comp_apply, g_A, L_wh]
    simp only [ProbabilityTheory.ofLp_matrixToEuclideanCLMRect]
    rw [mulVec_dotProduct_transpose_p2, hRinv_symm.eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      hA_wh, Matrix.sub_mulVec B_full (R_sel * B_sub * R_selᵀ), dotProduct_sub]
  -- Remainder C_n - qf_C →p 0
  have hJf_rem := eff_gmm_criterion_quadForm_approx h_full hΩhf_inm hΩtf_inm
  have hJa_rem := eff_gmm_criterion_quadForm_approx h_sub hΩhs_inm hΩts_inm
  let rem_C : ℕ → Ω → ℝ := fun n ω =>
    gmmSubsetCStatistic Y X Z Z_a Ωhat_full Ωtilde_full Ωhat_sub Ωtilde_sub n ω - qf_C n ω
  have hrem_C_inm : TendstoInMeasure P rem_C atTop (fun _ => 0) := by
    have hm := tendstoInMeasure_comp_continuousAt_const
      (h := fun p : ℝ × ℝ => p.1 - p.2)
      (continuous_fst.sub continuous_snd).continuousAt
      (tendstoInMeasure_prodMk_const hJf_rem hJa_rem)
    have h0 : (0 : ℝ) - 0 = 0 := sub_zero 0
    rw [h0] at hm
    exact hm.congr (fun n => Eventually.of_forall fun ω => by
      dsimp only [rem_C, gmmSubsetCStatistic]; rw [hqf_C_eq n ω]
      ring)
      (Eventually.of_forall fun _ => rfl)
  have hJf_aem : ∀ n, AEMeasurable (gmmJStatistic Y X Z Ωhat_full Ωtilde_full n) P := fun n =>
    aemeasurable_gmmCriterion_inv h_full hΩhf_aem
      (theorem_13_3.{_, 0} h_full (fun m => aemeasurable_mat_inv_p2 (hΩtf_aem m))
        (tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
          (Ch07.continuousAt_inv_of_posDef h_full.posDef_Ω) hΩtf_inm)
        h_full.posDef_Ω.inv).2.2.1 n
  have hJa_aem : ∀ n, AEMeasurable (gmmJStatistic Y X Z_a Ωhat_sub Ωtilde_sub n) P := fun n =>
    aemeasurable_gmmCriterion_inv h_sub hΩhs_aem
      (theorem_13_3.{_, 0} h_sub (fun m => aemeasurable_mat_inv_p2 (hΩts_aem m))
        (tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
          (Ch07.continuousAt_inv_of_posDef h_sub.posDef_Ω) hΩts_inm)
        h_sub.posDef_Ω.inv).2.2.1 n
  have hrem_C_aem : ∀ n, AEMeasurable (rem_C n) P :=
    fun n => ((hJf_aem n).sub (hJa_aem n)).sub (hqf_clt.forall_aemeasurable n)
  have htot := hqf_clt.add_of_tendstoInMeasure_const hrem_C_inm hrem_C_aem
  have hlhs : (fun n => qf_C n + rem_C n) =
      gmmSubsetCStatistic Y X Z Z_a Ωhat_full Ωtilde_full Ωhat_sub Ωtilde_sub := by
    ext n ω; simp [rem_C]
  have hrhs : (fun z : EuclideanSpace ℝ (Fin (ℓ_a + ℓ_b)) => ((g_A ∘ L_wh) ∘ id) z + 0) =
      g_A ∘ L_wh := by ext z; simp
  rw [hlhs, hrhs] at htot
  have hwh_map : P_sc.map L_wh = multivariateGaussian 0 1 := by
    dsimp [P_sc]
    rw [multivariateGaussian_map_clm L_wh 0 h_full.posDef_Ω.posSemidef, map_zero,
      clmToMatrix_matrixToEuclideanCLMRect, hRinv_symm.eq]
    congr 1
    have hRR' : R_sq * R_sq = Ω_f := hRR
    calc R_sq⁻¹ * Ω_f * R_sq⁻¹
        = (R_sq⁻¹ * R_sq) * (R_sq * R_sq⁻¹) := by rw [← hRR']; simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.nonsing_inv_mul R_sq hR_det, Matrix.mul_nonsing_inv R_sq hR_det,
            Matrix.one_mul]
  have hmap_eq : P_sc.map (g_A ∘ L_wh) = P'.map Q_lim := by
    rw [← Measure.map_map hg_A_cont.measurable L_wh.continuous.measurable, hwh_map,
      stdNormal_quadForm_idempotent_eq_chiSquared hℓb hA_symm hA_idem hA_rk,
      hQ_lim.map_eq]
  have : IsProbabilityMeasure (P_sc.map (g_A ∘ L_wh)) :=
    isProbabilityMeasure_map_of_aemeasurable htot.aemeasurable_limit
  have : IsProbabilityMeasure (P'.map Q_lim) :=
    isProbabilityMeasure_map_of_aemeasurable hQ_lim.aemeasurable
  refine ⟨htot.forall_aemeasurable, hQ_lim.aemeasurable, ?_⟩
  have hpt : (⟨P_sc.map (g_A ∘ L_wh), inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨P'.map Q_lim, inferInstance⟩ := Subtype.ext hmap_eq
  rw [← hpt]
  exact htot.tendsto

/-- ECON Theorem 13.15.
GMM Subset Overidentification `C`-Test: for partitioned instruments `Z = (Z_a, Z_b)` with
`0 < ℓ_b`, under `Ch12.Assumption12_2 P Y X Z β`, subset rank identification
`(Ch12.popCrossMat P (Z_a 0) (X 0)).rank = k`, and consistent efficient covariance estimators
`Ωhat_full →p Ω_full`, `Ωtilde_full →p Ω_full`, `Ωhat_sub →p Ω_aa`, `Ωtilde_sub →p Ω_aa`:
1. `gmmSubsetCStatistic Y X Z Z_a Ωhat_full Ωtilde_full Ωhat_sub Ωtilde_sub →d chiSquared ℓ_b`.
2. For `α = 1 - cdf (chiSquared ℓ_b) c`, `P.real {ω | c < C_n ω} → α` (asymptotic size `α`). -/
theorem theorem_13_15 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k ℓ_a ℓ_b : ℕ} (hℓb : 0 < ℓ_b)
    {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z_a : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ_a)}
    {Z_b : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ_b)}
    {β : EuclideanSpace ℝ (Fin k)}
    (h_full : Ch12.Assumption12_2 P Y X (fun i ω => stackEuclid (Z_a i ω) (Z_b i ω)) β)
    (hrank_a : (Ch12.popCrossMat P (Z_a 0) (X 0)).rank = k)
    {Ωhat_full Ωtilde_full : ℕ → Ω → Matrix (Fin (ℓ_a + ℓ_b)) (Fin (ℓ_a + ℓ_b)) ℝ}
    {Ωhat_sub Ωtilde_sub : ℕ → Ω → Matrix (Fin ℓ_a) (Fin ℓ_a) ℝ}
    (hΩhf_aem : ∀ n, AEMeasurable (Ωhat_full n) P)
    (hΩtf_aem : ∀ n, AEMeasurable (Ωtilde_full n) P)
    (hΩhs_aem : ∀ n, AEMeasurable (Ωhat_sub n) P)
    (hΩts_aem : ∀ n, AEMeasurable (Ωtilde_sub n) P)
    (hΩhf_inm : TendstoInMeasure P Ωhat_full atTop
      (fun _ => Ch12.scoreCov2SLS P (Y 0) (X 0) (fun ω => stackEuclid (Z_a 0 ω) (Z_b 0 ω)) β))
    (hΩtf_inm : TendstoInMeasure P Ωtilde_full atTop
      (fun _ => Ch12.scoreCov2SLS P (Y 0) (X 0) (fun ω => stackEuclid (Z_a 0 ω) (Z_b 0 ω)) β))
    (hΩhs_inm : TendstoInMeasure P Ωhat_sub atTop
      (fun _ => Ch12.scoreCov2SLS P (Y 0) (X 0) (Z_a 0) β))
    (hΩts_inm : TendstoInMeasure P Ωtilde_sub atTop
      (fun _ => Ch12.scoreCov2SLS P (Y 0) (X 0) (Z_a 0) β)) :
    let Z := fun i ω => stackEuclid (Z_a i ω) (Z_b i ω)
    (∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
      {Q_lim : Ω' → ℝ},
      HasLaw Q_lim (StatLean.MultipleTesting.chiSquared ℓ_b) P' →
      TendstoInDistribution
        (gmmSubsetCStatistic Y X Z Z_a Ωhat_full Ωtilde_full Ωhat_sub Ωtilde_sub)
        atTop Q_lim (fun _ => P) P') ∧
    (∀ {c α : ℝ}, α = 1 - ProbabilityTheory.cdf (StatLean.MultipleTesting.chiSquared ℓ_b) c →
      Tendsto (fun n => P.real
        {ω | c < gmmSubsetCStatistic Y X Z Z_a Ωhat_full Ωtilde_full Ωhat_sub Ωtilde_sub n ω})
        atTop (𝓝 α)) := by
  intro Z
  refine ⟨fun hQ => subset_c_clt_law hℓb h_full hrank_a hΩhf_aem hΩtf_aem hΩhs_aem hΩts_aem
      hΩhf_inm hΩtf_inm hΩhs_inm hΩts_inm hQ,
    fun {c α} hα => ?_⟩
  have : NeZero ℓ_b := ⟨hℓb.ne'⟩
  have hQ_id : HasLaw (id : ℝ → ℝ) (StatLean.MultipleTesting.chiSquared ℓ_b)
      (StatLean.MultipleTesting.chiSquared ℓ_b) := ⟨aemeasurable_id, Measure.map_id⟩
  exact tendsto_probReal_gt_of_tendstoInDistribution_chiSquared
    (subset_c_clt_law hℓb h_full hrank_a hΩhf_aem hΩtf_aem hΩhs_aem hΩts_aem
      hΩhf_inm hΩtf_inm hΩhs_inm hΩts_inm hQ_id) hα

/-! ### Block-Elimination Rank & Augmented-Instrument Helpers for Theorems 13.16-13.17 -/

/-- Block-elimination rank identity for `Q_{aX} = E[(Z₁; Z₂) (Z₁', W₂')]`:
when `MemLp Z₁ 2 P`, `MemLp Z₂ 2 P`, `MemLp W₂ 2 P`, and `(E[Z₁ Z₁']).PosDef`,
`(popCrossMat P (Z₁, Z₂) (Z₁, W₂)).rank = k₁ + (popCrossMat P Z₂_tilde W₂).rank` where
`Z₂_tilde ω := Z₂ ω - E[Z₂ Z₁'] (E[Z₁ Z₁'])⁻¹ Z₁ ω`. -/
private lemma partialed_instrument_rank_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k₁ ℓ₂ m₂ : ℕ}
    {Z₁ : Ω → EuclideanSpace ℝ (Fin k₁)}
    {Z₂ : Ω → EuclideanSpace ℝ (Fin ℓ₂)}
    {W₂ : Ω → EuclideanSpace ℝ (Fin m₂)}
    (hZ₁ : MemLp Z₁ 2 P) (hZ₂ : MemLp Z₂ 2 P) (hW₂ : MemLp W₂ 2 P)
    (hQ₁₁_pd : (Ch12.popCrossMat P Z₁ Z₁).PosDef) :
    let Q₁₁ := Ch12.popCrossMat P Z₁ Z₁
    let Q₂₁ := Ch12.popCrossMat P Z₂ Z₁
    let Z₂_tilde : Ω → EuclideanSpace ℝ (Fin ℓ₂) :=
      fun ω => Z₂ ω - WithLp.toLp 2 ((Q₂₁ * Q₁₁⁻¹) *ᵥ (Z₁ ω).ofLp)
    (Ch12.popCrossMat P (fun ω => stackEuclid (Z₁ ω) (Z₂ ω))
        (fun ω => stackEuclid (Z₁ ω) (W₂ ω))).rank =
      k₁ + (Ch12.popCrossMat P Z₂_tilde W₂).rank := by
  intro Q₁₁ Q₂₁ Z₂_tilde
  set Q₁₂ := Ch12.popCrossMat P Z₁ W₂
  set Q₂₂ := Ch12.popCrossMat P Z₂ W₂
  set S := Ch12.popCrossMat P Z₂_tilde W₂
  have hQ₁₁_det : IsUnit Q₁₁.det := (Matrix.isUnit_iff_isUnit_det _).mp hQ₁₁_pd.isUnit
  have hS_schur : S = Q₂₂ - Q₂₁ * Q₁₁⁻¹ * Q₁₂ := by
    ext r j
    have hZ₂W_int : Integrable (fun ω => Z₂ ω r * W₂ ω j) P :=
      (hZ₂.eval_piLp r).integrable_mul (hW₂.eval_piLp j)
    have hZ₁W_int : ∀ a : Fin k₁, Integrable (fun ω => Z₁ ω a * W₂ ω j) P :=
      fun a => (hZ₁.eval_piLp a).integrable_mul (hW₂.eval_piLp j)
    set C := Q₂₁ * Q₁₁⁻¹
    have hsum_int : Integrable (fun ω => ∑ a : Fin k₁, C r a * (Z₁ ω a * W₂ ω j)) P :=
      integrable_finsetSum Finset.univ fun a _ => (hZ₁W_int a).const_mul (C r a)
    have hpt : (fun ω => Z₂_tilde ω r * W₂ ω j) =
        fun ω => Z₂ ω r * W₂ ω j - ∑ a : Fin k₁, C r a * (Z₁ ω a * W₂ ω j) := by
      ext ω
      simp only [Z₂_tilde, PiLp.sub_apply, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
    simp only [S, Ch12.popCrossMat, Matrix.of_apply, Matrix.sub_apply, Matrix.mul_apply]
    rw [hpt, integral_sub hZ₂W_int hsum_int,
      integral_finsetSum Finset.univ fun a _ => (hZ₁W_int a).const_mul (C r a)]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_const_mul]; rfl
  -- Equivalence Fin d₁ ⊕ Fin d₂ ≃ Fin (d₁ + d₂) via finSumFinEquiv
  let eL := finSumFinEquiv (m := k₁) (n := ℓ₂)
  let eR := finSumFinEquiv (m := k₁) (n := m₂)
  set Q_aX := Ch12.popCrossMat P (fun ω => stackEuclid (Z₁ ω) (Z₂ ω))
    (fun ω => stackEuclid (Z₁ ω) (W₂ ω))
  let B_blk : Matrix (Fin k₁ ⊕ Fin ℓ₂) (Fin k₁ ⊕ Fin m₂) ℝ :=
    Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂
  have hQaX_reindex : Q_aX = Matrix.reindex eL eR B_blk := by
    ext p q
    obtain ⟨ip, rfl⟩ := eL.surjective p
    obtain ⟨jq, rfl⟩ := eR.surjective q
    cases ip <;> cases jq <;>
      simp [Q_aX, B_blk, eL, eR, stackEuclid, Ch12.popCrossMat, Q₁₁, Q₁₂, Q₂₁, Q₂₂]
  -- Eliminate off-diagonal blocks on Fin k₁ ⊕ Fin _
  let L_blk : Matrix (Fin k₁ ⊕ Fin ℓ₂) (Fin k₁ ⊕ Fin ℓ₂) ℝ :=
    Matrix.fromBlocks 1 0 (-(Q₂₁ * Q₁₁⁻¹)) 1
  let U_blk : Matrix (Fin k₁ ⊕ Fin m₂) (Fin k₁ ⊕ Fin m₂) ℝ :=
    Matrix.fromBlocks Q₁₁⁻¹ (-(Q₁₁⁻¹ * Q₁₂)) 0 1
  let D_blk : Matrix (Fin k₁ ⊕ Fin ℓ₂) (Fin k₁ ⊕ Fin m₂) ℝ :=
    Matrix.fromBlocks (1 : Matrix (Fin k₁) (Fin k₁) ℝ) 0 0 S
  have hL_det : IsUnit L_blk.det := by
    dsimp [L_blk]
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
    exact isUnit_one
  have hU_det : IsUnit U_blk.det := by
    dsimp [U_blk]
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hQ₁₁_pd.inv.isUnit
  have hLBU : L_blk * B_blk * U_blk = D_blk := by
    dsimp [L_blk, B_blk, U_blk, D_blk]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
      add_zero, Matrix.neg_mul, Matrix.mul_neg]
    have h11 : Q₁₁ * Q₁₁⁻¹ = 1 := Matrix.mul_nonsing_inv Q₁₁ hQ₁₁_det
    have h12 : -(Q₁₁ * (Q₁₁⁻¹ * Q₁₂)) + Q₁₂ = 0 := by
      rw [← Matrix.mul_assoc, h11, Matrix.one_mul, neg_add_cancel]
    have hL21 : -(Q₂₁ * Q₁₁⁻¹ * Q₁₁) + Q₂₁ = 0 := by
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul Q₁₁ hQ₁₁_det, Matrix.mul_one, neg_add_cancel]
    rw [h11, h12, hL21, Matrix.zero_mul, hS_schur]
    simp only [Matrix.zero_mul, Matrix.mul_assoc]
    congr 1; abel
  have hrk_B : B_blk.rank = D_blk.rank := by
    rw [← hLBU, Matrix.rank_mul_eq_left_of_isUnit_det U_blk _ hU_det,
      Matrix.rank_mul_eq_right_of_isUnit_det L_blk B_blk hL_det]
  have hrk_QaX : Q_aX.rank = B_blk.rank := by
    rw [hQaX_reindex]; exact Matrix.rank_reindex eL eR B_blk
  -- Compute D_blk.rank = k₁ + S.rank
  have hrk_D : D_blk.rank = k₁ + S.rank := by
    let φ_lin : ((Fin k₁ → ℝ) × LinearMap.range S.mulVecLin) →ₗ[ℝ]
        LinearMap.range D_blk.mulVecLin :=
      { toFun := fun p => ⟨Sum.elim p.1 p.2.1, by
          obtain ⟨u₂, hu₂⟩ := p.2.2
          change S *ᵥ u₂ = p.2.1 at hu₂
          refine ⟨Sum.elim p.1 u₂, ?_⟩
          change D_blk *ᵥ Sum.elim p.1 u₂ = Sum.elim p.1 p.2.1
          dsimp [D_blk]
          rw [Matrix.fromBlocks_mulVec]
          simp [hu₂]⟩
        map_add' := fun p q => by ext x; cases x <;> rfl
        map_smul' := fun r p => by ext x; cases x <;> rfl }
    let φ : ((Fin k₁ → ℝ) × LinearMap.range S.mulVecLin) ≃ₗ[ℝ]
        LinearMap.range D_blk.mulVecLin :=
      LinearEquiv.ofBijective φ_lin
        ⟨fun p q hpq => by
          have hval := congrArg Subtype.val hpq
          refine Prod.ext (funext fun a => ?_) (Subtype.ext (funext fun b => ?_))
          · exact congrFun hval (Sum.inl a)
          · exact congrFun hval (Sum.inr b),
        fun ⟨y, u, hu⟩ => by
          change D_blk *ᵥ u = y at hu
          dsimp [D_blk] at hu
          rw [Matrix.fromBlocks_mulVec] at hu
          simp only [Matrix.one_mulVec, Matrix.zero_mulVec, add_zero, zero_add] at hu
          refine ⟨(u ∘ Sum.inl, ⟨S *ᵥ (u ∘ Sum.inr), u ∘ Sum.inr, rfl⟩), Subtype.ext ?_⟩
          exact hu⟩
    have hf := φ.finrank_eq
    rw [Module.finrank_prod, Module.finrank_fin_fun] at hf
    exact hf.symm
  rw [hrk_QaX, hrk_B, hrk_D]

/-- Build full `Ch12.Assumption12_2 P Y X Z_full β` when `Z_full i ω = stackEuclid (Z_a i ω) (π (X i ω))`
for a coordinate projection `π`, given `Ch12.Assumption12_2 P Y X Z_a β`, `H₀ : E[π(X_0) e_0] = 0`,
and `(scoreCov2SLS P (Y 0) (X 0) (Z_full 0) β).PosDef`. -/
private lemma assumption12_2_augmented_endog
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k ℓ_a k₂ : ℕ}
    {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z_a : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ_a)}
    (idx : Fin k₂ → Fin k)
    {β : EuclideanSpace ℝ (Fin k)}
    (h_sub : Ch12.Assumption12_2 P Y X Z_a β)
    (hH₀ : ∀ j : Fin k₂, ∫ ω, X 0 ω (idx j) * (Y 0 ω - ⟪X 0 ω, β⟫) ∂P = 0)
    (hΩ_full : (Ch12.scoreCov2SLS P (Y 0) (X 0)
      (fun ω => stackEuclid (Z_a 0 ω) (WithLp.toLp 2 fun j => X 0 ω (idx j))) β).PosDef) :
    Ch12.Assumption12_2 P Y X
      (fun i ω => stackEuclid (Z_a i ω) (WithLp.toLp 2 fun j => X i ω (idx j))) β := by
  let subX : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k₂) :=
    fun x => WithLp.toLp 2 fun j => x (idx j)
  have hsubX_cont : Continuous subX :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => PiLp.continuous_apply 2 _ (idx j))
  let Z_full : ℕ → Ω → EuclideanSpace ℝ (Fin (ℓ_a + k₂)) :=
    fun i ω => stackEuclid (Z_a i ω) (subX (X i ω))
  let map_aug : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin ℓ_a) →
      ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (ℓ_a + k₂)) :=
    fun t => (t.1, t.2.1, stackEuclid t.2.2 (subX t.2.1))
  have hstack_cont : Continuous
      (fun p : EuclideanSpace ℝ (Fin ℓ_a) × EuclideanSpace ℝ (Fin k₂) => stackEuclid p.1 p.2) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun c => ?_)
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective c
    cases s with
    | inl a =>
        have heq : (fun p : EuclideanSpace ℝ (Fin ℓ_a) × EuclideanSpace ℝ (Fin k₂) =>
            Fin.append p.1.ofLp p.2.ofLp (finSumFinEquiv (Sum.inl a))) = fun p => p.1 a := by
          ext p; simp
        rw [heq]
        exact (PiLp.continuous_apply 2 (fun _ : Fin ℓ_a => ℝ) a).comp continuous_fst
    | inr j =>
        have heq : (fun p : EuclideanSpace ℝ (Fin ℓ_a) × EuclideanSpace ℝ (Fin k₂) =>
            Fin.append p.1.ofLp p.2.ofLp (finSumFinEquiv (Sum.inr j))) = fun p => p.2 j := by
          ext p; simp
        rw [heq]
        exact (PiLp.continuous_apply 2 (fun _ : Fin k₂ => ℝ) j).comp continuous_snd
  have hmap_meas : Measurable map_aug :=
    measurable_fst.prodMk
      ((measurable_fst.comp measurable_snd).prodMk
        ((hstack_cont.comp ((continuous_snd.comp continuous_snd).prodMk
          (hsubX_cont.comp (continuous_fst.comp continuous_snd)))).measurable))
  have hindep : iIndepFun (fun i ω => (Y i ω, X i ω, Z_full i ω)) P :=
    h_sub.indep.comp (fun _ => map_aug) (fun _ => hmap_meas)
  have hident : ∀ i, IdentDistrib (fun ω => (Y i ω, X i ω, Z_full i ω))
      (fun ω => (Y 0 ω, X 0 ω, Z_full 0 ω)) P P :=
    fun i => (h_sub.ident i).comp hmap_meas
  have hmemLp_Zf : MemLp (Z_full 0) 4 P := by
    refine memLp_euclideanSpace_of_coord fun c => ?_
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective c
    cases s with
    | inl a =>
        simpa [Z_full, stackEuclid] using h_sub.memLp_Z.eval_piLp a
    | inr j =>
        simpa [Z_full, stackEuclid, subX] using h_sub.memLp_X.eval_piLp (idx j)
  -- (popCrossMat P (Z_full 0) (Z_full 0)).PosDef follows from hΩ_full
  have hZf_L2 : MemLp (Z_full 0) 2 P := hmemLp_Zf.mono_exponent (by norm_num)
  have hQZZ_pd : (Ch12.popCrossMat P (Z_full 0) (Z_full 0)).PosDef := by
    have hherm : (Ch12.popCrossMat P (Z_full 0) (Z_full 0)).IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
      ext a b
      simp only [Ch12.popCrossMat, Matrix.transpose_apply, Matrix.of_apply]
      exact integral_congr_ae (ae_of_all P fun _ => mul_comm _ _)
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun u hu => ?_
    rw [star_trivial]
    have hZ_int : ∀ a b : Fin (ℓ_a + k₂),
        Integrable (fun ω => u a * (Z_full 0 ω a * Z_full 0 ω b * u b)) P := fun a b =>
      (((hZf_L2.eval_piLp a).integrable_mul (hZf_L2.eval_piLp b)).mul_const (u b)).const_mul (u a)
    have hqf_int : u ⬝ᵥ (Ch12.popCrossMat P (Z_full 0) (Z_full 0) *ᵥ u) =
        ∫ ω, (∑ a : Fin (ℓ_a + k₂), u a * Z_full 0 ω a) ^ 2 ∂P := by
      simp only [Ch12.popCrossMat, dotProduct, Matrix.mulVec, Matrix.of_apply]
      have h1 : (∑ a, u a * ∑ b, (∫ ω, Z_full 0 ω a * Z_full 0 ω b ∂P) * u b) =
          ∑ a, ∑ b, ∫ ω, u a * (Z_full 0 ω a * Z_full 0 ω b * u b) ∂P := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← integral_mul_const, ← integral_const_mul]
      rw [h1]
      have h2 : (∑ a, ∑ b, ∫ ω, u a * (Z_full 0 ω a * Z_full 0 ω b * u b) ∂P) =
          ∫ ω, ∑ a, ∑ b, u a * (Z_full 0 ω a * Z_full 0 ω b * u b) ∂P := by
        calc ∑ a, ∑ b, ∫ ω, u a * (Z_full 0 ω a * Z_full 0 ω b * u b) ∂P
            = ∑ a, ∫ ω, ∑ b, u a * (Z_full 0 ω a * Z_full 0 ω b * u b) ∂P :=
              Finset.sum_congr rfl fun a _ =>
                (integral_finsetSum Finset.univ fun b _ => hZ_int a b).symm
          _ = ∫ ω, ∑ a, ∑ b, u a * (Z_full 0 ω a * Z_full 0 ω b * u b) ∂P :=
              (integral_finsetSum Finset.univ fun a _ =>
                integrable_finsetSum Finset.univ fun b _ => hZ_int a b).symm
      rw [h2]
      refine integral_congr_ae (ae_of_all P fun _ => ?_)
      simp only [sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have hnn_int : 0 ≤ u ⬝ᵥ (Ch12.popCrossMat P (Z_full 0) (Z_full 0) *ᵥ u) := by
      rw [hqf_int]; exact integral_nonneg fun _ => sq_nonneg _
    rcases lt_or_eq_of_le hnn_int with hpos | heq0
    · exact hpos
    · exfalso
      have hsq_int : Integrable (fun ω => (∑ a : Fin (ℓ_a + k₂), u a * Z_full 0 ω a) ^ 2) P := by
        have hpt : (fun ω => (∑ a : Fin (ℓ_a + k₂), u a * Z_full 0 ω a) ^ 2) =
            fun ω => ∑ a, ∑ b, u a * (Z_full 0 ω a * Z_full 0 ω b * u b) := by
          ext ω; simp only [sq, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        rw [hpt]
        exact integrable_finsetSum Finset.univ fun a _ =>
          integrable_finsetSum Finset.univ fun b _ => hZ_int a b
      rw [hqf_int] at heq0
      have hae0 : (fun ω => (∑ a : Fin (ℓ_a + k₂), u a * Z_full 0 ω a) ^ 2) =ᵐ[P] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hsq_int).mp heq0.symm
      -- Multiply by e_0² to deduce u ⬝ᵥ (Ω_full *ᵥ u) = 0, contradicting hΩ_full
      have he4 : MemLp (Ch12.structError Y X β 0) 4 P := by
        have hinner : MemLp (fun ω => ⟪X 0 ω, β⟫) 4 P := by
          have heq : (fun ω => ⟪X 0 ω, β⟫) = fun ω => ∑ a : Fin k, β a * X 0 ω a := by
            ext ω; simp [PiLp.inner_apply]
          rw [heq]
          exact memLp_finsetSum Finset.univ fun a _ => (h_sub.memLp_X.eval_piLp a).const_mul (β a)
        exact h_sub.memLp_Y₁.sub hinner
      have he4_int : Integrable (fun ω => (Ch12.structError Y X β 0 ω) ^ 4) P := by
        have hr := he4.integrable_norm_rpow (by norm_num) (by norm_num)
        simpa [Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)] using hr
      have hΩ_entry : ∀ a b : Fin (ℓ_a + k₂),
          Integrable (fun ω => Z_full 0 ω a * Z_full 0 ω b * (Ch12.structError Y X β 0 ω) ^ 2) P := by
        intro a b
        have hZa4_int : Integrable (fun ω => (Z_full 0 ω a) ^ 4) P := by
          have hr := (hmemLp_Zf.eval_piLp a).integrable_norm_rpow (by norm_num) (by norm_num)
          simpa [Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)] using hr
        have hZb4_int : Integrable (fun ω => (Z_full 0 ω b) ^ 4) P := by
          have hr := (hmemLp_Zf.eval_piLp b).integrable_norm_rpow (by norm_num) (by norm_num)
          simpa [Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)] using hr
        refine ((hZa4_int.add hZb4_int).add he4_int).mono'
          ((((hmemLp_Zf.eval_piLp a).aestronglyMeasurable).mul
            (hmemLp_Zf.eval_piLp b).aestronglyMeasurable).mul (he4.aestronglyMeasurable.pow 2))
          (ae_of_all P fun ω => ?_)
        dsimp only [Pi.add_apply]
        set x := Z_full 0 ω a
        set y := Z_full 0 ω b
        set e := Ch12.structError Y X β 0 ω
        rw [Real.norm_eq_abs, abs_le]
        constructor <;>
          nlinarith [sq_nonneg (x ^ 2 - y ^ 2), sq_nonneg (x * y - e ^ 2),
            sq_nonneg (x * y + e ^ 2), sq_nonneg (x * y), sq_nonneg (e ^ 2)]
      have hΩ_qf : u ⬝ᵥ (Ch12.scoreCov2SLS P (Y 0) (X 0) (Z_full 0) β *ᵥ u) =
          ∫ ω, (∑ a : Fin (ℓ_a + k₂), u a * Z_full 0 ω a) ^ 2 *
            (Ch12.structError Y X β 0 ω) ^ 2 ∂P := by
        simp only [Ch12.scoreCov2SLS, dotProduct, Matrix.mulVec, Matrix.of_apply]
        change (∑ a, u a * ∑ b,
            (∫ ω, Z_full 0 ω a * Z_full 0 ω b * (Ch12.structError Y X β 0 ω) ^ 2 ∂P) * u b) = _
        have h1 : (∑ a, u a * ∑ b,
            (∫ ω, Z_full 0 ω a * Z_full 0 ω b * (Ch12.structError Y X β 0 ω) ^ 2 ∂P) * u b) =
            ∑ a, ∑ b, ∫ ω, u a *
              (Z_full 0 ω a * Z_full 0 ω b * (Ch12.structError Y X β 0 ω) ^ 2 * u b) ∂P := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [← integral_mul_const, ← integral_const_mul]
        rw [h1]
        have h2 : (∑ a, ∑ b, ∫ ω, u a *
            (Z_full 0 ω a * Z_full 0 ω b * (Ch12.structError Y X β 0 ω) ^ 2 * u b) ∂P) =
            ∫ ω, ∑ a, ∑ b, u a *
              (Z_full 0 ω a * Z_full 0 ω b * (Ch12.structError Y X β 0 ω) ^ 2 * u b) ∂P := by
          calc ∑ a, ∑ b, ∫ ω, u a *
                (Z_full 0 ω a * Z_full 0 ω b * (Ch12.structError Y X β 0 ω) ^ 2 * u b) ∂P
              = ∑ a, ∫ ω, ∑ b, u a *
                  (Z_full 0 ω a * Z_full 0 ω b * (Ch12.structError Y X β 0 ω) ^ 2 * u b) ∂P :=
                Finset.sum_congr rfl fun a _ =>
                  (integral_finsetSum Finset.univ fun b _ =>
                    ((hΩ_entry a b).mul_const (u b)).const_mul (u a)).symm
            _ = ∫ ω, ∑ a, ∑ b, u a *
                  (Z_full 0 ω a * Z_full 0 ω b * (Ch12.structError Y X β 0 ω) ^ 2 * u b) ∂P :=
                (integral_finsetSum Finset.univ fun a _ =>
                  integrable_finsetSum Finset.univ fun b _ =>
                    ((hΩ_entry a b).mul_const (u b)).const_mul (u a)).symm
        rw [h2]
        refine integral_congr_ae (ae_of_all P fun _ => ?_)
        simp only [sq, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      have hΩ_zero : u ⬝ᵥ (Ch12.scoreCov2SLS P (Y 0) (X 0) (Z_full 0) β *ᵥ u) = 0 := by
        rw [hΩ_qf]
        have hae_prod : (fun ω => (∑ a : Fin (ℓ_a + k₂), u a * Z_full 0 ω a) ^ 2 *
            (Ch12.structError Y X β 0 ω) ^ 2) =ᵐ[P] 0 := by
          filter_upwards [hae0] with ω hω
          change (∑ a, u a * Z_full 0 ω a) ^ 2 * (Ch12.structError Y X β 0 ω) ^ 2 = 0
          rw [show (∑ a, u a * Z_full 0 ω a) ^ 2 = 0 from hω, zero_mul]
        rw [integral_congr_ae hae_prod, Pi.zero_def, integral_zero]
      have hp := hΩ_full.dotProduct_mulVec_pos hu
      rw [star_trivial] at hp
      linarith
  -- Full rank of popCrossMat P (Z_full 0) (X 0)
  have hrank_Zf : (Ch12.popCrossMat P (Z_full 0) (X 0)).rank = k := by
    rw [Ch07.matrix_rank_eq_iff_injective_mulVec]
    have hinj_a : Function.Injective (Ch12.popCrossMat P (Z_a 0) (X 0)).mulVec :=
      (Ch07.matrix_rank_eq_iff_injective_mulVec _).mp h_sub.rank_QZX
    intro u v huv
    apply hinj_a
    ext a
    have hc := congrFun huv (Fin.castAdd k₂ a)
    simpa [Ch12.popCrossMat, Matrix.mulVec, dotProduct, Z_full, stackEuclid] using hc
  -- Exogeneity of Z_full
  have hexog_Zf : ∀ c : Fin (ℓ_a + k₂),
      ∫ ω, Z_full 0 ω c * (Y 0 ω - ⟪X 0 ω, β⟫) ∂P = 0 := fun c => by
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective c
    cases s with
    | inl a =>
        simpa [Z_full, stackEuclid] using h_sub.exog a
    | inr j =>
        simpa [Z_full, stackEuclid, subX] using hH₀ j
  exact {
    indep := hindep
    ident := hident
    memLp_Y₁ := h_sub.memLp_Y₁
    memLp_X := h_sub.memLp_X
    memLp_Z := hmemLp_Zf
    posDef_QZZ := hQZZ_pd
    rank_QZX := hrank_Zf
    exog := hexog_Zf
    posDef_Ω := hΩ_full }

/-! ### Theorem 13.16 (GMM Endogeneity C Test) -/

/-- ECON Theorem 13.16.
GMM Endogeneity `C`-Test: in the linear IV model `Y = Z₁' β₁ + Y₂' β₂ + e` with `0 < k₂`,
regressors `X = stackEuclid Z₁ Y₂`, maintained exogenous instruments `Z_a = stackEuclid Z₁ Z₂`,
and augmented instruments `Z_full = stackEuclid Z_a Y₂`, under `Ch12.Assumption12_2 P Y X Z_a β`,
augmented moment covariance positivity `(scoreCov2SLS P (Y 0) (X 0) (Z_full 0) β).PosDef`,
`H₀ : ∀ j, E[Y₂_j e] = 0`, and consistent efficient weight estimators:
1. Partialed-out rank identity: `(popCrossMat P (Z_a 0) (X 0)).rank = k₁ + (popCrossMat P Z₂_tilde (Y₂ 0)).rank`
   (reducing to `k₁ + (popCrossMat P (Z₂ 0) (Y₂ 0)).rank` when `popCrossMat P (Z₂ 0) (Z₁ 0) = 0`).
2. `gmmSubsetCStatistic Y X Z_full Z_a Ωhat_full Ωtilde_full Ωhat_sub Ωtilde_sub →d chiSquared k₂`.
3. For `α = 1 - cdf (chiSquared k₂) c`, `P.real {ω | c < C_n ω} → α` (asymptotic size `α`). -/
theorem theorem_13_16 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k₁ k₂ ℓ₂ : ℕ} (hk₂ : 0 < k₂)
    {Y : ℕ → Ω → ℝ}
    {Z₁ : ℕ → Ω → EuclideanSpace ℝ (Fin k₁)}
    {Y₂ : ℕ → Ω → EuclideanSpace ℝ (Fin k₂)}
    {Z₂ : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ₂)}
    {β : EuclideanSpace ℝ (Fin (k₁ + k₂))}
    (h_sub : Ch12.Assumption12_2 P Y
      (fun i ω => stackEuclid (Z₁ i ω) (Y₂ i ω))
      (fun i ω => stackEuclid (Z₁ i ω) (Z₂ i ω)) β)
    (hH₀ : ∀ j : Fin k₂, ∫ ω, Y₂ 0 ω j *
      (Y 0 ω - ⟪stackEuclid (Z₁ 0 ω) (Y₂ 0 ω), β⟫) ∂P = 0)
    (hΩ_full : (Ch12.scoreCov2SLS P (Y 0)
      (fun ω => stackEuclid (Z₁ 0 ω) (Y₂ 0 ω))
      (fun ω => stackEuclid (stackEuclid (Z₁ 0 ω) (Z₂ 0 ω)) (Y₂ 0 ω)) β).PosDef)
    {Ωhat_full Ωtilde_full :
      ℕ → Ω → Matrix (Fin ((k₁ + ℓ₂) + k₂)) (Fin ((k₁ + ℓ₂) + k₂)) ℝ}
    {Ωhat_sub Ωtilde_sub : ℕ → Ω → Matrix (Fin (k₁ + ℓ₂)) (Fin (k₁ + ℓ₂)) ℝ}
    (hΩhf_aem : ∀ n, AEMeasurable (Ωhat_full n) P)
    (hΩtf_aem : ∀ n, AEMeasurable (Ωtilde_full n) P)
    (hΩhs_aem : ∀ n, AEMeasurable (Ωhat_sub n) P)
    (hΩts_aem : ∀ n, AEMeasurable (Ωtilde_sub n) P)
    (hΩhf_inm : TendstoInMeasure P Ωhat_full atTop
      (fun _ => Ch12.scoreCov2SLS P (Y 0) (fun ω => stackEuclid (Z₁ 0 ω) (Y₂ 0 ω))
        (fun ω => stackEuclid (stackEuclid (Z₁ 0 ω) (Z₂ 0 ω)) (Y₂ 0 ω)) β))
    (hΩtf_inm : TendstoInMeasure P Ωtilde_full atTop
      (fun _ => Ch12.scoreCov2SLS P (Y 0) (fun ω => stackEuclid (Z₁ 0 ω) (Y₂ 0 ω))
        (fun ω => stackEuclid (stackEuclid (Z₁ 0 ω) (Z₂ 0 ω)) (Y₂ 0 ω)) β))
    (hΩhs_inm : TendstoInMeasure P Ωhat_sub atTop
      (fun _ => Ch12.scoreCov2SLS P (Y 0) (fun ω => stackEuclid (Z₁ 0 ω) (Y₂ 0 ω))
        (fun ω => stackEuclid (Z₁ 0 ω) (Z₂ 0 ω)) β))
    (hΩts_inm : TendstoInMeasure P Ωtilde_sub atTop
      (fun _ => Ch12.scoreCov2SLS P (Y 0) (fun ω => stackEuclid (Z₁ 0 ω) (Y₂ 0 ω))
        (fun ω => stackEuclid (Z₁ 0 ω) (Z₂ 0 ω)) β)) :
    let X := fun i ω => stackEuclid (Z₁ i ω) (Y₂ i ω)
    let Z_a := fun i ω => stackEuclid (Z₁ i ω) (Z₂ i ω)
    let Z_full := fun i ω => stackEuclid (Z_a i ω) (Y₂ i ω)
    let Z₂_tilde : Ω → EuclideanSpace ℝ (Fin ℓ₂) := fun ω =>
      Z₂ 0 ω - WithLp.toLp 2
        (((Ch12.popCrossMat P (Z₂ 0) (Z₁ 0) * (Ch12.popCrossMat P (Z₁ 0) (Z₁ 0))⁻¹) *ᵥ
          (Z₁ 0 ω).ofLp))
    ((Ch12.popCrossMat P (Z_a 0) (X 0)).rank =
        k₁ + (Ch12.popCrossMat P Z₂_tilde (Y₂ 0)).rank ∧
      (Ch12.popCrossMat P (Z₂ 0) (Z₁ 0) = 0 →
        (Ch12.popCrossMat P (Z_a 0) (X 0)).rank = k₁ + (Ch12.popCrossMat P (Z₂ 0) (Y₂ 0)).rank)) ∧
    (∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
      {Q_lim : Ω' → ℝ},
      HasLaw Q_lim (StatLean.MultipleTesting.chiSquared k₂) P' →
      TendstoInDistribution
        (gmmSubsetCStatistic Y X Z_full Z_a Ωhat_full Ωtilde_full Ωhat_sub Ωtilde_sub)
        atTop Q_lim (fun _ => P) P') ∧
    (∀ {c α : ℝ}, α = 1 - ProbabilityTheory.cdf (StatLean.MultipleTesting.chiSquared k₂) c →
      Tendsto (fun n => P.real
        {ω | c < gmmSubsetCStatistic Y X Z_full Z_a Ωhat_full Ωtilde_full Ωhat_sub Ωtilde_sub n ω})
        atTop (𝓝 α)) := by
  intro X Z_a Z_full Z₂_tilde
  -- 1. Partialed-out rank identity
  have hZ₁_L2 : MemLp (Z₁ 0) 2 P := by
    have h4 : MemLp (Z₁ 0) 4 P := memLp_euclideanSpace_of_coord fun a => by
      simpa [Z_a, stackEuclid] using h_sub.memLp_Z.eval_piLp (Fin.castAdd ℓ₂ a)
    exact h4.mono_exponent (by norm_num)
  have hZ₂_L2 : MemLp (Z₂ 0) 2 P := by
    have h4 : MemLp (Z₂ 0) 4 P := memLp_euclideanSpace_of_coord fun b => by
      simpa [Z_a, stackEuclid] using h_sub.memLp_Z.eval_piLp (Fin.natAdd k₁ b)
    exact h4.mono_exponent (by norm_num)
  have hY₂_L2 : MemLp (Y₂ 0) 2 P := by
    have h4 : MemLp (Y₂ 0) 4 P := memLp_euclideanSpace_of_coord fun j => by
      simpa [X, stackEuclid] using h_sub.memLp_X.eval_piLp (Fin.natAdd k₁ j)
    exact h4.mono_exponent (by norm_num)
  have hQ₁₁_pd : (Ch12.popCrossMat P (Z₁ 0) (Z₁ 0)).PosDef := by
    let R₁ := subInstSelector k₁ ℓ₂
    have hR₁_inj : Function.Injective R₁.mulVec := by
      intro u v huv; ext a
      simpa [R₁, subInstSelector, Matrix.mulVec, dotProduct, Fin.castAdd_inj] using
        congrFun huv (Fin.castAdd ℓ₂ a)
    have hsub_eq : R₁ᵀ * Ch12.popCrossMat P (Z_a 0) (Z_a 0) * R₁ =
        Ch12.popCrossMat P (Z₁ 0) (Z₁ 0) := by
      ext a b; simp [R₁, subInstSelector, Ch12.popCrossMat, Matrix.mul_apply, Z_a, stackEuclid]
    rw [← hsub_eq]; exact posDef_quad_p2 h_sub.posDef_QZZ hR₁_inj
  have hrk_id := partialed_instrument_rank_eq hZ₁_L2 hZ₂_L2 hY₂_L2 hQ₁₁_pd
  have hrk_orth : Ch12.popCrossMat P (Z₂ 0) (Z₁ 0) = 0 →
      (Ch12.popCrossMat P (Z_a 0) (X 0)).rank = k₁ + (Ch12.popCrossMat P (Z₂ 0) (Y₂ 0)).rank := by
    intro h0
    have hZt_eq : Z₂_tilde = Z₂ 0 := by
      ext ω b; simp [Z₂_tilde, h0]
    dsimp only [Z₂_tilde] at hZt_eq
    rw [hrk_id, hZt_eq]
  -- 2 & 3. Build full Assumption 12.2 and invoke Theorem 13.15
  let idx : Fin k₂ → Fin (k₁ + k₂) := Fin.natAdd k₁
  have hY₂_proj : ∀ i ω, (WithLp.toLp 2 fun j => X i ω (idx j)) = Y₂ i ω := fun i ω => by
    ext j; simp [X, idx, stackEuclid]
  have hH₀' : ∀ j : Fin k₂, ∫ ω, X 0 ω (idx j) * (Y 0 ω - ⟪X 0 ω, β⟫) ∂P = 0 := fun j => by
    simpa [X, idx, stackEuclid] using hH₀ j
  have hΩ_full' : (Ch12.scoreCov2SLS P (Y 0) (X 0)
      (fun ω => stackEuclid (Z_a 0 ω) (WithLp.toLp 2 fun j => X 0 ω (idx j))) β).PosDef := by
    simpa only [hY₂_proj 0] using hΩ_full
  have h_full_proj := assumption12_2_augmented_endog idx h_sub hH₀' hΩ_full'
  have hZf_eq : (fun i ω => stackEuclid (Z_a i ω) (WithLp.toLp 2 fun j => X i ω (idx j))) =
      Z_full := funext fun i => funext fun ω => by rw [hY₂_proj i ω]
  rw [hZf_eq] at h_full_proj
  have h15 := theorem_13_15 hk₂ h_full_proj h_sub.rank_QZX
    hΩhf_aem hΩtf_aem hΩhs_aem hΩts_aem hΩhf_inm hΩtf_inm hΩhs_inm hΩts_inm
  exact ⟨⟨hrk_id, hrk_orth⟩, h15.1, h15.2⟩

/-! ### Theorem 13.17 (GMM Subset Endogeneity C Test) -/

/-- ECON Theorem 13.17.
GMM Subset Endogeneity `C`-Test: in the linear IV model `Y = Z₁' β₁ + Y₂' β₂ + Y₃' β₃ + e` with
`0 < k₂`, regressors `X = stackEuclid Z₁ (stackEuclid Y₂ Y₃)`, maintained exogenous instruments
`Z_a = stackEuclid Z₁ Z₂`, and augmented instruments `Z_full = stackEuclid Z_a Y₂` (keeping `Y₃`
instrumented), under `Ch12.Assumption12_2 P Y X Z_a β`, augmented moment covariance positivity
`(scoreCov2SLS P (Y 0) (X 0) (Z_full 0) β).PosDef`, `H₀ : ∀ j, E[Y₂_j e] = 0`, and consistent
efficient weight estimators:
1. Partialed-out rank identity:
   `(popCrossMat P (Z_a 0) (X 0)).rank = k₁ + (popCrossMat P Z₂_tilde (stackEuclid (Y₂ 0) (Y₃ 0))).rank`
   (reducing to `k₁ + (popCrossMat P (Z₂ 0) (stackEuclid (Y₂ 0) (Y₃ 0))).rank` when `E[Z₂ Z₁'] = 0`).
2. `gmmSubsetCStatistic Y X Z_full Z_a Ωhat_full Ωtilde_full Ωhat_sub Ωtilde_sub →d chiSquared k₂`.
3. For `α = 1 - cdf (chiSquared k₂) c`, `P.real {ω | c < C_n ω} → α` (asymptotic size `α`). -/
theorem theorem_13_17 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k₁ k₂ k₃ ℓ₂ : ℕ} (hk₂ : 0 < k₂)
    {Y : ℕ → Ω → ℝ}
    {Z₁ : ℕ → Ω → EuclideanSpace ℝ (Fin k₁)}
    {Y₂ : ℕ → Ω → EuclideanSpace ℝ (Fin k₂)}
    {Y₃ : ℕ → Ω → EuclideanSpace ℝ (Fin k₃)}
    {Z₂ : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ₂)}
    {β : EuclideanSpace ℝ (Fin (k₁ + (k₂ + k₃)))}
    (h_sub : Ch12.Assumption12_2 P Y
      (fun i ω => stackEuclid (Z₁ i ω) (stackEuclid (Y₂ i ω) (Y₃ i ω)))
      (fun i ω => stackEuclid (Z₁ i ω) (Z₂ i ω)) β)
    (hH₀ : ∀ j : Fin k₂, ∫ ω, Y₂ 0 ω j *
      (Y 0 ω - ⟪stackEuclid (Z₁ 0 ω) (stackEuclid (Y₂ 0 ω) (Y₃ 0 ω)), β⟫) ∂P = 0)
    (hΩ_full : (Ch12.scoreCov2SLS P (Y 0)
      (fun ω => stackEuclid (Z₁ 0 ω) (stackEuclid (Y₂ 0 ω) (Y₃ 0 ω)))
      (fun ω => stackEuclid (stackEuclid (Z₁ 0 ω) (Z₂ 0 ω)) (Y₂ 0 ω)) β).PosDef)
    {Ωhat_full Ωtilde_full :
      ℕ → Ω → Matrix (Fin ((k₁ + ℓ₂) + k₂)) (Fin ((k₁ + ℓ₂) + k₂)) ℝ}
    {Ωhat_sub Ωtilde_sub : ℕ → Ω → Matrix (Fin (k₁ + ℓ₂)) (Fin (k₁ + ℓ₂)) ℝ}
    (hΩhf_aem : ∀ n, AEMeasurable (Ωhat_full n) P)
    (hΩtf_aem : ∀ n, AEMeasurable (Ωtilde_full n) P)
    (hΩhs_aem : ∀ n, AEMeasurable (Ωhat_sub n) P)
    (hΩts_aem : ∀ n, AEMeasurable (Ωtilde_sub n) P)
    (hΩhf_inm : TendstoInMeasure P Ωhat_full atTop
      (fun _ => Ch12.scoreCov2SLS P (Y 0)
        (fun ω => stackEuclid (Z₁ 0 ω) (stackEuclid (Y₂ 0 ω) (Y₃ 0 ω)))
        (fun ω => stackEuclid (stackEuclid (Z₁ 0 ω) (Z₂ 0 ω)) (Y₂ 0 ω)) β))
    (hΩtf_inm : TendstoInMeasure P Ωtilde_full atTop
      (fun _ => Ch12.scoreCov2SLS P (Y 0)
        (fun ω => stackEuclid (Z₁ 0 ω) (stackEuclid (Y₂ 0 ω) (Y₃ 0 ω)))
        (fun ω => stackEuclid (stackEuclid (Z₁ 0 ω) (Z₂ 0 ω)) (Y₂ 0 ω)) β))
    (hΩhs_inm : TendstoInMeasure P Ωhat_sub atTop
      (fun _ => Ch12.scoreCov2SLS P (Y 0)
        (fun ω => stackEuclid (Z₁ 0 ω) (stackEuclid (Y₂ 0 ω) (Y₃ 0 ω)))
        (fun ω => stackEuclid (Z₁ 0 ω) (Z₂ 0 ω)) β))
    (hΩts_inm : TendstoInMeasure P Ωtilde_sub atTop
      (fun _ => Ch12.scoreCov2SLS P (Y 0)
        (fun ω => stackEuclid (Z₁ 0 ω) (stackEuclid (Y₂ 0 ω) (Y₃ 0 ω)))
        (fun ω => stackEuclid (Z₁ 0 ω) (Z₂ 0 ω)) β)) :
    let Y₂₃ := fun i ω => stackEuclid (Y₂ i ω) (Y₃ i ω)
    let X := fun i ω => stackEuclid (Z₁ i ω) (Y₂₃ i ω)
    let Z_a := fun i ω => stackEuclid (Z₁ i ω) (Z₂ i ω)
    let Z_full := fun i ω => stackEuclid (Z_a i ω) (Y₂ i ω)
    let Z₂_tilde : Ω → EuclideanSpace ℝ (Fin ℓ₂) := fun ω =>
      Z₂ 0 ω - WithLp.toLp 2
        (((Ch12.popCrossMat P (Z₂ 0) (Z₁ 0) * (Ch12.popCrossMat P (Z₁ 0) (Z₁ 0))⁻¹) *ᵥ
          (Z₁ 0 ω).ofLp))
    ((Ch12.popCrossMat P (Z_a 0) (X 0)).rank =
        k₁ + (Ch12.popCrossMat P Z₂_tilde (Y₂₃ 0)).rank ∧
      (Ch12.popCrossMat P (Z₂ 0) (Z₁ 0) = 0 →
        (Ch12.popCrossMat P (Z_a 0) (X 0)).rank =
          k₁ + (Ch12.popCrossMat P (Z₂ 0) (Y₂₃ 0)).rank)) ∧
    (∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
      {Q_lim : Ω' → ℝ},
      HasLaw Q_lim (StatLean.MultipleTesting.chiSquared k₂) P' →
      TendstoInDistribution
        (gmmSubsetCStatistic Y X Z_full Z_a Ωhat_full Ωtilde_full Ωhat_sub Ωtilde_sub)
        atTop Q_lim (fun _ => P) P') ∧
    (∀ {c α : ℝ}, α = 1 - ProbabilityTheory.cdf (StatLean.MultipleTesting.chiSquared k₂) c →
      Tendsto (fun n => P.real
        {ω | c < gmmSubsetCStatistic Y X Z_full Z_a Ωhat_full Ωtilde_full Ωhat_sub Ωtilde_sub n ω})
        atTop (𝓝 α)) := by
  intro Y₂₃ X Z_a Z_full Z₂_tilde
  have hZ₁_L2 : MemLp (Z₁ 0) 2 P := by
    have h4 : MemLp (Z₁ 0) 4 P := memLp_euclideanSpace_of_coord fun a => by
      simpa [Z_a, stackEuclid] using h_sub.memLp_Z.eval_piLp (Fin.castAdd ℓ₂ a)
    exact h4.mono_exponent (by norm_num)
  have hZ₂_L2 : MemLp (Z₂ 0) 2 P := by
    have h4 : MemLp (Z₂ 0) 4 P := memLp_euclideanSpace_of_coord fun b => by
      simpa [Z_a, stackEuclid] using h_sub.memLp_Z.eval_piLp (Fin.natAdd k₁ b)
    exact h4.mono_exponent (by norm_num)
  have hY₂₃_L2 : MemLp (Y₂₃ 0) 2 P := by
    have h4 : MemLp (Y₂₃ 0) 4 P := memLp_euclideanSpace_of_coord fun j =>
      (h_sub.memLp_X.eval_piLp (Fin.natAdd k₁ j)).ae_eq
        (ae_of_all P fun ω => by simp [Y₂₃, stackEuclid])
    exact h4.mono_exponent (by norm_num)
  have hQ₁₁_pd : (Ch12.popCrossMat P (Z₁ 0) (Z₁ 0)).PosDef := by
    let R₁ := subInstSelector k₁ ℓ₂
    have hR₁_inj : Function.Injective R₁.mulVec := by
      intro u v huv; ext a
      simpa [R₁, subInstSelector, Matrix.mulVec, dotProduct, Fin.castAdd_inj] using
        congrFun huv (Fin.castAdd ℓ₂ a)
    have hsub_eq : R₁ᵀ * Ch12.popCrossMat P (Z_a 0) (Z_a 0) * R₁ =
        Ch12.popCrossMat P (Z₁ 0) (Z₁ 0) := by
      ext a b; simp [R₁, subInstSelector, Ch12.popCrossMat, Matrix.mul_apply, Z_a, stackEuclid]
    rw [← hsub_eq]; exact posDef_quad_p2 h_sub.posDef_QZZ hR₁_inj
  have hrk_id := partialed_instrument_rank_eq hZ₁_L2 hZ₂_L2 hY₂₃_L2 hQ₁₁_pd
  have hrk_orth : Ch12.popCrossMat P (Z₂ 0) (Z₁ 0) = 0 →
      (Ch12.popCrossMat P (Z_a 0) (X 0)).rank = k₁ + (Ch12.popCrossMat P (Z₂ 0) (Y₂₃ 0)).rank := by
    intro h0
    have hZt_eq : Z₂_tilde = Z₂ 0 := by ext ω b; simp [Z₂_tilde, h0]
    dsimp only [Z₂_tilde] at hZt_eq
    rw [hrk_id, hZt_eq]
  let idx : Fin k₂ → Fin (k₁ + (k₂ + k₃)) := fun j => Fin.natAdd k₁ (Fin.castAdd k₃ j)
  have hY₂_proj : ∀ i ω, (WithLp.toLp 2 fun j => X i ω (idx j)) = Y₂ i ω := fun i ω => by
    ext j; simp [X, Y₂₃, idx, stackEuclid]
  have hH₀' : ∀ j : Fin k₂, ∫ ω, X 0 ω (idx j) * (Y 0 ω - ⟪X 0 ω, β⟫) ∂P = 0 := fun j => by
    simpa [X, Y₂₃, idx, stackEuclid] using hH₀ j
  have hΩ_full' : (Ch12.scoreCov2SLS P (Y 0) (X 0)
      (fun ω => stackEuclid (Z_a 0 ω) (WithLp.toLp 2 fun j => X 0 ω (idx j))) β).PosDef := by
    simpa only [hY₂_proj 0] using hΩ_full
  have h_full_proj := assumption12_2_augmented_endog idx h_sub hH₀' hΩ_full'
  have hZf_eq : (fun i ω => stackEuclid (Z_a i ω) (WithLp.toLp 2 fun j => X i ω (idx j))) =
      Z_full := funext fun i => funext fun ω => by rw [hY₂_proj i ω]
  rw [hZf_eq] at h_full_proj
  have h15 := theorem_13_15 hk₂ h_full_proj h_sub.rank_QZX
    hΩhf_aem hΩtf_aem hΩhs_aem hΩts_aem hΩhf_inm hΩtf_inm hΩhs_inm hΩts_inm
  exact ⟨⟨hrk_id, hrk_orth⟩, h15.1, h15.2⟩

/-! ### Proposition 13.1 (Nonlinear GMM Consistency and Asymptotic Normality) -/

/-- If `M.PosSemidef` and `IsUnit M.det`, then `M.PosDef`. -/
private lemma posDef_of_posSemidef_isUnit_det {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hpsd : M.PosSemidef) (hdet : IsUnit M.det) : M.PosDef := by
  have hR_psd : (CFC.sqrt M).PosSemidef := by
    have h0 : (CFC.sqrt M - 0).PosSemidef := Matrix.le_iff.mp (CFC.sqrt_nonneg M)
    simpa using h0
  have hR_symm : (CFC.sqrt M).IsSymm := by
    rw [Matrix.IsSymm, ← conjTranspose_eq_transpose_of_trivial]
    exact hR_psd.isHermitian
  have hRR : CFC.sqrt M * CFC.sqrt M = M := CFC.sqrt_mul_sqrt_self M hpsd.nonneg
  have hR_det : IsUnit (CFC.sqrt M).det := by
    have hmul : (CFC.sqrt M).det * (CFC.sqrt M).det = M.det := by rw [← Matrix.det_mul, hRR]
    exact isUnit_of_mul_isUnit_left (hmul ▸ hdet)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun x hx => ?_
  rw [star_trivial]
  have hRx_ne : CFC.sqrt M *ᵥ x ≠ 0 := by
    intro h0
    have h1 : (CFC.sqrt M)⁻¹ *ᵥ (CFC.sqrt M *ᵥ x) = 0 := by rw [h0, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hR_det, Matrix.one_mulVec] at h1
    exact hx h1
  have hqf : x ⬝ᵥ (M *ᵥ x) = (CFC.sqrt M *ᵥ x) ⬝ᵥ (CFC.sqrt M *ᵥ x) := by
    calc x ⬝ᵥ (M *ᵥ x)
        = x ⬝ᵥ ((CFC.sqrt M * CFC.sqrt M) *ᵥ x) := by rw [hRR]
      _ = (CFC.sqrt M *ᵥ (CFC.sqrt M *ᵥ x)) ⬝ᵥ x := by
            rw [← Matrix.mulVec_mulVec, dotProduct_comm]
      _ = (CFC.sqrt M *ᵥ x) ⬝ᵥ (CFC.sqrt M *ᵥ x) := by
            rw [mulVec_dotProduct_transpose_p2, hR_symm.eq]
  rw [hqf]
  by_contra hle
  have hnn : 0 ≤ (CFC.sqrt M *ᵥ x) ⬝ᵥ (CFC.sqrt M *ᵥ x) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have heq0 : (CFC.sqrt M *ᵥ x) ⬝ᵥ (CFC.sqrt M *ᵥ x) = 0 := le_antisymm (not_lt.mp hle) hnn
  apply hRx_ne
  ext i
  exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
    mul_self_nonneg ((CFC.sqrt M *ᵥ x) j)).mp heq0 i (Finset.mem_univ i))

/-- Lower quadratic-form bound `lam0 * ‖u‖ ^ 2 ≤ u ⬝ᵥ (M *ᵥ u)` for `M.PosDef`. -/
private lemma posDef_lower_bound_p2 {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosDef) :
    ∃ lam0 : ℝ, 0 < lam0 ∧ ∀ u : EuclideanSpace ℝ (Fin k),
      lam0 * ‖u‖ ^ 2 ≤ u.ofLp ⬝ᵥ (M *ᵥ u.ofLp) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨1, zero_lt_one, fun u => ?_⟩
    simp [Subsingleton.elim u 0]
  · let qf : EuclideanSpace ℝ (Fin k) → ℝ := fun u => u.ofLp ⬝ᵥ (M *ᵥ u.ofLp)
    have hqf_cont : Continuous qf := by
      simp only [qf, dotProduct, Matrix.mulVec]
      exact continuous_finsetSum Finset.univ fun a _ =>
        (PiLp.continuous_apply 2 _ a).mul
          (continuous_finsetSum Finset.univ fun b _ =>
            continuous_const.mul (PiLp.continuous_apply 2 _ b))
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin k)) 1).exists_isMinOn
        ⟨EuclideanSpace.single ⟨0, hk⟩ 1, by simp⟩ hqf_cont.continuousOn
    have hu₀_norm : ‖u₀‖ = 1 := by simpa using hu₀_mem
    have hu₀_ne : u₀.ofLp ≠ 0 := fun h0 => by
      have : u₀ = 0 := by ext a; exact congrFun h0 a
      simp [this] at hu₀_norm
    have hlam_pos : 0 < qf u₀ := by
      simpa [qf, star_trivial] using hM.dotProduct_mulVec_pos hu₀_ne
    refine ⟨qf u₀, hlam_pos, fun u => ?_⟩
    by_cases hu : u = 0
    · simp [hu, qf]
    · have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have hmin_v : qf u₀ ≤ qf ((‖u‖)⁻¹ • u) :=
        hu₀_min (show (‖u‖)⁻¹ • u ∈ Metric.sphere 0 1 by
          simp [norm_smul, inv_mul_cancel₀ hun.ne'])
      have hsc : qf ((‖u‖)⁻¹ • u) = (‖u‖ ^ 2)⁻¹ * qf u := by
        dsimp [qf]
        change ((‖u‖)⁻¹ • u.ofLp) ⬝ᵥ (M *ᵥ ((‖u‖)⁻¹ • u.ofLp)) = _
        rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        ring
      rw [hsc] at hmin_v
      have hsq_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos hun
      calc qf u₀ * ‖u‖ ^ 2
          ≤ ((‖u‖ ^ 2)⁻¹ * qf u) * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right hmin_v hsq_pos.le
        _ = qf u := by field_simp [hsq_pos.ne']

private lemma nlGmm_clt_law {Ω Ω' α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {k ℓ : ℕ}
    {W_obs : ℕ → Ω → α}
    (hindep : iIndepFun W_obs P) (hident : ∀ i, IdentDistrib (W_obs i) (W_obs 0) P P)
    {g : α → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin ℓ)}
    {β₀ : EuclideanSpace ℝ (Fin k)}
    (hg₀_meas : Measurable (fun w => g w β₀))
    (hg₀_L2 : MemLp (fun ω => g (W_obs 0 ω) β₀) 2 P)
    (hg₀_zero : ∫ ω, g (W_obs 0 ω) β₀ ∂P = 0)
    {Q : Matrix (Fin ℓ) (Fin k) ℝ} {W : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hW_psd : W.PosSemidef) (hQWQ : IsUnit (Qᵀ * W * Q).det)
    {β_hat : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (hβ_aem : ∀ n, AEMeasurable (β_hat n) P)
    (horacle_diff : TendstoInMeasure P
      (fun (n : ℕ) ω =>
        Real.sqrt (n : ℝ) • (β_hat n ω - β₀) +
          WithLp.toLp 2
            (((Qᵀ * W * Q)⁻¹ * Qᵀ * W) *ᵥ
              (Real.sqrt (n : ℝ) • nlGmmSampleMoment g W_obs β₀ n ω).ofLp))
      atTop (fun _ => 0))
    {Y_lim : Ω' → EuclideanSpace ℝ (Fin k)}
    (hY_lim : HasLaw Y_lim
      (multivariateGaussian 0
        (gmmSandwich Q W (covMatrix (fun ω => g (W_obs 0 ω) β₀) P))) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (β_hat n ω - β₀))
      atTop Y_lim (fun _ => P) P' := by
  let Z₀ : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ) := fun i ω => g (W_obs i ω) β₀
  have hZ_indep : iIndepFun Z₀ P := hindep.comp (fun _ w => g w β₀) (fun _ => hg₀_meas)
  have hZ_ident : ∀ i, IdentDistrib (Z₀ i) (Z₀ 0) P P := fun i => (hident i).comp hg₀_meas
  set Ω_cov := covMatrix (Z₀ 0) P
  let P_sc : Measure (EuclideanSpace ℝ (Fin ℓ)) := multivariateGaussian 0 Ω_cov
  have hU_law : HasLaw (id : EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin ℓ)) P_sc P_sc :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hclt_raw := Hansen_PSE.Ch08.theorem_8_5 hZ_indep hZ_ident hg₀_L2 hU_law
  -- Note: for n ≥ 1, √n • nlGmmSampleMoment = (√n)⁻¹ • (∑ g(W_obs i, β₀) - n • 0)
  let S_n : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ) :=
    fun n ω => Real.sqrt (n : ℝ) • nlGmmSampleMoment g W_obs β₀ n ω
  have hS_eq : S_n = fun (n : ℕ) ω =>
      (Real.sqrt (n : ℝ))⁻¹ • (∑ i ∈ Finset.range n, Z₀ i ω - n • P[Z₀ 0]) := by
    ext n ω c
    have hz0 : P[Z₀ 0] = 0 := hg₀_zero
    rw [hz0, smul_zero, sub_zero]
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp [S_n, nlGmmSampleMoment]
    · have hsn_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)).ne'
      have hsq : (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
        (Real.mul_self_sqrt (Nat.cast_nonneg n)).symm
      simp only [S_n, nlGmmSampleMoment, Z₀, PiLp.smul_apply, smul_eq_mul, ← mul_assoc]
      congr 1
      conv_lhs => enter [2, 1]; rw [hsq]
      field_simp [hsn_ne]
  rw [← hS_eq] at hclt_raw
  set G : Matrix (Fin k) (Fin ℓ) ℝ := -((Qᵀ * W * Q)⁻¹ * Qᵀ * W)
  let L_G : EuclideanSpace ℝ (Fin ℓ) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    ProbabilityTheory.matrixToEuclideanCLMRect G
  have hmain : TendstoInDistribution (fun n ω => L_G (S_n n ω)) atTop L_G (fun _ => P) P_sc :=
    hclt_raw.continuous_comp L_G.continuous
  let rem : ℕ → Ω → EuclideanSpace ℝ (Fin k) :=
    fun n ω => Real.sqrt (n : ℝ) • (β_hat n ω - β₀) - L_G (S_n n ω)
  have hrem_inm : TendstoInMeasure P rem atTop (fun _ => 0) :=
    horacle_diff.congr
      (fun n => Eventually.of_forall fun ω => by
        ext a
        have hLG : (L_G (S_n n ω)).ofLp = G *ᵥ (S_n n ω).ofLp :=
          ProbabilityTheory.ofLp_matrixToEuclideanCLMRect G (S_n n ω)
        simp only [rem, S_n, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
          congrFun hLG a]
        simp only [G, Matrix.neg_mulVec, Pi.neg_apply, sub_neg_eq_add])
      (Eventually.of_forall fun _ => rfl)
  have hrem_aem : ∀ n, AEMeasurable (rem n) P := fun n =>
    (((hβ_aem n).sub_const β₀).const_smul (Real.sqrt (n : ℝ))).sub
      (hmain.forall_aemeasurable n)
  have htot := hmain.add_of_tendstoInMeasure_const hrem_inm hrem_aem
  have hlhs : (fun n => (fun ω => L_G (S_n n ω)) + rem n) =
      fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (β_hat n ω - β₀) := by
    ext n ω a; simp [rem]
  have hrhs : (fun z : EuclideanSpace ℝ (Fin ℓ) => L_G z + 0) = L_G := by ext z a; simp
  rw [hlhs, hrhs] at htot
  -- Compute G * Ω_cov * Gᵀ = gmmSandwich Q W Ω_cov
  have hW_symm : W.IsSymm := by
    rw [Matrix.IsSymm, ← conjTranspose_eq_transpose_of_trivial]; exact hW_psd.isHermitian
  have hM_psd : (Qᵀ * W * Q).PosSemidef := by
    have hp := hW_psd.conjTranspose_mul_mul_same Q
    simpa [conjTranspose_eq_transpose_of_trivial] using hp
  have hM_pd : (Qᵀ * W * Q).PosDef := posDef_of_posSemidef_isUnit_det hM_psd hQWQ
  have hMinv_symm : ((Qᵀ * W * Q)⁻¹).IsSymm := isSymm_of_posDef_p2 hM_pd.inv
  have hGΩGT : G * Ω_cov * Gᵀ = gmmSandwich Q W Ω_cov := by
    have hGT : Gᵀ = -(((Qᵀ * W * Q)⁻¹ * Qᵀ * W)ᵀ) := Matrix.transpose_neg _
    rw [hGT]
    dsimp only [G, gmmSandwich]
    rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_mul, neg_neg,
      Matrix.transpose_mul ((Qᵀ * W * Q)⁻¹ * Qᵀ) W,
      Matrix.transpose_mul (Qᵀ * W * Q)⁻¹ Qᵀ,
      Matrix.transpose_transpose Q, hW_symm.eq, hMinv_symm.eq]
    simp only [Matrix.mul_assoc]
  have hmap_eq : P_sc.map L_G = P'.map Y_lim := by
    dsimp [P_sc]
    rw [multivariateGaussian_map_clm L_G 0 (covMatrix_posSemidef hg₀_L2), map_zero,
      clmToMatrix_matrixToEuclideanCLMRect, hGΩGT, hY_lim.map_eq]
  have : IsProbabilityMeasure (P_sc.map L_G) :=
    isProbabilityMeasure_map_of_aemeasurable htot.aemeasurable_limit
  have : IsProbabilityMeasure (P'.map Y_lim) :=
    isProbabilityMeasure_map_of_aemeasurable hY_lim.aemeasurable
  refine ⟨htot.forall_aemeasurable, hY_lim.aemeasurable, ?_⟩
  have hpt : (⟨P_sc.map L_G, inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin k))) =
      ⟨P'.map Y_lim, inferInstance⟩ := Subtype.ext hmap_eq
  rw [← hpt]
  exact htot.tendsto

private lemma nlGmm_quad_pert_bound {k ℓ : ℕ}
    {u₀ g_b : EuclideanSpace ℝ (Fin ℓ)}
    {J₀ : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)}
    {Q : Matrix (Fin ℓ) (Fin k) ℝ}
    (hJ₀_mulVec : ∀ v : EuclideanSpace ℝ (Fin k), (J₀ v).ofLp = Q *ᵥ v.ofLp)
    {W W_s : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hW_symm : W.IsSymm)
    {d : EuclideanSpace ℝ (Fin k)} {δ_n : ℝ}
    (hδn_nn : 0 ≤ δ_n) (hδn_le1 : δ_n ≤ 1)
    (hWs_le : ‖W_s - W‖ ≤ δ_n)
    (hrem : ‖g_b - u₀ - J₀ d‖ ≤ δ_n * ‖d‖) :
    |g_b.ofLp ⬝ᵥ (W_s *ᵥ g_b.ofLp) - (u₀ + J₀ d).ofLp ⬝ᵥ (W *ᵥ (u₀ + J₀ d).ofLp)| ≤
      (6 * (‖Q‖ + 1) ^ 2 * (‖W‖ + 1)) * δ_n * (‖u₀‖ ^ 2 + ‖d‖ ^ 2) := by
  set K_Q : ℝ := ‖Q‖ + 1
  have hKQ_ge1 : 1 ≤ K_Q := by dsimp only [K_Q]; linarith [norm_nonneg Q]
  have hKQ_sq : 1 ≤ K_Q ^ 2 := by nlinarith only [hKQ_ge1]
  set C_W : ℝ := 6 * K_Q ^ 2 * (‖W‖ + 1)
  let g_l : EuclideanSpace ℝ (Fin ℓ) := u₀ + J₀ d
  let ρ : EuclideanSpace ℝ (Fin ℓ) := g_b - g_l
  have hρ_eq : ρ = g_b - u₀ - J₀ d := by dsimp only [ρ, g_l]; abel
  have hρ_le : ‖ρ‖ ≤ δ_n * ‖d‖ := by rwa [hρ_eq]
  have hρ_le1 : ‖ρ‖ ≤ ‖d‖ := hρ_le.trans (mul_le_of_le_one_left (norm_nonneg _) hδn_le1)
  have hglin_le : ‖g_l‖ ≤ ‖u₀‖ + ‖Q‖ * ‖d‖ := by
    have hJ_eq : J₀ d = WithLp.toLp 2 (Q *ᵥ d.ofLp) := by
      ext a; exact congrFun (hJ₀_mulVec d) a
    calc ‖g_l‖ ≤ ‖u₀‖ + ‖J₀ d‖ := norm_add_le _ _
      _ ≤ ‖u₀‖ + ‖Q‖ * ‖d‖ := by
          rw [hJ_eq]; exact add_le_add le_rfl (frobenius_mulVec_norm_le Q d)
  have hgb_le : ‖g_b‖ ≤ ‖u₀‖ + K_Q * ‖d‖ := by
    have hsp : g_b = g_l + ρ := by dsimp only [ρ]; abel
    calc ‖g_b‖ ≤ ‖g_l‖ + ‖ρ‖ := by rw [hsp]; exact norm_add_le _ _
      _ ≤ (‖u₀‖ + ‖Q‖ * ‖d‖) + ‖d‖ := add_le_add hglin_le hρ_le1
      _ = ‖u₀‖ + K_Q * ‖d‖ := by dsimp only [K_Q]; ring
  have hgb_sq : ‖g_b‖ ^ 2 ≤ 2 * K_Q ^ 2 * (‖u₀‖ ^ 2 + ‖d‖ ^ 2) := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hgb_le 2
    have h2 : (‖u₀‖ + K_Q * ‖d‖) ^ 2 ≤ 2 * ‖u₀‖ ^ 2 + 2 * K_Q ^ 2 * ‖d‖ ^ 2 := by
      nlinarith only [sq_nonneg (‖u₀‖ - K_Q * ‖d‖)]
    have h3 : ‖u₀‖ ^ 2 ≤ K_Q ^ 2 * ‖u₀‖ ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hKQ_sq
    linarith only [h1, h2, h3]
  have hgb_lp : g_b.ofLp = g_l.ofLp + ρ.ofLp := by
    ext a
    change g_b.ofLp a = g_l.ofLp a + (g_b.ofLp a - g_l.ofLp a)
    ring
  have hdecomp_S : g_b.ofLp ⬝ᵥ (W_s *ᵥ g_b.ofLp) - g_l.ofLp ⬝ᵥ (W *ᵥ g_l.ofLp) =
      g_b.ofLp ⬝ᵥ ((W_s - W) *ᵥ g_b.ofLp) +
      (2 * (g_l.ofLp ⬝ᵥ (W *ᵥ ρ.ofLp)) + ρ.ofLp ⬝ᵥ (W *ᵥ ρ.ofLp)) := by
    have hsubW : g_b.ofLp ⬝ᵥ (W_s *ᵥ g_b.ofLp) =
        g_b.ofLp ⬝ᵥ ((W_s - W) *ᵥ g_b.ofLp) + g_b.ofLp ⬝ᵥ (W *ᵥ g_b.ofLp) := by
      rw [Matrix.sub_mulVec W_s W, dotProduct_sub, sub_add_cancel]
    rw [hsubW]
    conv_lhs => enter [1, 2]; rw [hgb_lp]
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_mulVec_symm_p2 hW_symm ρ.ofLp g_l.ofLp]
    ring
  change |g_b.ofLp ⬝ᵥ (W_s *ᵥ g_b.ofLp) - g_l.ofLp ⬝ᵥ (W *ᵥ g_l.ofLp)| ≤
    C_W * δ_n * (‖u₀‖ ^ 2 + ‖d‖ ^ 2)
  rw [hdecomp_S]
  have hp1 : |g_b.ofLp ⬝ᵥ ((W_s - W) *ᵥ g_b.ofLp)| ≤
      2 * K_Q ^ 2 * δ_n * (‖u₀‖ ^ 2 + ‖d‖ ^ 2) := by
    calc |g_b.ofLp ⬝ᵥ ((W_s - W) *ᵥ g_b.ofLp)|
        ≤ ‖W_s - W‖ * ‖g_b‖ ^ 2 := quadForm_abs_le_frobenius_p2 _ _
      _ ≤ δ_n * (2 * K_Q ^ 2 * (‖u₀‖ ^ 2 + ‖d‖ ^ 2)) :=
          mul_le_mul hWs_le hgb_sq (sq_nonneg _) hδn_nn
      _ = 2 * K_Q ^ 2 * δ_n * (‖u₀‖ ^ 2 + ‖d‖ ^ 2) := by ring
  have hp2 : |2 * (g_l.ofLp ⬝ᵥ (W *ᵥ ρ.ofLp))| ≤
      3 * K_Q ^ 2 * ‖W‖ * δ_n * (‖u₀‖ ^ 2 + ‖d‖ ^ 2) := by
    have hin : g_l.ofLp ⬝ᵥ (W *ᵥ ρ.ofLp) = ⟪g_l, WithLp.toLp 2 (W *ᵥ ρ.ofLp)⟫ := by
      rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial, dotProduct]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hin]
    have h1 : 2 * |⟪g_l, WithLp.toLp 2 (W *ᵥ ρ.ofLp)⟫| ≤
        2 * ‖W‖ * (‖u₀‖ + K_Q * ‖d‖) * (δ_n * ‖d‖) := by
      have hc1 := (abs_real_inner_le_norm g_l (WithLp.toLp 2 (W *ᵥ ρ.ofLp))).trans
        (mul_le_mul_of_nonneg_left (frobenius_mulVec_norm_le W ρ) (norm_nonneg g_l))
      have hglin_KQ : ‖g_l‖ ≤ ‖u₀‖ + K_Q * ‖d‖ := by
        dsimp only [K_Q]
        have hd_nn : 0 ≤ ‖d‖ := norm_nonneg _
        linarith only [hglin_le, hd_nn]
      have hc2 : ‖g_l‖ * (‖W‖ * ‖ρ‖) ≤ (‖u₀‖ + K_Q * ‖d‖) * (‖W‖ * (δ_n * ‖d‖)) :=
        mul_le_mul hglin_KQ (mul_le_mul_of_nonneg_left hρ_le (norm_nonneg W))
          (by positivity) (by positivity)
      have heq_r : 2 * ((‖u₀‖ + K_Q * ‖d‖) * (‖W‖ * (δ_n * ‖d‖))) =
          2 * ‖W‖ * (‖u₀‖ + K_Q * ‖d‖) * (δ_n * ‖d‖) := by ring
      linarith only [hc1, hc2, heq_r]
    have h2 : 2 * (‖u₀‖ + K_Q * ‖d‖) * ‖d‖ ≤ 3 * K_Q ^ 2 * (‖u₀‖ ^ 2 + ‖d‖ ^ 2) := by
      have h2a : 2 * ‖u₀‖ * ‖d‖ ≤ K_Q ^ 2 * (‖u₀‖ ^ 2 + ‖d‖ ^ 2) := by
        have ham : 2 * ‖u₀‖ * ‖d‖ ≤ ‖u₀‖ ^ 2 + ‖d‖ ^ 2 := by
          nlinarith only [sq_nonneg (‖u₀‖ - ‖d‖)]
        have hsc : ‖u₀‖ ^ 2 + ‖d‖ ^ 2 ≤ K_Q ^ 2 * (‖u₀‖ ^ 2 + ‖d‖ ^ 2) :=
          le_mul_of_one_le_left (by positivity) hKQ_sq
        exact ham.trans hsc
      have h2b : 2 * K_Q * ‖d‖ ^ 2 ≤ 2 * K_Q ^ 2 * (‖u₀‖ ^ 2 + ‖d‖ ^ 2) := by
        have hk2 : K_Q ≤ K_Q ^ 2 := by nlinarith only [hKQ_ge1]
        have hd2 : K_Q * ‖d‖ ^ 2 ≤ K_Q ^ 2 * ‖d‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hk2 (sq_nonneg _)
        have hu2 : 0 ≤ K_Q ^ 2 * ‖u₀‖ ^ 2 := by positivity
        linarith only [hd2, hu2]
      linarith only [h2a, h2b, show 2 * (‖u₀‖ + K_Q * ‖d‖) * ‖d‖ =
        2 * ‖u₀‖ * ‖d‖ + 2 * K_Q * ‖d‖ ^ 2 by ring]
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (norm_nonneg W) hδn_nn)
    linarith only [h1, h3, show 2 * ‖W‖ * (‖u₀‖ + K_Q * ‖d‖) * (δ_n * ‖d‖) =
        (‖W‖ * δ_n) * (2 * (‖u₀‖ + K_Q * ‖d‖) * ‖d‖) by ring,
      show (‖W‖ * δ_n) * (3 * K_Q ^ 2 * (‖u₀‖ ^ 2 + ‖d‖ ^ 2)) =
        3 * K_Q ^ 2 * ‖W‖ * δ_n * (‖u₀‖ ^ 2 + ‖d‖ ^ 2) by ring]
  have hp3 : |ρ.ofLp ⬝ᵥ (W *ᵥ ρ.ofLp)| ≤
      K_Q ^ 2 * ‖W‖ * δ_n * (‖u₀‖ ^ 2 + ‖d‖ ^ 2) := by
    have hρ2 : ‖ρ‖ ^ 2 ≤ δ_n * ‖d‖ ^ 2 := by
      calc ‖ρ‖ ^ 2 = ‖ρ‖ * ‖ρ‖ := sq _
        _ ≤ (δ_n * ‖d‖) * ‖d‖ :=
            mul_le_mul hρ_le hρ_le1 (norm_nonneg _) (mul_nonneg hδn_nn (norm_nonneg _))
        _ = δ_n * ‖d‖ ^ 2 := by ring
    calc |ρ.ofLp ⬝ᵥ (W *ᵥ ρ.ofLp)|
        ≤ ‖W‖ * ‖ρ‖ ^ 2 := quadForm_abs_le_frobenius_p2 W ρ
      _ ≤ ‖W‖ * (δ_n * ‖d‖ ^ 2) := mul_le_mul_of_nonneg_left hρ2 (norm_nonneg W)
      _ ≤ K_Q ^ 2 * ‖W‖ * δ_n * (‖u₀‖ ^ 2 + ‖d‖ ^ 2) := by
          have h1 : ‖W‖ * (δ_n * ‖d‖ ^ 2) ≤ ‖W‖ * δ_n * (‖u₀‖ ^ 2 + ‖d‖ ^ 2) := by
            have hw0 : 0 ≤ ‖W‖ * δ_n := mul_nonneg (norm_nonneg W) hδn_nn
            have hu0 : 0 ≤ ‖u₀‖ ^ 2 := sq_nonneg _
            nlinarith only [hw0, hu0]
          have h2 : ‖W‖ * δ_n * (‖u₀‖ ^ 2 + ‖d‖ ^ 2) ≤
              K_Q ^ 2 * (‖W‖ * δ_n * (‖u₀‖ ^ 2 + ‖d‖ ^ 2)) :=
            le_mul_of_one_le_left (by positivity) hKQ_sq
          linarith only [h1, h2,
            show K_Q ^ 2 * (‖W‖ * δ_n * (‖u₀‖ ^ 2 + ‖d‖ ^ 2)) =
              K_Q ^ 2 * ‖W‖ * δ_n * (‖u₀‖ ^ 2 + ‖d‖ ^ 2) by ring]
  have hsum_ub : 2 * K_Q ^ 2 * δ_n * (‖u₀‖ ^ 2 + ‖d‖ ^ 2) +
      3 * K_Q ^ 2 * ‖W‖ * δ_n * (‖u₀‖ ^ 2 + ‖d‖ ^ 2) +
      K_Q ^ 2 * ‖W‖ * δ_n * (‖u₀‖ ^ 2 + ‖d‖ ^ 2) ≤
      C_W * δ_n * (‖u₀‖ ^ 2 + ‖d‖ ^ 2) := by
    dsimp only [C_W]
    have hfac : 0 ≤ K_Q ^ 2 * δ_n * (‖u₀‖ ^ 2 + ‖d‖ ^ 2) := by positivity
    have hw0 : 0 ≤ ‖W‖ := norm_nonneg W
    nlinarith only [hfac, hw0]
  refine ((abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))).trans ?_
  linarith only [hp1, hp2, hp3, hsum_ub]

private lemma nlGmm_linearized_pythagoras {k ℓ : ℕ}
    {u₀ : EuclideanSpace ℝ (Fin ℓ)}
    {J₀ : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)}
    {Q : Matrix (Fin ℓ) (Fin k) ℝ}
    {G_mat : Matrix (Fin k) (Fin ℓ) ℝ}
    {W : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hW_symm : W.IsSymm)
    (hJ₀_mulVec : ∀ v : EuclideanSpace ℝ (Fin k), (J₀ v).ofLp = Q *ᵥ v.ofLp)
    (hQWG : (Qᵀ * W) * (Q * G_mat) = Qᵀ * W)
    (β₀ b_hat : EuclideanSpace ℝ (Fin k)) :
    let b_s := β₀ - WithLp.toLp 2 (G_mat *ᵥ u₀.ofLp)
    (u₀ + J₀ (b_hat - β₀)).ofLp ⬝ᵥ (W *ᵥ (u₀ + J₀ (b_hat - β₀)).ofLp) -
      (u₀ + J₀ (b_s - β₀)).ofLp ⬝ᵥ (W *ᵥ (u₀ + J₀ (b_s - β₀)).ofLp) =
      (b_hat - b_s).ofLp ⬝ᵥ ((Qᵀ * W * Q) *ᵥ (b_hat - b_s).ofLp) := by
  intro b_s
  have hb_sub : b_s - β₀ = -(WithLp.toLp 2 (G_mat *ᵥ u₀.ofLp)) := by dsimp [b_s]; abel
  have hJ_bs : (J₀ (b_s - β₀)).ofLp = -((Q * G_mat) *ᵥ u₀.ofLp) := by
    rw [hJ₀_mulVec, hb_sub]
    change Q *ᵥ (-(G_mat *ᵥ u₀.ofLp)) = _
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec]
  have hfoc_lin : (Qᵀ * W) *ᵥ (u₀ + J₀ (b_s - β₀)).ofLp = 0 := by
    have hgl_bs : (u₀ + J₀ (b_s - β₀)).ofLp = u₀.ofLp - (Q * G_mat) *ᵥ u₀.ofLp := by
      ext a
      have ha := congrFun hJ_bs a
      change u₀.ofLp a + (J₀ (b_s - β₀)).ofLp a = u₀.ofLp a - ((Q * G_mat) *ᵥ u₀.ofLp) a
      rw [ha, Pi.neg_apply]
      ring
    rw [hgl_bs, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hQWG, sub_self]
  let Δ : EuclideanSpace ℝ (Fin k) := b_hat - b_s
  have hgl_diff : (u₀ + J₀ (b_hat - β₀)).ofLp =
      (u₀ + J₀ (b_s - β₀)).ofLp + Q *ᵥ Δ.ofLp := by
    have hsub_b : b_hat - β₀ = (b_s - β₀) + Δ := by dsimp [Δ]; abel
    ext a
    change u₀.ofLp a + (J₀ (b_hat - β₀)).ofLp a =
      (u₀.ofLp a + (J₀ (b_s - β₀)).ofLp a) + (Q *ᵥ Δ.ofLp) a
    rw [hsub_b, map_add]
    change u₀.ofLp a + ((J₀ (b_s - β₀)).ofLp a + (J₀ Δ).ofLp a) =
      (u₀.ofLp a + (J₀ (b_s - β₀)).ofLp a) + (Q *ᵥ Δ.ofLp) a
    rw [congrFun (hJ₀_mulVec Δ) a]
    ring
  rw [hgl_diff, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
  have hc1 : (Q *ᵥ Δ.ofLp) ⬝ᵥ (W *ᵥ (u₀ + J₀ (b_s - β₀)).ofLp) = 0 := by
    rw [mulVec_dotProduct_transpose_p2, Matrix.mulVec_mulVec, hfoc_lin, dotProduct_zero]
  have hc2 : (u₀ + J₀ (b_s - β₀)).ofLp ⬝ᵥ (W *ᵥ (Q *ᵥ Δ.ofLp)) = 0 := by
    rw [dotProduct_mulVec_symm_p2 hW_symm, hc1]
  have hqΔ : (Q *ᵥ Δ.ofLp) ⬝ᵥ (W *ᵥ (Q *ᵥ Δ.ofLp)) = Δ.ofLp ⬝ᵥ ((Qᵀ * W * Q) *ᵥ Δ.ofLp) := by
    rw [mulVec_dotProduct_transpose_p2, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [hc1, hc2, hqΔ]; ring

private lemma nlGmm_oracle_linearization {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {k ℓ : ℕ}
    {W_obs : ℕ → Ω → α}
    (hindep : iIndepFun W_obs P) (hident : ∀ i, IdentDistrib (W_obs i) (W_obs 0) P P)
    {B : Set (EuclideanSpace ℝ (Fin k))}
    {β₀ : EuclideanSpace ℝ (Fin k)} (_hβ₀_B : β₀ ∈ B)
    {g : α → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin ℓ)}
    (hg₀_meas : Measurable (fun w => g w β₀))
    (hg₀_L2 : MemLp (fun ω => g (W_obs 0 ω) β₀) 2 P)
    (hg₀_zero : ∫ ω, g (W_obs 0 ω) β₀ ∂P = 0)
    {What W_sym : ℕ → Ω → Matrix (Fin ℓ) (Fin ℓ) ℝ} {W : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hW_symm : W.IsSymm)
    (hWsym_inm : TendstoInMeasure P W_sym atTop (fun _ => W))
    (hcrit_sym : ∀ b n ω,
      nlGmmCriterion g W_obs What b n ω = nlGmmCriterion g W_obs W_sym b n ω)
    {r₀ : ℝ} (hr₀_pos : 0 < r₀)
    (hB₀_sub_B : Metric.closedBall β₀ r₀ ⊆ B)
    (hg'_meas : ∀ b ∈ Metric.closedBall β₀ r₀, Measurable (fun w => fderiv ℝ (g w) b))
    {L_env : α → ℝ} (hL_int : Integrable (fun ω => L_env (W_obs 0 ω)) P)
    (hg_diff : ∀ᵐ w ∂(P.map (W_obs 0)), ∀ b ∈ Metric.closedBall β₀ r₀,
      DifferentiableAt ℝ (g w) b)
    (hg'_cont : ∀ᵐ w ∂(P.map (W_obs 0)),
      ContinuousOn (fun b => fderiv ℝ (g w) b) (Metric.closedBall β₀ r₀))
    (hg'_bound : ∀ᵐ w ∂(P.map (W_obs 0)), ∀ b ∈ Metric.closedBall β₀ r₀,
      ‖fderiv ℝ (g w) b‖ ≤ L_env w)
    (Q : Matrix (Fin ℓ) (Fin k) ℝ)
    (G_mat : Matrix (Fin k) (Fin ℓ) ℝ)
    {lam0 : ℝ} (hlam_pos : 0 < lam0)
    (hJ₀_mulVec : ∀ v : EuclideanSpace ℝ (Fin k),
      ((∫ ω, fderiv ℝ (g (W_obs 0 ω)) β₀ ∂P) v).ofLp = Q *ᵥ v.ofLp)
    (hQWG : (Qᵀ * W) * (Q * G_mat) = Qᵀ * W)
    (hM_lb : ∀ u : EuclideanSpace ℝ (Fin k),
      lam0 * ‖u‖ ^ 2 ≤ u.ofLp ⬝ᵥ ((Qᵀ * W * Q) *ᵥ u.ofLp))
    {β_hat : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (hβ_inm : TendstoInMeasure P β_hat atTop (fun _ => β₀))
    {R_rem : ℕ → Ω → ℝ}
    (hnear : ∀ n ω, ∀ b ∈ B,
      nlGmmCriterion g W_obs What (β_hat n ω) n ω ≤
        nlGmmCriterion g W_obs What b n ω + R_rem n ω)
    (hR_rate : TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ) * R_rem n ω) atTop (fun _ => 0)) :
    TendstoInMeasure P
      (fun (n : ℕ) ω =>
        Real.sqrt (n : ℝ) • (β_hat n ω - β₀) +
          WithLp.toLp 2 (G_mat *ᵥ
            (Real.sqrt (n : ℝ) • nlGmmSampleMoment g W_obs β₀ n ω).ofLp))
      atTop (fun _ => 0) := by
  have hW0_aem : AEMeasurable (W_obs 0) P := (hident 0).aemeasurable_fst
  set B₀ : Set (EuclideanSpace ℝ (Fin k)) := Metric.closedBall β₀ r₀
  have hB₀_comp : IsCompact B₀ := isCompact_closedBall β₀ r₀
  obtain ⟨_, _, hUJ_inm⟩ := uniform_lln_compact hindep hident hB₀_comp hg'_meas hL_int
    hg'_bound hg'_cont
  let J_pop : EuclideanSpace ℝ (Fin k) → (EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) :=
    fun b => ∫ ω, fderiv ℝ (g (W_obs 0 ω)) b ∂P
  set U_J : ℕ → Ω → ℝ := fun n ω =>
    ⨆ b : B₀, ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, fderiv ℝ (g (W_obs i ω)) b.1 - J_pop b.1‖
  have hdiff_all := ae_forall_iid_of_ae_map hident hg_diff
  have hg'c_all := ae_forall_iid_of_ae_map hident hg'_cont
  have hg'b_all := ae_forall_iid_of_ae_map hident hg'_bound
  have hJpop_cont : ContinuousOn J_pop B₀ :=
    continuousOn_expected_moment hW0_aem hg'_meas hL_int
      (ae_all_iff.mp hg'b_all 0) (ae_all_iff.mp hg'c_all 0)
  have hβ₀_B₀ : β₀ ∈ B₀ := Metric.mem_closedBall_self hr₀_pos.le
  set M := Qᵀ * W * Q
  let b_star : ℕ → Ω → EuclideanSpace ℝ (Fin k) :=
    fun n ω => β₀ - WithLp.toLp 2 (G_mat *ᵥ (nlGmmSampleMoment g W_obs β₀ n ω).ofLp)
  let S_n : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ) :=
    fun n ω => Real.sqrt (n : ℝ) • nlGmmSampleMoment g W_obs β₀ n ω
  have hS_tight : BoundedInProbability (fun _ : ℕ => P) S_n atTop 1 := by
    let Z₀ : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ) := fun i ω => g (W_obs i ω) β₀
    have hZ_indep : iIndepFun Z₀ P := hindep.comp (fun _ w => g w β₀) (fun _ => hg₀_meas)
    have hZ_ident : ∀ i, IdentDistrib (Z₀ i) (Z₀ 0) P P := fun i => (hident i).comp hg₀_meas
    let P_sc : Measure (EuclideanSpace ℝ (Fin ℓ)) := multivariateGaussian 0 (covMatrix (Z₀ 0) P)
    have hU : HasLaw (id : EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin ℓ)) P_sc P_sc :=
      ⟨aemeasurable_id, Measure.map_id⟩
    have hclt := Hansen_PSE.Ch08.theorem_8_5 hZ_indep hZ_ident hg₀_L2 hU
    have hS_eq : S_n = fun (n : ℕ) ω =>
        (Real.sqrt (n : ℝ))⁻¹ • (∑ i ∈ Finset.range n, Z₀ i ω - n • P[Z₀ 0]) := by
      ext n ω c
      have hz0 : P[Z₀ 0] = 0 := hg₀_zero
      rw [hz0, smul_zero, sub_zero]
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · simp [S_n, nlGmmSampleMoment]
      · have hsn_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)).ne'
        have hsq : (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
          (Real.mul_self_sqrt (Nat.cast_nonneg n)).symm
        simp only [S_n, nlGmmSampleMoment, Z₀, PiLp.smul_apply, smul_eq_mul, ← mul_assoc]
        congr 1
        conv_lhs => enter [2, 1]; rw [hsq]
        field_simp [hsn_ne]
    rw [← hS_eq] at hclt
    exact Hansen_PSE.Ch08.result_8_14_distributional_convergence_implies hclt
  have hgbar0_inm : TendstoInMeasure P (nlGmmSampleMoment g W_obs β₀) atTop (fun _ => 0) := by
    let Z₀ : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ) := fun i ω => g (W_obs i ω) β₀
    have hZ_indep : iIndepFun Z₀ P := hindep.comp (fun _ w => g w β₀) (fun _ => hg₀_meas)
    have hZ_ident : ∀ i, IdentDistrib (Z₀ i) (Z₀ 0) P P := fun i => (hident i).comp hg₀_meas
    have hwlln := Hansen_PSE.Ch07.theorem_7_6 hZ_indep hZ_ident (hg₀_L2.integrable one_le_two)
    have hz0 : P[Z₀ 0] = 0 := hg₀_zero
    rwa [hz0] at hwlln
  have hbstar_inm : TendstoInMeasure P b_star atTop (fun _ => β₀) := by
    let L_b : EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin k) :=
      fun v => β₀ - WithLp.toLp 2 (G_mat *ᵥ v.ofLp)
    have hLb_cont : Continuous L_b :=
      continuous_const.sub ((ProbabilityTheory.matrixToEuclideanCLMRect G_mat).continuous)
    have hm := tendstoInMeasure_comp_continuousAt_const (h := L_b) hLb_cont.continuousAt hgbar0_inm
    have h0 : L_b 0 = β₀ := by ext a; simp [L_b]
    rw [h0] at hm
    exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
  let G_diff : Set Ω :=
    {ω | (∀ i : ℕ, ∀ b ∈ B₀, DifferentiableAt ℝ (g (W_obs i ω)) b) ∧
         (∀ i : ℕ, ContinuousOn (fun b => fderiv ℝ (g (W_obs i ω)) b) B₀) ∧
         (∀ i : ℕ, ∀ b ∈ B₀, ‖fderiv ℝ (g (W_obs i ω)) b‖ ≤ L_env (W_obs i ω))}
  have hGd_null : P G_diffᶜ = 0 :=
    mem_ae_iff.mp (hdiff_all.and (hg'c_all.and hg'b_all))
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  refine ENNReal.tendsto_atTop_zero.mpr fun η hη => ?_
  rcases eq_or_ne η ⊤ with rfl | hη_top
  · exact ⟨0, fun _ _ => le_top⟩
  have hη_pos : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hη_top
  have hη4_pos : 0 < η.toReal / 4 := by linarith
  have hη8_pos : 0 < η.toReal / 8 := by linarith
  obtain ⟨M_S, _, hls_S⟩ := hS_tight (η.toReal / 8) hη8_pos
  have hlt_84 : ENNReal.ofReal (η.toReal / 8) < ENNReal.ofReal (η.toReal / 4) :=
    (ENNReal.ofReal_lt_ofReal_iff hη4_pos).mpr (by linarith)
  have hS_ev : ∀ᶠ (n : ℕ) in atTop,
      P {ω | M_S < ‖S_n n ω‖} < ENNReal.ofReal (η.toReal / 4) :=
    (eventually_lt_of_limsup_lt (hls_S.trans_lt hlt_84)).mono fun _ hn => by simpa using hn
  set M_S1 : ℝ := max M_S 0 + 1
  have hMS1_pos : 0 < M_S1 := by dsimp [M_S1]; positivity
  set K_Q : ℝ := ‖Q‖ + 1
  have hKQ_ge1 : 1 ≤ K_Q := by dsimp [K_Q]; linarith [norm_nonneg Q]
  set C_W : ℝ := 6 * K_Q ^ 2 * (‖W‖ + 1)
  have hCW_pos : 0 < C_W := by dsimp [C_W]; positivity
  set C_G : ℝ := ‖G_mat‖ + 1
  have hCG_pos : 0 < C_G := by dsimp [C_G]; positivity
  set K_tot : ℝ := C_W * (2 + 3 * C_G ^ 2) * M_S1 ^ 2 + 1
  have hKtot_pos : 0 < K_tot := by dsimp [K_tot]; positivity
  set δ_t : ℝ := min 1 (min (lam0 / (4 * C_W)) ((lam0 / 4) * ε ^ 2 / K_tot))
  have hδt_pos : 0 < δ_t :=
    lt_min zero_lt_one (lt_min (div_pos hlam_pos (by positivity))
      (div_pos (mul_pos (by linarith) (sq_pos_of_pos hε)) hKtot_pos))
  obtain ⟨γ_J, hγJ_pos, hJ_ball⟩ :=
    Metric.continuousWithinAt_iff.mp (hJpop_cont β₀ hβ₀_B₀) (δ_t / 3) (by positivity)
  set r : ℝ := min (r₀ / 2) (γ_J / 2)
  have hr_pos : 0 < r := lt_min (half_pos hr₀_pos) (half_pos hγJ_pos)
  have hr_lt_r₀ : r < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀_pos)
  have hr_lt_γ : r < γ_J := (min_le_right _ _).trans_lt (half_lt_self hγJ_pos)
  have hJ_osc : ∀ u ∈ Metric.closedBall β₀ r, ‖J_pop u - J_pop β₀‖ ≤ δ_t / 3 := fun u hu => by
    have hu_B₀ : u ∈ B₀ := Metric.closedBall_subset_closedBall hr_lt_r₀.le hu
    have hd_lt : dist u β₀ < γ_J := (Metric.mem_closedBall.mp hu).trans_lt hr_lt_γ
    rw [← dist_eq_norm]
    exact (hJ_ball hu_B₀ hd_lt).le
  have hUJ_ev := ((tendstoInMeasure_iff_norm.mp hUJ_inm) (δ_t / 3) (by positivity)).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη8_pos))
  have hWs_ev := ((tendstoInMeasure_iff_norm.mp hWsym_inm) (δ_t / 3) (by positivity)).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη8_pos))
  have hβ_ev := ((tendstoInMeasure_iff_norm.mp hβ_inm) r hr_pos).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη8_pos))
  have hbs_ev := ((tendstoInMeasure_iff_norm.mp hbstar_inm) r hr_pos).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη8_pos))
  have hR_ev := ((tendstoInMeasure_iff_norm.mp hR_rate)
    ((lam0 / 4) * ε ^ 2) (mul_pos (by linarith) (sq_pos_of_pos hε))).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη4_pos))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((eventually_ge_atTop 1).and
      (hS_ev.and (hUJ_ev.and (hWs_ev.and (hβ_ev.and (hbs_ev.and hR_ev))))))
  refine ⟨N₀, fun n hn => ?_⟩
  obtain ⟨hn1, hSn_bd, hUJ_bd, hWs_bd, hβ_bd, hbs_bd, hRn_bd⟩ := hN₀ n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  set Ev := G_diffᶜ ∪
    ({ω | M_S < ‖S_n n ω‖} ∪
      ({ω | δ_t / 3 ≤ ‖U_J n ω - 0‖} ∪
        ({ω | δ_t / 3 ≤ ‖W_sym n ω - W‖} ∪
          ({ω | r ≤ ‖β_hat n ω - β₀‖} ∪
            ({ω | r ≤ ‖b_star n ω - β₀‖} ∪
              {ω | (lam0 / 4) * ε ^ 2 ≤ ‖(n : ℝ) * R_rem n ω - 0‖})))))
  have hsub : {ω | ε ≤ ‖(Real.sqrt (n : ℝ) • (β_hat n ω - β₀) +
      WithLp.toLp 2 (G_mat *ᵥ (S_n n ω).ofLp)) - 0‖} ⊆ Ev := by
    intro ω hω
    by_cases hgd : ω ∈ G_diff
    · by_contra hnot
      simp only [Ev, Set.mem_union, Set.mem_compl_iff, hgd, not_true_eq_false, false_or,
        Set.mem_ofPred, not_or, not_lt, not_le] at hnot
      obtain ⟨hS_le, hUJ_lt, hWs_lt, hβ_lt, hbs_lt, hRn_lt⟩ := hnot
      obtain ⟨hd_ω, _, hb_ω⟩ := hgd
      have hfJ_bdd : BddAbove (Set.range fun u : B₀ =>
          ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, fderiv ℝ (g (W_obs i ω)) u.1 - J_pop u.1‖) := by
        refine ⟨|(n : ℝ)⁻¹| * (∑ i ∈ Finset.range n, max (L_env (W_obs i ω)) 0) +
            (|∫ ω', L_env (W_obs 0 ω') ∂P| + 1), ?_⟩
        rintro _ ⟨u, rfl⟩
        have hint_u : Integrable (fun ω' => fderiv ℝ (g (W_obs 0 ω')) u.1) P :=
          hL_int.mono' (((hg'_meas u.1 u.2).comp_aemeasurable hW0_aem).aestronglyMeasurable)
            ((ae_all_iff.mp hg'b_all 0).mono fun ω' hω' => hω' u.1 u.2)
        have hJu_le : ‖J_pop u.1‖ ≤ |∫ ω', L_env (W_obs 0 ω') ∂P| + 1 := by
          have h1 : ‖J_pop u.1‖ ≤ ∫ ω', L_env (W_obs 0 ω') ∂P :=
            (norm_integral_le_integral_norm _).trans
              (integral_mono_ae hint_u.norm hL_int
                ((ae_all_iff.mp hg'b_all 0).mono fun ω' hω' => hω' u.1 u.2))
          linarith [le_abs_self (∫ ω', L_env (W_obs 0 ω') ∂P)]
        calc ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, fderiv ℝ (g (W_obs i ω)) u.1 - J_pop u.1‖
            ≤ ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, fderiv ℝ (g (W_obs i ω)) u.1‖ + ‖J_pop u.1‖ :=
              norm_sub_le _ _
          _ ≤ |(n : ℝ)⁻¹| * (∑ i ∈ Finset.range n, ‖fderiv ℝ (g (W_obs i ω)) u.1‖) +
                (|∫ ω', L_env (W_obs 0 ω') ∂P| + 1) := by
              rw [norm_smul, Real.norm_eq_abs]
              exact add_le_add (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (abs_nonneg _)) hJu_le
          _ ≤ |(n : ℝ)⁻¹| * (∑ i ∈ Finset.range n, max (L_env (W_obs i ω)) 0) +
                (|∫ ω', L_env (W_obs 0 ω') ∂P| + 1) := by
              gcongr with i
              exact (hb_ω i u.1 u.2).trans (le_max_left _ _)
      have hUJ_nn : 0 ≤ U_J n ω :=
        (norm_nonneg _).trans (le_ciSup hfJ_bdd ⟨β₀, hβ₀_B₀⟩)
      have hUJ_lt' : U_J n ω < δ_t / 3 := by
        simpa [Real.norm_eq_abs, abs_of_nonneg hUJ_nn] using hUJ_lt
      let h_lin : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin ℓ) :=
        fun b => nlGmmSampleMoment g W_obs b n ω - J_pop β₀ (b - β₀)
      have hrem_mvt : ∀ b ∈ Metric.closedBall β₀ r,
          ‖nlGmmSampleMoment g W_obs b n ω - nlGmmSampleMoment g W_obs β₀ n ω -
            J_pop β₀ (b - β₀)‖ ≤ (U_J n ω + δ_t / 3) * ‖b - β₀‖ := by
        intro b hb_r
        let h_f' : EuclideanSpace ℝ (Fin k) →
            (EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) :=
          fun u => ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, fderiv ℝ (g (W_obs i ω)) u) - J_pop β₀
        have hh_der : ∀ u ∈ Metric.closedBall β₀ r,
            HasFDerivWithinAt h_lin (h_f' u) (Metric.closedBall β₀ r) u := fun u hu_r => by
          have hu_B₀ : u ∈ B₀ := Metric.closedBall_subset_closedBall hr_lt_r₀.le hu_r
          have hsum_d : HasFDerivAt
              (fun x => ∑ i ∈ Finset.range n, g (W_obs i ω) x)
              (∑ i ∈ Finset.range n, fderiv ℝ (g (W_obs i ω)) u) u :=
            HasFDerivAt.fun_sum fun i _ => (hd_ω i u hu_B₀).hasFDerivAt
          have hgbar_d : HasFDerivAt (fun x => nlGmmSampleMoment g W_obs x n ω)
              ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, fderiv ℝ (g (W_obs i ω)) u) u :=
            hsum_d.const_smul (n : ℝ)⁻¹
          have hlin_d : HasFDerivAt (fun x => J_pop β₀ (x - β₀)) (J_pop β₀) u :=
            ((J_pop β₀).hasFDerivAt.sub_const (J_pop β₀ β₀)).congr_of_eventuallyEq
              (Eventually.of_forall fun x => map_sub (J_pop β₀) x β₀)
          exact (hgbar_d.sub hlin_d).hasFDerivWithinAt
        have hh_bd : ∀ u ∈ Metric.closedBall β₀ r, ‖h_f' u‖ ≤ U_J n ω + δ_t / 3 :=
          fun u hu_r => by
            have hu_B₀ : u ∈ B₀ := Metric.closedBall_subset_closedBall hr_lt_r₀.le hu_r
            have h1 : ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, fderiv ℝ (g (W_obs i ω)) u -
                J_pop u‖ ≤ U_J n ω := le_ciSup hfJ_bdd ⟨u, hu_B₀⟩
            have h2 : ‖J_pop u - J_pop β₀‖ ≤ δ_t / 3 := hJ_osc u hu_r
            have hsp : h_f' u =
                ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, fderiv ℝ (g (W_obs i ω)) u - J_pop u) +
                  (J_pop u - J_pop β₀) := by dsimp only [h_f']; abel
            rw [hsp]
            exact (norm_add_le _ _).trans (add_le_add h1 h2)
        have hmvt := (convex_closedBall β₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le
          hh_der hh_bd (Metric.mem_closedBall_self hr_pos.le) hb_r
        have heq_sub : h_lin b - h_lin β₀ =
            nlGmmSampleMoment g W_obs b n ω - nlGmmSampleMoment g W_obs β₀ n ω -
              J_pop β₀ (b - β₀) := by
          dsimp only [h_lin]; rw [sub_self, map_zero, sub_zero]; abel
        rwa [heq_sub] at hmvt
      set δ_n : ℝ := ‖W_sym n ω - W‖ + (U_J n ω + δ_t / 3)
      have hδn_lt : δ_n < δ_t := by dsimp only [δ_n]; linarith only [hWs_lt, hUJ_lt']
      have hδn_nn : 0 ≤ δ_n := by
        dsimp only [δ_n]
        have hw0 : 0 ≤ ‖W_sym n ω - W‖ := norm_nonneg _
        linarith only [hw0, hUJ_nn, hδt_pos]
      have hδn_le1 : δ_n ≤ 1 := hδn_lt.le.trans (min_le_left _ _)
      have hWs_le : ‖W_sym n ω - W‖ ≤ δ_n := by
        dsimp only [δ_n]; linarith only [hUJ_nn, hδt_pos]
      let g_lin : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin ℓ) :=
        fun b => nlGmmSampleMoment g W_obs β₀ n ω + J_pop β₀ (b - β₀)
      let S_lin : EuclideanSpace ℝ (Fin k) → ℝ :=
        fun b => (g_lin b).ofLp ⬝ᵥ (W *ᵥ (g_lin b).ofLp)
      have hS_pert : ∀ b ∈ Metric.closedBall β₀ r,
          |nlGmmCriterion g W_obs W_sym b n ω - S_lin b| ≤
            C_W * δ_n * (‖nlGmmSampleMoment g W_obs β₀ n ω‖ ^ 2 + ‖b - β₀‖ ^ 2) := by
        intro b hb_r
        have hrem_δ : ‖nlGmmSampleMoment g W_obs b n ω -
            nlGmmSampleMoment g W_obs β₀ n ω - J_pop β₀ (b - β₀)‖ ≤ δ_n * ‖b - β₀‖ := by
          refine (hrem_mvt b hb_r).trans ?_
          have hw0 : 0 ≤ ‖W_sym n ω - W‖ := norm_nonneg _
          exact mul_le_mul_of_nonneg_right (by dsimp only [δ_n]; linarith only [hw0])
            (norm_nonneg _)
        exact nlGmm_quad_pert_bound hJ₀_mulVec hW_symm hδn_nn hδn_le1 hWs_le hrem_δ
      set Δ := β_hat n ω - b_star n ω
      have hSlin_pyth : S_lin (β_hat n ω) - S_lin (b_star n ω) = Δ.ofLp ⬝ᵥ (M *ᵥ Δ.ofLp) :=
        nlGmm_linearized_pythagoras hW_symm hJ₀_mulVec hQWG β₀ (β_hat n ω)
      have hβ_in_r : β_hat n ω ∈ Metric.closedBall β₀ r := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hβ_lt.le
      have hbs_in_r : b_star n ω ∈ Metric.closedBall β₀ r := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hbs_lt.le
      have hbs_in_B : b_star n ω ∈ B :=
        hB₀_sub_B (Metric.closedBall_subset_closedBall hr_lt_r₀.le hbs_in_r)
      have hnear_bs := hnear n ω (b_star n ω) hbs_in_B
      rw [hcrit_sym (β_hat n ω) n ω, hcrit_sym (b_star n ω) n ω] at hnear_bs
      have hp_hat := (abs_le.mp (hS_pert (β_hat n ω) hβ_in_r)).1
      have hp_bs := (abs_le.mp (hS_pert (b_star n ω) hbs_in_r)).2
      have hΔ_lb : lam0 * ‖Δ‖ ^ 2 ≤ S_lin (β_hat n ω) - S_lin (b_star n ω) := by
        rw [hSlin_pyth]; exact hM_lb Δ
      set d₀ := b_star n ω - β₀
      have hβ_sq_split : ‖β_hat n ω - β₀‖ ^ 2 ≤ 2 * ‖Δ‖ ^ 2 + 2 * ‖d₀‖ ^ 2 := by
        have htr : ‖β_hat n ω - β₀‖ ≤ ‖Δ‖ + ‖d₀‖ := by
          have heq : β_hat n ω - β₀ = Δ + d₀ := by dsimp only [Δ, d₀]; abel
          rw [heq]; exact norm_add_le _ _
        have h1 := pow_le_pow_left₀ (norm_nonneg _) htr 2
        nlinarith only [h1, sq_nonneg (‖Δ‖ - ‖d₀‖)]
      have hraw_Δ : lam0 * ‖Δ‖ ^ 2 ≤ max (R_rem n ω) 0 +
          2 * C_W * δ_n * ‖Δ‖ ^ 2 +
          C_W * δ_n * (2 * ‖nlGmmSampleMoment g W_obs β₀ n ω‖ ^ 2 + 3 * ‖d₀‖ ^ 2) := by
        have hR_le_max : R_rem n ω ≤ max (R_rem n ω) 0 := le_max_left _ _
        have hcw_nn : 0 ≤ C_W * δ_n := mul_nonneg hCW_pos.le hδn_nn
        nlinarith only [hΔ_lb, hp_hat, hp_bs, hnear_bs, hR_le_max, hβ_sq_split, hcw_nn]
      have h2CW : 2 * C_W * δ_n ≤ lam0 / 2 := by
        have hd_le : δ_n ≤ lam0 / (4 * C_W) :=
          hδn_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
        calc 2 * C_W * δ_n ≤ 2 * C_W * (lam0 / (4 * C_W)) :=
              mul_le_mul_of_nonneg_left hd_le (by positivity)
          _ = lam0 / 2 := by field_simp [hCW_pos.ne']; ring
      have hhalf_Δ : (lam0 / 2) * ‖Δ‖ ^ 2 ≤ max (R_rem n ω) 0 +
          C_W * δ_n * (2 * ‖nlGmmSampleMoment g W_obs β₀ n ω‖ ^ 2 + 3 * ‖d₀‖ ^ 2) := by
        have hm := mul_le_mul_of_nonneg_right h2CW (sq_nonneg ‖Δ‖)
        linarith only [hraw_Δ, hm]
      have hn_Delta : (n : ℝ) * ‖Δ‖ ^ 2 = ‖Real.sqrt (n : ℝ) • Δ‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
          Real.sq_sqrt hn_pos.le]
      have hn_gbar : (n : ℝ) * ‖nlGmmSampleMoment g W_obs β₀ n ω‖ ^ 2 = ‖S_n n ω‖ ^ 2 := by
        dsimp only [S_n]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
          Real.sq_sqrt hn_pos.le]
      have hn_d₀ : (n : ℝ) * ‖d₀‖ ^ 2 ≤ C_G ^ 2 * ‖S_n n ω‖ ^ 2 := by
        have hd₀_le : ‖d₀‖ ≤ C_G * ‖nlGmmSampleMoment g W_obs β₀ n ω‖ := by
          have hd₀_eq : d₀ =
              -(WithLp.toLp 2 (G_mat *ᵥ (nlGmmSampleMoment g W_obs β₀ n ω).ofLp)) := by
            dsimp only [d₀, b_star]; abel
          rw [hd₀_eq, norm_neg]
          refine (frobenius_mulVec_norm_le G_mat _).trans ?_
          dsimp only [C_G]
          have hg0 : 0 ≤ ‖nlGmmSampleMoment g W_obs β₀ n ω‖ := norm_nonneg _
          nlinarith only [hg0]
        have hsq_d := pow_le_pow_left₀ (norm_nonneg _) hd₀_le 2
        calc (n : ℝ) * ‖d₀‖ ^ 2
            ≤ (n : ℝ) * (C_G * ‖nlGmmSampleMoment g W_obs β₀ n ω‖) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq_d hn_pos.le
          _ = C_G ^ 2 * ((n : ℝ) * ‖nlGmmSampleMoment g W_obs β₀ n ω‖ ^ 2) := by ring
          _ = C_G ^ 2 * ‖S_n n ω‖ ^ 2 := by rw [hn_gbar]
      have hscaled_Δ : (lam0 / 2) * ‖Real.sqrt (n : ℝ) • Δ‖ ^ 2 ≤
          (n : ℝ) * max (R_rem n ω) 0 +
            C_W * δ_n * (2 + 3 * C_G ^ 2) * ‖S_n n ω‖ ^ 2 := by
        have hcw3_nn : 0 ≤ C_W * δ_n * 3 := by
          have hcw_nn : 0 ≤ C_W * δ_n := mul_nonneg hCW_pos.le hδn_nn
          positivity
        calc (lam0 / 2) * ‖Real.sqrt (n : ℝ) • Δ‖ ^ 2
            = (n : ℝ) * ((lam0 / 2) * ‖Δ‖ ^ 2) := by rw [← hn_Delta]; ring
          _ ≤ (n : ℝ) * (max (R_rem n ω) 0 +
                C_W * δ_n * (2 * ‖nlGmmSampleMoment g W_obs β₀ n ω‖ ^ 2 + 3 * ‖d₀‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left hhalf_Δ hn_pos.le
          _ = (n : ℝ) * max (R_rem n ω) 0 +
                C_W * δ_n * 2 * ((n : ℝ) * ‖nlGmmSampleMoment g W_obs β₀ n ω‖ ^ 2) +
                (C_W * δ_n * 3) * ((n : ℝ) * ‖d₀‖ ^ 2) := by ring
          _ ≤ (n : ℝ) * max (R_rem n ω) 0 +
                C_W * δ_n * 2 * ‖S_n n ω‖ ^ 2 +
                (C_W * δ_n * 3) * (C_G ^ 2 * ‖S_n n ω‖ ^ 2) := by
              rw [hn_gbar]
              exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hn_d₀ hcw3_nn)
          _ = (n : ℝ) * max (R_rem n ω) 0 +
                C_W * δ_n * (2 + 3 * C_G ^ 2) * ‖S_n n ω‖ ^ 2 := by ring
      have hnR_lt : (n : ℝ) * max (R_rem n ω) 0 < (lam0 / 4) * ε ^ 2 := by
        rcases le_or_gt (R_rem n ω) 0 with hle0 | hgt0
        · rw [max_eq_right hle0, mul_zero]; positivity
        · rw [max_eq_left hgt0.le]
          have habs : |(n : ℝ) * R_rem n ω| < (lam0 / 4) * ε ^ 2 := by
            simpa [Real.norm_eq_abs] using hRn_lt
          exact (le_abs_self _).trans_lt habs
      have hSn_sq : ‖S_n n ω‖ ^ 2 ≤ M_S1 ^ 2 := by
        have h1 : ‖S_n n ω‖ ≤ M_S1 := by
          dsimp only [M_S1]
          have hm1 : M_S ≤ max M_S 0 := le_max_left M_S 0
          linarith only [hS_le, hm1]
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hrem_lt : C_W * δ_n * (2 + 3 * C_G ^ 2) * ‖S_n n ω‖ ^ 2 < (lam0 / 4) * ε ^ 2 := by
        rcases eq_or_lt_of_le hδn_nn with h0 | hpos_d
        · rw [← h0]; ring_nf; positivity
        · have hd_le : δ_n ≤ (lam0 / 4) * ε ^ 2 / K_tot :=
            hδn_lt.le.trans ((min_le_right _ _).trans (min_le_right _ _))
          have h1 : C_W * (2 + 3 * C_G ^ 2) * ‖S_n n ω‖ ^ 2 < K_tot := by
            have ha : C_W * (2 + 3 * C_G ^ 2) * ‖S_n n ω‖ ^ 2 ≤
                C_W * (2 + 3 * C_G ^ 2) * M_S1 ^ 2 :=
              mul_le_mul_of_nonneg_left hSn_sq (by positivity)
            dsimp only [K_tot]; linarith only [ha]
          calc C_W * δ_n * (2 + 3 * C_G ^ 2) * ‖S_n n ω‖ ^ 2
              = δ_n * (C_W * (2 + 3 * C_G ^ 2) * ‖S_n n ω‖ ^ 2) := by ring
            _ < δ_n * K_tot := mul_lt_mul_of_pos_left h1 hpos_d
            _ ≤ ((lam0 / 4) * ε ^ 2 / K_tot) * K_tot :=
                mul_le_mul_of_nonneg_right hd_le hKtot_pos.le
            _ = (lam0 / 4) * ε ^ 2 := div_mul_cancel₀ _ hKtot_pos.ne'
      have htot_lt : (lam0 / 2) * ‖Real.sqrt (n : ℝ) • Δ‖ ^ 2 < (lam0 / 2) * ε ^ 2 := by
        linarith only [hscaled_Δ, hnR_lt, hrem_lt]
      have hsq_lt : ‖Real.sqrt (n : ℝ) • Δ‖ ^ 2 < ε ^ 2 :=
        lt_of_mul_lt_mul_left htot_lt (half_pos hlam_pos).le
      have hvec_eq : Real.sqrt (n : ℝ) • (β_hat n ω - β₀) +
          WithLp.toLp 2 (G_mat *ᵥ (S_n n ω).ofLp) = Real.sqrt (n : ℝ) • Δ := by
        ext a
        dsimp only [Δ, b_star, S_n]
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, WithLp.ofLp_smul,
          Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        ring
      have hge_ε : ε ≤ ‖Real.sqrt (n : ℝ) • Δ‖ := by
        rw [← hvec_eq]; simpa using hω
      have hge_sq : ε ^ 2 ≤ ‖Real.sqrt (n : ℝ) • Δ‖ ^ 2 :=
        pow_le_pow_left₀ hε.le hge_ε 2
      linarith only [hsq_lt, hge_sq]
    · exact Or.inl hgd
  calc P {ω | ε ≤ ‖(Real.sqrt (n : ℝ) • (β_hat n ω - β₀) +
          WithLp.toLp 2 (G_mat *ᵥ (S_n n ω).ofLp)) - 0‖}
      ≤ P Ev := measure_mono hsub
    _ ≤ P G_diffᶜ + (P {ω | M_S < ‖S_n n ω‖} +
          (P {ω | δ_t / 3 ≤ ‖U_J n ω - 0‖} +
            (P {ω | δ_t / 3 ≤ ‖W_sym n ω - W‖} +
              (P {ω | r ≤ ‖β_hat n ω - β₀‖} +
                (P {ω | r ≤ ‖b_star n ω - β₀‖} +
                  P {ω | (lam0 / 4) * ε ^ 2 ≤ ‖(n : ℝ) * R_rem n ω - 0‖}))))) := by
        refine (measure_union_le _ _).trans (add_le_add le_rfl ?_)
        refine (measure_union_le _ _).trans (add_le_add le_rfl ?_)
        refine (measure_union_le _ _).trans (add_le_add le_rfl ?_)
        refine (measure_union_le _ _).trans (add_le_add le_rfl ?_)
        refine (measure_union_le _ _).trans (add_le_add le_rfl ?_)
        exact measure_union_le _ _
    _ ≤ 0 + (ENNReal.ofReal (η.toReal / 4) +
          (ENNReal.ofReal (η.toReal / 8) +
            (ENNReal.ofReal (η.toReal / 8) +
              (ENNReal.ofReal (η.toReal / 8) +
                (ENNReal.ofReal (η.toReal / 8) +
                  ENNReal.ofReal (η.toReal / 4)))))) := by
        rw [hGd_null]
        exact add_le_add le_rfl (add_le_add hSn_bd.le (add_le_add hUJ_bd.le
          (add_le_add hWs_bd.le (add_le_add hβ_bd.le (add_le_add hbs_bd.le hRn_bd.le)))))
    _ = ENNReal.ofReal η.toReal := by
        rw [zero_add, ← ENNReal.ofReal_add hη8_pos.le hη4_pos.le,
          ← ENNReal.ofReal_add hη8_pos.le (by positivity),
          ← ENNReal.ofReal_add hη8_pos.le (by positivity),
          ← ENNReal.ofReal_add hη8_pos.le (by positivity),
          ← ENNReal.ofReal_add hη4_pos.le (by positivity)]
        congr 1; ring
    _ ≤ η := ENNReal.ofReal_toReal_le

/-- ECON Proposition 13.1.
Distribution of the Nonlinear GMM Estimator under Regularity Conditions `(A1)`-`(A3)`:
Suppose `W_obs` is an i.i.d. sequence in `α`, `B ⊆ ℝ^k` is compact with `β₀ ∈ interior B`,
`g : α → ℝ^k → ℝ^ℓ` is Borel-measurable in `w` on `B` and `P.map (W_obs 0)`-a.e. continuous on `B`
with integrable envelope `M_env`, `MemLp (g (W_obs 0 ·) β₀) 2 P`, `E[g(W_0, β₀)] = 0`,
`What_n →p W` (`W.PosSemidef`) with `∀ b ∈ B, W *ᵥ (E[g(W_0, b)]).ofLp = 0 ↔ b = β₀`,
and on `Metric.closedBall β₀ r₀ ⊆ interior B` (`0 < r₀`) `g` is `C¹` `P.map (W_obs 0)`-a.e.
with integrable derivative envelope `L_env` and `IsUnit (Qᵀ * W * Q).det` for
`Q = E[∂g(W_0, β₀)/∂β']`. Then for any a.e.-measurable near-minimizer sequence `β_hat` in `B`
satisfying `S_n(β_hat) ≤ S_n(b) + R_rem` (`∀ b ∈ B`) with `n * R_rem →p 0`:
1. `β_hat →p β₀` (consistency).
2. `√n • (β_hat n ω - β₀) →d N(0, gmmSandwich Q W Ω)` where `Ω = covMatrix (g(W_0, β₀)) P`.
3. Under efficient weighting (`Ω.PosDef` and `W = Ω⁻¹`), `gmmSandwich Q W Ω = gmmEffVar Q Ω` and
   `√n • (β_hat n ω - β₀) →d N(0, gmmEffVar Q Ω)`. -/
theorem proposition_13_1 {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {k ℓ : ℕ}
    {W_obs : ℕ → Ω → α}
    (hindep : iIndepFun W_obs P) (hident : ∀ i, IdentDistrib (W_obs i) (W_obs 0) P P)
    {B : Set (EuclideanSpace ℝ (Fin k))} (hB : IsCompact B)
    {β₀ : EuclideanSpace ℝ (Fin k)} (hβ₀_int : β₀ ∈ interior B)
    {g : α → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin ℓ)}
    (hg_meas : ∀ b ∈ B, Measurable (fun w => g w b))
    {M_env : α → ℝ} (hM_int : Integrable (fun ω => M_env (W_obs 0 ω)) P)
    (hg_bound : ∀ᵐ w ∂(P.map (W_obs 0)), ∀ b ∈ B, ‖g w b‖ ≤ M_env w)
    (hg_cont : ∀ᵐ w ∂(P.map (W_obs 0)), ContinuousOn (g w) B)
    (hg₀_L2 : MemLp (fun ω => g (W_obs 0 ω) β₀) 2 P)
    (hg₀_zero : ∫ ω, g (W_obs 0 ω) β₀ ∂P = 0)
    {What : ℕ → Ω → Matrix (Fin ℓ) (Fin ℓ) ℝ} {W : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (_hW_aem : ∀ n, AEMeasurable (What n) P)
    (hW_inm : TendstoInMeasure P What atTop (fun _ => W))
    (hW_psd : W.PosSemidef)
    (hid : ∀ b ∈ B, W *ᵥ (∫ ω, g (W_obs 0 ω) b ∂P).ofLp = 0 ↔ b = β₀)
    {r₀ : ℝ} (hr₀_pos : 0 < r₀)
    (hball_sub : Metric.closedBall β₀ r₀ ⊆ interior B)
    (hg'_meas : ∀ b ∈ Metric.closedBall β₀ r₀, Measurable (fun w => fderiv ℝ (g w) b))
    {L_env : α → ℝ} (hL_int : Integrable (fun ω => L_env (W_obs 0 ω)) P)
    (hg_diff : ∀ᵐ w ∂(P.map (W_obs 0)), ∀ b ∈ Metric.closedBall β₀ r₀,
      DifferentiableAt ℝ (g w) b)
    (hg'_cont : ∀ᵐ w ∂(P.map (W_obs 0)),
      ContinuousOn (fun b => fderiv ℝ (g w) b) (Metric.closedBall β₀ r₀))
    (hg'_bound : ∀ᵐ w ∂(P.map (W_obs 0)), ∀ b ∈ Metric.closedBall β₀ r₀,
      ‖fderiv ℝ (g w) b‖ ≤ L_env w)
    (hQWQ : IsUnit
      ((Matrix.of fun a j => ∫ ω, clmToMatrix (fderiv ℝ (g (W_obs 0 ω)) β₀) a j ∂P)ᵀ * W *
        (Matrix.of fun a j => ∫ ω, clmToMatrix (fderiv ℝ (g (W_obs 0 ω)) β₀) a j ∂P)).det)
    {β_hat : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (hβ_aem : ∀ n, AEMeasurable (β_hat n) P)
    (hβ_mem : ∀ n ω, β_hat n ω ∈ B)
    {R_rem : ℕ → Ω → ℝ}
    (hnear : ∀ n ω, ∀ b ∈ B,
      nlGmmCriterion g W_obs What (β_hat n ω) n ω ≤
        nlGmmCriterion g W_obs What b n ω + R_rem n ω)
    (hR_rate : TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ) * R_rem n ω) atTop (fun _ => 0)) :
    let Q : Matrix (Fin ℓ) (Fin k) ℝ :=
      Matrix.of fun a j => ∫ ω, clmToMatrix (fderiv ℝ (g (W_obs 0 ω)) β₀) a j ∂P
    let Ω_cov : Matrix (Fin ℓ) (Fin ℓ) ℝ := covMatrix (fun ω => g (W_obs 0 ω) β₀) P
    TendstoInMeasure P β_hat atTop (fun _ => β₀) ∧
      (∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
        {Y_lim : Ω' → EuclideanSpace ℝ (Fin k)},
        HasLaw Y_lim (multivariateGaussian 0 (gmmSandwich Q W Ω_cov)) P' →
        TendstoInDistribution
          (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (β_hat n ω - β₀))
          atTop Y_lim (fun _ => P) P') ∧
      (Ω_cov.PosDef → W = Ω_cov⁻¹ →
        gmmSandwich Q W Ω_cov = gmmEffVar Q Ω_cov ∧
        ∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
          {Y_lim : Ω' → EuclideanSpace ℝ (Fin k)},
          HasLaw Y_lim (multivariateGaussian 0 (gmmEffVar Q Ω_cov)) P' →
          TendstoInDistribution
            (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (β_hat n ω - β₀))
            atTop Y_lim (fun _ => P) P') := by
  classical
  intro Q Ω_cov
  have hβ₀_B : β₀ ∈ B := interior_subset hβ₀_int
  have hW_symm : W.IsSymm := by
    rw [Matrix.IsSymm, ← conjTranspose_eq_transpose_of_trivial]; exact hW_psd.isHermitian
  have hW0_aem : AEMeasurable (W_obs 0) P := (hident 0).aemeasurable_fst
  let W_sym : ℕ → Ω → Matrix (Fin ℓ) (Fin ℓ) ℝ :=
    fun n ω => (1 / 2 : ℝ) • (What n ω + (What n ω)ᵀ)
  have hWsym_symm : ∀ n ω, (W_sym n ω).IsSymm := fun n ω => by
    rw [Matrix.IsSymm]; dsimp [W_sym]
    rw [Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
  have hcrit_sym : ∀ b n ω,
      nlGmmCriterion g W_obs What b n ω = nlGmmCriterion g W_obs W_sym b n ω := fun b n ω => by
    dsimp [nlGmmCriterion, W_sym]
    set v := (nlGmmSampleMoment g W_obs b n ω).ofLp
    have htr : v ⬝ᵥ ((What n ω)ᵀ *ᵥ v) = v ⬝ᵥ (What n ω *ᵥ v) := by
      rw [← mulVec_dotProduct_transpose_p2, dotProduct_comm]
    rw [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add, htr, smul_eq_mul]
    ring
  have hWsym_inm : TendstoInMeasure P W_sym atTop (fun _ => W) := by
    rw [Ch07.tendstoInMeasure_matrix_iff_entry]
    intro a b
    have hab := (Ch07.tendstoInMeasure_matrix_iff_entry.mp hW_inm) a b
    have hba := (Ch07.tendstoInMeasure_matrix_iff_entry.mp hW_inm) b a
    have hm := tendstoInMeasure_comp_continuousAt_const
      (h := fun p : ℝ × ℝ => (1 / 2 : ℝ) * (p.1 + p.2))
      (continuous_const.mul (continuous_fst.add continuous_snd)).continuousAt
      (tendstoInMeasure_prodMk_const hab hba)
    have hlim : (1 / 2 : ℝ) * (W a b + W b a) = W a b := by
      have hs := congrArg (fun A => A a b) hW_symm.eq
      simp only [Matrix.transpose_apply] at hs
      linarith
    rw [hlim] at hm
    exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
  have hR_inm : TendstoInMeasure P (fun (n : ℕ) ω => max (R_rem n ω) 0) atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hb := (tendstoInMeasure_iff_norm.mp hR_rate) ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine measure_mono fun ω hω => ?_
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hnn_max : (0 : ℝ) ≤ max (R_rem n ω) 0 := le_max_right (R_rem n ω) 0
    have hge : ε ≤ max (R_rem n ω) 0 := by
      have h1 : ε ≤ |max (R_rem n ω) 0| := by simpa [Real.norm_eq_abs] using hω
      rwa [abs_of_nonneg hnn_max] at h1
    have hpos_R : 0 < R_rem n ω := by
      by_contra hle; simp [max_eq_right (not_lt.mp hle), hε.not_ge] at hge
    have hR_ge : ε ≤ R_rem n ω := by simpa [max_eq_left hpos_R.le] using hge
    simp only [Set.mem_ofPred, sub_zero, Real.norm_eq_abs]
    calc ε ≤ 1 * R_rem n ω := by linarith
      _ ≤ (n : ℝ) * R_rem n ω := mul_le_mul_of_nonneg_right hn1 hpos_R.le
      _ ≤ |(n : ℝ) * R_rem n ω| := le_abs_self _
  -- Step 1: Consistency β_hat →p β₀ via UniformLLN + mEstimator_consistent
  let m₀ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin ℓ) :=
    fun b => ∫ ω, g (W_obs 0 ω) b ∂P
  have hbd_all := ae_forall_iid_of_ae_map hident hg_bound
  have hct_all := ae_forall_iid_of_ae_map hident hg_cont
  have hm₀_cont : ContinuousOn m₀ B :=
    continuousOn_expected_moment hW0_aem hg_meas hM_int
      (ae_all_iff.mp hbd_all 0) (ae_all_iff.mp hct_all 0)
  set C_m : ℝ := |∫ ω, M_env (W_obs 0 ω) ∂P| + 1
  have hCm_pos : 0 < C_m := by dsimp [C_m]; positivity
  have hm₀_le : ∀ b ∈ B, ‖m₀ b‖ ≤ C_m := fun b hb => by
    have hint_b : Integrable (fun ω => g (W_obs 0 ω) b) P :=
      hM_int.mono' (((hg_meas b hb).comp_aemeasurable hW0_aem).aestronglyMeasurable)
        ((ae_all_iff.mp hbd_all 0).mono fun ω hω => hω b hb)
    calc ‖m₀ b‖ ≤ ∫ ω, ‖g (W_obs 0 ω) b‖ ∂P := norm_integral_le_integral_norm _
      _ ≤ ∫ ω, M_env (W_obs 0 ω) ∂P :=
          integral_mono_ae hint_b.norm hM_int ((ae_all_iff.mp hbd_all 0).mono fun ω hω => hω b hb)
      _ ≤ C_m := by dsimp [C_m]; linarith [le_abs_self (∫ ω, M_env (W_obs 0 ω) ∂P)]
  obtain ⟨_, _, hUg_inm⟩ :=
    uniform_lln_compact hindep hident hB hg_meas hM_int hg_bound hg_cont
  set U_g : ℕ → Ω → ℝ := fun n ω =>
    ⨆ b : B, ‖nlGmmSampleMoment g W_obs b.1 n ω - m₀ b.1‖
  let S₀ : EuclideanSpace ℝ (Fin k) → ℝ := fun b => (m₀ b).ofLp ⬝ᵥ (W *ᵥ (m₀ b).ofLp)
  have hRW_psd : (CFC.sqrt W).PosSemidef := by
    have h0 : (CFC.sqrt W - 0).PosSemidef := Matrix.le_iff.mp (CFC.sqrt_nonneg W)
    simpa using h0
  have hRW_symm : (CFC.sqrt W).IsSymm := by
    rw [Matrix.IsSymm, ← conjTranspose_eq_transpose_of_trivial]; exact hRW_psd.isHermitian
  have hRW_sq : CFC.sqrt W * CFC.sqrt W = W := CFC.sqrt_mul_sqrt_self W hW_psd.nonneg
  let m_W : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin ℓ) :=
    fun b => WithLp.toLp 2 (CFC.sqrt W *ᵥ (m₀ b).ofLp)
  have hS₀_norm : ∀ b, S₀ b = ‖m_W b‖ ^ 2 := fun b => by
    dsimp [S₀, m_W]
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs]
    have h1 : (m₀ b).ofLp ⬝ᵥ (W *ᵥ (m₀ b).ofLp) =
        (CFC.sqrt W *ᵥ (m₀ b).ofLp) ⬝ᵥ (CFC.sqrt W *ᵥ (m₀ b).ofLp) := by
      calc (m₀ b).ofLp ⬝ᵥ (W *ᵥ (m₀ b).ofLp)
          = (m₀ b).ofLp ⬝ᵥ ((CFC.sqrt W * CFC.sqrt W) *ᵥ (m₀ b).ofLp) := by rw [hRW_sq]
        _ = (CFC.sqrt W *ᵥ (CFC.sqrt W *ᵥ (m₀ b).ofLp)) ⬝ᵥ (m₀ b).ofLp := by
              rw [← Matrix.mulVec_mulVec, dotProduct_comm]
        _ = (CFC.sqrt W *ᵥ (m₀ b).ofLp) ⬝ᵥ (CFC.sqrt W *ᵥ (m₀ b).ofLp) := by
              rw [mulVec_dotProduct_transpose_p2, hRW_symm.eq]
    rw [h1]
    simp [dotProduct, sq]
  have hmW_cont : ContinuousOn m_W B := by
    let L_RW : EuclideanSpace ℝ (Fin ℓ) →L[ℝ] EuclideanSpace ℝ (Fin ℓ) :=
      ProbabilityTheory.matrixToEuclideanCLMRect (CFC.sqrt W)
    exact L_RW.continuous.comp_continuousOn hm₀_cont
  have hmW_zero : m_W β₀ = 0 := by
    ext a; dsimp [m_W, m₀]; rw [hg₀_zero]; simp
  have hmW_uniq : ∀ b ∈ B, m_W b = 0 → b = β₀ := fun b hb hz => by
    refine (hid b hb).mp ?_
    have hz_lp : CFC.sqrt W *ᵥ (m₀ b).ofLp = 0 := funext fun a => congrArg (fun v => v a) hz
    rw [← hRW_sq, ← Matrix.mulVec_mulVec, hz_lp, Matrix.mulVec_zero]
  have hsep_mW := well_separated_of_unique_zero_compact hB hmW_cont hβ₀_B hmW_zero hmW_uniq
  have hsep_S₀ : ∀ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∀ b : B,
      ε ≤ dist b ⟨β₀, hβ₀_B⟩ → -S₀ b.1 ≤ -S₀ β₀ - η := by
    intro ε hε
    obtain ⟨η₀, hη₀, hsep₀⟩ := hsep_mW ε hε
    refine ⟨η₀ ^ 2, sq_pos_of_pos hη₀, fun b hb => ?_⟩
    have h1 : η₀ ≤ ‖m_W b.1‖ := hsep₀ b.1 b.2 hb
    have hsq : η₀ ^ 2 ≤ ‖m_W b.1‖ ^ 2 := pow_le_pow_left₀ hη₀.le h1 2
    rw [hS₀_norm b.1, hS₀_norm β₀, hmW_zero, norm_zero, zero_pow two_ne_zero]
    linarith
  let G_good : Set Ω :=
    {ω | (∀ i : ℕ, ContinuousOn (g (W_obs i ω)) B) ∧
         (∀ i : ℕ, ∀ b ∈ B, ‖g (W_obs i ω) b‖ ≤ M_env (W_obs i ω))}
  have hG_null : P G_goodᶜ = 0 := mem_ae_iff.mp (hct_all.and hbd_all)
  let U_S : ℕ → Ω → ℝ := fun n ω =>
    ‖W_sym n ω‖ * (U_g n ω) ^ 2 + 2 * C_m * ‖W_sym n ω‖ * |U_g n ω| +
      C_m ^ 2 * ‖W_sym n ω - W‖
  have hUS_inm : TendstoInMeasure P U_S atTop (fun _ => 0) := by
    have hW_norm_inm : TendstoInMeasure P (fun n ω => ‖W_sym n ω‖) atTop (fun _ => ‖W‖) :=
      tendstoInMeasure_comp_continuousAt_const continuous_norm.continuousAt hWsym_inm
    have hWd_inm : TendstoInMeasure P (fun n ω => ‖W_sym n ω - W‖) atTop (fun _ => 0) := by
      have hm := tendstoInMeasure_comp_continuousAt_const
        (h := fun A : Matrix (Fin ℓ) (Fin ℓ) ℝ => ‖A - W‖)
        (continuous_id.sub continuous_const).norm.continuousAt hWsym_inm
      simpa using hm
    let combS : ℝ × (ℝ × ℝ) → ℝ :=
      fun p => p.1 * p.2.1 ^ 2 + 2 * C_m * p.1 * |p.2.1| + C_m ^ 2 * p.2.2
    have hc_cont : Continuous combS :=
      (((continuous_fst.mul ((continuous_fst.comp continuous_snd).pow 2)).add
        ((continuous_const.mul continuous_fst).mul (continuous_fst.comp continuous_snd).abs)).add
        (continuous_const.mul (continuous_snd.comp continuous_snd)))
    have hm := tendstoInMeasure_comp_continuousAt_const (h := combS) hc_cont.continuousAt
      (tendstoInMeasure_prodMk_const hW_norm_inm (tendstoInMeasure_prodMk_const hUg_inm hWd_inm))
    have h0 : combS (‖W‖, (0, 0)) = 0 := by simp [combS]
    rw [h0] at hm
    exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
  let Mn_reg : ℕ → Ω → B → ℝ := fun n ω b =>
    if ω ∈ G_good then -nlGmmCriterion g W_obs What b.1 n ω else -S₀ b.1
  let R_reg : ℕ → Ω → ℝ := fun n ω =>
    if ω ∈ G_good then max (R_rem n ω) 0 else ‖S₀ (β_hat n ω) - S₀ β₀‖
  have hR_reg_inm : TendstoInMeasure P R_reg atTop (fun _ => 0) := by
    refine hR_inm.congr ?_ (Eventually.of_forall fun _ => rfl)
    intro n
    filter_upwards [mem_ae_iff.mpr hG_null] with ω hω
    dsimp only [R_reg]
    split_ifs
    rfl
  have hU_dom : ∀ n ω (b : B), |Mn_reg n ω b - (-S₀ b.1)| ≤ U_S n ω := by
    intro n ω b
    dsimp only [Mn_reg]
    split_ifs with hgood
    · obtain ⟨_, hbd_ω⟩ := hgood
      have hf_bdd : BddAbove (Set.range fun u : B =>
          ‖nlGmmSampleMoment g W_obs u.1 n ω - m₀ u.1‖) := by
        refine ⟨|(n : ℝ)⁻¹| * (∑ i ∈ Finset.range n, max (M_env (W_obs i ω)) 0) + C_m, ?_⟩
        rintro _ ⟨u, rfl⟩
        calc ‖nlGmmSampleMoment g W_obs u.1 n ω - m₀ u.1‖
            ≤ ‖nlGmmSampleMoment g W_obs u.1 n ω‖ + ‖m₀ u.1‖ := norm_sub_le _ _
          _ ≤ |(n : ℝ)⁻¹| * (∑ i ∈ Finset.range n, ‖g (W_obs i ω) u.1‖) + C_m := by
              dsimp [nlGmmSampleMoment]
              rw [norm_smul, Real.norm_eq_abs]
              exact add_le_add (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (abs_nonneg _))
                (hm₀_le u.1 u.2)
          _ ≤ |(n : ℝ)⁻¹| * (∑ i ∈ Finset.range n, max (M_env (W_obs i ω)) 0) + C_m := by
              gcongr with i
              exact (hbd_ω i u.1 u.2).trans (le_max_left _ _)
      have hle_Ug : ‖nlGmmSampleMoment g W_obs b.1 n ω - m₀ b.1‖ ≤ U_g n ω :=
        le_ciSup hf_bdd b
      rw [hcrit_sym]
      have hneg_abs : |-nlGmmCriterion g W_obs W_sym b.1 n ω - (-S₀ b.1)| =
          |nlGmmCriterion g W_obs W_sym b.1 n ω - S₀ b.1| := by
        rw [← abs_neg]; congr 1; ring
      rw [hneg_abs]
      set d_g := nlGmmSampleMoment g W_obs b.1 n ω - m₀ b.1
      have hg_split : (nlGmmSampleMoment g W_obs b.1 n ω).ofLp = (m₀ b.1).ofLp + d_g.ofLp := by
        dsimp [d_g]; abel
      have hdiff_id : nlGmmCriterion g W_obs W_sym b.1 n ω - S₀ b.1 =
          d_g.ofLp ⬝ᵥ (W_sym n ω *ᵥ d_g.ofLp) +
            2 * ((m₀ b.1).ofLp ⬝ᵥ (W_sym n ω *ᵥ d_g.ofLp)) +
            (m₀ b.1).ofLp ⬝ᵥ ((W_sym n ω - W) *ᵥ (m₀ b.1).ofLp) := by
        dsimp [nlGmmCriterion, S₀]
        rw [hg_split, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
          Matrix.sub_mulVec (W_sym n ω) W, dotProduct_sub,
          dotProduct_mulVec_symm_p2 (hWsym_symm n ω) d_g.ofLp]
        ring
      rw [hdiff_id]
      have ht1 : |d_g.ofLp ⬝ᵥ (W_sym n ω *ᵥ d_g.ofLp)| ≤ ‖W_sym n ω‖ * (U_g n ω) ^ 2 := by
        calc |d_g.ofLp ⬝ᵥ (W_sym n ω *ᵥ d_g.ofLp)|
            ≤ ‖W_sym n ω‖ * ‖d_g‖ ^ 2 := quadForm_abs_le_frobenius_p2 _ d_g
          _ ≤ ‖W_sym n ω‖ * (U_g n ω) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hle_Ug 2)
                (norm_nonneg _)
      have ht2 : |2 * ((m₀ b.1).ofLp ⬝ᵥ (W_sym n ω *ᵥ d_g.ofLp))| ≤
          2 * C_m * ‖W_sym n ω‖ * |U_g n ω| := by
        have hin : (m₀ b.1).ofLp ⬝ᵥ (W_sym n ω *ᵥ d_g.ofLp) =
            ⟪m₀ b.1, WithLp.toLp 2 (W_sym n ω *ᵥ d_g.ofLp)⟫ := by
          rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial, dotProduct]
          exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hin]
        calc 2 * |⟪m₀ b.1, WithLp.toLp 2 (W_sym n ω *ᵥ d_g.ofLp)⟫|
            ≤ 2 * (‖m₀ b.1‖ * ‖WithLp.toLp 2 (W_sym n ω *ᵥ d_g.ofLp)‖) :=
              mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
          _ ≤ 2 * (C_m * (‖W_sym n ω‖ * ‖d_g‖)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul (hm₀_le b.1 b.2) (frobenius_mulVec_norm_le _ d_g)
                  (norm_nonneg _) hCm_pos.le) (by norm_num)
          _ ≤ 2 * (C_m * (‖W_sym n ω‖ * |U_g n ω|)) := by
              have hle_abs : ‖d_g‖ ≤ |U_g n ω| := hle_Ug.trans (le_abs_self _)
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hle_abs (norm_nonneg _)) hCm_pos.le) (by norm_num)
          _ = 2 * C_m * ‖W_sym n ω‖ * |U_g n ω| := by ring
      have ht3 : |(m₀ b.1).ofLp ⬝ᵥ ((W_sym n ω - W) *ᵥ (m₀ b.1).ofLp)| ≤
          C_m ^ 2 * ‖W_sym n ω - W‖ := by
        calc |(m₀ b.1).ofLp ⬝ᵥ ((W_sym n ω - W) *ᵥ (m₀ b.1).ofLp)|
            ≤ ‖W_sym n ω - W‖ * ‖m₀ b.1‖ ^ 2 := quadForm_abs_le_frobenius_p2 _ (m₀ b.1)
          _ ≤ ‖W_sym n ω - W‖ * C_m ^ 2 :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (norm_nonneg _) (hm₀_le b.1 b.2) 2) (norm_nonneg _)
          _ = C_m ^ 2 * ‖W_sym n ω - W‖ := mul_comm _ _
      refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
      dsimp [U_S]; linarith [ht1, ht2, ht3]
    · rw [sub_self, abs_zero]
      dsimp [U_S]
      positivity
  have hnear_reg : ∀ n ω,
      Mn_reg n ω ⟨β₀, hβ₀_B⟩ - R_reg n ω ≤ Mn_reg n ω ⟨β_hat n ω, hβ_mem n ω⟩ := by
    intro n ω
    dsimp only [Mn_reg, R_reg]
    split_ifs with hgood
    · have hn0 := hnear n ω β₀ hβ₀_B
      linarith [hn0, le_max_left (R_rem n ω) 0]
    · rw [Real.norm_eq_abs]
      linarith [le_abs_self (S₀ (β_hat n ω) - S₀ β₀)]
  have hcons_B := AsymptoticStatistics.Consistency.mEstimator_consistent
    (P := P) (θ₀ := (⟨β₀, hβ₀_B⟩ : B)) (θhat := fun n ω => ⟨β_hat n ω, hβ_mem n ω⟩)
    hU_dom hUS_inm hsep_S₀ hnear_reg hR_reg_inm
  have hβ_inm : TendstoInMeasure P β_hat atTop (fun _ => β₀) := by
    rw [tendstoInMeasure_iff_dist]
    exact hcons_B
  -- Step 2: Identify clmToMatrix (E[fderiv g β₀]) = Q and invoke nlGmm_oracle_linearization
  have hβ₀_B₀ : β₀ ∈ Metric.closedBall β₀ r₀ := Metric.mem_closedBall_self hr₀_pos.le
  have hg'b_all := ae_forall_iid_of_ae_map hident hg'_bound
  have hint_J₀ : Integrable (fun ω => fderiv ℝ (g (W_obs 0 ω)) β₀) P :=
    hL_int.mono' (((hg'_meas β₀ hβ₀_B₀).comp_aemeasurable hW0_aem).aestronglyMeasurable)
      ((ae_all_iff.mp hg'b_all 0).mono fun ω hω => hω β₀ hβ₀_B₀)
  have hJ₀_mat : clmToMatrix (∫ ω, fderiv ℝ (g (W_obs 0 ω)) β₀ ∂P) = Q := by
    ext a j
    let eval_aj : (EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) →L[ℝ] ℝ :=
      (EuclideanSpace.proj a : EuclideanSpace ℝ (Fin ℓ) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin ℓ))
          (EuclideanSpace.single j (1 : ℝ)))
    have hev : ∀ T : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin ℓ),
        clmToMatrix T a j = eval_aj T := fun T => by rw [clmToMatrix_apply]; rfl
    dsimp only [Q]
    rw [Matrix.of_apply, hev]
    simp_rw [hev]
    exact (eval_aj.integral_comp_comm hint_J₀).symm
  have hJ₀_mulVec : ∀ v : EuclideanSpace ℝ (Fin k),
      ((∫ ω, fderiv ℝ (g (W_obs 0 ω)) β₀ ∂P) v).ofLp = Q *ᵥ v.ofLp := fun v => by
    rw [← hJ₀_mat]
    conv_lhs => rw [← matrixToEuclideanCLMRect_clmToMatrix (∫ ω, fderiv ℝ (g (W_obs 0 ω)) β₀ ∂P)]
    rw [ProbabilityTheory.ofLp_matrixToEuclideanCLMRect]
  have hM_psd : (Qᵀ * W * Q).PosSemidef := by
    have hp := hW_psd.conjTranspose_mul_mul_same Q
    simpa [conjTranspose_eq_transpose_of_trivial] using hp
  have hM_pd : (Qᵀ * W * Q).PosDef := posDef_of_posSemidef_isUnit_det hM_psd hQWQ
  obtain ⟨lam0, hlam_pos, hM_lb⟩ := posDef_lower_bound_p2 hM_pd
  have hQWG : (Qᵀ * W) * (Q * ((Qᵀ * W * Q)⁻¹ * Qᵀ * W)) = Qᵀ * W := by
    calc (Qᵀ * W) * (Q * ((Qᵀ * W * Q)⁻¹ * Qᵀ * W))
        = ((Qᵀ * W * Q) * (Qᵀ * W * Q)⁻¹) * (Qᵀ * W) := by simp only [Matrix.mul_assoc]
      _ = Qᵀ * W := by rw [Matrix.mul_nonsing_inv _ hQWQ, Matrix.one_mul]
  have horacle_diff := nlGmm_oracle_linearization hindep hident hβ₀_B
    (hg_meas β₀ hβ₀_B) hg₀_L2 hg₀_zero hW_symm hWsym_inm hcrit_sym
    hr₀_pos (hball_sub.trans interior_subset) hg'_meas hL_int hg_diff hg'_cont hg'_bound
    Q ((Qᵀ * W * Q)⁻¹ * Qᵀ * W) hlam_pos hJ₀_mulVec hQWG hM_lb
    hβ_inm hnear hR_rate
  -- Assemble consistency + general CLT + efficient specialization
  refine ⟨hβ_inm,
    fun hY => nlGmm_clt_law hindep hident (hg_meas β₀ hβ₀_B) hg₀_L2 hg₀_zero hW_psd hQWQ
      hβ_aem horacle_diff hY,
    fun hΩ_pd hW_eff => ?_⟩
  have hsw_eff : gmmSandwich Q W Ω_cov = gmmEffVar Q Ω_cov := by
    subst hW_eff
    have hΩ_det : IsUnit Ω_cov.det := (Matrix.isUnit_iff_isUnit_det _).mp hΩ_pd.isUnit
    dsimp [gmmSandwich, gmmEffVar]
    have hmid : Qᵀ * Ω_cov⁻¹ * Ω_cov * Ω_cov⁻¹ * Q = Qᵀ * Ω_cov⁻¹ * Q := by
      calc Qᵀ * Ω_cov⁻¹ * Ω_cov * Ω_cov⁻¹ * Q
          = Qᵀ * (Ω_cov⁻¹ * Ω_cov) * Ω_cov⁻¹ * Q := by simp only [Matrix.mul_assoc]
        _ = Qᵀ * Ω_cov⁻¹ * Q := by rw [Matrix.nonsing_inv_mul _ hΩ_det, Matrix.mul_one]
    rw [hmid, Matrix.nonsing_inv_mul _ hQWQ, Matrix.one_mul]
  refine ⟨hsw_eff, fun hY => ?_⟩
  rw [← hsw_eff] at hY
  exact nlGmm_clt_law hindep hident (hg_meas β₀ hβ₀_B) hg₀_L2 hg₀_zero hW_psd hQWQ
    hβ_aem horacle_diff hY

end Hansen_METRICS.Ch13
