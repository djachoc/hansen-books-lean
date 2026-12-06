import Hansen_METRICS.Ch08.FiniteSampleCLSAndMD
import Hansen_PSE.Ch08.CLTAndContinuousMapping
import Hansen_PSE.Ch08.StochasticOrders
import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
ECON Chapter 8, Part 2: Asymptotic Minimum Distance, Exclusion Restrictions, Misspecification, and Nonlinear/Inequality Constraints.

Formalizes Sections 8.6-8.15 of Bruce E. Hansen (2022), *Econometrics*:
* `Assumption8_1` (`Assumption 8.1`), `Assumption8_2` (`Assumption 8.2`).
* `theorem_8_6` (`Theorem 8.6`), `theorem_8_7` (`Theorem 8.7`), `theorem_8_8` (`Theorem 8.8`),
  `theorem_8_9` (`Theorem 8.9`).
* `result_8_9_exclusion_restriction_variances` (`Result (8.9 exclusion restriction variances)`),
  `result_8_9_cls_variance_homoskedastic_exclusion`
  (`Result (8.9 CLS variance under homoskedastic exclusion)`),
  `result_8_9_variance_reversal_heteroskedasticity`
  (`Result (8.9 variance reversal under heteroskedasticity)`).
* `result_8_11_asymptotic_hausman_equality` (`Result (8.11 asymptotic Hausman Equality)`).
* `result_8_13_probability_limit_misspecified_restriction`
  (`Result (8.13 probability limit under a misspecified restriction)`),
  `result_8_13_asymptotic_normality_fixed_misspecification`
  (`Result (8.13 asymptotic normality under fixed misspecification)`),
  `result_8_13_minimum_distance_local_misspecification`
  (`Result (8.13 minimum distance under local misspecification)`).
* `Assumption8_3` (`Assumption 8.3`), `theorem_8_10` (`Theorem 8.10`).
* `result_8_15_inequality_constraint_boundary` (`Result (8.15 inequality constraint at the boundary)`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Matrix Finset Asymptotics
open scoped ENNReal NNReal Topology RealInnerProductSpace Matrix.Norms.Frobenius MatrixOrder

namespace Hansen_METRICS.Ch08

open Hansen_PSE.Common

/-! ### Asymptotic Estimators & Assumptions 8.1-8.2 -/

/-- ECON Definition (8.8 efficient minimum distance estimator).
Closed-form efficient minimum distance estimator `β̃_emd = b - V̂ R (Rᵀ V̂ R)⁻¹ (Rᵀ b - c)` (8.25). -/
def emdBeta {κ ρ : Type*} [Fintype κ] [DecidableEq κ] [Fintype ρ] [DecidableEq ρ]
    (Vhat : Matrix κ κ ℝ) (R : Matrix κ ρ ℝ) (c : ρ → ℝ) (b : κ → ℝ) : κ → ℝ :=
  b - (Vhat * R * (Rᵀ * Vhat * R)⁻¹) *ᵥ (Rᵀ *ᵥ b - c)

/-- ECON Definition (8.2 constrained least squares).
Sample-indexed constrained least squares estimator `β̃_cls` on the first `n` observations
`(Y_i, X_i)_{i < n}` (`0` when `n = 0`). -/
def clsEstimator {Ω : Type*} {k q : ℕ}
    (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (R : Matrix (Fin k) (Fin q) ℝ) (c : Fin q → ℝ) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin k) :=
  if n = 0 then 0
  else WithLp.toLp 2 (clsBeta (Matrix.of fun (i : Fin n) a => X i ω a)
    (fun (i : Fin n) => Y i ω) R c)

/-- ECON Assumption 8.1.
Full column rank `rank(R) = q` (`Function.Injective R.mulVec`) and exact population linear
restriction validity `Rᵀ *ᵥ β = c`. -/
structure Assumption8_1 {k q : ℕ} (R : Matrix (Fin k) (Fin q) ℝ)
    (β : Fin k → ℝ) (c : Fin q → ℝ) : Prop where
  injective_R : Function.Injective R.mulVec
  valid : Rᵀ *ᵥ β = c

/-- ECON Assumption 8.2.
Symmetric a.e.-measurable sample weighting matrices `What_n` converging entrywise in probability
to a symmetric positive definite population weighting matrix `W > 0`. -/
structure Assumption8_2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k : ℕ}
    (What : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ) (W : Matrix (Fin k) (Fin k) ℝ) : Prop where
  aemeasurable_What : ∀ n, AEMeasurable (What n) P
  isHermitian_What : ∀ n ω, (What n ω).IsHermitian
  tendstoInMeasure_What : ∀ i j : Fin k,
    TendstoInMeasure P (fun n ω => What n ω i j) atTop (fun _ => W i j)
  posDef_W : W.PosDef

/-! ### Reusable Matrix Continuity, Measurability, and Gaussian Pushforward Helpers -/

private lemma aemeasurable_matrix_entry {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m k : ℕ} {M : Ω → Matrix (Fin m) (Fin k) ℝ} (hM : AEMeasurable M P)
    (a : Fin m) (b : Fin k) :
    AEMeasurable (fun ω => M ω a b) P :=
  (measurable_pi_apply (X := fun _ : Fin k => ℝ) b).comp_aemeasurable
    ((measurable_pi_apply (X := fun _ : Fin m => Fin k → ℝ) a).comp_aemeasurable hM)

private lemma aemeasurable_matrix_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d₁ d₂ d₃ : ℕ} {A : Ω → Matrix (Fin d₁) (Fin d₂) ℝ} {B : Ω → Matrix (Fin d₂) (Fin d₃) ℝ}
    (hA : AEMeasurable A P) (hB : AEMeasurable B P) :
    AEMeasurable (fun ω => A ω * B ω) P := by
  refine AEMeasurable.of_eval fun i => AEMeasurable.of_eval fun j => ?_
  simp only [Matrix.mul_apply]
  exact Finset.aemeasurable_fun_sum Finset.univ fun c _ =>
    (aemeasurable_matrix_entry hA i c).mul (aemeasurable_matrix_entry hB c j)

private lemma continuousAt_matrix_mul {X : Type*} [TopologicalSpace X] {d₁ d₂ d₃ : ℕ}
    {f : X → Matrix (Fin d₁) (Fin d₂) ℝ} {g : X → Matrix (Fin d₂) (Fin d₃) ℝ} {x₀ : X}
    (hf : ContinuousAt f x₀) (hg : ContinuousAt g x₀) :
    ContinuousAt (fun x => f x * g x) x₀ := by
  refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
  simp only [Matrix.mul_apply]
  exact tendsto_finsetSum Finset.univ fun c _ =>
    ((((continuous_apply c).comp
      (continuous_apply (A := fun _ : Fin d₁ => Fin d₂ → ℝ) i)).continuousAt.comp hf).mul
    (((continuous_apply j).comp
      (continuous_apply (A := fun _ : Fin d₂ => Fin d₃ → ℝ) c)).continuousAt.comp hg))

private lemma tendstoInMeasure_add_local {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [SeminormedAddCommGroup E] {f g : ℕ → Ω → E} {a b : E}
    (hf : TendstoInMeasure P f atTop (fun _ => a))
    (hg : TendstoInMeasure P g atTop (fun _ => b)) :
    TendstoInMeasure P (fun n ω => f n ω + g n ω) atTop (fun _ => a + b) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hf' := (tendstoInMeasure_iff_norm.mp hf) (ε / 2) (half_pos hε)
  have hg' := (tendstoInMeasure_iff_norm.mp hg) (ε / 2) (half_pos hε)
  have hsum : Tendsto (fun n => P {ω | ε / 2 ≤ ‖f n ω - a‖} + P {ω | ε / 2 ≤ ‖g n ω - b‖})
      atTop (𝓝 0) := by
    simpa using Tendsto.add hf' hg'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  by_contra hnot
  simp only [Set.mem_union, Set.mem_ofPred, not_or, not_le] at hnot
  have htri : ‖(f n ω + g n ω) - (a + b)‖ ≤ ‖f n ω - a‖ + ‖g n ω - b‖ := by
    have heq : (f n ω + g n ω) - (a + b) = (f n ω - a) + (g n ω - b) := by abel
    rw [heq]
    exact norm_add_le _ _
  have hge : ε ≤ ‖(f n ω + g n ω) - (a + b)‖ := hω
  linarith [hnot.1, hnot.2]

private lemma slutsky_vec_add {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {k : ℕ} {Z : ℕ → Ω → EuclideanSpace ℝ (Fin k)} {Z₀ : Ω' → EuclideanSpace ℝ (Fin k)}
    {c : ℕ → Ω → EuclideanSpace ℝ (Fin k)} {c₀ : EuclideanSpace ℝ (Fin k)}
    (hZ : TendstoInDistribution Z atTop Z₀ (fun _ => P) P')
    (hc : TendstoInMeasure P c atTop (fun _ => c₀))
    (hc_meas : ∀ n, AEMeasurable (c n) P) :
    TendstoInDistribution (fun n ω => Z n ω + c n ω) atTop (fun ω' => Z₀ ω' + c₀)
      (fun _ => P) P' :=
  hZ.add_of_tendstoInMeasure_const hc hc_meas

private lemma slutsky_clm_apply {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {m k : ℕ} {Z : ℕ → Ω → EuclideanSpace ℝ (Fin m)} {Z₀ : Ω' → EuclideanSpace ℝ (Fin m)}
    {C : ℕ → Ω → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k)}
    {C₀ : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k)}
    (hZ : TendstoInDistribution Z atTop Z₀ (fun _ => P) P')
    (hC : TendstoInMeasure P C atTop (fun _ => C₀))
    (hC_meas : ∀ n, AEMeasurable (C n) P) :
    TendstoInDistribution (fun n ω => C n ω (Z n ω)) atTop (fun ω' => C₀ (Z₀ ω'))
      (fun _ => P) P' :=
  hZ.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : EuclideanSpace ℝ (Fin m) ×
      (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k)) => p.2 p.1)
    (continuous_snd.clm_apply continuous_fst) hC hC_meas

private lemma aemeasurable_matrix_inv_of_aemeasurable {Ω : Type*} [MeasurableSpace Ω]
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
      (AEMeasurable.of_eval fun p => aemeasurable_matrix_entry hM p.1 p.2)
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

private lemma aemeasurable_matrixToEuclideanCLMRect {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m k : ℕ} {M : Ω → Matrix (Fin k) (Fin m) ℝ}
    (hM : ∀ a b, AEMeasurable (fun ω => M ω a b) P) :
    AEMeasurable (fun ω => ProbabilityTheory.matrixToEuclideanCLMRect (M ω)) P := by
  let vecToCLM : EuclideanSpace ℝ (Fin k × Fin m) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k)) :=
    { toFun := fun v => ProbabilityTheory.matrixToEuclideanCLMRect (Matrix.of fun a b => v (a, b))
      map_add' := fun u v => by
        ext x a
        simp [ProbabilityTheory.ofLp_matrixToEuclideanCLMRect, Matrix.mulVec, dotProduct,
          add_mul, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        ext x a
        simp [ProbabilityTheory.ofLp_matrixToEuclideanCLMRect, Matrix.mulVec, dotProduct,
          mul_assoc, Finset.mul_sum] }
  have hcont : Continuous vecToCLM := vecToCLM.continuous_of_finiteDimensional
  let M_vec : Ω → EuclideanSpace ℝ (Fin k × Fin m) :=
    fun ω => WithLp.toLp 2 fun p => M ω p.1 p.2
  have hM_vec : AEMeasurable M_vec P :=
    (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
      (AEMeasurable.of_eval fun p => hM p.1 p.2)
  have heq : (fun ω => ProbabilityTheory.matrixToEuclideanCLMRect (M ω)) = vecToCLM ∘ M_vec := by
    ext ω x a
    dsimp only [Function.comp_apply, vecToCLM, LinearMap.coe_mk, AddHom.coe_mk]
    have h1 : (Matrix.of fun r s => M_vec ω (r, s)) = M ω := by ext r s; rfl
    rw [h1]
  rw [heq]
  exact hcont.measurable.comp_aemeasurable hM_vec

private lemma tendstoInMeasure_matrixToEuclideanCLMRect {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m k : ℕ} {M : ℕ → Ω → Matrix (Fin k) (Fin m) ℝ}
    {M₀ : Matrix (Fin k) (Fin m) ℝ}
    (hM : TendstoInMeasure P M atTop (fun _ => M₀)) :
    TendstoInMeasure P (fun n ω => ProbabilityTheory.matrixToEuclideanCLMRect (M n ω))
      atTop (fun _ => ProbabilityTheory.matrixToEuclideanCLMRect M₀) := by
  let vecToCLM : EuclideanSpace ℝ (Fin k × Fin m) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k)) :=
    { toFun := fun v => ProbabilityTheory.matrixToEuclideanCLMRect (Matrix.of fun a b => v (a, b))
      map_add' := fun u v => by
        ext x a
        simp [ProbabilityTheory.ofLp_matrixToEuclideanCLMRect, Matrix.mulVec, dotProduct,
          add_mul, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        ext x a
        simp [ProbabilityTheory.ofLp_matrixToEuclideanCLMRect, Matrix.mulVec, dotProduct,
          mul_assoc, Finset.mul_sum] }
  have hcont : Continuous vecToCLM := vecToCLM.continuous_of_finiteDimensional
  let toVec : Matrix (Fin k) (Fin m) ℝ → EuclideanSpace ℝ (Fin k × Fin m) :=
    fun A => WithLp.toLp 2 fun p => A p.1 p.2
  have hvec : TendstoInMeasure P (fun n ω => toVec (M n ω)) atTop (fun _ => toVec M₀) := by
    rw [tendstoInMeasure_euclideanSpace_iff_coord]
    intro p
    exact (Ch07.tendstoInMeasure_matrix_iff_entry.mp hM) p.1 p.2
  have hm := tendstoInMeasure_comp_continuousAt_const (h := vecToCLM) hcont.continuousAt hvec
  refine hm.congr (fun _ => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun _ => ?_)
  · ext x a; rfl
  · ext x a; rfl

private lemma continuousAt_inv_of_isUnit {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit A) :
    ContinuousAt Inv.inv A := by
  refine continuousAt_matrix_inv A ?_
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have heq : (Ring.inverse : ℝ → ℝ) = Inv.inv := funext Ring.inverse_eq_inv
  rw [heq]
  exact continuousAt_inv₀ hdet.ne_zero

private lemma posDef_quad_sandwich {k q : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    {R : Matrix (Fin k) (Fin q) ℝ} (hM : M.PosDef) (hR : Function.Injective R.mulVec) :
    (Rᵀ * M * R).PosDef := by
  have h := hM.conjTranspose_mul_mul_same hR
  rwa [conjTranspose_eq_transpose_of_trivial] at h

private lemma continuousAt_mdGain {k q : ℕ} {W : Matrix (Fin k) (Fin k) ℝ}
    {R : Matrix (Fin k) (Fin q) ℝ} (hW : W.PosDef) (hR : Function.Injective R.mulVec) :
    ContinuousAt (fun M : Matrix (Fin k) (Fin k) ℝ => M⁻¹ * R * (Rᵀ * M⁻¹ * R)⁻¹) W := by
  have hWinv_cont : ContinuousAt (fun M : Matrix (Fin k) (Fin k) ℝ => M⁻¹) W :=
    Ch07.continuousAt_inv_of_posDef hW
  have hH_pd : (Rᵀ * W⁻¹ * R).PosDef := posDef_quad_sandwich hW.inv hR
  have hH_cont : ContinuousAt (fun M : Matrix (Fin k) (Fin k) ℝ => Rᵀ * M⁻¹ * R) W :=
    continuousAt_matrix_mul (continuousAt_matrix_mul continuousAt_const hWinv_cont)
      continuousAt_const
  have hHinv_cont : ContinuousAt (fun M : Matrix (Fin k) (Fin k) ℝ => (Rᵀ * M⁻¹ * R)⁻¹) W :=
    ContinuousAt.comp (g := Inv.inv) (Ch07.continuousAt_inv_of_posDef hH_pd) hH_cont
  exact continuousAt_matrix_mul (continuousAt_matrix_mul hWinv_cont continuousAt_const) hHinv_cont

private lemma continuousAt_mdProj {k q : ℕ} {W : Matrix (Fin k) (Fin k) ℝ}
    {R : Matrix (Fin k) (Fin q) ℝ} (hW : W.PosDef) (hR : Function.Injective R.mulVec) :
    ContinuousAt (fun M : Matrix (Fin k) (Fin k) ℝ => mdProj M R) W := by
  change ContinuousAt (fun M => 1 - M⁻¹ * R * (Rᵀ * M⁻¹ * R)⁻¹ * Rᵀ) W
  exact continuousAt_const.sub
    (continuousAt_matrix_mul (continuousAt_mdGain hW hR) continuousAt_const)

private lemma aemeasurable_mdGain_entry {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k q : ℕ} {What : Ω → Matrix (Fin k) (Fin k) ℝ} (hW : AEMeasurable What P)
    (R : Matrix (Fin k) (Fin q) ℝ) (a : Fin k) (j : Fin q) :
    AEMeasurable (fun ω => ((What ω)⁻¹ * R * (Rᵀ * (What ω)⁻¹ * R)⁻¹) a j) P := by
  have hWinv : AEMeasurable (fun ω => (What ω)⁻¹) P := aemeasurable_matrix_inv_of_aemeasurable hW
  have hH : AEMeasurable (fun ω => Rᵀ * (What ω)⁻¹ * R) P :=
    aemeasurable_matrix_mul (aemeasurable_matrix_mul aemeasurable_const hWinv) aemeasurable_const
  have hHinv : AEMeasurable (fun ω => (Rᵀ * (What ω)⁻¹ * R)⁻¹) P :=
    aemeasurable_matrix_inv_of_aemeasurable hH
  have hG : AEMeasurable (fun ω => (What ω)⁻¹ * R * (Rᵀ * (What ω)⁻¹ * R)⁻¹) P :=
    aemeasurable_matrix_mul (aemeasurable_matrix_mul hWinv aemeasurable_const) hHinv
  exact aemeasurable_matrix_entry hG a j

private lemma aemeasurable_mdProj_entry {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k q : ℕ} {What : Ω → Matrix (Fin k) (Fin k) ℝ} (hW : AEMeasurable What P)
    (R : Matrix (Fin k) (Fin q) ℝ) (a b : Fin k) :
    AEMeasurable (fun ω => mdProj (What ω) R a b) P := by
  simp only [mdProj, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply]
  refine aemeasurable_const.sub (Finset.aemeasurable_fun_sum Finset.univ fun j _ => ?_)
  exact (aemeasurable_mdGain_entry hW R a j).mul_const (R b j)

private lemma asympVarBeta_posSemidef_ch08 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h : Ch07.Assumption7_2 P Y X) :
    (Ch07.asympVarBeta P (Y 0) (X 0)).PosSemidef := by
  set Q := Ch07.popGram P (X 0)
  have hQsymm : (Q⁻¹)ᵀ = Q⁻¹ := by
    have hs : Qᵀ = Q := by ext a b; simp [Q, Ch07.popGram, mul_comm]
    rw [Matrix.transpose_nonsing_inv, hs]
  have hΩ_psd : (Ch07.scoreCov P (Y 0) (X 0)).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
      ext a b
      simp only [Ch07.scoreCov, Matrix.transpose_apply, Matrix.of_apply]
      exact integral_congr_ae (ae_of_all P fun ω => by ring)
    · simp only [star_trivial]
      have hentry := (Ch07.theorem_7_2.{_, 0} h).1
      have hsum_int : ∀ a b : Fin k,
          Integrable (fun ω =>
            v a * (X 0 ω a * X 0 ω b * (Ch07.obsError P Y X 0 ω) ^ 2 * v b)) P :=
        fun a b => ((hentry a b).mul_const (v b)).const_mul (v a)
      have heq : v ⬝ᵥ (Ch07.scoreCov P (Y 0) (X 0) *ᵥ v) =
          ∫ ω, (∑ a : Fin k, v a * X 0 ω a) ^ 2 * (Ch07.obsError P Y X 0 ω) ^ 2 ∂P := by
        simp only [Ch07.scoreCov, dotProduct, Matrix.mulVec, Matrix.of_apply]
        change (∑ a : Fin k, v a * ∑ b : Fin k,
            (∫ ω, X 0 ω a * X 0 ω b * (Ch07.obsError P Y X 0 ω) ^ 2 ∂P) * v b) = _
        have h1 : (∑ a : Fin k, v a * ∑ b : Fin k,
            (∫ ω, X 0 ω a * X 0 ω b * (Ch07.obsError P Y X 0 ω) ^ 2 ∂P) * v b) =
            ∑ a : Fin k, ∑ b : Fin k,
              ∫ ω, v a * (X 0 ω a * X 0 ω b * (Ch07.obsError P Y X 0 ω) ^ 2 * v b) ∂P := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [← integral_mul_const, ← integral_const_mul]
        rw [h1]
        have h2 : (∑ a : Fin k, ∑ b : Fin k,
            ∫ ω, v a * (X 0 ω a * X 0 ω b * (Ch07.obsError P Y X 0 ω) ^ 2 * v b) ∂P) =
            ∫ ω, ∑ a : Fin k, ∑ b : Fin k,
              v a * (X 0 ω a * X 0 ω b * (Ch07.obsError P Y X 0 ω) ^ 2 * v b) ∂P := by
          calc ∑ a : Fin k, ∑ b : Fin k,
                ∫ ω, v a * (X 0 ω a * X 0 ω b * (Ch07.obsError P Y X 0 ω) ^ 2 * v b) ∂P
              = ∑ a : Fin k, ∫ ω, ∑ b : Fin k,
                  v a * (X 0 ω a * X 0 ω b * (Ch07.obsError P Y X 0 ω) ^ 2 * v b) ∂P :=
                Finset.sum_congr rfl fun a _ =>
                  (integral_finsetSum Finset.univ fun b _ => hsum_int a b).symm
            _ = ∫ ω, ∑ a : Fin k, ∑ b : Fin k,
                  v a * (X 0 ω a * X 0 ω b * (Ch07.obsError P Y X 0 ω) ^ 2 * v b) ∂P :=
                (integral_finsetSum Finset.univ fun a _ =>
                  integrable_finsetSum Finset.univ fun b _ => hsum_int a b).symm
        rw [h2]
        refine integral_congr_ae (ae_of_all P fun ω => ?_)
        simp only [sq, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [heq]
      exact integral_nonneg fun ω => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have h1 := hΩ_psd.mul_mul_conjTranspose_same Q⁻¹
  rwa [conjTranspose_eq_transpose_of_trivial, hQsymm] at h1

private lemma asympVarBeta_posDef_of_scoreCov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} {Y₀ : Ω → ℝ} {X₀ : Ω → EuclideanSpace ℝ (Fin k)}
    (hQ : (Ch07.popGram P X₀).PosDef) (hΩ : (Ch07.scoreCov P Y₀ X₀).PosDef) :
    (Ch07.asympVarBeta P Y₀ X₀).PosDef := by
  set Q := Ch07.popGram P X₀
  have hQinv_symm : (Q⁻¹)ᵀ = Q⁻¹ := by
    have hs : Qᵀ = Q := by ext a b; simp [Q, Ch07.popGram, mul_comm]
    rw [Matrix.transpose_nonsing_inv, hs]
  have hQinv_inj : Function.Injective Q⁻¹.mulVec := by
    intro u v huv
    have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit
    have h1 : Q *ᵥ (Q⁻¹ *ᵥ u) = u := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Q hdet, Matrix.one_mulVec]
    have h2 : Q *ᵥ (Q⁻¹ *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Q hdet, Matrix.one_mulVec]
    rw [← h1, ← h2, huv]
  have hp := posDef_quad_sandwich hΩ hQinv_inj
  rwa [hQinv_symm] at hp

private lemma tendstoInDistribution_retarget_gaussian
    {Ω Ω' Ω'' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ω'']
    {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {k : ℕ} {T : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z₁ : Ω' → EuclideanSpace ℝ (Fin k)} {Z₂ : Ω'' → EuclideanSpace ℝ (Fin k)}
    {μ : EuclideanSpace ℝ (Fin k)} {S : Matrix (Fin k) (Fin k) ℝ}
    (hconv : TendstoInDistribution T atTop Z₁ (fun _ => P) P')
    (h1 : HasLaw Z₁ (multivariateGaussian μ S) P')
    (h2 : HasLaw Z₂ (multivariateGaussian μ S) P'') :
    TendstoInDistribution T atTop Z₂ (fun _ => P) P'' := by
  have : IsProbabilityMeasure (P'.map Z₁) :=
    isProbabilityMeasure_map_of_aemeasurable hconv.aemeasurable_limit
  have : IsProbabilityMeasure (P''.map Z₂) :=
    isProbabilityMeasure_map_of_aemeasurable h2.aemeasurable
  refine ⟨hconv.forall_aemeasurable, h2.aemeasurable, ?_⟩
  have hpt : (⟨P'.map Z₁, inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin k))) =
      ⟨P''.map Z₂, inferInstance⟩ := Subtype.ext (h1.map_eq.trans h2.map_eq.symm)
  rw [← hpt]
  exact hconv.tendsto

/-- ECON Theorem 8.7.
Four-term expansion (8.24) of `mdAsympVar V W R = Π(W) V Π(W)ᵀ` for symmetric `W`. -/
theorem mdAsympVar_eq_four_term {κ ρ : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ρ] [DecidableEq ρ] {V W : Matrix κ κ ℝ} (hW : W.IsSymm) (R : Matrix κ ρ ℝ) :
    mdAsympVar V W R =
      V - W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹ * Rᵀ * V -
        V * R * (Rᵀ * W⁻¹ * R)⁻¹ * Rᵀ * W⁻¹ +
        W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹ * Rᵀ * V * R * (Rᵀ * W⁻¹ * R)⁻¹ * Rᵀ * W⁻¹ := by
  have hWinv_symm : (W⁻¹)ᵀ = W⁻¹ := by rw [Matrix.transpose_nonsing_inv, hW.eq]
  have hH_symm : ((Rᵀ * W⁻¹ * R)⁻¹)ᵀ = (Rᵀ * W⁻¹ * R)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv]
    simp [Matrix.transpose_mul, hWinv_symm, Matrix.mul_assoc]
  have hP_tr : (mdProj W R)ᵀ = 1 - R * (Rᵀ * W⁻¹ * R)⁻¹ * Rᵀ * W⁻¹ := by
    simp only [mdProj, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_transpose, hWinv_symm, hH_symm]
    simp only [Matrix.mul_assoc]
  dsimp only [mdAsympVar]
  rw [hP_tr]
  simp only [mdProj, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_assoc]
  abel

/-! ### Result 8.13: probability limit under a misspecified restriction -/

/-- ECON Result (8.13 probability limit under a misspecified restriction).
Under `Assumption7_1 P Y X`, `Assumption8_2 P What W`, and `Function.Injective R.mulVec` with
true `c* := Rᵀ *ᵥ β` and imposed `c` (possibly `c* ≠ c`), the minimum distance estimator converges
in probability to the pseudo-true projection `β*_md = β - W⁻¹ R (Rᵀ W⁻¹ R)⁻¹ (c* - c)` (8.38),
and the asymptotic bias vanishes if and only if `c* = c`. -/
theorem result_8_13_probability_limit_misspecified_restriction
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k q : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {What : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ} {W : Matrix (Fin k) (Fin k) ℝ}
    {R : Matrix (Fin k) (Fin q) ℝ} (c : Fin q → ℝ)
    (h7 : Ch07.Assumption7_1 P Y X)
    (h82 : Assumption8_2 P What W)
    (hR : Function.Injective R.mulVec) :
    let β := Ch07.projCoef P (Y 0) (X 0)
    let c_star : Fin q → ℝ := Rᵀ *ᵥ β.ofLp
    let β_md_star : EuclideanSpace ℝ (Fin k) :=
      WithLp.toLp 2 (β.ofLp - (W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹) *ᵥ (c_star - c))
    TendstoInMeasure P
      (fun n ω => WithLp.toLp 2 (mdBeta (What n ω) R c (Ch07.olsEstimator Y X n ω).ofLp))
      atTop (fun _ => β_md_star) ∧
      ((W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹) *ᵥ (c_star - c) = 0 ↔ c_star = c) := by
  dsimp only
  set β := Ch07.projCoef P (Y 0) (X 0)
  set c_star : Fin q → ℝ := Rᵀ *ᵥ β.ofLp
  have hWhat_mat : TendstoInMeasure P What atTop (fun _ => W) :=
    Ch07.tendstoInMeasure_matrix_iff_entry.mpr h82.tendstoInMeasure_What
  have hgain_inm : TendstoInMeasure P
      (fun n ω => (What n ω)⁻¹ * R * (Rᵀ * (What n ω)⁻¹ * R)⁻¹)
      atTop (fun _ => W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (continuousAt_mdGain h82.posDef_W hR) hWhat_mat
  have hβ_inm := (Ch07.theorem_7_1 h7).2.2.2.2
  let mdMap : Matrix (Fin k) (Fin q) ℝ × EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) :=
    fun p => WithLp.toLp 2 (p.2.ofLp - p.1 *ᵥ (Rᵀ *ᵥ p.2.ofLp - c))
  have hmd_cont : Continuous mdMap := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)).comp (continuous_pi fun a => ?_)
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    refine ((PiLp.continuous_apply 2 _ a).comp continuous_snd).sub ?_
    refine continuous_finsetSum Finset.univ fun j _ => ?_
    have h1 : Continuous (fun p : Matrix (Fin k) (Fin q) ℝ × EuclideanSpace ℝ (Fin k) => p.1 a j) :=
      (continuous_apply j).comp ((continuous_apply a).comp continuous_fst)
    have h2 : Continuous (fun p : Matrix (Fin k) (Fin q) ℝ × EuclideanSpace ℝ (Fin k) =>
        (∑ b : Fin k, R b j * p.2 b) - c j) :=
      (continuous_finsetSum Finset.univ fun b _ =>
        continuous_const.mul ((PiLp.continuous_apply 2 _ b).comp continuous_snd)).sub
        continuous_const
    exact h1.mul h2
  have hm := tendstoInMeasure_comp_continuousAt_const (h := mdMap) hmd_cont.continuousAt
    (tendstoInMeasure_prodMk_const hgain_inm hβ_inm)
  refine ⟨hm.congr (fun _ => Eventually.of_forall fun _ => rfl)
    (Eventually.of_forall fun _ => rfl), ?_⟩
  constructor
  · intro h0
    have hmul : Rᵀ *ᵥ ((W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹) *ᵥ (c_star - c)) = 0 := by
      rw [h0, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec] at hmul
    have hH_unit : IsUnit (Rᵀ * W⁻¹ * R).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (posDef_quad_sandwich h82.posDef_W.inv hR).isUnit
    have hassoc : Rᵀ * (W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹) = 1 := by
      calc Rᵀ * (W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹)
          = (Rᵀ * W⁻¹ * R) * (Rᵀ * W⁻¹ * R)⁻¹ := by simp only [Matrix.mul_assoc]
        _ = 1 := Matrix.mul_nonsing_inv _ hH_unit
    rw [hassoc, Matrix.one_mulVec] at hmul
    exact sub_eq_zero.mp hmul
  · intro heq
    rw [heq, sub_self, Matrix.mulVec_zero]

/-! ### Theorem 8.6 (Consistency of Minimum Distance) -/

/-- ECON Theorem 8.6.
Consistency of Minimum Distance: under `Assumption7_1 P Y X`, `Assumption8_1 R β c`, and
`Assumption8_2 P What W`, `β̃_md(What_n, β̂_n) →p β` as `n → ∞`. -/
theorem theorem_8_6 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k q : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {What : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ} {W : Matrix (Fin k) (Fin k) ℝ}
    {R : Matrix (Fin k) (Fin q) ℝ} {c : Fin q → ℝ}
    (h7 : Ch07.Assumption7_1 P Y X)
    (h81 : Assumption8_1 R (Ch07.projCoef P (Y 0) (X 0)).ofLp c)
    (h82 : Assumption8_2 P What W) :
    TendstoInMeasure P
      (fun n ω => WithLp.toLp 2 (mdBeta (What n ω) R c (Ch07.olsEstimator Y X n ω).ofLp))
      atTop (fun _ => Ch07.projCoef P (Y 0) (X 0)) := by
  have hmis := (result_8_13_probability_limit_misspecified_restriction c h7 h82 h81.injective_R).1
  refine hmis.congr (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => ?_)
  ext a
  simp [h81.valid]

/-! ### Theorem 8.7 (Asymptotic Normality of Minimum Distance) -/

/-- ECON Theorem 8.7.
Asymptotic Normality of Minimum Distance: under `Assumption7_2 P Y X`, `Assumption8_1 R β c`,
and `Assumption8_2 P What W`, `√n (β̃_md - β) →d N(0, V_β(W))` where
`V_β(W) = mdAsympVar V_β W R = Π(W) V_β Π(W)ᵀ` (8.24). -/
theorem theorem_8_7 {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {k q : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {What : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ} {W : Matrix (Fin k) (Fin k) ℝ}
    {R : Matrix (Fin k) (Fin q) ℝ} {c : Fin q → ℝ}
    (h7 : Ch07.Assumption7_2 P Y X)
    (h81 : Assumption8_1 R (Ch07.projCoef P (Y 0) (X 0)).ofLp c)
    (h82 : Assumption8_2 P What W)
    {Z : Ω' → EuclideanSpace ℝ (Fin k)}
    (hZ : HasLaw Z
      (multivariateGaussian 0 (mdAsympVar (Ch07.asympVarBeta P (Y 0) (X 0)) W R)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω =>
        Real.sqrt (n : ℝ) •
          (WithLp.toLp 2 (mdBeta (What n ω) R c (Ch07.olsEstimator Y X n ω).ofLp) -
            Ch07.projCoef P (Y 0) (X 0)))
      atTop Z (fun _ => P) P' := by
  set β := Ch07.projCoef P (Y 0) (X 0)
  set V := Ch07.asympVarBeta P (Y 0) (X 0)
  let P_lim : Measure (EuclideanSpace ℝ (Fin k)) := multivariateGaussian 0 V
  have hξ_law : HasLaw (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) P_lim P_lim :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hols_clt := Ch07.theorem_7_3 h7 hξ_law
  have hWhat_mat : TendstoInMeasure P What atTop (fun _ => W) :=
    Ch07.tendstoInMeasure_matrix_iff_entry.mpr h82.tendstoInMeasure_What
  have hP_inm : TendstoInMeasure P (fun n ω => mdProj (What n ω) R) atTop (fun _ => mdProj W R) :=
    tendstoInMeasure_comp_continuousAt_const (h := fun M => mdProj M R)
      (continuousAt_mdProj h82.posDef_W h81.injective_R) hWhat_mat
  have hC_inm := tendstoInMeasure_matrixToEuclideanCLMRect hP_inm
  have hC_aem : ∀ n,
      AEMeasurable (fun ω => ProbabilityTheory.matrixToEuclideanCLMRect (mdProj (What n ω) R)) P :=
    fun n => aemeasurable_matrixToEuclideanCLMRect
      (fun a b => aemeasurable_mdProj_entry (h82.aemeasurable_What n) R a b)
  have hslut := slutsky_clm_apply hols_clt hC_inm hC_aem
  have hident : (fun (n : ℕ) ω =>
      ProbabilityTheory.matrixToEuclideanCLMRect (mdProj (What n ω) R)
        (Real.sqrt (n : ℝ) • (Ch07.olsEstimator Y X n ω - β))) =
      fun (n : ℕ) ω =>
        Real.sqrt (n : ℝ) •
          (WithLp.toLp 2 (mdBeta (What n ω) R c (Ch07.olsEstimator Y X n ω).ofLp) - β) := by
    ext n ω a
    rw [map_smul]
    have hex := congrFun (mdBeta_sub_eq_mdProj_mulVec (What n ω) R
      h81.valid (Ch07.olsEstimator Y X n ω).ofLp) a
    simp only [PiLp.smul_apply, PiLp.sub_apply, WithLp.ofLp_sub,
      ProbabilityTheory.ofLp_matrixToEuclideanCLMRect]
    rw [← hex]
    rfl
  rw [hident] at hslut
  let L₀ : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    ProbabilityTheory.matrixToEuclideanCLMRect (mdProj W R)
  have hL₀_law : HasLaw L₀ (multivariateGaussian 0 (mdAsympVar V W R)) P_lim := by
    refine ⟨L₀.continuous.measurable.aemeasurable, ?_⟩
    dsimp [P_lim]
    rw [multivariateGaussian_map_clm L₀ 0 (asympVarBeta_posSemidef_ch08 h7), map_zero,
      clmToMatrix_matrixToEuclideanCLMRect]
    rfl
  exact tendstoInDistribution_retarget_gaussian hslut hL₀_law hZ

/-! ### Theorem 8.8 (Asymptotic Distribution of CLS Estimator) -/

private lemma smul_inv_mdBeta_local {k q : ℕ} {α : ℝ} (hα : α ≠ 0)
    (W : Matrix (Fin k) (Fin k) ℝ) (R : Matrix (Fin k) (Fin q) ℝ)
    (c : Fin q → ℝ) (b : Fin k → ℝ) :
    mdBeta (α • W) R c b = mdBeta W R c b := by
  have hα_inv : α⁻¹ ≠ 0 := inv_ne_zero hα
  dsimp only [mdBeta]
  rw [Ch07.matrix_smul_inv hα W]
  have hinner : Rᵀ * (α⁻¹ • W⁻¹) * R = α⁻¹ • (Rᵀ * W⁻¹ * R) := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [hinner, Ch07.matrix_smul_inv hα_inv, inv_inv, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hα, one_smul]

private lemma clsEstimator_eq_mdBeta_sampleGram {Ω : Type*} {k q : ℕ}
    (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (R : Matrix (Fin k) (Fin q) ℝ) (c : Fin q → ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    clsEstimator Y X R c n ω =
      WithLp.toLp 2 (mdBeta (Ch07.sampleGram X n ω) R c (Ch07.olsEstimator Y X n ω).ofLp) := by
  have hn_ne : n ≠ 0 := by omega
  have hn_cast : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_ne
  have hinv_ne : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero hn_cast
  simp only [clsEstimator, hn_ne, ↓reduceIte]
  set X_mat : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun (i : Fin n) a => X i ω a
  set Y_vec : Fin n → ℝ := fun (i : Fin n) => Y i ω
  have hgram : Ch07.sampleGram X n ω = (n : ℝ)⁻¹ • (X_matᵀ * X_mat) := by
    ext a b
    simp only [Ch07.sampleGram, X_mat, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply,
      Matrix.mul_apply, Matrix.transpose_apply]
    congr 1
    exact (Fin.sum_univ_eq_sum_range (fun c => X c ω a * X c ω b) n).symm
  have hcross : (Ch07.sampleCross X Y n ω).ofLp = (n : ℝ)⁻¹ • (X_matᵀ *ᵥ Y_vec) := by
    ext a
    have hsum : ∀ f : ℕ → EuclideanSpace ℝ (Fin k),
        (∑ i ∈ Finset.range n, f i).ofLp a = ∑ i ∈ Finset.range n, (f i).ofLp a := by
      intro f
      induction n with
      | zero => rfl
      | succ m _ => simp [Finset.sum_range_succ]
    simp only [Ch07.sampleCross, X_mat, Y_vec, PiLp.smul_apply, hsum, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun c => (X c ω).ofLp a * Y c ω) n]
    exact Finset.sum_congr rfl fun i _ => mul_comm (Y i ω) ((X i ω).ofLp a)
  have hols : (Ch07.olsEstimator Y X n ω).ofLp = Ch03.olsCoef X_mat Y_vec := by
    change (Ch07.sampleGram X n ω)⁻¹ *ᵥ (Ch07.sampleCross X Y n ω).ofLp =
      (X_matᵀ * X_mat)⁻¹ *ᵥ (X_matᵀ *ᵥ Y_vec)
    rw [hgram, hcross, Ch07.matrix_smul_inv hinv_ne, inv_inv, Matrix.smul_mulVec,
      Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hn_cast, one_smul]
  rw [hols]
  congr 1
  rw [hgram]
  exact (smul_inv_mdBeta_local hinv_ne (X_matᵀ * X_mat) R c (Ch03.olsCoef X_mat Y_vec)).symm

private lemma assumption8_2_sampleGram {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h7 : Ch07.Assumption7_1 P Y X) :
    Assumption8_2 P (Ch07.sampleGram X) (Ch07.popGram P (X 0)) where
  aemeasurable_What := fun n => by
    have hX_aem : ∀ i, AEMeasurable (X i) P :=
      fun i => ((h7.ident i).comp measurable_snd).aemeasurable_fst
    refine AEMeasurable.of_eval fun a => AEMeasurable.of_eval fun b => ?_
    simp only [Ch07.sampleGram, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
    exact (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ =>
      ((PiLp.continuous_apply 2 _ a).measurable.comp_aemeasurable (hX_aem i)).mul
        ((PiLp.continuous_apply 2 _ b).measurable.comp_aemeasurable (hX_aem i))).const_mul _
  isHermitian_What := fun n ω => by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    ext a b
    simp [Ch07.sampleGram, Matrix.sum_apply, mul_comm]
  tendstoInMeasure_What := fun a b =>
    (Ch07.tendstoInMeasure_matrix_iff_entry.mp (Ch07.theorem_7_1 h7).1) a b
  posDef_W := h7.posDef_Q

/-- ECON Theorem 8.8.
Asymptotic Distribution of CLS Estimator: under `Assumption7_2 P Y X` and `Assumption8_1 R β c`,
`√n (β̃_cls - β) →d N(0, V_cls)` where `V_cls = mdAsympVar V_β Q_{XX} R`. -/
theorem theorem_8_8 {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {k q : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {R : Matrix (Fin k) (Fin q) ℝ} {c : Fin q → ℝ}
    (h7 : Ch07.Assumption7_2 P Y X)
    (h81 : Assumption8_1 R (Ch07.projCoef P (Y 0) (X 0)).ofLp c)
    {Z : Ω' → EuclideanSpace ℝ (Fin k)}
    (hZ : HasLaw Z
      (multivariateGaussian 0
        (mdAsympVar (Ch07.asympVarBeta P (Y 0) (X 0)) (Ch07.popGram P (X 0)) R)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω =>
        Real.sqrt (n : ℝ) • (clsEstimator Y X R c n ω - Ch07.projCoef P (Y 0) (X 0)))
      atTop Z (fun _ => P) P' := by
  have hmd := theorem_8_7 h7 h81 (assumption8_2_sampleGram h7.toAssumption7_1) hZ
  refine hmd.congr (fun n => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun _ => rfl)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · dsimp only
    rw [clsEstimator_eq_mdBeta_sampleGram Y X R c hn ω]

/-! ### Theorem 8.9 (Efficient Minimum Distance Estimator) -/

private lemma emdAsympVar_optimality {k q : ℕ} {V : Matrix (Fin k) (Fin k) ℝ}
    {R : Matrix (Fin k) (Fin q) ℝ} (hV : V.PosDef) (hR : Function.Injective R.mulVec) :
    mdAsympVar V V⁻¹ R = emdAsympVar V R ∧
      emdAsympVar V R ≤ V ∧
      ∀ W : Matrix (Fin k) (Fin k) ℝ, W.PosDef → emdAsympVar V R ≤ mdAsympVar V W R := by
  have hV_symm : Vᵀ = V := by
    simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hV.isHermitian
  have hV_unit : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV.isUnit
  have hV_inv_inv : (V⁻¹)⁻¹ = V := by
    have hWinv_unit : IsUnit (V⁻¹).det := (Matrix.isUnit_iff_isUnit_det V⁻¹).mp hV.inv.isUnit
    calc (V⁻¹)⁻¹ = (V * V⁻¹) * (V⁻¹)⁻¹ := by rw [Matrix.mul_nonsing_inv V hV_unit, Matrix.one_mul]
      _ = V * (V⁻¹ * (V⁻¹)⁻¹) := Matrix.mul_assoc _ _ _
      _ = V := by rw [Matrix.mul_nonsing_inv V⁻¹ hWinv_unit, Matrix.mul_one]
  have hHV_pd : (Rᵀ * V * R).PosDef := posDef_quad_sandwich hV hR
  have hHV_unit : IsUnit (Rᵀ * V * R).det := (Matrix.isUnit_iff_isUnit_det _).mp hHV_pd.isUnit
  have hHV_inv_symm : ((Rᵀ * V * R)⁻¹)ᵀ = (Rᵀ * V * R)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv]
    simp [Matrix.transpose_mul, hV_symm, Matrix.mul_assoc]
  set P_emd : Matrix (Fin k) (Fin k) ℝ := 1 - V * R * (Rᵀ * V * R)⁻¹ * Rᵀ
  have hP_eq : mdProj V⁻¹ R = P_emd := by simp [mdProj, P_emd, hV_inv_inv]
  have hPV : P_emd * V = emdAsympVar V R := by
    dsimp [P_emd, emdAsympVar]
    rw [Matrix.sub_mul, Matrix.one_mul]
  have hPVR : (P_emd * V) * R = 0 := by
    rw [hPV]
    dsimp [emdAsympVar]
    rw [Matrix.sub_mul]
    have hassoc : V * R * (Rᵀ * V * R)⁻¹ * Rᵀ * V * R =
        V * R * ((Rᵀ * V * R)⁻¹ * (Rᵀ * V * R)) := by simp only [Matrix.mul_assoc]
    rw [hassoc, Matrix.nonsing_inv_mul _ hHV_unit, Matrix.mul_one, sub_self]
  have hP_tr : P_emdᵀ = 1 - R * ((Rᵀ * V * R)⁻¹ * Rᵀ * V) := by
    simp only [P_emd, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_transpose, hV_symm, hHV_inv_symm]
    simp only [Matrix.mul_assoc]
  have hPVP : P_emd * V * P_emdᵀ = emdAsympVar V R := by
    rw [hP_tr, Matrix.mul_sub, Matrix.mul_one]
    have hassoc : P_emd * V * (R * ((Rᵀ * V * R)⁻¹ * Rᵀ * V)) =
        ((P_emd * V) * R) * ((Rᵀ * V * R)⁻¹ * Rᵀ * V) := by simp only [Matrix.mul_assoc]
    rw [hassoc, hPVR, Matrix.zero_mul, sub_zero, hPV]
  have hp1 : mdAsympVar V V⁻¹ R = emdAsympVar V R := by
    dsimp [mdAsympVar]
    rw [hP_eq, hPVP]
  have hp2 : emdAsympVar V R ≤ V := by
    rw [Matrix.le_iff]
    have hdiff : V - emdAsympVar V R = (V * R) * (Rᵀ * V * R)⁻¹ * (V * R)ᵀ := by
      dsimp [emdAsympVar]
      simp [Matrix.transpose_mul, hV_symm, Matrix.mul_assoc]
    rw [hdiff, ← conjTranspose_eq_transpose_of_trivial]
    exact hHV_pd.inv.posSemidef.mul_mul_conjTranspose_same (V * R)
  refine ⟨hp1, hp2, fun W _hW => ?_⟩
  rw [Matrix.le_iff]
  set Δ : Matrix (Fin k) (Fin k) ℝ := mdProj W R - P_emd
  have hΔ_factor : Δ = (V * R * (Rᵀ * V * R)⁻¹ - W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹) * Rᵀ := by
    dsimp [Δ, mdProj, P_emd]
    rw [Matrix.sub_mul]
    abel
  have hΔ_tr : Δᵀ = R * (V * R * (Rᵀ * V * R)⁻¹ - W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹)ᵀ := by
    rw [hΔ_factor, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hcross1 : P_emd * V * Δᵀ = 0 := by
    rw [hΔ_tr, ← Matrix.mul_assoc (P_emd * V) R, hPVR, Matrix.zero_mul]
  have hPV_symm : (P_emd * V)ᵀ = P_emd * V := by
    rw [hPV]
    dsimp [emdAsympVar]
    simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
      hV_symm, hHV_inv_symm]
    simp only [Matrix.mul_assoc]
  have hcross2 : Δ * V * P_emdᵀ = 0 := by
    have ht : (P_emd * V * Δᵀ)ᵀ = Δ * V * P_emdᵀ := by
      calc (P_emd * V * Δᵀ)ᵀ = Δ * (P_emd * V)ᵀ := by
            rw [Matrix.transpose_mul, Matrix.transpose_transpose]
        _ = Δ * (V * P_emdᵀ) := by rw [Matrix.transpose_mul, hV_symm]
        _ = Δ * V * P_emdᵀ := (Matrix.mul_assoc Δ V P_emdᵀ).symm
    rw [← ht, hcross1, Matrix.transpose_zero]
  have hexpand : mdAsympVar V W R = emdAsympVar V R + Δ * V * Δᵀ := by
    have hsplit : mdProj W R = P_emd + Δ := by simp [Δ]
    dsimp [mdAsympVar]
    rw [hsplit, Matrix.transpose_add]
    calc (P_emd + Δ) * V * (P_emdᵀ + Δᵀ)
        = P_emd * V * P_emdᵀ + P_emd * V * Δᵀ + Δ * V * P_emdᵀ + Δ * V * Δᵀ := by
          noncomm_ring
      _ = emdAsympVar V R + Δ * V * Δᵀ := by rw [hPVP, hcross1, hcross2, add_zero, add_zero]
  rw [hexpand, add_sub_cancel_left, ← conjTranspose_eq_transpose_of_trivial]
  exact hV.posSemidef.mul_mul_conjTranspose_same Δ

/-- ECON Theorem 8.9.
Efficient Minimum Distance Estimator: under `Assumption7_2 P Y X`, `Assumption8_1 R β c`,
`(scoreCov P (Y 0) (X 0)).PosDef`, and entrywise consistent `Vhat →p V_β`:
(a) both `√n (β̃_emd - β)` (`emdBeta Vhat`) and `√n (β̃_md(Vhat⁻¹) - β)` converge in distribution
    to `N(0, V_{β,emd})` with `V_{β,emd} = emdAsympVar V_β R` (8.26),
(b) `V_{β,emd} ≤ V_β` in the Loewner order (8.27), and
(c) `∀ W, W.PosDef → V_{β,emd} ≤ V_β(W)` in the Loewner order (8.28). -/
theorem theorem_8_9 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k q : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {R : Matrix (Fin k) (Fin q) ℝ} {c : Fin q → ℝ}
    {Vhat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ}
    (h7 : Ch07.Assumption7_2 P Y X)
    (h81 : Assumption8_1 R (Ch07.projCoef P (Y 0) (X 0)).ofLp c)
    (hΩ : (Ch07.scoreCov P (Y 0) (X 0)).PosDef)
    (hVhat_aem : ∀ n, AEMeasurable (Vhat n) P)
    (hVhat_inm : ∀ i j : Fin k,
      TendstoInMeasure P (fun n ω => Vhat n ω i j) atTop
        (fun _ => Ch07.asympVarBeta P (Y 0) (X 0) i j)) :
    let β := Ch07.projCoef P (Y 0) (X 0)
    let V := Ch07.asympVarBeta P (Y 0) (X 0)
    (∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
      {Z : Ω' → EuclideanSpace ℝ (Fin k)},
      HasLaw Z (multivariateGaussian 0 (emdAsympVar V R)) P' →
      TendstoInDistribution
        (fun (n : ℕ) ω =>
          Real.sqrt (n : ℝ) •
            (WithLp.toLp 2 (mdBeta (Vhat n ω)⁻¹ R c (Ch07.olsEstimator Y X n ω).ofLp) - β))
        atTop Z (fun _ => P) P' ∧
      TendstoInDistribution
        (fun (n : ℕ) ω =>
          Real.sqrt (n : ℝ) •
            (WithLp.toLp 2 (emdBeta (Vhat n ω) R c (Ch07.olsEstimator Y X n ω).ofLp) - β))
        atTop Z (fun _ => P) P') ∧
      emdAsympVar V R ≤ V ∧
      (∀ W : Matrix (Fin k) (Fin k) ℝ, W.PosDef → emdAsympVar V R ≤ mdAsympVar V W R) := by
  dsimp only
  set β := Ch07.projCoef P (Y 0) (X 0)
  set V := Ch07.asympVarBeta P (Y 0) (X 0)
  have hV_pd : V.PosDef := asympVarBeta_posDef_of_scoreCov h7.posDef_Q hΩ
  obtain ⟨hopt_eq, hopt_le_V, hopt_le_W⟩ := emdAsympVar_optimality hV_pd h81.injective_R
  refine ⟨?_, hopt_le_V, hopt_le_W⟩
  intro Ω' _ P' _ Z hZ
  let P_lim : Measure (EuclideanSpace ℝ (Fin k)) := multivariateGaussian 0 V
  have hξ_law : HasLaw (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) P_lim P_lim :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hols_clt := Ch07.theorem_7_3 h7 hξ_law
  have hVhat_mat : TendstoInMeasure P Vhat atTop (fun _ => V) :=
    Ch07.tendstoInMeasure_matrix_iff_entry.mpr hVhat_inm
  have hVinv_inm : TendstoInMeasure P (fun n ω => (Vhat n ω)⁻¹) atTop (fun _ => V⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (Ch07.continuousAt_inv_of_posDef hV_pd) hVhat_mat
  let P_emd : Matrix (Fin k) (Fin k) ℝ := 1 - V * R * (Rᵀ * V * R)⁻¹ * Rᵀ
  have hP_eq : mdProj V⁻¹ R = P_emd := by
    have hV_unit : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV_pd.isUnit
    have hWinv_unit : IsUnit (V⁻¹).det := (Matrix.isUnit_iff_isUnit_det V⁻¹).mp hV_pd.inv.isUnit
    have hV_inv_inv : (V⁻¹)⁻¹ = V := by
      calc (V⁻¹)⁻¹ = (V * V⁻¹) * (V⁻¹)⁻¹ := by rw [Matrix.mul_nonsing_inv V hV_unit, Matrix.one_mul]
        _ = V * (V⁻¹ * (V⁻¹)⁻¹) := Matrix.mul_assoc _ _ _
        _ = V := by rw [Matrix.mul_nonsing_inv V⁻¹ hWinv_unit, Matrix.mul_one]
    simp [mdProj, P_emd, hV_inv_inv]
  let L₀ : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    ProbabilityTheory.matrixToEuclideanCLMRect (mdProj V⁻¹ R)
  have hL₀_law : HasLaw L₀ (multivariateGaussian 0 (emdAsympVar V R)) P_lim := by
    refine ⟨L₀.continuous.measurable.aemeasurable, ?_⟩
    dsimp [P_lim]
    rw [multivariateGaussian_map_clm L₀ 0 hV_pd.posSemidef, map_zero,
      clmToMatrix_matrixToEuclideanCLMRect, ← mdAsympVar, hopt_eq]
  -- Part (a1): mdBeta Vhat⁻¹
  have hp_inv : TendstoInDistribution
      (fun (n : ℕ) ω =>
        Real.sqrt (n : ℝ) •
          (WithLp.toLp 2 (mdBeta (Vhat n ω)⁻¹ R c (Ch07.olsEstimator Y X n ω).ofLp) - β))
      atTop Z (fun _ => P) P' := by
    have hP1_inm : TendstoInMeasure P (fun n ω => mdProj (Vhat n ω)⁻¹ R)
        atTop (fun _ => mdProj V⁻¹ R) :=
      tendstoInMeasure_comp_continuousAt_const (h := fun M => mdProj M R)
        (continuousAt_mdProj hV_pd.inv h81.injective_R) hVinv_inm
    have hC1_inm := tendstoInMeasure_matrixToEuclideanCLMRect hP1_inm
    have hC1_aem : ∀ n,
        AEMeasurable (fun ω =>
          ProbabilityTheory.matrixToEuclideanCLMRect (mdProj (Vhat n ω)⁻¹ R)) P :=
      fun n => aemeasurable_matrixToEuclideanCLMRect (fun a b =>
        aemeasurable_mdProj_entry (aemeasurable_matrix_inv_of_aemeasurable (hVhat_aem n)) R a b)
    have hslut := slutsky_clm_apply hols_clt hC1_inm hC1_aem
    have hident : (fun (n : ℕ) ω =>
        ProbabilityTheory.matrixToEuclideanCLMRect (mdProj (Vhat n ω)⁻¹ R)
          (Real.sqrt (n : ℝ) • (Ch07.olsEstimator Y X n ω - β))) =
        fun (n : ℕ) ω =>
          Real.sqrt (n : ℝ) •
            (WithLp.toLp 2 (mdBeta (Vhat n ω)⁻¹ R c (Ch07.olsEstimator Y X n ω).ofLp) - β) := by
      ext n ω a
      rw [map_smul]
      have hex := congrFun (mdBeta_sub_eq_mdProj_mulVec (Vhat n ω)⁻¹ R
        h81.valid (Ch07.olsEstimator Y X n ω).ofLp) a
      simp only [PiLp.smul_apply, PiLp.sub_apply, WithLp.ofLp_sub,
        ProbabilityTheory.ofLp_matrixToEuclideanCLMRect]
      rw [← hex]
      rfl
    rw [hident] at hslut
    exact tendstoInDistribution_retarget_gaussian hslut hL₀_law hZ
  -- Part (a2): emdBeta Vhat (8.25)
  have hp_emd : TendstoInDistribution
      (fun (n : ℕ) ω =>
        Real.sqrt (n : ℝ) •
          (WithLp.toLp 2 (emdBeta (Vhat n ω) R c (Ch07.olsEstimator Y X n ω).ofLp) - β))
      atTop Z (fun _ => P) P' := by
    let emdProj : Matrix (Fin k) (Fin k) ℝ → Matrix (Fin k) (Fin k) ℝ :=
      fun M => 1 - M * R * (Rᵀ * M * R)⁻¹ * Rᵀ
    have hemd_cont : ContinuousAt emdProj V := by
      have hHV_pd : (Rᵀ * V * R).PosDef := posDef_quad_sandwich hV_pd h81.injective_R
      have hH_cont : ContinuousAt (fun M : Matrix (Fin k) (Fin k) ℝ => Rᵀ * M * R) V :=
        continuousAt_matrix_mul (continuousAt_matrix_mul continuousAt_const continuousAt_id)
          continuousAt_const
      have hHinv_cont : ContinuousAt (fun M : Matrix (Fin k) (Fin k) ℝ => (Rᵀ * M * R)⁻¹) V :=
        ContinuousAt.comp (g := Inv.inv) (Ch07.continuousAt_inv_of_posDef hHV_pd) hH_cont
      exact continuousAt_const.sub (continuousAt_matrix_mul
        (continuousAt_matrix_mul (continuousAt_matrix_mul continuousAt_id continuousAt_const)
          hHinv_cont) continuousAt_const)
    have hP2_inm : TendstoInMeasure P (fun n ω => emdProj (Vhat n ω))
        atTop (fun _ => mdProj V⁻¹ R) := by
      rw [hP_eq]
      exact tendstoInMeasure_comp_continuousAt_const (h := emdProj) hemd_cont hVhat_mat
    have hC2_inm := tendstoInMeasure_matrixToEuclideanCLMRect hP2_inm
    have hC2_aem : ∀ n,
        AEMeasurable (fun ω =>
          ProbabilityTheory.matrixToEuclideanCLMRect (emdProj (Vhat n ω))) P := by
      intro n
      have hR_const : AEMeasurable (fun _ : Ω => R) P := aemeasurable_const
      have hRt_const : AEMeasurable (fun _ : Ω => Rᵀ) P := aemeasurable_const
      have hH : AEMeasurable (fun ω => Rᵀ * Vhat n ω * R) P :=
        aemeasurable_matrix_mul (aemeasurable_matrix_mul hRt_const (hVhat_aem n)) hR_const
      have hHinv := aemeasurable_matrix_inv_of_aemeasurable hH
      have hK : AEMeasurable (fun ω => Vhat n ω * R * (Rᵀ * Vhat n ω * R)⁻¹ * Rᵀ) P :=
        aemeasurable_matrix_mul
          (aemeasurable_matrix_mul (aemeasurable_matrix_mul (hVhat_aem n) hR_const) hHinv)
          hRt_const
      exact aemeasurable_matrixToEuclideanCLMRect fun a b =>
        aemeasurable_const.sub (aemeasurable_matrix_entry hK a b)
    have hslut := slutsky_clm_apply hols_clt hC2_inm hC2_aem
    have hident : (fun (n : ℕ) ω =>
        ProbabilityTheory.matrixToEuclideanCLMRect (emdProj (Vhat n ω))
          (Real.sqrt (n : ℝ) • (Ch07.olsEstimator Y X n ω - β))) =
        fun (n : ℕ) ω =>
          Real.sqrt (n : ℝ) •
            (WithLp.toLp 2 (emdBeta (Vhat n ω) R c (Ch07.olsEstimator Y X n ω).ofLp) - β) := by
      ext n ω a
      rw [map_smul]
      have hex : emdBeta (Vhat n ω) R c (Ch07.olsEstimator Y X n ω).ofLp - β.ofLp =
          emdProj (Vhat n ω) *ᵥ (Ch07.olsEstimator Y X n ω - β).ofLp := by
        change emdBeta (Vhat n ω) R c (Ch07.olsEstimator Y X n ω).ofLp - β.ofLp =
          emdProj (Vhat n ω) *ᵥ ((Ch07.olsEstimator Y X n ω).ofLp - β.ofLp)
        dsimp only [emdBeta, emdProj]
        rw [← h81.valid, ← Matrix.mulVec_sub, Matrix.sub_mulVec, Matrix.one_mulVec,
          Matrix.mulVec_mulVec]
        ext b
        simp only [Pi.sub_apply]
        ring
      have hexa := congrFun hex a
      simp only [PiLp.smul_apply, ProbabilityTheory.ofLp_matrixToEuclideanCLMRect]
      rw [← hexa]
      rfl
    rw [hident] at hslut
    exact tendstoInDistribution_retarget_gaussian hslut hL₀_law hZ
  exact ⟨hp_inv, hp_emd⟩

/-! ### Section 8.9 Exclusion Restriction Revisited -/

private lemma excl_block_identities {k₁ k₂ : ℕ}
    {Q₁₁ : Matrix (Fin k₁) (Fin k₁) ℝ} {Q₁₂ : Matrix (Fin k₁) (Fin k₂) ℝ}
    {Q₂₁ : Matrix (Fin k₂) (Fin k₁) ℝ} {Q₂₂ : Matrix (Fin k₂) (Fin k₂) ℝ}
    (hQ : (Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂).PosDef)
    (Ω₁₁ : Matrix (Fin k₁) (Fin k₁) ℝ) (Ω₁₂ : Matrix (Fin k₁) (Fin k₂) ℝ)
    (Ω₂₁ : Matrix (Fin k₂) (Fin k₁) ℝ) (Ω₂₂ : Matrix (Fin k₂) (Fin k₂) ℝ)
    (Vhat : Matrix (Fin k₁ ⊕ Fin k₂) (Fin k₁ ⊕ Fin k₂) ℝ)
    (bhat : Fin k₁ ⊕ Fin k₂ → ℝ) :
    let Q := Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂
    let Ω_mat := Matrix.fromBlocks Ω₁₁ Ω₁₂ Ω₂₁ Ω₂₂
    let V := Q⁻¹ * Ω_mat * Q⁻¹
    let R := exclSelector k₁ k₂
    ((mdProj Q R).toBlocks₁₁ = 1 ∧ (mdProj Q R).toBlocks₁₂ = Q₁₁⁻¹ * Q₁₂) ∧
      (mdAsympVar V Q R).toBlocks₁₁ = Q₁₁⁻¹ * Ω₁₁ * Q₁₁⁻¹ ∧
      ((emdBeta Vhat R 0 bhat) ∘ Sum.inl =
          (bhat ∘ Sum.inl) - (Vhat.toBlocks₁₂ * (Vhat.toBlocks₂₂)⁻¹) *ᵥ (bhat ∘ Sum.inr) ∧
        (IsUnit Vhat.toBlocks₂₂ → (emdBeta Vhat R 0 bhat) ∘ Sum.inr = 0)) ∧
      (IsUnit V.toBlocks₂₂ →
        (emdAsympVar V R).toBlocks₁₁ =
          V.toBlocks₁₁ - V.toBlocks₁₂ * (V.toBlocks₂₂)⁻¹ * V.toBlocks₂₁) := by
  dsimp only
  set Q := Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂
  set Ω_mat := Matrix.fromBlocks Ω₁₁ Ω₁₂ Ω₂₁ Ω₂₂
  set V := Q⁻¹ * Ω_mat * Q⁻¹
  set R := exclSelector k₁ k₂
  have hQ_symm : Qᵀ = Q := by
    simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hQ.isHermitian
  have hQ11_symm : Q₁₁ᵀ = Q₁₁ := by
    ext a b
    simpa [Q] using congrArg (fun M => M (Sum.inl a) (Sum.inl b)) hQ_symm
  have hQ11_inv_symm : (Q₁₁⁻¹)ᵀ = Q₁₁⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hQ11_symm]
  have hmul_R : ∀ M : Matrix (Fin k₁ ⊕ Fin k₂) (Fin k₁ ⊕ Fin k₂) ℝ,
      M * R = Matrix.of fun x j =>
        match x with
        | Sum.inl i => M.toBlocks₁₂ i j
        | Sum.inr i => M.toBlocks₂₂ i j := by
    intro M
    ext x j
    cases x <;> simp [R, exclSelector, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.toBlocks₁₂, Matrix.toBlocks₂₂]
  have hRt_mul_R : ∀ M : Matrix (Fin k₁ ⊕ Fin k₂) (Fin k₁ ⊕ Fin k₂) ℝ,
      Rᵀ * M * R = M.toBlocks₂₂ := by
    intro M
    rw [Matrix.mul_assoc, hmul_R M]
    ext i j
    simp [R, exclSelector, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.toBlocks₂₂]
  -- Partitioned inverse of Q via AppA.result_A_6_partitioned_matrix_inverse
  obtain ⟨hu11, hu22, huS1, huS2⟩ :=
    (AppA.result_A_6_partitioned_matrix_inverse Q₁₁ Q₁₂ Q₂₁ Q₂₂).2 hQ
  have hinv_full :=
    ((AppA.result_A_6_partitioned_matrix_inverse Q₁₁ Q₁₂ Q₂₁ Q₂₂).1 hu11 hu22 huS1 huS2).2
  have halt :=
    (AppA.result_A_6_alternative_partitioned_inverse_expressions Q₁₁ Q₁₂ Q₂₁ Q₂₂).1 hu11 huS2
  set S₂ := Q₂₂ - Q₂₁ * Q₁₁⁻¹ * Q₁₂
  have hS₂_unit : IsUnit S₂.det := (Matrix.isUnit_iff_isUnit_det S₂).mp huS2
  have hQinv_12 : (Q⁻¹).toBlocks₁₂ = -(Q₁₁⁻¹ * Q₁₂ * S₂⁻¹) := by
    rw [halt]; rfl
  have hQinv_22 : (Q⁻¹).toBlocks₂₂ = S₂⁻¹ := by
    rw [halt]; rfl
  have hS₂_inv_inv : (S₂⁻¹)⁻¹ = S₂ := by
    have hSinv_u : IsUnit (S₂⁻¹).det :=
      (Matrix.isUnit_iff_isUnit_det S₂⁻¹).mp (Matrix.isUnit_nonsing_inv_iff.mpr huS2)
    calc (S₂⁻¹)⁻¹ = (S₂ * S₂⁻¹) * (S₂⁻¹)⁻¹ := by
          rw [Matrix.mul_nonsing_inv S₂ hS₂_unit, Matrix.one_mul]
      _ = S₂ * (S₂⁻¹ * (S₂⁻¹)⁻¹) := Matrix.mul_assoc _ _ _
      _ = S₂ := by rw [Matrix.mul_nonsing_inv S₂⁻¹ hSinv_u, Matrix.mul_one]
  -- (1) Top block row of mdProj Q R is [I_{k₁}, Q₁₁⁻¹ * Q₁₂]
  have htop_11 : (mdProj Q R).toBlocks₁₁ = 1 := by
    ext i₁ i₂
    simp only [mdProj, Matrix.toBlocks₁₁, Matrix.of_apply, Matrix.sub_apply, hRt_mul_R Q⁻¹,
      hQinv_22, hS₂_inv_inv]
    have hmul0 : (Q⁻¹ * R * S₂ * Rᵀ) (Sum.inl i₁) (Sum.inl i₂) = 0 := by
      simp [R, exclSelector, Matrix.mul_apply, Fintype.sum_sum_type]
    rw [hmul0, sub_zero]
    simp [Matrix.one_apply]
  have htop_12 : (mdProj Q R).toBlocks₁₂ = Q₁₁⁻¹ * Q₁₂ := by
    have hprod : (Q⁻¹).toBlocks₁₂ * S₂ = -(Q₁₁⁻¹ * Q₁₂) := by
      rw [hQinv_12, Matrix.neg_mul, Matrix.mul_assoc (Q₁₁⁻¹ * Q₁₂) S₂⁻¹ S₂,
        Matrix.nonsing_inv_mul S₂ hS₂_unit, Matrix.mul_one]
    ext i j
    simp only [mdProj, Matrix.toBlocks₁₂, Matrix.of_apply, Matrix.sub_apply, hRt_mul_R Q⁻¹,
      hQinv_22, hS₂_inv_inv]
    have h1 : (1 : Matrix (Fin k₁ ⊕ Fin k₂) (Fin k₁ ⊕ Fin k₂) ℝ) (Sum.inl i) (Sum.inr j) = 0 := by
      simp
    have h2 : (Q⁻¹ * R * S₂ * Rᵀ) (Sum.inl i) (Sum.inr j) = ((Q⁻¹).toBlocks₁₂ * S₂) i j := by
      rw [hmul_R Q⁻¹]
      simp [R, exclSelector, Matrix.mul_apply]
    rw [h1, h2, hprod, Matrix.neg_apply, zero_sub, neg_neg]
  -- (2) (mdAsympVar V Q R).toBlocks₁₁ = Q₁₁⁻¹ * Ω₁₁ * Q₁₁⁻¹ (8.29)
  have hcls_11 : (mdAsympVar V Q R).toBlocks₁₁ = Q₁₁⁻¹ * Ω₁₁ * Q₁₁⁻¹ := by
    -- Top row of mdProj Q R * Q⁻¹ equals [Q₁₁⁻¹, 0]
    have hrow_Qinv_11 : (mdProj Q R * Q⁻¹).toBlocks₁₁ = Q₁₁⁻¹ := by
      have hblk : (mdProj Q R * Q⁻¹).toBlocks₁₁ =
          (mdProj Q R).toBlocks₁₁ * (Q⁻¹).toBlocks₁₁ +
            (mdProj Q R).toBlocks₁₂ * (Q⁻¹).toBlocks₂₁ := by
        ext a b
        simp [Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.mul_apply,
          Fintype.sum_sum_type]
      rw [hblk, htop_11, htop_12, Matrix.one_mul]
      have h11_formula : (Q⁻¹).toBlocks₁₁ = Q₁₁⁻¹ + Q₁₁⁻¹ * Q₁₂ * S₂⁻¹ * Q₂₁ * Q₁₁⁻¹ := by
        rw [halt]; rfl
      have h21_formula : (Q⁻¹).toBlocks₂₁ = -(S₂⁻¹ * Q₂₁ * Q₁₁⁻¹) := by
        rw [halt]; rfl
      rw [h11_formula, h21_formula, Matrix.mul_neg]
      have hassoc : (Q₁₁⁻¹ * Q₁₂) * (S₂⁻¹ * Q₂₁ * Q₁₁⁻¹) =
          Q₁₁⁻¹ * Q₁₂ * S₂⁻¹ * Q₂₁ * Q₁₁⁻¹ := by simp only [Matrix.mul_assoc]
      rw [hassoc, add_neg_cancel_right]
    have hrow_Qinv_12 : (mdProj Q R * Q⁻¹).toBlocks₁₂ = 0 := by
      have hblk : (mdProj Q R * Q⁻¹).toBlocks₁₂ =
          (mdProj Q R).toBlocks₁₁ * (Q⁻¹).toBlocks₁₂ +
            (mdProj Q R).toBlocks₁₂ * (Q⁻¹).toBlocks₂₂ := by
        ext a b
        simp [Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₂, Matrix.mul_apply,
          Fintype.sum_sum_type]
      rw [hblk, htop_11, htop_12, Matrix.one_mul, hQinv_12, hQinv_22, neg_add_cancel]
    have hQinv_symm : (Q⁻¹)ᵀ = Q⁻¹ := by rw [Matrix.transpose_nonsing_inv, hQ_symm]
    let A : Matrix (Fin k₁ ⊕ Fin k₂) (Fin k₁ ⊕ Fin k₂) ℝ := mdProj Q R * Q⁻¹
    have hvar_fact : mdAsympVar V Q R = A * Ω_mat * Aᵀ := by
      dsimp [mdAsympVar, V, A]
      have htr : (Q⁻¹ * (mdProj Q R)ᵀ) = Aᵀ := by
        simp [A, Matrix.transpose_mul, hQinv_symm]
      calc mdProj Q R * (Q⁻¹ * Ω_mat * Q⁻¹) * (mdProj Q R)ᵀ
          = (mdProj Q R * Q⁻¹) * Ω_mat * (Q⁻¹ * (mdProj Q R)ᵀ) := by simp only [Matrix.mul_assoc]
        _ = A * Ω_mat * Aᵀ := by rw [htr]
    rw [hvar_fact]
    ext a b
    have hA11 : ∀ r s, A (Sum.inl r) (Sum.inl s) = Q₁₁⁻¹ r s :=
      fun r s => congrArg (fun M => M r s) hrow_Qinv_11
    have hA12 : ∀ r s, A (Sum.inl r) (Sum.inr s) = 0 :=
      fun r s => congrArg (fun M => M r s) hrow_Qinv_12
    simp only [Matrix.toBlocks₁₁, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fintype.sum_sum_type, hA11, hA12, Ω_mat, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, zero_mul, mul_zero, add_zero, Finset.sum_const_zero]
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ => ?_
    have hsym := congrArg (fun M => M c₁ b) hQ11_inv_symm
    simp only [Matrix.transpose_apply] at hsym
    congr 1
  -- (3) Algebraic EMD block formula (8.30)
  have hRt_b : Rᵀ *ᵥ bhat - 0 = bhat ∘ Sum.inr := by
    ext j
    simp [R, exclSelector, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hemd_inl : (emdBeta Vhat R 0 bhat) ∘ Sum.inl =
      (bhat ∘ Sum.inl) - (Vhat.toBlocks₁₂ * (Vhat.toBlocks₂₂)⁻¹) *ᵥ (bhat ∘ Sum.inr) := by
    ext i
    simp only [Function.comp_apply, emdBeta, hRt_b, hRt_mul_R Vhat, Pi.sub_apply, Matrix.mulVec,
      dotProduct]
    congr 1
    rw [hmul_R Vhat]
    simp [Matrix.mul_apply]
  have hemd_inr : IsUnit Vhat.toBlocks₂₂ → (emdBeta Vhat R 0 bhat) ∘ Sum.inr = 0 := by
    intro hu
    have hdet : IsUnit (Vhat.toBlocks₂₂).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
    ext j
    simp only [Function.comp_apply, emdBeta, hRt_b, hRt_mul_R Vhat, Pi.sub_apply, Pi.zero_apply]
    have hrow : ((Vhat * R * (Vhat.toBlocks₂₂)⁻¹) *ᵥ (bhat ∘ Sum.inr)) (Sum.inr j) =
        ((Vhat.toBlocks₂₂ * (Vhat.toBlocks₂₂)⁻¹) *ᵥ (bhat ∘ Sum.inr)) j := by
      rw [hmul_R Vhat]
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
    rw [hrow, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    exact sub_self _
  -- (4) Schur complement EMD variance block (8.31)
  have hemd_var_11 : IsUnit V.toBlocks₂₂ →
      (emdAsympVar V R).toBlocks₁₁ =
        V.toBlocks₁₁ - V.toBlocks₁₂ * (V.toBlocks₂₂)⁻¹ * V.toBlocks₂₁ := by
    intro _hu
    ext i₁ i₂
    simp only [emdAsympVar, hRt_mul_R V, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁,
      Matrix.of_apply, Matrix.sub_apply]
    congr 1
    rw [hmul_R V]
    simp only [R, exclSelector, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Fintype.sum_sum_type, zero_mul, mul_zero, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rfl
  exact ⟨⟨htop_11, htop_12⟩, hcls_11, ⟨hemd_inl, hemd_inr⟩, hemd_var_11⟩

/-- ECON Result (8.9 exclusion restriction variances).
For the partitioned linear model `Y = X₁' β₁ + X₂' β₂ + e` with exclusion restriction `β₂ = 0`:
1. Block matrix identities on `Fin k₁ ⊕ Fin k₂`:
   (a) the top block row of `mdProj Q R = I - Q⁻¹ R (Rᵀ Q⁻¹ R)⁻¹ Rᵀ` is `[I_{k₁}, Q₁₁⁻¹ Q₁₂]`,
   (b) `(mdAsympVar V Q R).toBlocks₁₁ = Q₁₁⁻¹ Ω₁₁ Q₁₁⁻¹` (8.29),
   (c) `(emdBeta Vhat R 0 bhat)₁ = bhat₁ - Vhat₁₂ Vhat₂₂⁻¹ bhat₂` and `(emdBeta Vhat R 0 bhat)₂ = 0`
     when `IsUnit Vhat₂₂` (8.30), and
   (d) `(emdAsympVar V R).toBlocks₁₁ = V₁₁ - V₁₂ V₂₂⁻¹ V₂₁` when `IsUnit V₂₂` (8.31).
2. Asymptotic normal limits under `Assumption7_2 P Y X` on `Fin (k₁ + k₂)` with `β₂ = 0`:
   (a) for (8.29), the short OLS / CLS `β̃₁` satisfies `√n (β̃₁ - β₁) →d N(0, Q₁₁⁻¹ Ω₁₁ Q₁₁⁻¹)`, and
   (b) for (8.31), adding `(scoreCov P (Y 0) (X 0)).PosDef` and entrywise `Vhat →p V_β`, the retained
     EMD estimator `β̄₁ = β̂₁ - V̂₁₂ V̂₂₂⁻¹ β̂₂` satisfies
     `√n (β̄₁ - β₁) →d N(0, V₁₁ - V₁₂ V₂₂⁻¹ V₂₁)`. -/
theorem result_8_9_exclusion_restriction_variances {k₁ k₂ : ℕ} :
    (∀ {Q₁₁ : Matrix (Fin k₁) (Fin k₁) ℝ} {Q₁₂ : Matrix (Fin k₁) (Fin k₂) ℝ}
       {Q₂₁ : Matrix (Fin k₂) (Fin k₁) ℝ} {Q₂₂ : Matrix (Fin k₂) (Fin k₂) ℝ},
      (Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂).PosDef →
      ∀ (Ω₁₁ : Matrix (Fin k₁) (Fin k₁) ℝ) (Ω₁₂ : Matrix (Fin k₁) (Fin k₂) ℝ)
        (Ω₂₁ : Matrix (Fin k₂) (Fin k₁) ℝ) (Ω₂₂ : Matrix (Fin k₂) (Fin k₂) ℝ)
        (Vhat : Matrix (Fin k₁ ⊕ Fin k₂) (Fin k₁ ⊕ Fin k₂) ℝ)
        (bhat : Fin k₁ ⊕ Fin k₂ → ℝ),
        let Q := Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂
        let Ω_mat := Matrix.fromBlocks Ω₁₁ Ω₁₂ Ω₂₁ Ω₂₂
        let V := Q⁻¹ * Ω_mat * Q⁻¹
        let R := exclSelector k₁ k₂
        ((mdProj Q R).toBlocks₁₁ = 1 ∧ (mdProj Q R).toBlocks₁₂ = Q₁₁⁻¹ * Q₁₂) ∧
          (mdAsympVar V Q R).toBlocks₁₁ = Q₁₁⁻¹ * Ω₁₁ * Q₁₁⁻¹ ∧
          ((emdBeta Vhat R 0 bhat) ∘ Sum.inl =
              (bhat ∘ Sum.inl) - (Vhat.toBlocks₁₂ * (Vhat.toBlocks₂₂)⁻¹) *ᵥ (bhat ∘ Sum.inr) ∧
            (IsUnit Vhat.toBlocks₂₂ → (emdBeta Vhat R 0 bhat) ∘ Sum.inr = 0)) ∧
          (IsUnit V.toBlocks₂₂ →
            (emdAsympVar V R).toBlocks₁₁ =
              V.toBlocks₁₁ - V.toBlocks₁₂ * (V.toBlocks₂₂)⁻¹ * V.toBlocks₂₁)) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
       {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin (k₁ + k₂))},
      Ch07.Assumption7_2 P Y X →
      (∀ j : Fin k₂, Ch07.projCoef P (Y 0) (X 0) (Fin.natAdd k₁ j) = 0) →
      let X₁ : ℕ → Ω → EuclideanSpace ℝ (Fin k₁) :=
        fun i ω => WithLp.toLp 2 fun a => X i ω (Fin.castAdd k₂ a)
      let β₁ : EuclideanSpace ℝ (Fin k₁) :=
        WithLp.toLp 2 fun a => Ch07.projCoef P (Y 0) (X 0) (Fin.castAdd k₂ a)
      let Q₁₁ : Matrix (Fin k₁) (Fin k₁) ℝ :=
        (Ch07.popGram P (X 0)).submatrix (Fin.castAdd k₂) (Fin.castAdd k₂)
      let Ω₁₁ : Matrix (Fin k₁) (Fin k₁) ℝ :=
        (Ch07.scoreCov P (Y 0) (X 0)).submatrix (Fin.castAdd k₂) (Fin.castAdd k₂)
      let V := Ch07.asympVarBeta P (Y 0) (X 0)
      let V₁₁ := V.submatrix (Fin.castAdd k₂) (Fin.castAdd k₂)
      let V₁₂ := V.submatrix (Fin.castAdd k₂) (Fin.natAdd k₁)
      let V₂₁ := V.submatrix (Fin.natAdd k₁) (Fin.castAdd k₂)
      let V₂₂ := V.submatrix (Fin.natAdd k₁) (Fin.natAdd k₁)
      (∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
         {Z₁ : Ω' → EuclideanSpace ℝ (Fin k₁)},
        HasLaw Z₁ (multivariateGaussian 0 (Q₁₁⁻¹ * Ω₁₁ * Q₁₁⁻¹)) P' →
        TendstoInDistribution
          (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (Ch07.olsEstimator Y X₁ n ω - β₁))
          atTop Z₁ (fun _ => P) P') ∧
      ((Ch07.scoreCov P (Y 0) (X 0)).PosDef →
        ∀ {Vhat : ℕ → Ω → Matrix (Fin (k₁ + k₂)) (Fin (k₁ + k₂)) ℝ},
          (∀ n, AEMeasurable (Vhat n) P) →
          (∀ a b : Fin (k₁ + k₂),
            TendstoInMeasure P (fun n ω => Vhat n ω a b) atTop (fun _ => V a b)) →
          ∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
             {Z₂ : Ω' → EuclideanSpace ℝ (Fin k₁)},
            HasLaw Z₂ (multivariateGaussian 0 (V₁₁ - V₁₂ * V₂₂⁻¹ * V₂₁)) P' →
            TendstoInDistribution
              (fun (n : ℕ) ω =>
                let bhat := Ch07.olsEstimator Y X n ω
                let bhat₁ : Fin k₁ → ℝ := fun a => bhat (Fin.castAdd k₂ a)
                let bhat₂ : Fin k₂ → ℝ := fun b => bhat (Fin.natAdd k₁ b)
                let Vhat₁₂ := (Vhat n ω).submatrix (Fin.castAdd k₂) (Fin.natAdd k₁)
                let Vhat₂₂ := (Vhat n ω).submatrix (Fin.natAdd k₁) (Fin.natAdd k₁)
                Real.sqrt (n : ℝ) •
                  (WithLp.toLp 2 (bhat₁ - (Vhat₁₂ * Vhat₂₂⁻¹) *ᵥ bhat₂) - β₁))
              atTop Z₂ (fun _ => P) P')) := by
  refine ⟨fun hQ => excl_block_identities hQ, ?_⟩
  intro Ω _ P _ Y X h7 hβ₂
  dsimp only
  set X₁ : ℕ → Ω → EuclideanSpace ℝ (Fin k₁) :=
    fun i ω => WithLp.toLp 2 fun a => X i ω (Fin.castAdd k₂ a)
  set β := Ch07.projCoef P (Y 0) (X 0)
  set β₁ : EuclideanSpace ℝ (Fin k₁) :=
    WithLp.toLp 2 fun a => β (Fin.castAdd k₂ a)
  set Q := Ch07.popGram P (X 0)
  set Q₁₁ : Matrix (Fin k₁) (Fin k₁) ℝ := Q.submatrix (Fin.castAdd k₂) (Fin.castAdd k₂)
  set Ω₁₁ : Matrix (Fin k₁) (Fin k₁) ℝ :=
    (Ch07.scoreCov P (Y 0) (X 0)).submatrix (Fin.castAdd k₂) (Fin.castAdd k₂)
  set V := Ch07.asympVarBeta P (Y 0) (X 0)
  constructor
  · -- (8.29) Direct application of Theorem 7.3 to (Y, X₁) under β₂ = 0
    intro Ω' _ P' _ Z₁ hZ₁
    let proj₁ : EuclideanSpace ℝ (Fin (k₁ + k₂)) →L[ℝ] EuclideanSpace ℝ (Fin k₁) :=
      ProbabilityTheory.matrixToEuclideanCLMRect
        (Matrix.of fun (a : Fin k₁) (c : Fin (k₁ + k₂)) => if Fin.castAdd k₂ a = c then 1 else 0)
    have hproj₁_eq : ∀ v : EuclideanSpace ℝ (Fin (k₁ + k₂)),
        proj₁ v = WithLp.toLp 2 fun a => v (Fin.castAdd k₂ a) := by
      intro v; ext a
      simp [proj₁, ProbabilityTheory.ofLp_matrixToEuclideanCLMRect, Matrix.mulVec, dotProduct]
    have hX₁_eq : ∀ i ω, X₁ i ω = proj₁ (X i ω) := fun i ω => (hproj₁_eq (X i ω)).symm
    let pairMap : ℝ × EuclideanSpace ℝ (Fin (k₁ + k₂)) → ℝ × EuclideanSpace ℝ (Fin k₁) :=
      fun z => (z.1, proj₁ z.2)
    have hpair_meas : Measurable pairMap :=
      measurable_fst.prodMk (proj₁.continuous.measurable.comp measurable_snd)
    have hQ₁₁_eq : Ch07.popGram P (X₁ 0) = Q₁₁ := by
      ext a b; rfl
    have hQ₁₁_pd : Q₁₁.PosDef := h7.posDef_Q.submatrix (Fin.castAdd_injective k₁ k₂)
    have h7_short : Ch07.Assumption7_2 P Y X₁ :=
      { indep := (h7.indep.comp (fun _ => pairMap) (fun _ => hpair_meas)).congr
          (fun i => ae_of_all P fun ω => by simp [pairMap, hX₁_eq])
        ident := fun i => by
          have hi := (h7.ident i).comp hpair_meas
          simpa [Function.comp_def, pairMap, hX₁_eq] using hi
        memLp_Y := h7.memLp_Y
        memLp_X := by
          have hm : MemLp (proj₁ ∘ X 0) 4 P := proj₁.comp_memLp' h7.memLp_X
          have heq : proj₁ ∘ X 0 = X₁ 0 := funext fun ω => (hX₁_eq 0 ω).symm
          rwa [heq] at hm
        posDef_Q := hQ₁₁_eq.symm ▸ hQ₁₁_pd }
    -- Verify projCoef P (Y 0) (X₁ 0) = β₁ under β₂ = 0
    have hinner_eq : ∀ ω, ⟪X 0 ω, β⟫ = ⟪X₁ 0 ω, β₁⟫ := by
      intro ω
      rw [PiLp.inner_apply, PiLp.inner_apply, ← finSumFinEquiv.sum_comp]
      simp [Fintype.sum_sum_type, finSumFinEquiv, hβ₂, X₁, β₁]
    have hcross₁ : (Ch07.popCross P (X₁ 0) (Y 0)).ofLp = Q₁₁ *ᵥ β₁.ofLp := by
      have horth := Ch07.popCross_obsError_eq_zero
        h7.toAssumption7_1.memLp_Y h7.toAssumption7_1.memLp_X h7.posDef_Q
      ext a
      have ha := congrArg (fun v => v (Fin.castAdd k₂ a)) horth
      simp only [Ch07.popCross, Ch07.obsError, WithLp.ofLp_toLp, PiLp.zero_apply] at ha
      have hexp : (fun ω => X 0 ω (Fin.castAdd k₂ a) * (Y 0 ω - ⟪X 0 ω, β⟫)) =
          fun ω => X₁ 0 ω a * Y 0 ω - ∑ b : Fin k₁, β₁ b * (X₁ 0 ω a * X₁ 0 ω b) := by
        ext ω
        rw [hinner_eq ω, PiLp.inner_apply]
        simp [X₁, mul_sub, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
      rw [hexp] at ha
      have hint1 : Integrable (fun ω => X₁ 0 ω a * Y 0 ω) P :=
        ((h7_short.toAssumption7_1.memLp_X.eval_piLp a).integrable_mul
          h7_short.toAssumption7_1.memLp_Y)
      have hint2 : ∀ b : Fin k₁, Integrable (fun ω => β₁ b * (X₁ 0 ω a * X₁ 0 ω b)) P :=
        fun b => ((h7_short.toAssumption7_1.memLp_X.eval_piLp a).integrable_mul
          (h7_short.toAssumption7_1.memLp_X.eval_piLp b)).const_mul _
      rw [integral_sub hint1 (integrable_finsetSum Finset.univ fun b _ => hint2 b),
        integral_finsetSum Finset.univ fun b _ => hint2 b] at ha
      have hsum : (∑ b : Fin k₁, ∫ ω, β₁ b * (X₁ 0 ω a * X₁ 0 ω b) ∂P) = (Q₁₁ *ᵥ β₁.ofLp) a := by
        simp only [Q₁₁, Q, Ch07.popGram, Matrix.submatrix_apply, Matrix.mulVec, dotProduct,
          Matrix.of_apply, X₁]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [integral_const_mul, mul_comm]
      rw [hsum] at ha
      simp only [Ch07.popCross, WithLp.ofLp_toLp]
      linarith
    have hproj_eq : Ch07.projCoef P (Y 0) (X₁ 0) = β₁ := by
      ext a
      simp only [Ch07.projCoef, hQ₁₁_eq, hcross₁, WithLp.ofLp_toLp]
      have hdet : IsUnit Q₁₁.det := (Matrix.isUnit_iff_isUnit_det Q₁₁).mp hQ₁₁_pd.isUnit
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Q₁₁ hdet, Matrix.one_mulVec]
    have hΩ₁₁_eq : Ch07.scoreCov P (Y 0) (X₁ 0) = Ω₁₁ := by
      ext a b
      simp only [Ch07.scoreCov, hproj_eq, Ω₁₁, Matrix.submatrix_apply, Matrix.of_apply]
      refine integral_congr_ae (ae_of_all P fun ω => ?_)
      dsimp only
      change X₁ 0 ω a * X₁ 0 ω b * (Y 0 ω - ⟪X₁ 0 ω, β₁⟫) ^ 2 =
        X 0 ω (Fin.castAdd k₂ a) * X 0 ω (Fin.castAdd k₂ b) * (Y 0 ω - ⟪X 0 ω, β⟫) ^ 2
      rw [hinner_eq ω]
    have hV₁_eq : Ch07.asympVarBeta P (Y 0) (X₁ 0) = Q₁₁⁻¹ * Ω₁₁ * Q₁₁⁻¹ := by
      simp [Ch07.asympVarBeta, hQ₁₁_eq, hΩ₁₁_eq]
    rw [← hproj_eq]
    exact Ch07.theorem_7_3 h7_short (hV₁_eq.symm ▸ hZ₁)
  · -- (8.31) Retained EMD estimator via Theorem 8.9 + block projection
    intro hΩ Vhat hVhat_aem hVhat_inm Ω' _ P' _ Z₂ hZ₂
    let R_fin : Matrix (Fin (k₁ + k₂)) (Fin k₂) ℝ :=
      Matrix.of fun c j => if c = Fin.natAdd k₁ j then 1 else 0
    have hR_inj : Function.Injective R_fin.mulVec := by
      intro u v huv
      ext j
      have hj := congrFun huv (Fin.natAdd k₁ j)
      simpa [R_fin, Matrix.mulVec, dotProduct, Fin.natAdd_inj] using hj
    have hR_valid : R_finᵀ *ᵥ β.ofLp = 0 := by
      ext j
      have hj : (∑ x : Fin (k₁ + k₂), R_fin x j * β x) = β (Fin.natAdd k₁ j) := by
        rw [Finset.sum_eq_single (Fin.natAdd k₁ j)]
        · simp [R_fin]
        · intro x _ hx; simp [R_fin, hx]
        · intro hnc; exact False.elim (hnc (Finset.mem_univ _))
      simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hj] using hβ₂ j
    have h81_fin : Assumption8_1 R_fin β.ofLp 0 := ⟨hR_inj, hR_valid⟩
    set V₁₁ := V.submatrix (Fin.castAdd k₂) (Fin.castAdd k₂)
    set V₁₂ := V.submatrix (Fin.castAdd k₂) (Fin.natAdd k₁)
    set V₂₁ := V.submatrix (Fin.natAdd k₁) (Fin.castAdd k₂)
    set V₂₂ := V.submatrix (Fin.natAdd k₁) (Fin.natAdd k₁)
    let P_emd_law : Measure (EuclideanSpace ℝ (Fin (k₁ + k₂))) :=
      multivariateGaussian 0 (emdAsympVar V R_fin)
    have hid_law : HasLaw (id : EuclideanSpace ℝ (Fin (k₁ + k₂)) → EuclideanSpace ℝ (Fin (k₁ + k₂)))
        P_emd_law P_emd_law := ⟨aemeasurable_id, Measure.map_id⟩
    have hemd_clt := ((theorem_8_9 h7 h81_fin hΩ hVhat_aem hVhat_inm).1 hid_law).2
    let S₁ : Matrix (Fin k₁) (Fin (k₁ + k₂)) ℝ :=
      Matrix.of fun a c => if Fin.castAdd k₂ a = c then 1 else 0
    let L₁ : EuclideanSpace ℝ (Fin (k₁ + k₂)) →L[ℝ] EuclideanSpace ℝ (Fin k₁) :=
      ProbabilityTheory.matrixToEuclideanCLMRect S₁
    have hcomp_clt := hemd_clt.continuous_comp L₁.continuous
    -- Show L₁ applied to √n (emdBeta - β) equals √n (β̄₁ - β₁)
    have hlhs_eq : (fun (n : ℕ) ω =>
        L₁ (Real.sqrt (n : ℝ) •
          (WithLp.toLp 2 (emdBeta (Vhat n ω) R_fin 0 (Ch07.olsEstimator Y X n ω).ofLp) - β))) =
        fun (n : ℕ) ω =>
          let bhat := Ch07.olsEstimator Y X n ω
          let bhat₁ : Fin k₁ → ℝ := fun a => bhat (Fin.castAdd k₂ a)
          let bhat₂ : Fin k₂ → ℝ := fun b => bhat (Fin.natAdd k₁ b)
          let Vhat₁₂ := (Vhat n ω).submatrix (Fin.castAdd k₂) (Fin.natAdd k₁)
          let Vhat₂₂ := (Vhat n ω).submatrix (Fin.natAdd k₁) (Fin.natAdd k₁)
          Real.sqrt (n : ℝ) •
            (WithLp.toLp 2 (bhat₁ - (Vhat₁₂ * Vhat₂₂⁻¹) *ᵥ bhat₂) - β₁) := by
      ext n ω a
      rw [map_smul]
      simp only [PiLp.smul_apply, PiLp.sub_apply]
      congr 1
      have hL₁_val : ∀ u : EuclideanSpace ℝ (Fin (k₁ + k₂)), L₁ u a = u (Fin.castAdd k₂ a) := by
        intro u
        simp [L₁, S₁, ProbabilityTheory.ofLp_matrixToEuclideanCLMRect, Matrix.mulVec, dotProduct]
      rw [hL₁_val]
      simp only [PiLp.sub_apply, β₁]
      congr 1
      set bhat := Ch07.olsEstimator Y X n ω
      set M := Vhat n ω
      have hRt_M_R : R_finᵀ * M * R_fin = M.submatrix (Fin.natAdd k₁) (Fin.natAdd k₁) := by
        ext r s
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply]
        have h1 : ∀ c : Fin (k₁ + k₂),
            (∑ x : Fin (k₁ + k₂), R_fin x r * M x c) = M (Fin.natAdd k₁ r) c := by
          intro c
          rw [Finset.sum_eq_single (Fin.natAdd k₁ r)]
          · simp [R_fin]
          · intro x _ hx; simp [R_fin, hx]
          · intro hnc; exact False.elim (hnc (Finset.mem_univ _))
        simp_rw [h1]
        rw [Finset.sum_eq_single (Fin.natAdd k₁ s)]
        · simp [R_fin]
        · intro x _ hx; simp [R_fin, hx]
        · intro hnc; exact False.elim (hnc (Finset.mem_univ _))
      have hRt_b : R_finᵀ *ᵥ bhat.ofLp - 0 = fun j => bhat (Fin.natAdd k₁ j) := by
        ext j
        simp only [Pi.sub_apply, Pi.zero_apply, sub_zero, Matrix.mulVec, dotProduct,
          Matrix.transpose_apply]
        rw [Finset.sum_eq_single (Fin.natAdd k₁ j)]
        · simp [R_fin]
        · intro x _ hx; simp [R_fin, hx]
        · intro hnc; exact False.elim (hnc (Finset.mem_univ _))
      have hMR_row : ∀ j : Fin k₂,
          (M * R_fin) (Fin.castAdd k₂ a) j = M (Fin.castAdd k₂ a) (Fin.natAdd k₁ j) := by
        intro j
        simp only [Matrix.mul_apply]
        rw [Finset.sum_eq_single (Fin.natAdd k₁ j)]
        · simp [R_fin]
        · intro x _ hx; simp [R_fin, hx]
        · intro hnc; exact False.elim (hnc (Finset.mem_univ _))
      dsimp only [emdBeta]
      rw [hRt_M_R, hRt_b]
      simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.submatrix_apply,
        hMR_row]
    have hcomp_clt' : TendstoInDistribution
        (fun (n : ℕ) ω =>
          let bhat := Ch07.olsEstimator Y X n ω
          let bhat₁ : Fin k₁ → ℝ := fun a => bhat (Fin.castAdd k₂ a)
          let bhat₂ : Fin k₂ → ℝ := fun b => bhat (Fin.natAdd k₁ b)
          let Vhat₁₂ := (Vhat n ω).submatrix (Fin.castAdd k₂) (Fin.natAdd k₁)
          let Vhat₂₂ := (Vhat n ω).submatrix (Fin.natAdd k₁) (Fin.natAdd k₁)
          Real.sqrt (n : ℝ) •
            (WithLp.toLp 2 (bhat₁ - (Vhat₁₂ * Vhat₂₂⁻¹) *ᵥ bhat₂) - β₁))
        atTop (L₁ ∘ id) (fun _ => P) P_emd_law :=
      hcomp_clt.congr (fun n => Eventually.of_forall fun ω => congrFun (congrFun hlhs_eq n) ω)
        (Eventually.of_forall fun _ => rfl)
    -- Identify covariance S₁ * emdAsympVar V R_fin * S₁ᵀ = V₁₁ - V₁₂ V₂₂⁻¹ V₂₁
    have hV_pd : V.PosDef := asympVarBeta_posDef_of_scoreCov h7.posDef_Q hΩ
    have hopt_V := (emdAsympVar_optimality hV_pd hR_inj)
    have hemd_psd : (emdAsympVar V R_fin).PosSemidef := by
      rw [← hopt_V.1]
      exact hV_pd.posSemidef.mul_mul_conjTranspose_same (mdProj V⁻¹ R_fin)
    have hcov_11 : S₁ * emdAsympVar V R_fin * S₁ᵀ = V₁₁ - V₁₂ * V₂₂⁻¹ * V₂₁ := by
      have hRt_V_R : R_finᵀ * V * R_fin = V₂₂ := by
        ext r s
        simp only [Matrix.mul_apply, Matrix.transpose_apply, V₂₂, Matrix.submatrix_apply]
        have h1 : ∀ c : Fin (k₁ + k₂),
            (∑ x : Fin (k₁ + k₂), R_fin x r * V x c) = V (Fin.natAdd k₁ r) c := by
          intro c
          rw [Finset.sum_eq_single (Fin.natAdd k₁ r)]
          · simp [R_fin]
          · intro x _ hx; simp [R_fin, hx]
          · intro hnc; exact False.elim (hnc (Finset.mem_univ _))
        simp_rw [h1]
        rw [Finset.sum_eq_single (Fin.natAdd k₁ s)]
        · simp [R_fin]
        · intro x _ hx; simp [R_fin, hx]
        · intro hnc; exact False.elim (hnc (Finset.mem_univ _))
      ext a₁ a₂
      have hS₁_mul : ∀ C : Matrix (Fin (k₁ + k₂)) (Fin (k₁ + k₂)) ℝ,
          (S₁ * C * S₁ᵀ) a₁ a₂ = C (Fin.castAdd k₂ a₁) (Fin.castAdd k₂ a₂) := by
        intro C
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        rw [Finset.sum_eq_single (Fin.castAdd k₂ a₂)]
        · simp only [S₁, Matrix.of_apply, ↓reduceIte, mul_one]
          rw [Finset.sum_eq_single (Fin.castAdd k₂ a₁)]
          · simp
          · intro x _ hx; simp [hx.symm]
          · intro hnc; exact False.elim (hnc (Finset.mem_univ _))
        · intro x _ hx; simp [S₁, hx.symm]
        · intro hnc; exact False.elim (hnc (Finset.mem_univ _))
      rw [hS₁_mul]
      dsimp only [emdAsympVar]
      rw [hRt_V_R, Matrix.sub_apply]
      congr 1
      have hVR : ∀ j : Fin k₂,
          (V * R_fin) (Fin.castAdd k₂ a₁) j = V₁₂ a₁ j := by
        intro j
        simp only [Matrix.mul_apply, V₁₂, Matrix.submatrix_apply]
        rw [Finset.sum_eq_single (Fin.natAdd k₁ j)]
        · simp [R_fin]
        · intro x _ hx; simp [R_fin, hx]
        · intro hnc; exact False.elim (hnc (Finset.mem_univ _))
      have hRtV : ∀ j : Fin k₂,
          (R_finᵀ * V) j (Fin.castAdd k₂ a₂) = V₂₁ j a₂ := by
        intro j
        simp only [Matrix.mul_apply, Matrix.transpose_apply, V₂₁, Matrix.submatrix_apply]
        rw [Finset.sum_eq_single (Fin.natAdd k₁ j)]
        · simp [R_fin]
        · intro x _ hx; simp [R_fin, hx]
        · intro hnc; exact False.elim (hnc (Finset.mem_univ _))
      have hassoc : (V * R_fin * V₂₂⁻¹ * R_finᵀ * V) = (V * R_fin) * V₂₂⁻¹ * (R_finᵀ * V) := by
        simp only [Matrix.mul_assoc]
      rw [hassoc]
      simp only [Matrix.mul_apply, hVR, hRtV]
    have hL₁_law : HasLaw (L₁ ∘ id)
        (multivariateGaussian 0 (V₁₁ - V₁₂ * V₂₂⁻¹ * V₂₁)) P_emd_law := by
      refine ⟨L₁.continuous.measurable.aemeasurable, ?_⟩
      dsimp [P_emd_law, Function.comp_def]
      rw [multivariateGaussian_map_clm L₁ 0 hemd_psd, map_zero,
        clmToMatrix_matrixToEuclideanCLMRect, hcov_11]
    exact tendstoInDistribution_retarget_gaussian hcomp_clt' hL₁_law hZ₂

/-- ECON Result (8.9 CLS variance under homoskedastic exclusion).
For partitioned symmetric positive definite `Q = Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂` and `0 ≤ σ2`:
1. `(Q⁻¹).toBlocks₁₁ = (Q₁₁ - Q₁₂ * Q₂₂⁻¹ * Q₂₁)⁻¹`.
2. `(Q₁₁ - Q₁₂ * Q₂₂⁻¹ * Q₂₁)⁻¹ - Q₁₁⁻¹ = Q₁₁⁻¹ * Q₁₂ * (Q₂₂ - Q₂₁ * Q₁₁⁻¹ * Q₁₂)⁻¹ * Q₂₁ * Q₁₁⁻¹`.
3. `σ2 • Q₁₁⁻¹ ≤ σ2 • (Q₁₁ - Q₁₂ * Q₂₂⁻¹ * Q₂₁)⁻¹` (and `σ2 • Q₁₁⁻¹ ≤ (σ2 • Q⁻¹).toBlocks₁₁`)
   in the Loewner order.
4. For `0 < σ2`, equality `σ2 • Q₁₁⁻¹ = σ2 • (Q₁₁ - Q₁₂ * Q₂₂⁻¹ * Q₂₁)⁻¹` holds if and only if
   `Q₁₂ = 0`. -/
theorem result_8_9_cls_variance_homoskedastic_exclusion
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {Q₁₁ : Matrix ι₁ ι₁ ℝ} {Q₁₂ : Matrix ι₁ ι₂ ℝ}
    {Q₂₁ : Matrix ι₂ ι₁ ℝ} {Q₂₂ : Matrix ι₂ ι₂ ℝ}
    (hQ : (Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂).PosDef) {σ2 : ℝ} (hσ2 : 0 ≤ σ2) :
    let Q := Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂
    let Q₁₁_2 := Q₁₁ - Q₁₂ * Q₂₂⁻¹ * Q₂₁
    let Q₂₂_1 := Q₂₂ - Q₂₁ * Q₁₁⁻¹ * Q₁₂
    (Q⁻¹).toBlocks₁₁ = Q₁₁_2⁻¹ ∧
      Q₁₁_2⁻¹ - Q₁₁⁻¹ = Q₁₁⁻¹ * Q₁₂ * Q₂₂_1⁻¹ * Q₂₁ * Q₁₁⁻¹ ∧
      σ2 • Q₁₁⁻¹ ≤ σ2 • Q₁₁_2⁻¹ ∧
      σ2 • Q₁₁⁻¹ ≤ (σ2 • Q⁻¹).toBlocks₁₁ ∧
      (Q₁₂ = 0 → σ2 • Q₁₁⁻¹ = σ2 • Q₁₁_2⁻¹) ∧
      (0 < σ2 → (σ2 • Q₁₁⁻¹ = σ2 • Q₁₁_2⁻¹ ↔ Q₁₂ = 0)) := by
  dsimp only
  set Q := Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂
  set Q₁₁_2 := Q₁₁ - Q₁₂ * Q₂₂⁻¹ * Q₂₁
  set Q₂₂_1 := Q₂₂ - Q₂₁ * Q₁₁⁻¹ * Q₁₂
  obtain ⟨hu11, hu22, huS1, huS2⟩ :=
    (AppA.result_A_6_partitioned_matrix_inverse Q₁₁ Q₁₂ Q₂₁ Q₂₂).2 hQ
  have hinv_full :=
    ((AppA.result_A_6_partitioned_matrix_inverse Q₁₁ Q₁₂ Q₂₁ Q₂₂).1 hu11 hu22 huS1 huS2).2
  have halt :=
    ((AppA.result_A_6_alternative_partitioned_inverse_expressions Q₁₁ Q₁₂ Q₂₁ Q₂₂).2.2
      hu11 hu22 huS1 huS2).1
  have hp1 : (Q⁻¹).toBlocks₁₁ = Q₁₁_2⁻¹ := by rw [hinv_full]; rfl
  have hp2 : Q₁₁_2⁻¹ - Q₁₁⁻¹ = Q₁₁⁻¹ * Q₁₂ * Q₂₂_1⁻¹ * Q₂₁ * Q₁₁⁻¹ := by
    rw [halt, add_sub_cancel_left]
  -- Symmetry of Q implies Q₁₁ᵀ = Q₁₁, Q₂₂ᵀ = Q₂₂, Q₂₁ = Q₁₂ᵀ, and Q₂₂_1.PosDef
  have hQ_symm : Qᵀ = Q := by
    simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hQ.isHermitian
  have hQ11_symm : Q₁₁ᵀ = Q₁₁ := by
    ext a b; simpa [Q] using congrArg (fun M => M (Sum.inl a) (Sum.inl b)) hQ_symm
  have hQ22_symm : Q₂₂ᵀ = Q₂₂ := by
    ext a b; simpa [Q] using congrArg (fun M => M (Sum.inr a) (Sum.inr b)) hQ_symm
  have hQ21_eq : Q₂₁ = Q₁₂ᵀ := by
    ext a b; simpa [Q] using congrArg (fun M => M (Sum.inl b) (Sum.inr a)) hQ_symm
  have hQ11_inv_symm : (Q₁₁⁻¹)ᵀ = Q₁₁⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hQ11_symm]
  have hS₂_herm : Q₂₂_1.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    dsimp [Q₂₂_1]
    simp [Matrix.transpose_sub, Matrix.transpose_mul, hQ22_symm, hQ21_eq, hQ11_inv_symm,
      Matrix.mul_assoc]
  have hS₂_pd : Q₂₂_1.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hS₂_herm fun y hy => ?_
    let v : ι₁ ⊕ ι₂ → ℝ := Sum.elim (-((Q₁₁⁻¹ * Q₁₂) *ᵥ y)) y
    have hv : v ≠ 0 := fun h0 => hy (funext fun j => congrFun h0 (Sum.inr j))
    have hp := hQ.dotProduct_mulVec_pos hv
    have hd11 : IsUnit Q₁₁.det := (Matrix.isUnit_iff_isUnit_det Q₁₁).mp hu11
    have hmv : Q *ᵥ v = Sum.elim (0 : ι₁ → ℝ) (Q₂₂_1 *ᵥ y) := by
      dsimp only [Q, v, Q₂₂_1]
      rw [Matrix.fromBlocks_mulVec]
      congr 1
      · rw [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
          ← Matrix.mul_assoc, Matrix.mul_nonsing_inv Q₁₁ hd11, Matrix.one_mul, neg_add_cancel]
      · rw [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
          ← Matrix.mul_assoc, add_comm, ← sub_eq_add_neg, Matrix.sub_mulVec]
    rw [hmv] at hp
    simpa [v] using hp
  have hdiff_psd : (Q₁₁_2⁻¹ - Q₁₁⁻¹).PosSemidef := by
    rw [hp2]
    have hfac : Q₁₁⁻¹ * Q₁₂ * Q₂₂_1⁻¹ * Q₂₁ * Q₁₁⁻¹ =
        (Q₁₁⁻¹ * Q₁₂) * Q₂₂_1⁻¹ * (Q₁₁⁻¹ * Q₁₂)ᵀ := by
      simp [hQ21_eq, Matrix.transpose_mul, hQ11_inv_symm, Matrix.mul_assoc]
    rw [hfac, ← conjTranspose_eq_transpose_of_trivial]
    exact hS₂_pd.inv.posSemidef.mul_mul_conjTranspose_same (Q₁₁⁻¹ * Q₁₂)
  have hp3 : σ2 • Q₁₁⁻¹ ≤ σ2 • Q₁₁_2⁻¹ := by
    rw [Matrix.le_iff, ← smul_sub]
    exact hdiff_psd.smul hσ2
  have hp4 : σ2 • Q₁₁⁻¹ ≤ (σ2 • Q⁻¹).toBlocks₁₁ := by
    have hsc : (σ2 • Q⁻¹).toBlocks₁₁ = σ2 • (Q⁻¹).toBlocks₁₁ := by ext a b; rfl
    rw [hsc, hp1]
    exact hp3
  have hzero_imp : Q₁₂ = 0 → σ2 • Q₁₁⁻¹ = σ2 • Q₁₁_2⁻¹ := by
    intro h0
    dsimp [Q₁₁_2]
    rw [h0, Matrix.zero_mul, Matrix.zero_mul, sub_zero]
  refine ⟨hp1, hp2, hp3, hp4, hzero_imp, fun hpos => ⟨?_, hzero_imp⟩⟩
  intro heq
  have hdiff0 : Q₁₁⁻¹ * Q₁₂ * Q₂₂_1⁻¹ * Q₂₁ * Q₁₁⁻¹ = 0 := by
    have hsub0 : σ2 • (Q₁₁_2⁻¹ - Q₁₁⁻¹) = 0 := by
      rw [smul_sub, sub_eq_zero]
      exact heq.symm
    have h0 := (smul_eq_zero.mp hsub0).resolve_left hpos.ne'
    rwa [← hp2]
  -- Left- and right-multiply by Q₁₁ and its transpose to isolate Q₁₂ * Q₂₂_1⁻¹ * Q₁₂ᵀ = 0
  have hd11 : IsUnit Q₁₁.det := (Matrix.isUnit_iff_isUnit_det Q₁₁).mp hu11
  have hmid0 : Q₁₂ * Q₂₂_1⁻¹ * Q₁₂ᵀ = 0 := by
    have hmul : Q₁₁ * (Q₁₁⁻¹ * Q₁₂ * Q₂₂_1⁻¹ * Q₂₁ * Q₁₁⁻¹) * Q₁₁ = 0 := by
      rw [hdiff0, Matrix.mul_zero, Matrix.zero_mul]
    have hlhs : Q₁₁ * (Q₁₁⁻¹ * Q₁₂ * Q₂₂_1⁻¹ * Q₂₁ * Q₁₁⁻¹) * Q₁₁ =
        Q₁₂ * Q₂₂_1⁻¹ * Q₁₂ᵀ := by
      calc Q₁₁ * (Q₁₁⁻¹ * Q₁₂ * Q₂₂_1⁻¹ * Q₂₁ * Q₁₁⁻¹) * Q₁₁
          = (Q₁₁ * Q₁₁⁻¹) * Q₁₂ * Q₂₂_1⁻¹ * Q₂₁ * (Q₁₁⁻¹ * Q₁₁) := by
            simp only [Matrix.mul_assoc]
        _ = Q₁₂ * Q₂₂_1⁻¹ * Q₁₂ᵀ := by
            rw [Matrix.mul_nonsing_inv Q₁₁ hd11, Matrix.nonsing_inv_mul Q₁₁ hd11,
              Matrix.one_mul, Matrix.mul_one, hQ21_eq]
    rwa [hlhs] at hmul
  ext i j
  have hrow0 : (fun s => Q₁₂ i s) = 0 := by
    by_contra hne
    have hpos_q := hS₂_pd.inv.dotProduct_mulVec_pos hne
    rw [star_trivial] at hpos_q
    have hii := congrArg (fun M => M i i) hmid0
    have hquad_eq : (Q₁₂ * Q₂₂_1⁻¹ * Q₁₂ᵀ) i i =
        (fun s => Q₁₂ i s) ⬝ᵥ (Q₂₂_1⁻¹ *ᵥ fun s => Q₁₂ i s) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
        Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [hquad_eq, Matrix.zero_apply] at hii
    linarith
  exact congrFun hrow0 j

/-- ECON Result (8.9 variance reversal under heteroskedasticity).
For Hansen's heteroskedastic example `Q = !![1, 1/2; 1/2, 1]` and `Ω = !![1, 7/8; 7/8, 1]`,
both `Q` and `Ω` are positive definite, `Q_{11·2} = 3/4`, and `V = Q⁻¹ * Ω * Q⁻¹` satisfies
`V 0 0 = 2/3` (8.32, OLS), `Ω 0 0 / (Q 0 0)^2 = 1` (8.33, CLS), and
`V 0 0 - V 0 1 ^ 2 / V 1 1 = 5/8` (8.34, EMD), so `5/8 < 2/3 < 1`. -/
theorem result_8_9_variance_reversal_heteroskedasticity :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := !![1, (1 / 2 : ℝ); 1 / 2, 1]
    let Ω_mat : Matrix (Fin 2) (Fin 2) ℝ := !![1, (7 / 8 : ℝ); 7 / 8, 1]
    let V : Matrix (Fin 2) (Fin 2) ℝ := Q⁻¹ * Ω_mat * Q⁻¹
    Q.PosDef ∧
      Ω_mat.PosDef ∧
      Q 0 0 - Q 0 1 * (Q 1 1)⁻¹ * Q 1 0 = 3 / 4 ∧
      V = !![(2 / 3 : ℝ), 1 / 6; 1 / 6, 2 / 3] ∧
      V 0 0 = 2 / 3 ∧
      Ω_mat 0 0 / (Q 0 0) ^ 2 = 1 ∧
      V 0 0 - V 0 1 ^ 2 / V 1 1 = 5 / 8 ∧
      V 0 0 - V 0 1 ^ 2 / V 1 1 < V 0 0 ∧
      V 0 0 < Ω_mat 0 0 / (Q 0 0) ^ 2 := by
  dsimp only
  set Q : Matrix (Fin 2) (Fin 2) ℝ := !![1, (1 / 2 : ℝ); 1 / 2, 1]
  set Ω_mat : Matrix (Fin 2) (Fin 2) ℝ := !![1, (7 / 8 : ℝ); 7 / 8, 1]
  set V : Matrix (Fin 2) (Fin 2) ℝ := Q⁻¹ * Ω_mat * Q⁻¹
  have hQ_pd : Q.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Q]
    · have hqf : star x ⬝ᵥ (Q *ᵥ x) = x 0 ^ 2 + x 0 * x 1 + x 1 ^ 2 := by
        simp [Q, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
        ring
      rw [hqf]
      have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra h0
        push Not at h0
        exact hx (funext fun i => by fin_cases i <;> simp [h0])
      rcases hne with h0 | h1
      · have hpos : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
        have hsq : 0 ≤ (x 1 + x 0 / 2) ^ 2 := sq_nonneg _
        nlinarith
      · have hpos : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
        have hsq : 0 ≤ (x 0 + x 1 / 2) ^ 2 := sq_nonneg _
        nlinarith
  have hΩ_pd : Ω_mat.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Ω_mat]
    · have hqf : star x ⬝ᵥ (Ω_mat *ᵥ x) = x 0 ^ 2 + (7 / 4 : ℝ) * (x 0 * x 1) + x 1 ^ 2 := by
        simp [Ω_mat, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
        ring
      rw [hqf]
      have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra h0
        push Not at h0
        exact hx (funext fun i => by fin_cases i <;> simp [h0])
      rcases hne with h0 | h1
      · have hpos : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
        have hsq : 0 ≤ (x 1 + (7 / 8 : ℝ) * x 0) ^ 2 := sq_nonneg _
        nlinarith
      · have hpos : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
        have hsq : 0 ≤ (x 0 + (7 / 8 : ℝ) * x 1) ^ 2 := sq_nonneg _
        nlinarith
  have hdetQ : Q.det = 3 / 4 := by
    simp [Q, Matrix.det_fin_two]; norm_num
  have hQinv : Q⁻¹ = !![(4 / 3 : ℝ), -(2 / 3); -(2 / 3), 4 / 3] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.inv_def, hdetQ, Q, Matrix.adjugate_fin_two, Ring.inverse_eq_inv]
  have hV_eq : V = !![(2 / 3 : ℝ), 1 / 6; 1 / 6, 2 / 3] := by
    dsimp [V]
    rw [hQinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Ω_mat, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  refine ⟨hQ_pd, hΩ_pd, ?_, hV_eq, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Q]; norm_num
  · rw [hV_eq]; simp
  · simp [Ω_mat, Q]
  · rw [hV_eq]; simp; norm_num
  · rw [hV_eq]; simp
  · rw [hV_eq]; simp [Ω_mat, Q]; norm_num

/-! ### Result (8.11 asymptotic Hausman Equality) -/

/-- ECON Result (8.11 asymptotic Hausman Equality).
Under the hypotheses of `Theorem 8.9`, the scaled difference `√n (β̂_ols - β̃_emd)` converges in
distribution to `N(0, V_β R (Rᵀ V_β R)⁻¹ Rᵀ V_β)` (for both `emdBeta Vhat` and `mdBeta Vhat⁻¹`),
and `V_β R (Rᵀ V_β R)⁻¹ Rᵀ V_β = V_β - V_{β,emd}` (8.37). -/
theorem result_8_11_asymptotic_hausman_equality
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k q : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {R : Matrix (Fin k) (Fin q) ℝ} {c : Fin q → ℝ}
    {Vhat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ}
    (h7 : Ch07.Assumption7_2 P Y X)
    (h81 : Assumption8_1 R (Ch07.projCoef P (Y 0) (X 0)).ofLp c)
    (hΩ : (Ch07.scoreCov P (Y 0) (X 0)).PosDef)
    (hVhat_aem : ∀ n, AEMeasurable (Vhat n) P)
    (hVhat_inm : ∀ i j : Fin k,
      TendstoInMeasure P (fun n ω => Vhat n ω i j) atTop
        (fun _ => Ch07.asympVarBeta P (Y 0) (X 0) i j)) :
    let V := Ch07.asympVarBeta P (Y 0) (X 0)
    let V_diff := V * R * (Rᵀ * V * R)⁻¹ * Rᵀ * V
    V_diff = V - emdAsympVar V R ∧
      V_diff.PosSemidef ∧
      ∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
        {Z : Ω' → EuclideanSpace ℝ (Fin k)},
        HasLaw Z (multivariateGaussian 0 V_diff) P' →
        TendstoInDistribution
          (fun (n : ℕ) ω =>
            Real.sqrt (n : ℝ) •
              (Ch07.olsEstimator Y X n ω -
                WithLp.toLp 2 (emdBeta (Vhat n ω) R c (Ch07.olsEstimator Y X n ω).ofLp)))
          atTop Z (fun _ => P) P' ∧
        TendstoInDistribution
          (fun (n : ℕ) ω =>
            Real.sqrt (n : ℝ) •
              (Ch07.olsEstimator Y X n ω -
                WithLp.toLp 2 (mdBeta (Vhat n ω)⁻¹ R c (Ch07.olsEstimator Y X n ω).ofLp)))
          atTop Z (fun _ => P) P' := by
  dsimp only
  set β := Ch07.projCoef P (Y 0) (X 0)
  set V := Ch07.asympVarBeta P (Y 0) (X 0)
  set V_diff := V * R * (Rᵀ * V * R)⁻¹ * Rᵀ * V
  have hV_pd : V.PosDef := asympVarBeta_posDef_of_scoreCov h7.posDef_Q hΩ
  have hV_symm : Vᵀ = V := by
    simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hV_pd.isHermitian
  have hHV_pd : (Rᵀ * V * R).PosDef := posDef_quad_sandwich hV_pd h81.injective_R
  have hHV_unit : IsUnit (Rᵀ * V * R).det := (Matrix.isUnit_iff_isUnit_det _).mp hHV_pd.isUnit
  have hHV_inv_symm : ((Rᵀ * V * R)⁻¹)ᵀ = (Rᵀ * V * R)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv]
    simp [Matrix.transpose_mul, hV_symm, Matrix.mul_assoc]
  have heq_diff : V_diff = V - emdAsympVar V R := by
    dsimp [V_diff, emdAsympVar]; abel
  have hpsd_diff : V_diff.PosSemidef := by
    have hle := (emdAsympVar_optimality hV_pd h81.injective_R).2.1
    rw [Matrix.le_iff] at hle
    rwa [heq_diff]
  refine ⟨heq_diff, hpsd_diff, ?_⟩
  intro Ω' _ P' _ Z hZ
  let P_lim : Measure (EuclideanSpace ℝ (Fin k)) := multivariateGaussian 0 V
  have hξ_law : HasLaw (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) P_lim P_lim :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hols_clt := Ch07.theorem_7_3 h7 hξ_law
  let K₀ : Matrix (Fin k) (Fin k) ℝ := V * R * (Rᵀ * V * R)⁻¹ * Rᵀ
  have hK₀_cov : K₀ * V * K₀ᵀ = V_diff := by
    have hK₀_tr : K₀ᵀ = R * (Rᵀ * V * R)⁻¹ * Rᵀ * V := by
      simp only [K₀, Matrix.transpose_mul, Matrix.transpose_transpose, hV_symm, hHV_inv_symm]
      simp only [Matrix.mul_assoc]
    rw [hK₀_tr]
    dsimp [K₀, V_diff]
    have hassoc : V * R * (Rᵀ * V * R)⁻¹ * Rᵀ * V * (R * (Rᵀ * V * R)⁻¹ * Rᵀ * V) =
        V * R * ((Rᵀ * V * R)⁻¹ * (Rᵀ * V * R)) * (Rᵀ * V * R)⁻¹ * Rᵀ * V := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, Matrix.nonsing_inv_mul _ hHV_unit, Matrix.mul_one]
  let L_diff : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    ProbabilityTheory.matrixToEuclideanCLMRect K₀
  have hL_law : HasLaw L_diff (multivariateGaussian 0 V_diff) P_lim := by
    refine ⟨L_diff.continuous.measurable.aemeasurable, ?_⟩
    dsimp [P_lim]
    rw [multivariateGaussian_map_clm L_diff 0 hV_pd.posSemidef, map_zero,
      clmToMatrix_matrixToEuclideanCLMRect, hK₀_cov]
  have hVhat_mat : TendstoInMeasure P Vhat atTop (fun _ => V) :=
    Ch07.tendstoInMeasure_matrix_iff_entry.mpr hVhat_inm
  -- (1) emdBeta Vhat
  have hp_emd : TendstoInDistribution
      (fun (n : ℕ) ω =>
        Real.sqrt (n : ℝ) •
          (Ch07.olsEstimator Y X n ω -
            WithLp.toLp 2 (emdBeta (Vhat n ω) R c (Ch07.olsEstimator Y X n ω).ofLp)))
      atTop Z (fun _ => P) P' := by
    let K_map : Matrix (Fin k) (Fin k) ℝ → Matrix (Fin k) (Fin k) ℝ :=
      fun M => M * R * (Rᵀ * M * R)⁻¹ * Rᵀ
    have hK_cont : ContinuousAt K_map V := by
      have hH_cont : ContinuousAt (fun M : Matrix (Fin k) (Fin k) ℝ => Rᵀ * M * R) V :=
        continuousAt_matrix_mul (continuousAt_matrix_mul continuousAt_const continuousAt_id)
          continuousAt_const
      have hHinv_cont : ContinuousAt (fun M : Matrix (Fin k) (Fin k) ℝ => (Rᵀ * M * R)⁻¹) V :=
        ContinuousAt.comp (g := Inv.inv) (Ch07.continuousAt_inv_of_posDef hHV_pd) hH_cont
      exact continuousAt_matrix_mul
        (continuousAt_matrix_mul (continuousAt_matrix_mul continuousAt_id continuousAt_const)
          hHinv_cont) continuousAt_const
    have hK_inm : TendstoInMeasure P (fun n ω => K_map (Vhat n ω)) atTop (fun _ => K₀) :=
      tendstoInMeasure_comp_continuousAt_const (h := K_map) hK_cont hVhat_mat
    have hCK_inm := tendstoInMeasure_matrixToEuclideanCLMRect hK_inm
    have hCK_aem : ∀ n,
        AEMeasurable (fun ω =>
          ProbabilityTheory.matrixToEuclideanCLMRect (K_map (Vhat n ω))) P := by
      intro n
      have hR_const : AEMeasurable (fun _ : Ω => R) P := aemeasurable_const
      have hRt_const : AEMeasurable (fun _ : Ω => Rᵀ) P := aemeasurable_const
      have hH : AEMeasurable (fun ω => Rᵀ * Vhat n ω * R) P :=
        aemeasurable_matrix_mul (aemeasurable_matrix_mul hRt_const (hVhat_aem n)) hR_const
      have hHinv := aemeasurable_matrix_inv_of_aemeasurable hH
      have hK : AEMeasurable (fun ω => K_map (Vhat n ω)) P :=
        aemeasurable_matrix_mul
          (aemeasurable_matrix_mul (aemeasurable_matrix_mul (hVhat_aem n) hR_const) hHinv)
          hRt_const
      exact aemeasurable_matrixToEuclideanCLMRect fun a b => aemeasurable_matrix_entry hK a b
    have hslut := slutsky_clm_apply hols_clt hCK_inm hCK_aem
    have hident : (fun (n : ℕ) ω =>
        ProbabilityTheory.matrixToEuclideanCLMRect (K_map (Vhat n ω))
          (Real.sqrt (n : ℝ) • (Ch07.olsEstimator Y X n ω - β))) =
        fun (n : ℕ) ω =>
          Real.sqrt (n : ℝ) •
            (Ch07.olsEstimator Y X n ω -
              WithLp.toLp 2 (emdBeta (Vhat n ω) R c (Ch07.olsEstimator Y X n ω).ofLp)) := by
      ext n ω a
      rw [map_smul]
      have hex : (Ch07.olsEstimator Y X n ω).ofLp -
            emdBeta (Vhat n ω) R c (Ch07.olsEstimator Y X n ω).ofLp =
          K_map (Vhat n ω) *ᵥ (Ch07.olsEstimator Y X n ω - β).ofLp := by
        change (Ch07.olsEstimator Y X n ω).ofLp -
            emdBeta (Vhat n ω) R c (Ch07.olsEstimator Y X n ω).ofLp =
          K_map (Vhat n ω) *ᵥ ((Ch07.olsEstimator Y X n ω).ofLp - β.ofLp)
        dsimp only [emdBeta, K_map]
        rw [sub_sub_cancel, ← h81.valid, ← Matrix.mulVec_sub, Matrix.mulVec_mulVec]
      have hexa := congrFun hex a
      simp only [PiLp.smul_apply, ProbabilityTheory.ofLp_matrixToEuclideanCLMRect]
      rw [← hexa]
      rfl
    rw [hident] at hslut
    exact tendstoInDistribution_retarget_gaussian hslut hL_law hZ
  -- (2) mdBeta Vhat⁻¹
  have hp_inv : TendstoInDistribution
      (fun (n : ℕ) ω =>
        Real.sqrt (n : ℝ) •
          (Ch07.olsEstimator Y X n ω -
            WithLp.toLp 2 (mdBeta (Vhat n ω)⁻¹ R c (Ch07.olsEstimator Y X n ω).ofLp)))
      atTop Z (fun _ => P) P' := by
    have hVinv_inm : TendstoInMeasure P (fun n ω => (Vhat n ω)⁻¹) atTop (fun _ => V⁻¹) :=
      tendstoInMeasure_comp_continuousAt_const (Ch07.continuousAt_inv_of_posDef hV_pd) hVhat_mat
    have hV_unit : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV_pd.isUnit
    have hWinv_unit : IsUnit (V⁻¹).det := (Matrix.isUnit_iff_isUnit_det V⁻¹).mp hV_pd.inv.isUnit
    have hV_inv_inv : (V⁻¹)⁻¹ = V := by
      calc (V⁻¹)⁻¹ = (V * V⁻¹) * (V⁻¹)⁻¹ := by rw [Matrix.mul_nonsing_inv V hV_unit, Matrix.one_mul]
        _ = V * (V⁻¹ * (V⁻¹)⁻¹) := Matrix.mul_assoc _ _ _
        _ = V := by rw [Matrix.mul_nonsing_inv V⁻¹ hWinv_unit, Matrix.mul_one]
    have h1mP_eq : 1 - mdProj V⁻¹ R = K₀ := by
      simp [mdProj, K₀, hV_inv_inv]
    have hK2_inm : TendstoInMeasure P (fun n ω => 1 - mdProj (Vhat n ω)⁻¹ R) atTop (fun _ => K₀) := by
      rw [← h1mP_eq]
      exact tendstoInMeasure_comp_continuousAt_const (h := fun M => 1 - mdProj M R)
        (continuousAt_const.sub (continuousAt_mdProj hV_pd.inv h81.injective_R)) hVinv_inm
    have hCK2_inm := tendstoInMeasure_matrixToEuclideanCLMRect hK2_inm
    have hCK2_aem : ∀ n,
        AEMeasurable (fun ω =>
          ProbabilityTheory.matrixToEuclideanCLMRect (1 - mdProj (Vhat n ω)⁻¹ R)) P :=
      fun n => aemeasurable_matrixToEuclideanCLMRect fun a b =>
        aemeasurable_const.sub
          (aemeasurable_mdProj_entry (aemeasurable_matrix_inv_of_aemeasurable (hVhat_aem n)) R a b)
    have hslut := slutsky_clm_apply hols_clt hCK2_inm hCK2_aem
    have hident : (fun (n : ℕ) ω =>
        ProbabilityTheory.matrixToEuclideanCLMRect (1 - mdProj (Vhat n ω)⁻¹ R)
          (Real.sqrt (n : ℝ) • (Ch07.olsEstimator Y X n ω - β))) =
        fun (n : ℕ) ω =>
          Real.sqrt (n : ℝ) •
            (Ch07.olsEstimator Y X n ω -
              WithLp.toLp 2 (mdBeta (Vhat n ω)⁻¹ R c (Ch07.olsEstimator Y X n ω).ofLp)) := by
      ext n ω a
      rw [map_smul]
      have hex := congrFun (mdBeta_sub_eq_mdProj_mulVec (Vhat n ω)⁻¹ R
        h81.valid (Ch07.olsEstimator Y X n ω).ofLp) a
      simp only [PiLp.smul_apply, PiLp.sub_apply, WithLp.ofLp_sub,
        ProbabilityTheory.ofLp_matrixToEuclideanCLMRect,
        Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, smul_eq_mul] at hex ⊢
      rw [← hex]
      ring
    rw [hident] at hslut
    exact tendstoInDistribution_retarget_gaussian hslut hL_law hZ
  exact ⟨hp_emd, hp_inv⟩

/-! ### Section 8.13 Fixed and Local Misspecification -/

/-- ECON Result (8.13 asymptotic normality under fixed misspecification).
Under `Assumption7_2 P Y X` and `Function.Injective R.mulVec` with arbitrary `c`
(`c* := Rᵀ *ᵥ β ≠ c` allowed):
1. Under `Assumption8_2 P What W`, centering at the random sample-weight pseudo-true vector
   `β*_n = β - What_n⁻¹ R (Rᵀ What_n⁻¹ R)⁻¹ (c* - c)` (8.39) yields
   `√n (β̃_md - β*_n) →d N(0, V_β(W))` (8.40).
2. In the efficient-weight case with `(scoreCov P (Y 0) (X 0)).PosDef` and unrestricted-residual
   consistent `Vhat →p V_β`, centering `emdBeta Vhat` at
   `β*_{n,emd} = β - Vhat_n R (Rᵀ Vhat_n R)⁻¹ (c* - c)` yields
   `√n (β̃_emd - β*_{n,emd}) →d N(0, V_{β,emd})`. -/
theorem result_8_13_asymptotic_normality_fixed_misspecification
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k q : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {R : Matrix (Fin k) (Fin q) ℝ} (c : Fin q → ℝ)
    (h7 : Ch07.Assumption7_2 P Y X)
    (hR : Function.Injective R.mulVec) :
    let β := Ch07.projCoef P (Y 0) (X 0)
    let c_star : Fin q → ℝ := Rᵀ *ᵥ β.ofLp
    let V := Ch07.asympVarBeta P (Y 0) (X 0)
    (∀ {What : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ} {W : Matrix (Fin k) (Fin k) ℝ},
      Assumption8_2 P What W →
      ∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
        {Z : Ω' → EuclideanSpace ℝ (Fin k)},
        HasLaw Z (multivariateGaussian 0 (mdAsympVar V W R)) P' →
        let β_n_star : ℕ → Ω → EuclideanSpace ℝ (Fin k) := fun n ω =>
          WithLp.toLp 2 (β.ofLp -
            ((What n ω)⁻¹ * R * (Rᵀ * (What n ω)⁻¹ * R)⁻¹) *ᵥ (c_star - c))
        TendstoInDistribution
          (fun (n : ℕ) ω =>
            Real.sqrt (n : ℝ) •
              (WithLp.toLp 2 (mdBeta (What n ω) R c (Ch07.olsEstimator Y X n ω).ofLp) -
                β_n_star n ω))
          atTop Z (fun _ => P) P') ∧
    ((Ch07.scoreCov P (Y 0) (X 0)).PosDef →
      ∀ {Vhat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ},
        (∀ n, AEMeasurable (Vhat n) P) →
        (∀ i j : Fin k, TendstoInMeasure P (fun n ω => Vhat n ω i j) atTop (fun _ => V i j)) →
        ∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
          {Z : Ω' → EuclideanSpace ℝ (Fin k)},
          HasLaw Z (multivariateGaussian 0 (emdAsympVar V R)) P' →
          let β_n_star_emd : ℕ → Ω → EuclideanSpace ℝ (Fin k) := fun n ω =>
            WithLp.toLp 2 (β.ofLp -
              (Vhat n ω * R * (Rᵀ * Vhat n ω * R)⁻¹) *ᵥ (c_star - c))
          TendstoInDistribution
            (fun (n : ℕ) ω =>
              Real.sqrt (n : ℝ) •
                (WithLp.toLp 2 (emdBeta (Vhat n ω) R c (Ch07.olsEstimator Y X n ω).ofLp) -
                  β_n_star_emd n ω))
            atTop Z (fun _ => P) P') := by
  dsimp only
  set β := Ch07.projCoef P (Y 0) (X 0)
  set c_star : Fin q → ℝ := Rᵀ *ᵥ β.ofLp
  set V := Ch07.asympVarBeta P (Y 0) (X 0)
  have h81_star : Assumption8_1 R β.ofLp c_star := ⟨hR, rfl⟩
  constructor
  · intro What W h82 Ω' _ P' _ Z hZ
    have hclt := theorem_8_7 h7 h81_star h82 hZ
    refine hclt.congr (fun n => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun _ => rfl)
    ext a
    dsimp only
    change Real.sqrt (n : ℝ) *
        ((mdBeta (What n ω) R c_star (Ch07.olsEstimator Y X n ω).ofLp) a - β.ofLp a) =
      Real.sqrt (n : ℝ) *
        ((mdBeta (What n ω) R c (Ch07.olsEstimator Y X n ω).ofLp) a -
          (β.ofLp - ((What n ω)⁻¹ * R * (Rᵀ * (What n ω)⁻¹ * R)⁻¹) *ᵥ (c_star - c)) a)
    congr 1
    dsimp only [mdBeta]
    set G := (What n ω)⁻¹ * R * (Rᵀ * (What n ω)⁻¹ * R)⁻¹
    set bhat := (Ch07.olsEstimator Y X n ω).ofLp
    have hlin : G *ᵥ (Rᵀ *ᵥ bhat - c_star) =
        G *ᵥ (Rᵀ *ᵥ bhat - c) - G *ᵥ (c_star - c) := by
      symm
      rw [← Matrix.mulVec_sub, sub_sub_sub_cancel_right]
    have ha := congrFun hlin a
    simp only [Pi.sub_apply] at ha ⊢
    linarith
  · intro hΩ Vhat hVhat_aem hVhat_inm Ω' _ P' _ Z hZ
    have hclt := ((theorem_8_9 h7 h81_star hΩ hVhat_aem hVhat_inm).1 hZ).2
    refine hclt.congr (fun n => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun _ => rfl)
    ext a
    dsimp only
    change Real.sqrt (n : ℝ) *
        ((emdBeta (Vhat n ω) R c_star (Ch07.olsEstimator Y X n ω).ofLp) a - β.ofLp a) =
      Real.sqrt (n : ℝ) *
        ((emdBeta (Vhat n ω) R c (Ch07.olsEstimator Y X n ω).ofLp) a -
          (β.ofLp - (Vhat n ω * R * (Rᵀ * Vhat n ω * R)⁻¹) *ᵥ (c_star - c)) a)
    congr 1
    dsimp only [emdBeta]
    set G := Vhat n ω * R * (Rᵀ * Vhat n ω * R)⁻¹
    set bhat := (Ch07.olsEstimator Y X n ω).ofLp
    have hlin : G *ᵥ (Rᵀ *ᵥ bhat - c_star) =
        G *ᵥ (Rᵀ *ᵥ bhat - c) - G *ᵥ (c_star - c) := by
      symm
      rw [← Matrix.mulVec_sub, sub_sub_sub_cancel_right]
    have ha := congrFun hlin a
    simp only [Pi.sub_apply] at ha ⊢
    linarith

private lemma local_misspec_ols_clt
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {k : ℕ} {e : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {β_seq : ℕ → EuclideanSpace ℝ (Fin k)} {Y_arr : ℕ → ℕ → Ω → ℝ}
    {Z₀ : Ω' → EuclideanSpace ℝ (Fin k)}
    (hindep : iIndepFun (fun i ω => (e i ω, X i ω)) P)
    (hident : ∀ i : ℕ, IdentDistrib (fun ω => (e i ω, X i ω)) (fun ω => (e 0 ω, X 0 ω)) P P)
    (he4 : MemLp (e 0) 4 P)
    (hX4 : MemLp (X 0) 4 P)
    (hQ : (Ch07.popGram P (X 0)).PosDef)
    (horth : ∀ a : Fin k, ∫ ω, X 0 ω a * e 0 ω ∂P = 0)
    (hY : ∀ n i ω, Y_arr n i ω = ⟪X i ω, β_seq n⟫ + e i ω)
    (hZ₀ : HasLaw Z₀ (multivariateGaussian 0 (Ch07.asympVarBeta P (e 0) (X 0))) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (Ch07.olsEstimator (Y_arr n) X n ω - β_seq n))
      atTop Z₀ (fun _ => P) P' := by
  have h7_e : Ch07.Assumption7_2 P e X :=
    { indep := hindep, ident := hident, memLp_Y := he4, memLp_X := hX4, posDef_Q := hQ }
  have hproj_e : Ch07.projCoef P (e 0) (X 0) = 0 := by
    have hcross0 : (Ch07.popCross P (X 0) (e 0)).ofLp = 0 := by
      ext a; exact horth a
    ext a
    simp [Ch07.projCoef, hcross0]
  have he_aem : ∀ i, AEMeasurable (e i) P :=
    fun i => ((hident i).comp measurable_fst).aemeasurable_fst
  have hX_aem : ∀ i, AEMeasurable (X i) P :=
    fun i => ((hident i).comp measurable_snd).aemeasurable_fst
  have hgram_aem : ∀ n, AEMeasurable (Ch07.sampleGram X n) P :=
    (assumption8_2_sampleGram h7_e.toAssumption7_1).aemeasurable_What
  have hols_arr_aem : ∀ n, AEMeasurable (Ch07.olsEstimator (Y_arr n) X n) P := by
    intro n
    have hY_aem : ∀ i, AEMeasurable (Y_arr n i) P := fun i => by
      have heq : Y_arr n i = fun ω => ⟪X i ω, β_seq n⟫ + e i ω := funext (hY n i)
      rw [heq]
      exact ((continuous_id.inner continuous_const).measurable.comp_aemeasurable (hX_aem i)).add
        (he_aem i)
    have hXY_aem : AEMeasurable (Ch07.sampleCross X (Y_arr n) n) P :=
      (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ =>
        (hY_aem i).smul (hX_aem i)).const_smul (n : ℝ)⁻¹
    have hGinv_aem := aemeasurable_matrix_inv_of_aemeasurable (hgram_aem n)
    refine (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (AEMeasurable.of_eval fun a => ?_)
    dsimp only [Ch07.olsEstimator]
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.aemeasurable_fun_sum Finset.univ fun b _ =>
      (aemeasurable_matrix_entry hGinv_aem a b).mul
        ((PiLp.continuous_apply 2 _ b).measurable.comp_aemeasurable hXY_aem)
  have hols_e_aem : ∀ n, AEMeasurable (Ch07.olsEstimator e X n) P := by
    intro n
    have hXe_aem : AEMeasurable (Ch07.sampleCross X e n) P :=
      (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ =>
        (he_aem i).smul (hX_aem i)).const_smul (n : ℝ)⁻¹
    have hGinv_aem := aemeasurable_matrix_inv_of_aemeasurable (hgram_aem n)
    refine (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (AEMeasurable.of_eval fun a => ?_)
    dsimp only [Ch07.olsEstimator]
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.aemeasurable_fun_sum Finset.univ fun b _ =>
      (aemeasurable_matrix_entry hGinv_aem a b).mul
        ((PiLp.continuous_apply 2 _ b).measurable.comp_aemeasurable hXe_aem)
  let R_ols : ℕ → Ω → EuclideanSpace ℝ (Fin k) := fun n ω =>
    Real.sqrt (n : ℝ) • (Ch07.olsEstimator (Y_arr n) X n ω - β_seq n) -
      Real.sqrt (n : ℝ) • Ch07.olsEstimator e X n ω
  have hR_ols_inm : TendstoInMeasure P R_ols atTop (fun _ => 0) := by
    have hdet_inm : TendstoInMeasure P (fun n ω => (Ch07.sampleGram X n ω).det)
        atTop (fun _ => (Ch07.popGram P (X 0)).det) :=
      tendstoInMeasure_comp_continuousAt_const (h := Matrix.det)
        continuous_id.matrix_det.continuousAt (Ch07.theorem_7_1 h7_e.toAssumption7_1).1
    have hQdet_pos : 0 < (Ch07.popGram P (X 0)).det := hQ.det_pos
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hbad := (tendstoInMeasure_iff_norm.mp hdet_inm)
      ((Ch07.popGram P (X 0)).det / 2) (half_pos hQdet_pos)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbad
      (fun _ => zero_le) fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hempty : {ω : Ω | ε ≤ ‖R_ols 0 ω - 0‖} = ∅ := by
        ext ω; simp [R_ols, hε.not_ge]
      rw [hempty, measure_empty]; exact zero_le
    · refine measure_mono fun ω hω => ?_
      by_contra hlt
      have hclose : |(Ch07.sampleGram X n ω).det - (Ch07.popGram P (X 0)).det| <
          (Ch07.popGram P (X 0)).det / 2 := by
        simpa [Real.norm_eq_abs] using not_le.mp hlt
      have hdet_pos_ω : 0 < (Ch07.sampleGram X n ω).det := by linarith [(abs_lt.mp hclose).1]
      have hdet_u : IsUnit (Ch07.sampleGram X n ω).det := Ne.isUnit hdet_pos_ω.ne'
      have hcross_eq : (Ch07.sampleCross X (Y_arr n) n ω).ofLp =
          Ch07.sampleGram X n ω *ᵥ (β_seq n).ofLp + (Ch07.sampleCross X e n ω).ofLp := by
        ext a
        have hsum : ∀ f : ℕ → EuclideanSpace ℝ (Fin k),
            (∑ i ∈ Finset.range n, f i).ofLp a = ∑ i ∈ Finset.range n, (f i).ofLp a := by
          intro f
          induction n with
          | zero => rfl
          | succ m _ => simp [Finset.sum_range_succ]
        simp only [Ch07.sampleCross, Ch07.sampleGram, hY, PiLp.smul_apply, hsum, Pi.add_apply,
          Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply,
          smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : ∑ x : Fin k, (n : ℝ)⁻¹ * (X i ω a * X i ω x) * (β_seq n) x =
            (n : ℝ)⁻¹ * ((∑ x : Fin k, (β_seq n) x * X i ω x) * X i ω a) := by
          rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring
        rw [h1]; ring
      have hdiff_eq : Ch07.olsEstimator (Y_arr n) X n ω - β_seq n =
          Ch07.olsEstimator e X n ω := by
        ext a
        simp only [Ch07.olsEstimator, PiLp.sub_apply]
        change ((Ch07.sampleGram X n ω)⁻¹ *ᵥ (Ch07.sampleCross X (Y_arr n) n ω).ofLp) a -
            (β_seq n) a = _
        rw [hcross_eq, Matrix.mulVec_add, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ hdet_u, Matrix.one_mulVec, Pi.add_apply, add_sub_cancel_left]
      have hR0 : R_ols n ω = 0 := by simp [R_ols, hdiff_eq]
      simp [hR0, hε.not_ge] at hω
  have hR_ols_aem : ∀ n, AEMeasurable (R_ols n) P := fun n =>
    (((hols_arr_aem n).sub_const (β_seq n)).const_smul (Real.sqrt (n : ℝ))).sub
      ((hols_e_aem n).const_smul (Real.sqrt (n : ℝ)))
  have he_clt := Ch07.theorem_7_3 h7_e hZ₀
  rw [hproj_e] at he_clt
  have he_clt' : TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • Ch07.olsEstimator e X n ω)
      atTop Z₀ (fun _ => P) P' := by
    simpa using he_clt
  have hsum := slutsky_vec_add he_clt' hR_ols_inm hR_ols_aem
  exact hsum.congr (fun n => Eventually.of_forall fun ω => by simp [R_ols])
    (Eventually.of_forall fun ω' => by simp)

private lemma hasLaw_mdProj_shift {k q : ℕ} (V W : Matrix (Fin k) (Fin k) ℝ)
    (R : Matrix (Fin k) (Fin q) ℝ) (δ_star : EuclideanSpace ℝ (Fin k))
    (hV : V.PosSemidef) :
    let P_lim : Measure (EuclideanSpace ℝ (Fin k)) := multivariateGaussian 0 V
    let L₀ : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
      ProbabilityTheory.matrixToEuclideanCLMRect (mdProj W R)
    HasLaw (fun z : EuclideanSpace ℝ (Fin k) => L₀ z + (-δ_star))
      (multivariateGaussian (-δ_star) (mdAsympVar V W R)) P_lim := by
  dsimp only
  let P_lim : Measure (EuclideanSpace ℝ (Fin k)) := multivariateGaussian 0 V
  let L₀ : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    ProbabilityTheory.matrixToEuclideanCLMRect (mdProj W R)
  have hξ_law : HasLaw (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) P_lim P_lim :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have haff := Hansen_PSE.Ch05.theorem_5_15_hasLaw (-δ_star) (mdProj W R) hV hξ_law
  have hmu_eq :
      -δ_star + (ProbabilityTheory.matrixToEuclideanCLMRect (mdProj W R)) 0 = -δ_star := by
    rw [ContinuousLinearMap.map_zero, add_zero]
  have hfun : (fun ω : EuclideanSpace ℝ (Fin k) =>
      -δ_star + (ProbabilityTheory.matrixToEuclideanCLMRect (mdProj W R)) (id ω)) =
      (fun z => L₀ z + (-δ_star)) :=
    funext fun z => add_comm (-δ_star) (L₀ z)
  refine ⟨(L₀.continuous.add continuous_const).measurable.aemeasurable, ?_⟩
  exact (congrArg (fun f => Measure.map f P_lim) hfun.symm).trans
    (haff.map_eq.trans
      (congrArg (fun m => multivariateGaussian m (mdAsympVar V W R)) hmu_eq))

/-- ECON Result (8.13 minimum distance under local misspecification).
For a fixed i.i.d. regressor-error process `(X_i, e_i)` satisfying fourth-moment regularity,
`E[X_0 e_0] = 0`, and `(popGram P (X 0)).PosDef`, with drifting true parameter sequence `β_n`
satisfying `Rᵀ *ᵥ β_n = c + n^{-1/2} • δ` (`1 ≤ n`, 8.41), triangular-array outcomes
`Y_{ni} = ⟪X_i, β_n⟫ + e_i`, `Function.Injective R.mulVec`, and `Assumption8_2 P What W`:
1. Unrestricted OLS satisfies `√n (β̂_n - β_n) →d N(0, V_β)` (8.42).
2. Minimum distance satisfies `√n (β̃_md - β_n) →d N(-δ*, V_β(W))` where
   `δ* = W⁻¹ R (Rᵀ W⁻¹ R)⁻¹ δ` (correcting the printed sign in 8.43). -/
theorem result_8_13_minimum_distance_local_misspecification
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k q : ℕ} {e : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {What : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ} {W : Matrix (Fin k) (Fin k) ℝ}
    {R : Matrix (Fin k) (Fin q) ℝ} {c δ : Fin q → ℝ}
    {β_seq : ℕ → EuclideanSpace ℝ (Fin k)} {Y_arr : ℕ → ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun i ω => (e i ω, X i ω)) P)
    (hident : ∀ i : ℕ, IdentDistrib (fun ω => (e i ω, X i ω)) (fun ω => (e 0 ω, X 0 ω)) P P)
    (he4 : MemLp (e 0) 4 P)
    (hX4 : MemLp (X 0) 4 P)
    (hQ : (Ch07.popGram P (X 0)).PosDef)
    (horth : ∀ a : Fin k, ∫ ω, X 0 ω a * e 0 ω ∂P = 0)
    (hY : ∀ n i ω, Y_arr n i ω = ⟪X i ω, β_seq n⟫ + e i ω)
    (hlocal : ∀ n : ℕ, 1 ≤ n → Rᵀ *ᵥ (β_seq n).ofLp = c + (Real.sqrt (n : ℝ))⁻¹ • δ)
    (hR : Function.Injective R.mulVec)
    (h82 : Assumption8_2 P What W) :
    let V := Ch07.asympVarBeta P (e 0) (X 0)
    let δ_star : EuclideanSpace ℝ (Fin k) :=
      WithLp.toLp 2 ((W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹) *ᵥ δ)
    (∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
       {Z₀ : Ω' → EuclideanSpace ℝ (Fin k)},
      HasLaw Z₀ (multivariateGaussian 0 V) P' →
      TendstoInDistribution
        (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (Ch07.olsEstimator (Y_arr n) X n ω - β_seq n))
        atTop Z₀ (fun _ => P) P') ∧
    (∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
       {Z : Ω' → EuclideanSpace ℝ (Fin k)},
      HasLaw Z (multivariateGaussian (-δ_star) (mdAsympVar V W R)) P' →
      TendstoInDistribution
        (fun (n : ℕ) ω =>
          Real.sqrt (n : ℝ) •
            (WithLp.toLp 2 (mdBeta (What n ω) R c (Ch07.olsEstimator (Y_arr n) X n ω).ofLp) -
              β_seq n))
        atTop Z (fun _ => P) P') := by
  dsimp only
  have h7_e : Ch07.Assumption7_2 P e X :=
    { indep := hindep, ident := hident, memLp_Y := he4, memLp_X := hX4, posDef_Q := hQ }
  set V := Ch07.asympVarBeta P (e 0) (X 0)
  set δ_star : EuclideanSpace ℝ (Fin k) :=
    WithLp.toLp 2 ((W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹) *ᵥ δ)
  refine ⟨fun hZ₀ => local_misspec_ols_clt hindep hident he4 hX4 hQ horth hY hZ₀, ?_⟩
  intro Ω' _ P' _ Z hZ
  let P_lim : Measure (EuclideanSpace ℝ (Fin k)) := multivariateGaussian 0 V
  have hξ_law : HasLaw (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) P_lim P_lim :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hols_n_clt := local_misspec_ols_clt hindep hident he4 hX4 hQ horth hY hξ_law
  have hWhat_mat : TendstoInMeasure P What atTop (fun _ => W) :=
    Ch07.tendstoInMeasure_matrix_iff_entry.mpr h82.tendstoInMeasure_What
  have hP_inm : TendstoInMeasure P (fun n ω => mdProj (What n ω) R) atTop (fun _ => mdProj W R) :=
    tendstoInMeasure_comp_continuousAt_const (h := fun M => mdProj M R)
      (continuousAt_mdProj h82.posDef_W hR) hWhat_mat
  have hC_inm := tendstoInMeasure_matrixToEuclideanCLMRect hP_inm
  have hC_aem : ∀ n,
      AEMeasurable (fun ω => ProbabilityTheory.matrixToEuclideanCLMRect (mdProj (What n ω) R)) P :=
    fun n => aemeasurable_matrixToEuclideanCLMRect
      (fun a b => aemeasurable_mdProj_entry (h82.aemeasurable_What n) R a b)
  have hterm1 := slutsky_clm_apply hols_n_clt hC_inm hC_aem
  let drift : ℕ → Ω → EuclideanSpace ℝ (Fin k) := fun n ω =>
    if n = 0 then 0
    else -(WithLp.toLp 2 (((What n ω)⁻¹ * R * (Rᵀ * (What n ω)⁻¹ * R)⁻¹) *ᵥ δ))
  have hgain_inm : TendstoInMeasure P
      (fun n ω => (What n ω)⁻¹ * R * (Rᵀ * (What n ω)⁻¹ * R)⁻¹)
      atTop (fun _ => W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (continuousAt_mdGain h82.posDef_W hR) hWhat_mat
  have hdrift_raw : TendstoInMeasure P
      (fun n ω => -(WithLp.toLp 2 (((What n ω)⁻¹ * R * (Rᵀ * (What n ω)⁻¹ * R)⁻¹) *ᵥ δ)))
      atTop (fun _ => -δ_star) := by
    let gMap : Matrix (Fin k) (Fin q) ℝ → EuclideanSpace ℝ (Fin k) :=
      fun G => -(WithLp.toLp 2 (G *ᵥ δ))
    have hg_cont : Continuous gMap := by
      refine ((PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)).comp (continuous_pi fun a => ?_)).neg
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum Finset.univ fun j _ =>
        ((continuous_apply j).comp
          (continuous_apply (A := fun _ : Fin k => Fin q → ℝ) a)).mul continuous_const
    exact tendstoInMeasure_comp_continuousAt_const (h := gMap) hg_cont.continuousAt hgain_inm
  have hdrift_inm : TendstoInMeasure P drift atTop (fun _ => -δ_star) := by
    refine hdrift_raw.congr' ?_ (Eventually.of_forall fun _ => rfl)
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine Eventually.of_forall fun ω => ?_
    have hn0 : n ≠ 0 := by omega
    simp [drift, hn0]
  have hdrift_aem : ∀ n, AEMeasurable (drift n) P := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [drift]
    · have hn0 : n ≠ 0 := hn.ne'
      simp only [drift, hn0, ↓reduceIte]
      refine ((PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
        (AEMeasurable.of_eval fun a => ?_)).neg
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.aemeasurable_fun_sum Finset.univ fun j _ =>
        (aemeasurable_mdGain_entry (h82.aemeasurable_What n) R a j).mul_const (δ j)
  have hsum_clt := slutsky_vec_add hterm1 hdrift_inm hdrift_aem
  have hlhs_eq : (fun (n : ℕ) ω =>
      ProbabilityTheory.matrixToEuclideanCLMRect (mdProj (What n ω) R)
        (Real.sqrt (n : ℝ) • (Ch07.olsEstimator (Y_arr n) X n ω - β_seq n)) + drift n ω) =
      fun (n : ℕ) ω =>
        Real.sqrt (n : ℝ) •
          (WithLp.toLp 2 (mdBeta (What n ω) R c (Ch07.olsEstimator (Y_arr n) X n ω).ofLp) -
            β_seq n) := by
    ext n ω a
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [drift]
    · have hn0 : n ≠ 0 := hn.ne'
      have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
      have hc_eq : c = Rᵀ *ᵥ (β_seq n).ofLp - (Real.sqrt (n : ℝ))⁻¹ • δ :=
        eq_sub_of_add_eq (hlocal n hn).symm
      rw [map_smul]
      simp only [drift, hn0, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
        PiLp.sub_apply, ProbabilityTheory.ofLp_matrixToEuclideanCLMRect, mdBeta, mdProj, hc_eq]
      set G := (What n ω)⁻¹ * R * (Rᵀ * (What n ω)⁻¹ * R)⁻¹
      set bhat := (Ch07.olsEstimator (Y_arr n) X n ω).ofLp
      set btrue := (β_seq n).ofLp
      have h1 : Rᵀ *ᵥ bhat - (Rᵀ *ᵥ btrue - (Real.sqrt (n : ℝ))⁻¹ • δ) =
          Rᵀ *ᵥ (bhat - btrue) + (Real.sqrt (n : ℝ))⁻¹ • δ := by
        rw [Matrix.mulVec_sub]; abel
      rw [h1, Matrix.mulVec_add, Matrix.mulVec_smul]
      change Real.sqrt (n : ℝ) • (((1 - G * Rᵀ) *ᵥ (bhat - btrue)) a) + -(G *ᵥ δ) a =
        Real.sqrt (n : ℝ) •
          ((bhat - (G *ᵥ (Rᵀ *ᵥ (bhat - btrue)) + (Real.sqrt (n : ℝ))⁻¹ • (G *ᵥ δ))) a - btrue a)
      have h2 : ((1 - G * Rᵀ) *ᵥ (bhat - btrue)) a =
          (bhat - btrue) a - (G *ᵥ (Rᵀ *ᵥ (bhat - btrue))) a := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec, Pi.sub_apply]
      rw [h2]
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hcancel : Real.sqrt (n : ℝ) * ((Real.sqrt (n : ℝ))⁻¹ * (G *ᵥ δ) a) = (G *ᵥ δ) a := by
        rw [← mul_assoc, mul_inv_cancel₀ hsq_pos.ne', one_mul]
      linarith
  rw [hlhs_eq] at hsum_clt
  exact tendstoInDistribution_retarget_gaussian hsum_clt
    (hasLaw_mdProj_shift V W R δ_star (asympVarBeta_posSemidef_ch08 h7_e)) hZ

/-! ### Assumption 8.3 and Theorem 8.10 (Nonlinear Equality Constraints) -/

/-- ECON Assumption 8.3.
Nonlinear equality restriction `r(β) = 0` with `C¹` regularity (`ContDiffAt ℝ 1 r β`),
full-rank transposed Jacobian (`Function.Surjective (fderiv ℝ r β)`), and global continuity
(`Continuous r`) ensuring `{b | r b = 0}` is closed. -/
structure Assumption8_3 {k q : ℕ}
    (r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q))
    (β : EuclideanSpace ℝ (Fin k)) : Prop where
  zero_at : r β = 0
  contDiffAt : ContDiffAt ℝ 1 r β
  surjective_fderiv : Function.Surjective (fderiv ℝ r β)
  continuous_r : Continuous r

private lemma surjective_iff_injective_transpose_clmToMatrix {k q : ℕ}
    (L : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin q)) :
    Function.Surjective L ↔ Function.Injective ((clmToMatrix L)ᵀ).mulVec := by
  set A := clmToMatrix L
  have hLA : ∀ x : EuclideanSpace ℝ (Fin k), (L x).ofLp = A *ᵥ x.ofLp := by
    intro x
    conv_lhs => rw [← matrixToEuclideanCLMRect_clmToMatrix L]
    rw [ProbabilityTheory.ofLp_matrixToEuclideanCLMRect]
  constructor
  · intro hsurj u v huv
    have h0 : Aᵀ *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    obtain ⟨x, hx⟩ := hsurj (WithLp.toLp 2 (u - v))
    have hAu : A *ᵥ x.ofLp = u - v := by
      have h1 := hLA x
      rw [hx] at h1
      exact h1.symm
    have hnorm0 : (u - v) ⬝ᵥ (u - v) = 0 := by
      calc (u - v) ⬝ᵥ (u - v)
          = (u - v) ⬝ᵥ (A *ᵥ x.ofLp) := by rw [hAu]
        _ = (Aᵀ *ᵥ (u - v)) ⬝ᵥ x.ofLp := by
            rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
        _ = 0 := by rw [h0, zero_dotProduct]
    have hall0 : u - v = 0 := by
      ext j
      have hnn : ∀ s : Fin q, 0 ≤ (u - v) s * (u - v) s := fun s => mul_self_nonneg _
      have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => hnn s).mp hnorm0 j
        (Finset.mem_univ j)
      exact mul_self_eq_zero.mp hj0
    exact sub_eq_zero.mp hall0
  · intro hinj y
    have hAA_pd : (A * Aᵀ).PosDef := by
      have hp := Matrix.PosDef.one.conjTranspose_mul_mul_same hinj
      simpa [conjTranspose_eq_transpose_of_trivial] using hp
    have hdet : IsUnit (A * Aᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hAA_pd.isUnit
    let x : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (Aᵀ *ᵥ ((A * Aᵀ)⁻¹ *ᵥ y.ofLp))
    refine ⟨x, ?_⟩
    ext j
    have hx_eq := congrFun (hLA x) j
    rw [hx_eq]
    dsimp [x]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mulVec]

private lemma quadForm_abs_le_frobenius_mul_norm_sq {k : ℕ}
    (A : Matrix (Fin k) (Fin k) ℝ) (u : EuclideanSpace ℝ (Fin k)) :
    |u.ofLp ⬝ᵥ (A *ᵥ u.ofLp)| ≤ ‖A‖ * ‖u‖ ^ 2 := by
  have hcs_row : ∀ a : Fin k,
      (∑ b : Fin k, |A a b| * |u b|) ^ 2 ≤
        (∑ b : Fin k, |A a b| ^ 2) * (∑ b : Fin k, |u b| ^ 2) :=
    fun a => Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) Finset.univ
      (fun b => |A a b|) (fun b => |u b|)
  have hu_sq : ∑ b : Fin k, |u b| ^ 2 = ‖u‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs]
  have hrow_le : ∀ a : Fin k,
      ∑ b : Fin k, |A a b| * |u b| ≤ Real.sqrt (∑ b : Fin k, |A a b| ^ 2) * ‖u‖ := by
    intro a
    have h1 := hcs_row a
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
    _ = ∑ a : Fin k, |u a| * |(A *ᵥ u.ofLp) a| := by
        refine Finset.sum_congr rfl fun a _ => abs_mul _ _
    _ ≤ ∑ a : Fin k, |u a| * (∑ b : Fin k, |A a b| * |u b|) := by
        refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        calc |∑ b : Fin k, A a b * u b|
            ≤ ∑ b : Fin k, |A a b * u b| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ b : Fin k, |A a b| * |u b| := Finset.sum_congr rfl fun _ _ => abs_mul _ _
    _ ≤ ∑ a : Fin k, |u a| * (Real.sqrt (∑ b : Fin k, |A a b| ^ 2) * ‖u‖) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hrow_le a) (abs_nonneg _)
    _ = (∑ a : Fin k, |u a| * Real.sqrt (∑ b : Fin k, |A a b| ^ 2)) * ‖u‖ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ (‖u‖ * ‖A‖) * ‖u‖ := mul_le_mul_of_nonneg_right houter_le (norm_nonneg u)
    _ = ‖A‖ * ‖u‖ ^ 2 := by ring

private lemma exists_posDef_lower_eigenbound {k : ℕ} {W : Matrix (Fin k) (Fin k) ℝ}
    (hW : W.PosDef) :
    ∃ lam0 : ℝ, 0 < lam0 ∧ ∀ u : EuclideanSpace ℝ (Fin k),
      lam0 * ‖u‖ ^ 2 ≤ u.ofLp ⬝ᵥ (W *ᵥ u.ofLp) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨1, zero_lt_one, fun u => ?_⟩
    have hu0 : u = 0 := Subsingleton.elim _ _
    simp [hu0]
  · let qf : EuclideanSpace ℝ (Fin k) → ℝ := fun u => u.ofLp ⬝ᵥ (W *ᵥ u.ofLp)
    have hqf_cont : Continuous qf := by
      simp only [qf, dotProduct, Matrix.mulVec]
      exact continuous_finsetSum Finset.univ fun a _ =>
        (PiLp.continuous_apply 2 _ a).mul
          (continuous_finsetSum Finset.univ fun b _ =>
            continuous_const.mul (PiLp.continuous_apply 2 _ b))
    let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1
    have hS_comp : IsCompact S := isCompact_sphere 0 1
    have hS_ne : S.Nonempty := by
      let e₀ : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single ⟨0, hk⟩ 1
      refine ⟨e₀, ?_⟩
      simp [S, e₀]
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := hS_comp.exists_isMinOn hS_ne hqf_cont.continuousOn
    have hu₀_norm : ‖u₀‖ = 1 := by simpa [S] using hu₀_mem
    have hu₀_ne : u₀.ofLp ≠ 0 := by
      intro h0
      have : u₀ = 0 := by ext a; exact congrFun h0 a
      simp [this] at hu₀_norm
    have hlam_pos : 0 < qf u₀ := by
      simpa [qf, star_trivial] using hW.dotProduct_mulVec_pos hu₀_ne
    refine ⟨qf u₀, hlam_pos, fun u => ?_⟩
    by_cases hu : u = 0
    · simp [hu, qf]
    · have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
      let v : EuclideanSpace ℝ (Fin k) := (‖u‖)⁻¹ • u
      have hv_mem : v ∈ S := by
        simp [S, v, norm_smul, inv_mul_cancel₀ hun.ne']
      have hmin_v : qf u₀ ≤ qf v := hu₀_min hv_mem
      have hqf_scale : qf v = (‖u‖ ^ 2)⁻¹ * qf u := by
        dsimp [qf, v]
        change ((‖u‖)⁻¹ • u.ofLp) ⬝ᵥ (W *ᵥ ((‖u‖)⁻¹ • u.ofLp)) = _
        rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        ring
      rw [hqf_scale] at hmin_v
      have hsq_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos hun
      calc qf u₀ * ‖u‖ ^ 2
          ≤ ((‖u‖ ^ 2)⁻¹ * qf u) * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right hmin_v hsq_pos.le
        _ = qf u * ((‖u‖ ^ 2)⁻¹ * ‖u‖ ^ 2) := by ring
        _ = qf u := by rw [inv_mul_cancel₀ hsq_pos.ne', mul_one]

private lemma posDef_and_quadForm_sandwich_of_close {k : ℕ}
    {W M : Matrix (Fin k) (Fin k) ℝ} {lam0 : ℝ}
    (hM_herm : M.IsHermitian)
    (hlam_pos : 0 < lam0)
    (hW_lb : ∀ u : EuclideanSpace ℝ (Fin k), lam0 * ‖u‖ ^ 2 ≤ u.ofLp ⬝ᵥ (W *ᵥ u.ofLp))
    (hclose : ‖M - W‖ ≤ lam0 / 2) :
    M.PosDef ∧
      ∀ u : EuclideanSpace ℝ (Fin k),
        (lam0 / 2) * ‖u‖ ^ 2 ≤ u.ofLp ⬝ᵥ (M *ᵥ u.ofLp) ∧
          u.ofLp ⬝ᵥ (M *ᵥ u.ofLp) ≤ (‖W‖ + lam0 / 2) * ‖u‖ ^ 2 := by
  have hbounds : ∀ u : EuclideanSpace ℝ (Fin k),
      (lam0 / 2) * ‖u‖ ^ 2 ≤ u.ofLp ⬝ᵥ (M *ᵥ u.ofLp) ∧
        u.ofLp ⬝ᵥ (M *ᵥ u.ofLp) ≤ (‖W‖ + lam0 / 2) * ‖u‖ ^ 2 := by
    intro u
    have hsplit : u.ofLp ⬝ᵥ (M *ᵥ u.ofLp) =
        u.ofLp ⬝ᵥ (W *ᵥ u.ofLp) + u.ofLp ⬝ᵥ ((M - W) *ᵥ u.ofLp) := by
      rw [Matrix.sub_mulVec, dotProduct_sub, add_sub_cancel]
    have herr := quadForm_abs_le_frobenius_mul_norm_sq (M - W) u
    have herr' : |u.ofLp ⬝ᵥ ((M - W) *ᵥ u.ofLp)| ≤ (lam0 / 2) * ‖u‖ ^ 2 :=
      herr.trans (mul_le_mul_of_nonneg_right hclose (sq_nonneg ‖u‖))
    have hW_ub := (le_abs_self _).trans (quadForm_abs_le_frobenius_mul_norm_sq W u)
    have hlb_W := hW_lb u
    obtain ⟨h1, h2⟩ := abs_le.mp herr'
    constructor <;> linarith
  refine ⟨Matrix.PosDef.of_dotProduct_mulVec_pos hM_herm fun x hx => ?_, hbounds⟩
  let u : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 x
  have hu_ne : u ≠ 0 := fun h0 => hx (funext fun a => congrArg (fun v => v a) h0)
  have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
  have hlb := (hbounds u).1
  rw [star_trivial]
  exact lt_of_lt_of_le (mul_pos (half_pos hlam_pos) hu_pos) hlb

private lemma lagrange_kkt_elimination {k q : ℕ}
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)}
    {β bhat x₀ : EuclideanSpace ℝ (Fin k)}
    {W₀ : Matrix (Fin k) (Fin k) ℝ} {R : Matrix (Fin k) (Fin q) ℝ} {n : ℕ}
    (hn : 1 ≤ n)
    (hW₀ : W₀.PosDef)
    (hx₀_feas : r x₀ = 0)
    (hx₀_min : ∀ b : EuclideanSpace ℝ (Fin k), r b = 0 →
      mdCriterion n W₀ bhat.ofLp x₀.ofLp ≤ mdCriterion n W₀ bhat.ofLp b.ofLp)
    (hr_strict : HasStrictFDerivAt r (fderiv ℝ r x₀) x₀)
    (hr_surj : Function.Surjective (fderiv ℝ r x₀))
    (hHR_unit : IsUnit (Rᵀ * W₀⁻¹ * Ch07.gradTransposed r x₀)) :
    let R_x₀ := Ch07.gradTransposed r x₀
    let H_n := Rᵀ * W₀⁻¹ * R_x₀
    (x₀ - β).ofLp =
      (1 - W₀⁻¹ * R_x₀ * H_n⁻¹ * Rᵀ) *ᵥ (bhat - β).ofLp +
        (W₀⁻¹ * R_x₀ * H_n⁻¹) *ᵥ (Rᵀ *ᵥ (x₀ - β).ofLp) := by
  dsimp only
  set Dr_x₀ := fderiv ℝ r x₀
  set R_x₀ := Ch07.gradTransposed r x₀
  set H_n := Rᵀ * W₀⁻¹ * R_x₀
  have hW₀_symm : W₀ᵀ = W₀ := by
    simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hW₀.isHermitian
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let L_W : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    ProbabilityTheory.matrixToEuclideanCLMRect W₀
  let φ : EuclideanSpace ℝ (Fin k) → ℝ := fun b => ⟪b - bhat, L_W (b - bhat)⟫
  have hmd_eq_φ : ∀ b : EuclideanSpace ℝ (Fin k),
      mdCriterion n W₀ bhat.ofLp b.ofLp = (n : ℝ) * φ b := by
    intro b
    dsimp [mdCriterion, φ, L_W]
    congr 1
    rw [PiLp.inner_apply]
    simp only [ProbabilityTheory.ofLp_matrixToEuclideanCLMRect, PiLp.sub_apply]
    have hneg : bhat.ofLp - b.ofLp = -(b.ofLp - bhat.ofLp) := by abel
    rw [hneg, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
    simp only [dotProduct, Matrix.mulVec, Pi.sub_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hextr : IsLocalExtrOn φ {x | r x = r x₀} x₀ := by
    refine Or.inl (eventually_nhdsWithin_of_forall fun b hb => ?_)
    have hb0 : r b = 0 := hb.trans hx₀_feas
    have hle := hx₀_min b hb0
    rw [hmd_eq_φ x₀, hmd_eq_φ b] at hle
    exact le_of_mul_le_mul_left hle hn_pos
  have hf₁ : HasStrictFDerivAt (fun b => b - bhat) (ContinuousLinearMap.id ℝ _) x₀ :=
    (hasStrictFDerivAt_id x₀).sub_const bhat
  have hf₂ : HasStrictFDerivAt (fun b => L_W (b - bhat))
      (L_W.comp (ContinuousLinearMap.id ℝ _)) x₀ :=
    L_W.hasStrictFDerivAt.comp x₀ hf₁
  have hφ_strict := hf₁.inner ℝ hf₂
  obtain ⟨Λ, Λ₀, hΛ_ne, hΛ_eq⟩ :=
    hextr.exists_linear_map_of_hasStrictFDerivAt hr_strict hφ_strict
  have hΛ₀_ne : Λ₀ ≠ 0 := by
    intro h0
    apply hΛ_ne
    refine Prod.ext ?_ h0
    ext y
    obtain ⟨x, rfl⟩ := hr_surj y
    have hx := hΛ_eq x
    simpa [h0] using hx
  let μ : Fin q → ℝ := fun j => -(Λ (EuclideanSpace.single j 1)) / (2 * Λ₀)
  have hfoc : W₀ *ᵥ (x₀ - bhat).ofLp = R_x₀ *ᵥ μ := by
    ext i
    let e_i : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single i 1
    have h1 := hΛ_eq e_i
    have hφ'_ei : ((fderivInnerCLM ℝ (x₀ - bhat, L_W (x₀ - bhat))).comp
        ((ContinuousLinearMap.id ℝ _).prod (L_W.comp (ContinuousLinearMap.id ℝ _)))) e_i =
        2 * (W₀ *ᵥ (x₀ - bhat).ofLp) i := by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply]
      have ht1 : ⟪x₀ - bhat, L_W e_i⟫ = (W₀ *ᵥ (x₀ - bhat).ofLp) i := by
        rw [PiLp.inner_apply]
        simp only [L_W, e_i, ProbabilityTheory.ofLp_matrixToEuclideanCLMRect, Matrix.mulVec,
          dotProduct, PiLp.single_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hcol : (∑ x : Fin k, W₀ a x * if x = i then (1 : ℝ) else 0) = W₀ a i := by
          simp
        rw [hcol]
        have hsym := congrArg (fun M => M i a) hW₀_symm
        simp only [Matrix.transpose_apply] at hsym
        rw [hsym, mul_comm]
      have ht2 : ⟪e_i, L_W (x₀ - bhat)⟫ = (W₀ *ᵥ (x₀ - bhat).ofLp) i := by
        rw [PiLp.inner_apply]
        simp only [L_W, e_i, ProbabilityTheory.ofLp_matrixToEuclideanCLMRect, Matrix.mulVec,
          dotProduct, PiLp.single_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
        rw [Finset.sum_eq_single i]
        · simp
        · intro a _ ha; simp [ha]
        · intro hnc; exact False.elim (hnc (Finset.mem_univ _))
      rw [ht1, ht2]; ring
    have hDr_basis : Dr_x₀ e_i =
        ∑ j : Fin q, clmToMatrix Dr_x₀ j i • EuclideanSpace.single j (1 : ℝ) := by
      ext j
      have hsum_j : ∀ (s_fin : Finset (Fin q)) (f : Fin q → EuclideanSpace ℝ (Fin q)),
          (∑ s ∈ s_fin, f s) j = ∑ s ∈ s_fin, f s j := by
        intro s_fin f
        induction s_fin using Finset.induction_on with
        | empty => rfl
        | insert x t hx ih => simp [Finset.sum_insert hx, ih]
      rw [hsum_j Finset.univ _, Finset.sum_eq_single j]
      · simp [clmToMatrix_apply, e_i]
      · intro s _ hs; simp [hs.symm]
      · intro hnc; exact False.elim (hnc (Finset.mem_univ _))
    have hΛ_ei : Λ (Dr_x₀ e_i) = ∑ j : Fin q, R_x₀ i j * Λ (EuclideanSpace.single j 1) := by
      rw [hDr_basis, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul]
      rfl
    rw [hφ'_ei, smul_eq_mul] at h1
    have h2Λ₀ : 2 * Λ₀ ≠ 0 := mul_ne_zero two_ne_zero hΛ₀_ne
    have hsum_μ : (R_x₀ *ᵥ μ) i = -(Λ (Dr_x₀ e_i)) / (2 * Λ₀) := by
      rw [hΛ_ei]
      simp only [Matrix.mulVec, dotProduct, μ]
      have hpull : ∑ x : Fin q, R_x₀ i x * (-Λ (EuclideanSpace.single x 1) / (2 * Λ₀)) =
          (∑ x : Fin q, -(R_x₀ i x * Λ (EuclideanSpace.single x 1))) / (2 * Λ₀) := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun x _ => by ring
      rw [hpull, Finset.sum_neg_distrib, neg_div]
    rw [hsum_μ]
    field_simp [h2Λ₀]
    linarith
  -- Eliminate μ using invertibility of W₀ and H_n = Rᵀ * W₀⁻¹ * R_x₀
  have hW₀_unit : IsUnit W₀.det := (Matrix.isUnit_iff_isUnit_det W₀).mp hW₀.isUnit
  have hH_unit : IsUnit H_n.det := (Matrix.isUnit_iff_isUnit_det H_n).mp hHR_unit
  have hdiff_bhat : (x₀ - bhat).ofLp = (W₀⁻¹ * R_x₀) *ᵥ μ := by
    have h1 : W₀⁻¹ *ᵥ (W₀ *ᵥ (x₀ - bhat).ofLp) = (x₀ - bhat).ofLp := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul W₀ hW₀_unit, Matrix.one_mulVec]
    rw [← h1, hfoc, Matrix.mulVec_mulVec]
  have hsplit_β : (x₀ - bhat).ofLp = (x₀ - β).ofLp - (bhat - β).ofLp := by
    ext a; simp
  have hH_μ : H_n *ᵥ μ = Rᵀ *ᵥ (x₀ - β).ofLp - Rᵀ *ᵥ (bhat - β).ofLp := by
    calc H_n *ᵥ μ
        = Rᵀ *ᵥ ((W₀⁻¹ * R_x₀) *ᵥ μ) := by
          dsimp [H_n]; rw [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = Rᵀ *ᵥ ((x₀ - β).ofLp - (bhat - β).ofLp) := by rw [← hdiff_bhat, hsplit_β]
      _ = Rᵀ *ᵥ (x₀ - β).ofLp - Rᵀ *ᵥ (bhat - β).ofLp := Matrix.mulVec_sub _ _ _
  have hμ_eq : μ = H_n⁻¹ *ᵥ (Rᵀ *ᵥ (x₀ - β).ofLp - Rᵀ *ᵥ (bhat - β).ofLp) := by
    have h1 : H_n⁻¹ *ᵥ (H_n *ᵥ μ) = μ := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul H_n hH_unit, Matrix.one_mulVec]
    rw [← h1, hH_μ]
  have hx₀_β : (x₀ - β).ofLp = (bhat - β).ofLp + (W₀⁻¹ * R_x₀) *ᵥ μ := by
    ext a
    have ha := congrFun (hsplit_β.symm.trans hdiff_bhat) a
    simp only [Pi.sub_apply, Pi.add_apply] at ha ⊢
    linarith
  conv_lhs => rw [hx₀_β, hμ_eq]
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
  ext a
  simp only [Pi.add_apply, Pi.sub_apply, Matrix.mul_assoc]
  ring

private lemma nonlinear_md_consistency_and_clt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k q : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {What : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ} {W : Matrix (Fin k) (Fin k) ℝ}
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)}
    {βtilde : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h7 : Ch07.Assumption7_2 P Y X)
    (h82 : Assumption8_2 P What W)
    (h83 : Assumption8_3 r (Ch07.projCoef P (Y 0) (X 0)))
    (h_aem : ∀ n, AEMeasurable (βtilde n) P)
    (h_feas : ∀ n ω, r (βtilde n ω) = 0)
    (h_min : ∀ n ω (b : EuclideanSpace ℝ (Fin k)), r b = 0 →
      mdCriterion n (What n ω) (Ch07.olsEstimator Y X n ω).ofLp (βtilde n ω).ofLp ≤
        mdCriterion n (What n ω) (Ch07.olsEstimator Y X n ω).ofLp b.ofLp) :
    let β := Ch07.projCoef P (Y 0) (X 0)
    let V := Ch07.asympVarBeta P (Y 0) (X 0)
    let R := Ch07.gradTransposed r β
    TendstoInMeasure P βtilde atTop (fun _ => β) ∧
      ∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
        {Z : Ω' → EuclideanSpace ℝ (Fin k)},
        HasLaw Z (multivariateGaussian 0 (mdAsympVar V W R)) P' →
        TendstoInDistribution
          (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (βtilde n ω - β))
          atTop Z (fun _ => P) P' := by
  dsimp only
  set β := Ch07.projCoef P (Y 0) (X 0)
  set V := Ch07.asympVarBeta P (Y 0) (X 0)
  set Dr := fderiv ℝ r β
  set R := Ch07.gradTransposed r β
  have hR_inj : Function.Injective R.mulVec :=
    (surjective_iff_injective_transpose_clmToMatrix Dr).mp h83.surjective_fderiv
  -- Step 1: Compactness-free quadratic sandwich, consistency β̃ →p β, and √n-tightness
  obtain ⟨lam0, hlam_pos, hW_lb⟩ := exists_posDef_lower_eigenbound h82.posDef_W
  have hWhat_mat : TendstoInMeasure P What atTop (fun _ => W) :=
    Ch07.tendstoInMeasure_matrix_iff_entry.mpr h82.tendstoInMeasure_What
  have hW_bad : Tendsto (fun n => P {ω | lam0 / 2 ≤ ‖What n ω - W‖}) atTop (𝓝 0) :=
    (tendstoInMeasure_iff_norm.mp hWhat_mat) (lam0 / 2) (half_pos hlam_pos)
  set C_κ : ℝ := 1 + Real.sqrt ((‖W‖ + lam0 / 2) / (lam0 / 2))
  have hCκ_pos : 0 < C_κ := by
    have hnn : 0 ≤ Real.sqrt ((‖W‖ + lam0 / 2) / (lam0 / 2)) := Real.sqrt_nonneg _
    dsimp [C_κ]
    linarith
  have hbound_on_good : ∀ {n : ℕ} {ω : Ω}, 1 ≤ n → ‖What n ω - W‖ < lam0 / 2 →
      ‖βtilde n ω - β‖ ≤ C_κ * ‖Ch07.olsEstimator Y X n ω - β‖ := by
    intro n ω hn hclose
    obtain ⟨_, hsw⟩ := posDef_and_quadForm_sandwich_of_close
      (h82.isHermitian_What n ω) hlam_pos hW_lb hclose.le
    set bhat := Ch07.olsEstimator Y X n ω
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hJ_le := h_min n ω β h83.zero_at
    dsimp only [mdCriterion] at hJ_le
    have hq_le : (bhat.ofLp - (βtilde n ω).ofLp) ⬝ᵥ
        (What n ω *ᵥ (bhat.ofLp - (βtilde n ω).ofLp)) ≤
        (bhat.ofLp - β.ofLp) ⬝ᵥ (What n ω *ᵥ (bhat.ofLp - β.ofLp)) :=
      le_of_mul_le_mul_left hJ_le hn_pos
    have hlb := (hsw (bhat - βtilde n ω)).1
    have hub := (hsw (bhat - β)).2
    have hsq_le : ‖bhat - βtilde n ω‖ ^ 2 ≤
        ((‖W‖ + lam0 / 2) / (lam0 / 2)) * ‖bhat - β‖ ^ 2 := by
      have hhalf_pos : 0 < lam0 / 2 := half_pos hlam_pos
      rw [div_mul_eq_mul_div, le_div_iff₀ hhalf_pos]
      have h1 : (lam0 / 2) * ‖bhat - βtilde n ω‖ ^ 2 ≤
          (‖W‖ + lam0 / 2) * ‖bhat - β‖ ^ 2 := by
        simpa using hlb.trans (hq_le.trans hub)
      linarith
    have hnorm_le : ‖bhat - βtilde n ω‖ ≤
        Real.sqrt ((‖W‖ + lam0 / 2) / (lam0 / 2)) * ‖bhat - β‖ := by
      have h1 := Real.sqrt_le_sqrt hsq_le
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (norm_nonneg _)] at h1
    calc ‖βtilde n ω - β‖
        = ‖(βtilde n ω - bhat) + (bhat - β)‖ := by congr 1; abel
      _ ≤ ‖βtilde n ω - bhat‖ + ‖bhat - β‖ := norm_add_le _ _
      _ = ‖bhat - βtilde n ω‖ + ‖bhat - β‖ := by rw [norm_sub_rev]
      _ ≤ Real.sqrt ((‖W‖ + lam0 / 2) / (lam0 / 2)) * ‖bhat - β‖ + ‖bhat - β‖ := by linarith
      _ = C_κ * ‖bhat - β‖ := by dsimp [C_κ]; ring
  -- Consistency: βtilde →p β
  have hβ_inm := (Ch07.theorem_7_1 h7.toAssumption7_1).2.2.2.2
  have hβtilde_inm : TendstoInMeasure P βtilde atTop (fun _ => β) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hols_tail := (tendstoInMeasure_iff_norm.mp hβ_inm) (ε / C_κ) (div_pos hε hCκ_pos)
    have hsum_zero : Tendsto
        (fun n => P {ω | lam0 / 2 ≤ ‖What n ω - W‖} +
          P {ω | ε / C_κ ≤ ‖Ch07.olsEstimator Y X n ω - β‖})
        atTop (𝓝 0) := by
      simpa using Tendsto.add hW_bad hols_tail
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_zero
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine (measure_mono ?_).trans (measure_union_le _ _)
    intro ω hω
    by_cases hW_ω : lam0 / 2 ≤ ‖What n ω - W‖
    · exact Or.inl hW_ω
    · refine Or.inr ?_
      have hb := hbound_on_good hn (not_le.mp hW_ω)
      have hε_le : ε ≤ ‖Ch07.olsEstimator Y X n ω - β‖ * C_κ := by
        rw [mul_comm]
        exact (show ε ≤ ‖βtilde n ω - β‖ from hω).trans hb
      exact (div_le_iff₀ hCκ_pos).mpr hε_le
  refine ⟨hβtilde_inm, ?_⟩
  -- √n-tightness: √n • (βtilde - β) = O_p(1)
  let P_lim : Measure (EuclideanSpace ℝ (Fin k)) := multivariateGaussian 0 V
  have hξ_law : HasLaw (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) P_lim P_lim :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hols_clt := Ch07.theorem_7_3 h7 hξ_law
  have hols_tight : BoundedInProbability (fun _ : ℕ => P)
      (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (Ch07.olsEstimator Y X n ω - β)) atTop 1 :=
    Hansen_PSE.Ch08.result_8_14_distributional_convergence_implies hols_clt
  have htilde_tight_ev : ∀ {η_r : ℝ}, 0 < η_r →
      ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ᶠ (n : ℕ) in atTop,
        P {ω | M₁ < ‖Real.sqrt (n : ℝ) • (βtilde n ω - β)‖} ≤ ENNReal.ofReal η_r := by
    intro η_r hη_r
    have hη4 : 0 < η_r / 4 := by linarith
    have hη2 : 0 < η_r / 2 := half_pos hη_r
    obtain ⟨M₀, hM₀_nn, hls⟩ := hols_tight (η_r / 4) hη4
    have hlt_24 : ENNReal.ofReal (η_r / 4) < ENNReal.ofReal (η_r / 2) :=
      (ENNReal.ofReal_lt_ofReal_iff hη2).mpr (by linarith)
    have hols_ev : ∀ᶠ (n : ℕ) in atTop,
        P {ω | M₀ < ‖Real.sqrt (n : ℝ) • (Ch07.olsEstimator Y X n ω - β)‖} <
          ENNReal.ofReal (η_r / 2) := by
      refine (eventually_lt_of_limsup_lt (hls.trans_lt hlt_24)).mono fun n hn => ?_
      simpa using hn
    have hW_ev : ∀ᶠ (n : ℕ) in atTop,
        P {ω | lam0 / 2 ≤ ‖What n ω - W‖} < ENNReal.ofReal (η_r / 2) :=
      hW_bad.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη2))
    refine ⟨C_κ * M₀, mul_nonneg hCκ_pos.le hM₀_nn, ?_⟩
    filter_upwards [eventually_ge_atTop 1, hols_ev, hW_ev] with n hn h1 h2
    have hsub : {ω | C_κ * M₀ < ‖Real.sqrt (n : ℝ) • (βtilde n ω - β)‖} ⊆
        {ω | lam0 / 2 ≤ ‖What n ω - W‖} ∪
          {ω | M₀ < ‖Real.sqrt (n : ℝ) • (Ch07.olsEstimator Y X n ω - β)‖} := by
      intro ω hω
      by_cases hW_ω : lam0 / 2 ≤ ‖What n ω - W‖
      · exact Or.inl hW_ω
      · refine Or.inr ?_
        have hb := hbound_on_good hn (not_le.mp hW_ω)
        have hsn_nn : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
        have hmul_b : ‖Real.sqrt (n : ℝ) • (βtilde n ω - β)‖ ≤
            C_κ * ‖Real.sqrt (n : ℝ) • (Ch07.olsEstimator Y X n ω - β)‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hsn_nn]
          calc Real.sqrt (n : ℝ) * ‖βtilde n ω - β‖
              ≤ Real.sqrt (n : ℝ) * (C_κ * ‖Ch07.olsEstimator Y X n ω - β‖) :=
                mul_le_mul_of_nonneg_left hb hsn_nn
            _ = C_κ * (Real.sqrt (n : ℝ) * ‖Ch07.olsEstimator Y X n ω - β‖) := by ring
        exact lt_of_mul_lt_mul_left (hω.trans_le hmul_b) hCκ_pos.le
    calc P {ω | C_κ * M₀ < ‖Real.sqrt (n : ℝ) • (βtilde n ω - β)‖}
        ≤ P {ω | lam0 / 2 ≤ ‖What n ω - W‖} +
            P {ω | M₀ < ‖Real.sqrt (n : ℝ) • (Ch07.olsEstimator Y X n ω - β)‖} :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal (η_r / 2) + ENNReal.ofReal (η_r / 2) := add_le_add h2.le h1.le
      _ = ENNReal.ofReal η_r := by
          rw [← ENNReal.ofReal_add hη2.le hη2.le, add_halves]
  -- Step 2: Fréchet linearization Dr (√n (βtilde - β)) →p 0 without coordinatewise MVT
  have hDr_inm : TendstoInMeasure P
      (fun (n : ℕ) ω => Dr (Real.sqrt (n : ℝ) • (βtilde n ω - β))) atTop (fun _ => 0) := by
    have hfderiv : HasFDerivAt r Dr β :=
      (h83.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt
    have hlittle := hfderiv.isLittleO
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    refine ENNReal.tendsto_atTop_zero.mpr fun η hη => ?_
    rcases eq_or_ne η ⊤ with rfl | hη_top
    · exact ⟨0, fun _ _ => le_top⟩
    have hη_pos : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hη_top
    have hη2_pos : 0 < η.toReal / 2 := half_pos hη_pos
    have hη2 : (0 : ℝ≥0∞) < ENNReal.ofReal (η.toReal / 2) := ENNReal.ofReal_pos.mpr hη2_pos
    obtain ⟨M₁, hM₁_nn, hM₁_ev⟩ := htilde_tight_ev hη2_pos
    set M₂ : ℝ := M₁ + 1
    have hM₂_pos : 0 < M₂ := by dsimp [M₂]; linarith
    have hc_pos : 0 < ε / M₂ := div_pos hε hM₂_pos
    have hball_mem : {x : EuclideanSpace ℝ (Fin k) |
        ‖r x - r β - Dr (x - β)‖ ≤ (ε / M₂) * ‖x - β‖} ∈ 𝓝 β :=
      hlittle.bound hc_pos
    obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.mem_nhds_iff.mp hball_mem
    have hcons_ev := ((tendstoInMeasure_iff_norm.mp hβtilde_inm) δ₀ hδ₀_pos).eventually
      (gt_mem_nhds hη2)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hM₁_ev.and hcons_ev)
    refine ⟨N₁, fun n hn => ?_⟩
    obtain ⟨htight_n, hcons_n⟩ := hN₁ n hn
    have hsub : {ω | ε ≤ ‖Dr (Real.sqrt (n : ℝ) • (βtilde n ω - β)) - 0‖} ⊆
        {ω | M₁ < ‖Real.sqrt (n : ℝ) • (βtilde n ω - β)‖} ∪
          {ω | δ₀ ≤ ‖βtilde n ω - β‖} := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred, not_or, not_lt, not_le] at hnot
      obtain ⟨ht_ω, hd_ω⟩ := hnot
      have hmem_ball : βtilde n ω ∈ Metric.ball β δ₀ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hd_ω
      have hrem_le : ‖r (βtilde n ω) - r β - Dr (βtilde n ω - β)‖ ≤
          (ε / M₂) * ‖βtilde n ω - β‖ := hδ₀_sub hmem_ball
      have hDr_eq : Dr (βtilde n ω - β) = -(r (βtilde n ω) - r β - Dr (βtilde n ω - β)) := by
        rw [h_feas n ω, h83.zero_at, sub_self, zero_sub, neg_neg]
      have hDr_bound : ‖Dr (βtilde n ω - β)‖ ≤ (ε / M₂) * ‖βtilde n ω - β‖ := by
        rw [hDr_eq, norm_neg]; exact hrem_le
      have hsn_nn : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
      have hscaled_le : ‖Dr (Real.sqrt (n : ℝ) • (βtilde n ω - β))‖ ≤ (ε / M₂) * M₁ := by
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hsn_nn]
        calc Real.sqrt (n : ℝ) * ‖Dr (βtilde n ω - β)‖
            ≤ Real.sqrt (n : ℝ) * ((ε / M₂) * ‖βtilde n ω - β‖) :=
              mul_le_mul_of_nonneg_left hDr_bound hsn_nn
          _ = (ε / M₂) * ‖Real.sqrt (n : ℝ) • (βtilde n ω - β)‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hsn_nn]; ring
          _ ≤ (ε / M₂) * M₁ := mul_le_mul_of_nonneg_left ht_ω hc_pos.le
      have hlt_ε : (ε / M₂) * M₁ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hM₂_pos]
        dsimp [M₂]
        linarith
      have hge_ε : ε ≤ ‖Dr (Real.sqrt (n : ℝ) • (βtilde n ω - β))‖ := by
        simpa using hω
      linarith
    calc P {ω | ε ≤ ‖Dr (Real.sqrt (n : ℝ) • (βtilde n ω - β)) - 0‖}
        ≤ P {ω | M₁ < ‖Real.sqrt (n : ℝ) • (βtilde n ω - β)‖} +
            P {ω | δ₀ ≤ ‖βtilde n ω - β‖} :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal (η.toReal / 2) + ENNReal.ofReal (η.toReal / 2) :=
          add_le_add htight_n hcons_n.le
      _ = ENNReal.ofReal η.toReal := by
          rw [← ENNReal.ofReal_add hη2_pos.le hη2_pos.le, add_halves]
      _ ≤ η := ENNReal.ofReal_toReal_le
  -- Step 3: Local C¹ + LICQ neighborhood and Lagrange KKT elimination
  have hcont_fderiv : ContinuousAt (fderiv ℝ r) β :=
    h83.contDiffAt.continuousAt_fderiv (by norm_num)
  have hev_cd : ∀ᶠ x in 𝓝 β, ContDiffAt ℝ 1 r x :=
    h83.contDiffAt.eventually (by simp)
  -- Continuity of det((gradTransposed r x)ᵀ * gradTransposed r x) > 0 at β gives LICQ near β
  have hRR_pos : 0 < (Rᵀ * R).det := by
    have hp := posDef_quad_sandwich (M := (1 : Matrix (Fin k) (Fin k) ℝ)) Matrix.PosDef.one hR_inj
    rw [Matrix.mul_one] at hp
    exact hp.det_pos
  have hRR_cont : ContinuousAt
      (fun x : EuclideanSpace ℝ (Fin k) =>
        ((Ch07.gradTransposed r x)ᵀ * Ch07.gradTransposed r x).det) β := by
    have hmat_cont : ContinuousAt (fun x => Ch07.gradTransposed r x) β := by
      refine continuousAt_pi.mpr fun a => continuousAt_pi.mpr fun j => ?_
      exact (continuous_clmToMatrix_apply j a).continuousAt.comp hcont_fderiv
    have hmatT_cont : ContinuousAt (fun x => (Ch07.gradTransposed r x)ᵀ) β := by
      refine continuousAt_pi.mpr fun j => continuousAt_pi.mpr fun a => ?_
      exact (continuous_clmToMatrix_apply j a).continuousAt.comp hcont_fderiv
    exact continuous_id.matrix_det.continuousAt.comp
      (continuousAt_matrix_mul hmatT_cont hmat_cont)
  have hev_licq : ∀ᶠ x in 𝓝 β, Function.Surjective (fderiv ℝ r x) := by
    have hev_det := hRR_cont.eventually (lt_mem_nhds hRR_pos)
    refine hev_det.mono fun x hx => ?_
    rw [surjective_iff_injective_transpose_clmToMatrix]
    intro u v huv
    have h0 : Ch07.gradTransposed r x *ᵥ (u - v) = 0 := by
      dsimp [Ch07.gradTransposed]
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
  -- R̂_n := gradTransposed r (βtilde n ω) →p R and is AEMeasurable
  let Rhat : ℕ → Ω → Matrix (Fin k) (Fin q) ℝ := fun n ω => Ch07.gradTransposed r (βtilde n ω)
  have hRhat_inm : TendstoInMeasure P Rhat atTop (fun _ => R) := by
    rw [Ch07.tendstoInMeasure_matrix_iff_entry]
    intro a j
    have hcont_aj : ContinuousAt (fun x => clmToMatrix (fderiv ℝ r x) j a) β :=
      (continuous_clmToMatrix_apply j a).continuousAt.comp hcont_fderiv
    exact tendstoInMeasure_comp_continuousAt_const
      (h := fun x => clmToMatrix (fderiv ℝ r x) j a) hcont_aj hβtilde_inm
  have hRhat_aem : ∀ n, AEMeasurable (Rhat n) P := fun n =>
    AEMeasurable.of_eval fun a => AEMeasurable.of_eval fun j =>
      (measurable_clmToMatrix_fderiv_apply r j a).comp_aemeasurable (h_aem n)
  -- Matrices Ĥ_n = Rᵀ What_n⁻¹ R̂_n →p H₀ = Rᵀ W⁻¹ R (PosDef), Ĝ_n = What_n⁻¹ R̂_n Ĥ_n⁻¹, P̂_n = 1 - Ĝ_n Rᵀ
  let Hhat : ℕ → Ω → Matrix (Fin q) (Fin q) ℝ := fun n ω => Rᵀ * (What n ω)⁻¹ * Rhat n ω
  set H₀ : Matrix (Fin q) (Fin q) ℝ := Rᵀ * W⁻¹ * R
  have hH₀_pd : H₀.PosDef := posDef_quad_sandwich h82.posDef_W.inv hR_inj
  have hWinv_inm : TendstoInMeasure P (fun n ω => (What n ω)⁻¹) atTop (fun _ => W⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (Ch07.continuousAt_inv_of_posDef h82.posDef_W)
      hWhat_mat
  have hHhat_inm : TendstoInMeasure P Hhat atTop (fun _ => H₀) := by
    let hMap : Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin q) ℝ → Matrix (Fin q) (Fin q) ℝ :=
      fun p => Rᵀ * p.1 * p.2
    have hh_cont : ContinuousAt hMap (W⁻¹, R) :=
      continuousAt_matrix_mul
        (continuousAt_matrix_mul continuousAt_const continuous_fst.continuousAt)
        continuous_snd.continuousAt
    exact (tendstoInMeasure_comp_continuousAt_const (h := hMap) hh_cont
      (tendstoInMeasure_prodMk_const hWinv_inm hRhat_inm)).congr
      (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
  have hHinv_inm : TendstoInMeasure P (fun n ω => (Hhat n ω)⁻¹) atTop (fun _ => H₀⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (Ch07.continuousAt_inv_of_posDef hH₀_pd) hHhat_inm
  let Ghat : ℕ → Ω → Matrix (Fin k) (Fin q) ℝ :=
    fun n ω => (What n ω)⁻¹ * Rhat n ω * (Hhat n ω)⁻¹
  set G₀ : Matrix (Fin k) (Fin q) ℝ := W⁻¹ * R * H₀⁻¹
  have hGhat_inm : TendstoInMeasure P Ghat atTop (fun _ => G₀) := by
    let gMap : (Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin q) ℝ) × Matrix (Fin q) (Fin q) ℝ →
        Matrix (Fin k) (Fin q) ℝ := fun p => p.1.1 * p.1.2 * p.2
    have hg_cont : ContinuousAt gMap ((W⁻¹, R), H₀⁻¹) :=
      continuousAt_matrix_mul
        (continuousAt_matrix_mul (continuous_fst.comp continuous_fst).continuousAt
          (continuous_snd.comp continuous_fst).continuousAt)
        continuous_snd.continuousAt
    exact (tendstoInMeasure_comp_continuousAt_const (h := gMap) hg_cont
      (tendstoInMeasure_prodMk_const (tendstoInMeasure_prodMk_const hWinv_inm hRhat_inm)
        hHinv_inm)).congr
      (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
  have hGhat_aem : ∀ n, AEMeasurable (Ghat n) P := by
    intro n
    have hRt_const : AEMeasurable (fun _ : Ω => Rᵀ) P := aemeasurable_const
    have hWinv_aem := aemeasurable_matrix_inv_of_aemeasurable (h82.aemeasurable_What n)
    have hH_aem : AEMeasurable (Hhat n) P :=
      aemeasurable_matrix_mul (aemeasurable_matrix_mul hRt_const hWinv_aem) (hRhat_aem n)
    have hHinv_aem := aemeasurable_matrix_inv_of_aemeasurable hH_aem
    exact aemeasurable_matrix_mul (aemeasurable_matrix_mul hWinv_aem (hRhat_aem n)) hHinv_aem
  let Phat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ := fun n ω => 1 - Ghat n ω * Rᵀ
  have hPhat_inm : TendstoInMeasure P Phat atTop (fun _ => mdProj W R) := by
    let pMap : Matrix (Fin k) (Fin q) ℝ → Matrix (Fin k) (Fin k) ℝ := fun G => 1 - G * Rᵀ
    have hp_cont : ContinuousAt pMap G₀ :=
      continuousAt_const.sub (continuousAt_matrix_mul continuousAt_id continuousAt_const)
    exact (tendstoInMeasure_comp_continuousAt_const (h := pMap) hp_cont hGhat_inm).congr
      (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
  have hPhat_clm_inm := tendstoInMeasure_matrixToEuclideanCLMRect hPhat_inm
  have hPhat_clm_aem : ∀ n,
      AEMeasurable (fun ω => ProbabilityTheory.matrixToEuclideanCLMRect (Phat n ω)) P :=
    fun n => aemeasurable_matrixToEuclideanCLMRect fun a b => by
      simp only [Phat, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply]
      exact aemeasurable_const.sub (Finset.aemeasurable_fun_sum Finset.univ fun j _ =>
        (aemeasurable_matrix_entry (hGhat_aem n) a j).mul_const (R b j))
  -- Main Gaussian term P̂_n (√n (β̂ - β)) →d N(0, mdAsympVar V W R)
  intro Ω' _ P' _ Z hZ
  have hmain_clt := slutsky_clm_apply hols_clt hPhat_clm_inm hPhat_clm_aem
  -- Remainder rem_n := √n (βtilde - β) - P̂_n (√n (β̂ - β)) →p 0
  let rem : ℕ → Ω → EuclideanSpace ℝ (Fin k) := fun n ω =>
    Real.sqrt (n : ℝ) • (βtilde n ω - β) -
      ProbabilityTheory.matrixToEuclideanCLMRect (Phat n ω)
        (Real.sqrt (n : ℝ) • (Ch07.olsEstimator Y X n ω - β))
  let linRem : ℕ → Ω → EuclideanSpace ℝ (Fin k) := fun n ω =>
    ProbabilityTheory.matrixToEuclideanCLMRect (Ghat n ω)
      (Dr (Real.sqrt (n : ℝ) • (βtilde n ω - β)))
  have hlinRem_inm : TendstoInMeasure P linRem atTop (fun _ => 0) := by
    let actMap : Matrix (Fin k) (Fin q) ℝ × EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin k) :=
      fun p => WithLp.toLp 2 (p.1 *ᵥ p.2.ofLp)
    have hact_cont : Continuous actMap := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)).comp (continuous_pi fun a => ?_)
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum Finset.univ fun j _ =>
        ((continuous_apply j).comp
          ((continuous_apply (A := fun _ : Fin k => Fin q → ℝ) a).comp continuous_fst)).mul
          ((PiLp.continuous_apply 2 _ j).comp continuous_snd)
    have hm := tendstoInMeasure_comp_continuousAt_const (h := actMap) hact_cont.continuousAt
      (tendstoInMeasure_prodMk_const hGhat_inm hDr_inm)
    exact hm.congr
      (fun _ => Eventually.of_forall fun _ => by
        ext a; simp only [actMap, linRem, ProbabilityTheory.ofLp_matrixToEuclideanCLMRect])
      (Eventually.of_forall fun _ => by ext a; simp [actMap])
  have hHdet_inm : TendstoInMeasure P (fun n ω => (Hhat n ω).det) atTop (fun _ => H₀.det) :=
    tendstoInMeasure_comp_continuousAt_const (h := Matrix.det)
      continuous_id.matrix_det.continuousAt hHhat_inm
  have hrem_diff_inm : TendstoInMeasure P (fun n ω => rem n ω - linRem n ω) atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hb1 := hW_bad
    have hb2 := (tendstoInMeasure_iff_norm.mp hβtilde_inm) δ₁ hδ₁_pos
    have hb3 := (tendstoInMeasure_iff_norm.mp hHdet_inm) (H₀.det / 2) (half_pos hH₀_pd.det_pos)
    have hb_sum : Tendsto
        (fun n => (P {ω | lam0 / 2 ≤ ‖What n ω - W‖} + P {ω | δ₁ ≤ ‖βtilde n ω - β‖}) +
          P {ω | H₀.det / 2 ≤ ‖(Hhat n ω).det - H₀.det‖}) atTop (𝓝 0) := by
      simpa using Tendsto.add (Tendsto.add hb1 hb2) hb3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb_sum
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hsub : {ω | ε ≤ ‖(rem n ω - linRem n ω) - 0‖} ⊆
        ({ω | lam0 / 2 ≤ ‖What n ω - W‖} ∪ {ω | δ₁ ≤ ‖βtilde n ω - β‖}) ∪
          {ω | H₀.det / 2 ≤ ‖(Hhat n ω).det - H₀.det‖} := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred, not_or, not_le] at hnot
      obtain ⟨⟨hW_ω, hδ_ω⟩, hH_ω⟩ := hnot
      have hW_pd_ω : (What n ω).PosDef :=
        (posDef_and_quadForm_sandwich_of_close (h82.isHermitian_What n ω) hlam_pos hW_lb hW_ω.le).1
      have hmem_δ₁ : βtilde n ω ∈ Metric.ball β δ₁ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hδ_ω
      obtain ⟨hcd_ω, hsurj_ω⟩ := hδ₁_ball hmem_δ₁
      have hstrict_ω : HasStrictFDerivAt r (fderiv ℝ r (βtilde n ω)) (βtilde n ω) :=
        hcd_ω.hasStrictFDerivAt one_ne_zero
      have hH_pos_ω : 0 < (Hhat n ω).det := by
        have habs : |(Hhat n ω).det - H₀.det| < H₀.det / 2 := by
          simpa [Real.norm_eq_abs] using hH_ω
        linarith [(abs_lt.mp habs).1, hH₀_pd.det_pos]
      have hH_unit_ω : IsUnit (Hhat n ω) :=
        (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hH_pos_ω.ne')
      have hkkt := lagrange_kkt_elimination (β := β) (R := R) hn hW_pd_ω (h_feas n ω) (h_min n ω)
        hstrict_ω hsurj_ω hH_unit_ω
      -- Multiply hkkt by √n and observe Dr u = Rᵀ *ᵥ u
      have hDr_mulVec : ∀ u : EuclideanSpace ℝ (Fin k),
          (Dr u).ofLp = Rᵀ *ᵥ u.ofLp := by
        intro u
        have hRT : Rᵀ = clmToMatrix Dr := by simp [R, Ch07.gradTransposed]; rfl
        rw [hRT]
        conv_lhs => rw [← matrixToEuclideanCLMRect_clmToMatrix Dr]
        rw [ProbabilityTheory.ofLp_matrixToEuclideanCLMRect]
      have hzero_ω : rem n ω - linRem n ω = 0 := by
        ext a
        have ha := congrFun hkkt a
        simp only [rem, linRem, Phat, Ghat, Hhat, Rhat, PiLp.sub_apply, PiLp.smul_apply,
          PiLp.zero_apply, ProbabilityTheory.ofLp_matrixToEuclideanCLMRect, map_smul,
          hDr_mulVec (βtilde n ω - β), smul_eq_mul]
        dsimp only at ha
        simp only [PiLp.sub_apply, Pi.add_apply] at ha
        rw [ha]
        ring
      simp [hzero_ω, hε.not_ge] at hω
    exact (measure_mono hsub).trans
      ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
  have hrem_inm : TendstoInMeasure P rem atTop (fun _ => 0) := by
    have hsum := tendstoInMeasure_add_local hrem_diff_inm hlinRem_inm
    refine hsum.congr (fun n => Eventually.of_forall fun ω => by simp)
      (Eventually.of_forall fun _ => by simp)
  have hrem_aem : ∀ n, AEMeasurable (rem n) P := fun n =>
    (((h_aem n).sub_const β).const_smul (Real.sqrt (n : ℝ))).sub
      (hmain_clt.forall_aemeasurable n)
  have htotal_clt := slutsky_vec_add hmain_clt hrem_inm hrem_aem
  have hlhs_eq : (fun (n : ℕ) ω =>
      ProbabilityTheory.matrixToEuclideanCLMRect (Phat n ω)
        (Real.sqrt (n : ℝ) • (Ch07.olsEstimator Y X n ω - β)) + rem n ω) =
      fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (βtilde n ω - β) := by
    ext n ω a; simp [rem]
  rw [hlhs_eq] at htotal_clt
  let L₀ : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    ProbabilityTheory.matrixToEuclideanCLMRect (mdProj W R)
  have hL₀_law : HasLaw (fun z => L₀ z + 0)
      (multivariateGaussian 0 (mdAsympVar V W R)) P_lim := by
    refine ⟨(L₀.continuous.add continuous_const).measurable.aemeasurable, ?_⟩
    have h1 : (fun z => L₀ z + 0) = L₀ := by ext z a; simp
    rw [h1]
    dsimp [P_lim]
    rw [multivariateGaussian_map_clm L₀ 0 (asympVarBeta_posSemidef_ch08 h7), map_zero,
      clmToMatrix_matrixToEuclideanCLMRect]
    rfl
  exact tendstoInDistribution_retarget_gaussian htotal_clt hL₀_law hZ

/-- ECON Theorem 8.10.
Nonlinearly Constrained Minimum Distance and Least Squares: under `Assumption7_2 P Y X`,
`Assumption8_2 P What W`, and `Assumption8_3 r β`, setting `R := gradTransposed r β`:
1. Any a.e.-measurable nonlinear minimum distance estimator sequence `βtilde` solving (8.46)
   (`r(βtilde) = 0` and minimizing `mdCriterion` on `{b | r b = 0}`) satisfies `βtilde →p β` and
   `√n (βtilde - β) →d N(0, mdAsympVar V_β W R)`.
2. Any a.e.-measurable nonlinear constrained least squares estimator sequence `βcls_nl` solving
   (8.45) (`r(βcls_nl) = 0` and minimizing `olsSSE` on `{b | r b = 0}`) satisfies
   `βcls_nl →p β` and `√n (βcls_nl - β) →d N(0, mdAsympVar V_β Q_{XX} R)`.
3. When `(scoreCov P (Y 0) (X 0)).PosDef`, `mdAsympVar V_β W R` is minimized in the Loewner order
   over `W > 0` at `W = V_β⁻¹`, where it equals `emdAsympVar V_β R`. -/
theorem theorem_8_10 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k q : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {What : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ} {W : Matrix (Fin k) (Fin k) ℝ}
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)}
    (h7 : Ch07.Assumption7_2 P Y X)
    (h82 : Assumption8_2 P What W)
    (h83 : Assumption8_3 r (Ch07.projCoef P (Y 0) (X 0))) :
    let β := Ch07.projCoef P (Y 0) (X 0)
    let V := Ch07.asympVarBeta P (Y 0) (X 0)
    let Q := Ch07.popGram P (X 0)
    let R := Ch07.gradTransposed r β
    (∀ {βtilde : ℕ → Ω → EuclideanSpace ℝ (Fin k)},
      (∀ n, AEMeasurable (βtilde n) P) →
      (∀ n ω, r (βtilde n ω) = 0) →
      (∀ n ω (b : EuclideanSpace ℝ (Fin k)), r b = 0 →
        mdCriterion n (What n ω) (Ch07.olsEstimator Y X n ω).ofLp (βtilde n ω).ofLp ≤
          mdCriterion n (What n ω) (Ch07.olsEstimator Y X n ω).ofLp b.ofLp) →
      TendstoInMeasure P βtilde atTop (fun _ => β) ∧
        ∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
          {Z : Ω' → EuclideanSpace ℝ (Fin k)},
          HasLaw Z (multivariateGaussian 0 (mdAsympVar V W R)) P' →
          TendstoInDistribution
            (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (βtilde n ω - β))
            atTop Z (fun _ => P) P') ∧
    (∀ {βcls_nl : ℕ → Ω → EuclideanSpace ℝ (Fin k)},
      (∀ n, AEMeasurable (βcls_nl n) P) →
      (∀ n ω, r (βcls_nl n ω) = 0) →
      (∀ n ω (b : EuclideanSpace ℝ (Fin k)), r b = 0 →
        Ch03.olsSSE (Matrix.of fun (i : Fin n) a => X i ω a) (fun (i : Fin n) => Y i ω)
          (βcls_nl n ω).ofLp ≤
        Ch03.olsSSE (Matrix.of fun (i : Fin n) a => X i ω a) (fun (i : Fin n) => Y i ω) b.ofLp) →
      TendstoInMeasure P βcls_nl atTop (fun _ => β) ∧
        ∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
          {Z : Ω' → EuclideanSpace ℝ (Fin k)},
          HasLaw Z (multivariateGaussian 0 (mdAsympVar V Q R)) P' →
          TendstoInDistribution
            (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (βcls_nl n ω - β))
            atTop Z (fun _ => P) P') ∧
    ((Ch07.scoreCov P (Y 0) (X 0)).PosDef →
      mdAsympVar V V⁻¹ R = emdAsympVar V R ∧
        ∀ W' : Matrix (Fin k) (Fin k) ℝ, W'.PosDef → emdAsympVar V R ≤ mdAsympVar V W' R) := by
  dsimp only
  set β := Ch07.projCoef P (Y 0) (X 0)
  set V := Ch07.asympVarBeta P (Y 0) (X 0)
  set Q := Ch07.popGram P (X 0)
  set R := Ch07.gradTransposed r β
  refine ⟨fun h_aem h_feas h_min =>
    nonlinear_md_consistency_and_clt h7 h82 h83 h_aem h_feas h_min, ?_, ?_⟩
  · -- Part 2: Nonlinear CLS reduced to nonlinear MD via Result (8.5 CLS as minimum distance)
    classical
    intro βcls_nl h_aem h_feas h_min_sse
    have h82_Q := assumption8_2_sampleGram h7.toAssumption7_1
    obtain ⟨lamQ, hlamQ_pos, hQ_lb⟩ := exists_posDef_lower_eigenbound h7.posDef_Q
    -- Measurable good event E_n := {‖sampleGram X n ω - Q‖ ≤ lamQ / 3} (implies sampleGram.PosDef)
    have hlamQ3_pos : 0 < lamQ / 3 := by linarith
    have hlamQ3_le : lamQ / 3 ≤ lamQ / 2 := by linarith
    let toVecKK : Matrix (Fin k) (Fin k) ℝ → EuclideanSpace ℝ (Fin k × Fin k) :=
      fun M => WithLp.toLp 2 fun p => M p.1 p.2
    have hiso_Q : ∀ M : Matrix (Fin k) (Fin k) ℝ, ‖M - Q‖ = ‖toVecKK M - toVecKK Q‖ := by
      intro M
      have h1 : ‖M - Q‖ ^ 2 = ∑ a : Fin k, ∑ b : Fin k, ‖(M - Q) a b‖ ^ 2 := by
        rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
        simp_rw [Real.rpow_two]
        exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have h2 : ‖toVecKK M - toVecKK Q‖ ^ 2 =
          ∑ p : Fin k × Fin k, ‖(toVecKK M - toVecKK Q) p‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ _
      have heq : ‖M - Q‖ ^ 2 = ‖toVecKK M - toVecKK Q‖ ^ 2 := by
        rw [h1, h2, ← Fintype.sum_prod_type']; rfl
      have hs := congrArg Real.sqrt heq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hs
    let goodSet : Set (EuclideanSpace ℝ (Fin k × Fin k)) :=
      Metric.closedBall (toVecKK Q) (lamQ / 3)
    have hgood_meas : MeasurableSet goodSet := Metric.isClosed_closedBall.measurableSet
    let E_good : ℕ → Set Ω := fun n =>
      if n = 0 then ∅ else (fun ω => toVecKK (Ch07.sampleGram X n ω)) ⁻¹' goodSet
    let What_mod : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ := fun n ω =>
      if n = 0 then 0
      else if toVecKK (Ch07.sampleGram X n ω) ∈ goodSet then Ch07.sampleGram X n ω else 0
    let β_mod : ℕ → Ω → EuclideanSpace ℝ (Fin k) := fun n ω =>
      if n = 0 then β
      else if toVecKK (Ch07.sampleGram X n ω) ∈ goodSet then βcls_nl n ω else β
    have hgram_vec_aem : ∀ n, AEMeasurable (fun ω => toVecKK (Ch07.sampleGram X n ω)) P := fun n =>
      (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
        (AEMeasurable.of_eval fun p => aemeasurable_matrix_entry (h82_Q.aemeasurable_What n) p.1 p.2)
    have hE_bad : Tendsto (fun n => P (E_good n)ᶜ) atTop (𝓝 0) := by
      have hQ_inm := (Ch07.theorem_7_1 h7.toAssumption7_1).1
      have htail := (tendstoInMeasure_iff_norm.mp hQ_inm) (lamQ / 3) hlamQ3_pos
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail
        (Eventually.of_forall fun _ => zero_le) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : n ≠ 0 := by omega
      refine measure_mono fun ω hω => ?_
      simp only [E_good, hn0, ↓reduceIte, Set.mem_compl_iff, Set.mem_preimage, goodSet,
        Metric.mem_closedBall, dist_eq_norm, not_le, ← hiso_Q] at hω
      exact hω.le
    have h82_mod : Assumption8_2 P What_mod Q :=
      { aemeasurable_What := fun n => by
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · simp [What_mod]
          · have hn0 : n ≠ 0 := hn.ne'
            refine AEMeasurable.of_eval fun a => AEMeasurable.of_eval fun b => ?_
            have heq : (fun ω => What_mod n ω a b) =
                ((fun ω => toVecKK (Ch07.sampleGram X n ω)) ⁻¹' goodSet).indicator
                  (fun ω => Ch07.sampleGram X n ω a b) := by
              ext ω
              by_cases hm : toVecKK (Ch07.sampleGram X n ω) ∈ goodSet <;>
                simp [What_mod, hn0, hm]
            rw [heq]
            exact (aemeasurable_matrix_entry (h82_Q.aemeasurable_What n) a b).indicator₀
              ((hgram_vec_aem n).nullMeasurable hgood_meas)
        isHermitian_What := fun n ω => by
          by_cases h0 : n = 0
          · simp [What_mod, h0]
          · by_cases hm : toVecKK (Ch07.sampleGram X n ω) ∈ goodSet
            · dsimp [What_mod]
              simp only [h0, hm, ↓reduceIte]
              exact h82_Q.isHermitian_What n ω
            · dsimp [What_mod]; simp [h0, hm]
        tendstoInMeasure_What := fun a b => by
          have hab := h82_Q.tendstoInMeasure_What a b
          have hdiff : TendstoInMeasure P
              (fun n ω => What_mod n ω a b - Ch07.sampleGram X n ω a b) atTop (fun _ => 0) := by
            rw [tendstoInMeasure_iff_norm]
            intro ε hε
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hE_bad
              (Eventually.of_forall fun _ => zero_le) ?_
            filter_upwards [eventually_ge_atTop 1] with n hn
            have hn0 : n ≠ 0 := by omega
            refine measure_mono fun ω hω => ?_
            intro hmem
            have hmem' : toVecKK (Ch07.sampleGram X n ω) ∈ goodSet := by
              simpa [E_good, hn0] using hmem
            have heq_ω : What_mod n ω a b = Ch07.sampleGram X n ω a b := by
              dsimp [What_mod]; simp [hn0, hmem']
            simp [heq_ω, hε.not_ge] at hω
          have hsum := tendstoInMeasure_add_local hab hdiff
          exact hsum.congr (fun n => Eventually.of_forall fun ω => by ring)
            (Eventually.of_forall fun _ => by simp [Q])
        posDef_W := h7.posDef_Q }
    have hβ_mod_aem : ∀ n, AEMeasurable (β_mod n) P := fun n => by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [β_mod]
      · have hn0 : n ≠ 0 := hn.ne'
        have heq : β_mod n = fun ω =>
            (((fun ω' => toVecKK (Ch07.sampleGram X n ω')) ⁻¹' goodSet).indicator
              (fun ω' => βcls_nl n ω' - β) ω) + β := by
          ext ω a
          by_cases hm : toVecKK (Ch07.sampleGram X n ω) ∈ goodSet <;>
            simp [β_mod, hn0, hm]
        rw [heq]
        exact (((h_aem n).sub_const β).indicator₀
          ((hgram_vec_aem n).nullMeasurable hgood_meas)).add_const β
    have hβ_mod_feas : ∀ n ω, r (β_mod n ω) = 0 := fun n ω => by
      by_cases h0 : n = 0
      · simp [β_mod, h0, h83.zero_at]
      · by_cases hm : toVecKK (Ch07.sampleGram X n ω) ∈ goodSet
        · dsimp [β_mod]; simp [h0, hm, h_feas n ω]
        · dsimp [β_mod]; simp [h0, hm, h83.zero_at]
    have hβ_mod_min : ∀ n ω (b : EuclideanSpace ℝ (Fin k)), r b = 0 →
        mdCriterion n (What_mod n ω) (Ch07.olsEstimator Y X n ω).ofLp (β_mod n ω).ofLp ≤
          mdCriterion n (What_mod n ω) (Ch07.olsEstimator Y X n ω).ofLp b.ofLp := by
      intro n ω b hb
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [mdCriterion]
      · have hn0 : n ≠ 0 := hn.ne'
        by_cases hm : toVecKK (Ch07.sampleGram X n ω) ∈ goodSet
        · dsimp only [What_mod, β_mod]
          simp only [hn0, hm, ↓reduceIte]
          have hclose : ‖Ch07.sampleGram X n ω - Q‖ ≤ lamQ / 2 := by
            have hle3 : ‖Ch07.sampleGram X n ω - Q‖ ≤ lamQ / 3 := by
              rw [hiso_Q]; simpa [goodSet, Metric.mem_closedBall, dist_eq_norm] using hm
            exact hle3.trans hlamQ3_le
          have hQhat_pd : (Ch07.sampleGram X n ω).PosDef :=
            (posDef_and_quadForm_sandwich_of_close (h82_Q.isHermitian_What n ω) hlamQ_pos
              hQ_lb hclose).1
          set X_mat : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun (i : Fin n) a => X i ω a
          set Y_vec : Fin n → ℝ := fun (i : Fin n) => Y i ω
          have hgram_eq : Ch07.sampleGram X n ω = (n : ℝ)⁻¹ • (X_matᵀ * X_mat) := by
            ext c₁ c₂
            simp only [Ch07.sampleGram, X_mat, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply,
              Matrix.mul_apply, Matrix.transpose_apply]
            congr 1
            exact (Fin.sum_univ_eq_sum_range (fun c => X c ω c₁ * X c ω c₂) n).symm
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
          have hXtX_pd : (X_matᵀ * X_mat).PosDef := by
            have h1 : X_matᵀ * X_mat = (n : ℝ) • Ch07.sampleGram X n ω := by
              rw [hgram_eq, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
            rw [h1]
            exact hQhat_pd.smul hn_pos
          have hX_inj : Function.Injective X_mat.mulVec :=
            (Ch03.posDef_transpose_mul_self_iff X_mat).mp hXtX_pd
          have hols_eq : (Ch07.olsEstimator Y X n ω).ofLp = Ch03.olsCoef X_mat Y_vec := by
            have hinv_ne : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero hn_pos.ne'
            have hcross : (Ch07.sampleCross X Y n ω).ofLp = (n : ℝ)⁻¹ • (X_matᵀ *ᵥ Y_vec) := by
              ext c₁
              have hsum : ∀ f : ℕ → EuclideanSpace ℝ (Fin k),
                  (∑ i ∈ Finset.range n, f i).ofLp c₁ = ∑ i ∈ Finset.range n, (f i).ofLp c₁ := by
                intro f
                induction n with
                | zero => rfl
                | succ m _ => simp [Finset.sum_range_succ]
              simp only [Ch07.sampleCross, X_mat, Y_vec, PiLp.smul_apply, hsum, Matrix.mulVec,
                dotProduct, Matrix.transpose_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
              congr 1
              rw [Fin.sum_univ_eq_sum_range (fun c => (X c ω).ofLp c₁ * Y c ω) n]
              exact Finset.sum_congr rfl fun i _ => mul_comm (Y i ω) ((X i ω).ofLp c₁)
            change (Ch07.sampleGram X n ω)⁻¹ *ᵥ (Ch07.sampleCross X Y n ω).ofLp = _
            rw [hgram_eq, hcross, Ch07.matrix_smul_inv hinv_ne, inv_inv, Matrix.smul_mulVec,
              Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
            rfl
          have hdecomp := (result_8_5_cls_minimum_distance X_mat Y_vec R 0 hX_inj hn).1
          have hsse_le : Ch03.olsSSE X_mat Y_vec (βcls_nl n ω).ofLp ≤
              Ch03.olsSSE X_mat Y_vec b.ofLp := h_min_sse n ω b hb
          have hd1 := hdecomp (βcls_nl n ω).ofLp
          have hd2 := hdecomp b.ofLp
          rw [← hgram_eq, ← hols_eq] at hd1 hd2
          linarith
        · dsimp only [What_mod]
          simp [hn0, hm, mdCriterion]
    obtain ⟨hmod_cons, hmod_clt⟩ := nonlinear_md_consistency_and_clt
      h7 h82_mod h83 hβ_mod_aem hβ_mod_feas hβ_mod_min
    -- Transfer consistency and CLT from β_mod to βcls_nl since P(β_mod ≠ βcls_nl) ≤ P((E_good)ᶜ) → 0
    have hdiff_mod : TendstoInMeasure P (fun n ω => βcls_nl n ω - β_mod n ω) atTop (fun _ => 0) := by
      rw [tendstoInMeasure_iff_norm]
      intro ε hε
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hE_bad
        (Eventually.of_forall fun _ => zero_le) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : n ≠ 0 := by omega
      refine measure_mono fun ω hω hmem => ?_
      have hm : toVecKK (Ch07.sampleGram X n ω) ∈ goodSet := by simpa [E_good, hn0] using hmem
      have heq_ω : β_mod n ω = βcls_nl n ω := by dsimp [β_mod]; simp [hn0, hm]
      simp [heq_ω, hε.not_ge] at hω
    have hdiff_scaled : TendstoInMeasure P
        (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (βcls_nl n ω - β_mod n ω)) atTop (fun _ => 0) := by
      rw [tendstoInMeasure_iff_norm]
      intro ε hε
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hE_bad
        (Eventually.of_forall fun _ => zero_le) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : n ≠ 0 := by omega
      refine measure_mono fun ω hω hmem => ?_
      have hm : toVecKK (Ch07.sampleGram X n ω) ∈ goodSet := by simpa [E_good, hn0] using hmem
      have heq_ω : β_mod n ω = βcls_nl n ω := by dsimp [β_mod]; simp [hn0, hm]
      simp [heq_ω, hε.not_ge] at hω
    refine ⟨?_, ?_⟩
    · have hsum := tendstoInMeasure_add_local hmod_cons hdiff_mod
      exact hsum.congr (fun n => Eventually.of_forall fun ω => by simp)
        (Eventually.of_forall fun _ => by simp [β])
    · intro Ω' _ P' _ Z hZ
      have hc := hmod_clt hZ
      have hd_aem : ∀ n : ℕ, AEMeasurable
          (fun ω => Real.sqrt (n : ℝ) • (βcls_nl n ω - β_mod n ω)) P :=
        fun n => ((h_aem n).sub (hβ_mod_aem n)).const_smul (Real.sqrt (n : ℝ))
      have hsum := slutsky_vec_add hc hdiff_scaled hd_aem
      refine hsum.congr (fun n => Eventually.of_forall fun ω => ?_)
        (Eventually.of_forall fun ω' => by simp)
      ext a
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      ring
  · -- Part 3: Optimality at W = V⁻¹
    intro hΩ
    have hV_pd : V.PosDef := asympVarBeta_posDef_of_scoreCov h7.posDef_Q hΩ
    have hR_inj : Function.Injective R.mulVec :=
      (surjective_iff_injective_transpose_clmToMatrix (fderiv ℝ r β)).mp h83.surjective_fderiv
    obtain ⟨hp1, _, hp3⟩ := emdAsympVar_optimality hV_pd hR_inj
    exact ⟨hp1, hp3⟩

/-- ECON Theorem 8.10.
Transfer lemma: if `f n = g n` on events `G n` with `P (G n)ᶜ → 0` and `g →p h`, then `f →p h`.
Used to weaken "exact minimizer for every `n` and every `ω`" to "exact minimizer on events of
probability tending to one". -/
theorem theorem_8_10_tendstoInMeasure_of_eqOn_compl
    {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [EDist E]
    {f g : ℕ → Ω → E} {h : Ω → E} {G : ℕ → Set Ω}
    (hG : Tendsto (fun n => P ((G n)ᶜ)) atTop (𝓝 0))
    (heq : ∀ n, ∀ ω ∈ G n, f n ω = g n ω)
    (hg : TendstoInMeasure P g atTop h) :
    TendstoInMeasure P f atTop h := by
  intro ε hε
  have hsub : ∀ n, {ω | ε ≤ edist (f n ω) (h ω)} ⊆
      {ω | ε ≤ edist (g n ω) (h ω)} ∪ (G n)ᶜ := by
    intro n ω hω
    by_cases hmem : ω ∈ G n
    · left
      show ε ≤ edist (g n ω) (h ω)
      rw [← heq n ω hmem]
      exact hω
    · right
      exact hmem
  have hle : ∀ n, P {ω | ε ≤ edist (f n ω) (h ω)} ≤
      P {ω | ε ≤ edist (g n ω) (h ω)} + P ((G n)ᶜ) :=
    fun n => (measure_mono (hsub n)).trans (measure_union_le _ _)
  have hsum : Tendsto (fun n => P {ω | ε ≤ edist (g n ω) (h ω)} + P ((G n)ᶜ)) atTop (𝓝 0) := by
    simpa using (hg ε hε).add hG
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le) hle

/-- ECON Theorem 8.10.
Part 1 of `theorem_8_10` with the minimizer hypothesis required only on measurable events `G n`
with `P (G n)ᶜ → 0` (as in the book, where `β̃_md` need exist only with probability tending to
one), instead of at every `n` and every `ω`. -/
theorem theorem_8_10_eventually {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {k q : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {What : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ} {W : Matrix (Fin k) (Fin k) ℝ}
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)}
    (h7 : Ch07.Assumption7_2 P Y X)
    (h82 : Assumption8_2 P What W)
    (h83 : Assumption8_3 r (Ch07.projCoef P (Y 0) (X 0)))
    {βtilde : ℕ → Ω → EuclideanSpace ℝ (Fin k)} {G : ℕ → Set Ω}
    (hG_meas : ∀ n, MeasurableSet (G n))
    (hG : Tendsto (fun n => P ((G n)ᶜ)) atTop (𝓝 0))
    (h_aem : ∀ n, AEMeasurable (βtilde n) P)
    (h_feas : ∀ n, ∀ ω ∈ G n, r (βtilde n ω) = 0)
    (h_min : ∀ n, ∀ ω ∈ G n, ∀ b : EuclideanSpace ℝ (Fin k), r b = 0 →
      mdCriterion n (What n ω) (Ch07.olsEstimator Y X n ω).ofLp (βtilde n ω).ofLp ≤
        mdCriterion n (What n ω) (Ch07.olsEstimator Y X n ω).ofLp b.ofLp) :
    TendstoInMeasure P βtilde atTop (fun _ => Ch07.projCoef P (Y 0) (X 0)) ∧
      ∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
        {Z : Ω' → EuclideanSpace ℝ (Fin k)},
        HasLaw Z (multivariateGaussian 0
          (mdAsympVar (Ch07.asympVarBeta P (Y 0) (X 0)) W
            (Ch07.gradTransposed r (Ch07.projCoef P (Y 0) (X 0))))) P' →
        TendstoInDistribution
          (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (βtilde n ω - Ch07.projCoef P (Y 0) (X 0)))
          atTop Z (fun _ => P) P' := by
  classical
  set β := Ch07.projCoef P (Y 0) (X 0) with hβ
  let What' : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ := fun n => (G n).indicator (What n)
  let βt' : ℕ → Ω → EuclideanSpace ℝ (Fin k) :=
    fun n ω => (G n).indicator (fun ω => βtilde n ω - β) ω + β
  have hWeq : ∀ n, ∀ ω ∈ G n, What' n ω = What n ω := fun n ω hω =>
    Set.indicator_of_mem hω _
  have hWne : ∀ n, ∀ ω, ω ∉ G n → What' n ω = 0 := fun n ω hω =>
    Set.indicator_of_notMem hω _
  have hβeq : ∀ n, ∀ ω ∈ G n, βt' n ω = βtilde n ω := by
    intro n ω hω
    simp only [βt', Set.indicator_of_mem hω, sub_add_cancel]
  have hβne : ∀ n, ∀ ω, ω ∉ G n → βt' n ω = β := by
    intro n ω hω
    simp only [βt', Set.indicator_of_notMem hω, zero_add]
  have h82' : Assumption8_2 P What' W :=
    { aemeasurable_What := fun n => (h82.aemeasurable_What n).indicator (hG_meas n)
      isHermitian_What := fun n ω => by
        by_cases hω : ω ∈ G n
        · rw [hWeq n ω hω]; exact h82.isHermitian_What n ω
        · rw [hWne n ω hω]; exact Matrix.isHermitian_zero
      tendstoInMeasure_What := fun i j =>
        theorem_8_10_tendstoInMeasure_of_eqOn_compl hG
          (fun n ω hω => by
            show What' n ω i j = What n ω i j
            rw [hWeq n ω hω])
          (h82.tendstoInMeasure_What i j)
      posDef_W := h82.posDef_W }
  have h_aem' : ∀ n, AEMeasurable (βt' n) P := fun n =>
    (((h_aem n).sub_const β).indicator (hG_meas n)).add_const β
  have h_feas' : ∀ n ω, r (βt' n ω) = 0 := by
    intro n ω
    by_cases hω : ω ∈ G n
    · rw [hβeq n ω hω]; exact h_feas n ω hω
    · rw [hβne n ω hω]; exact h83.zero_at
  have h_min' : ∀ n ω (b : EuclideanSpace ℝ (Fin k)), r b = 0 →
      mdCriterion n (What' n ω) (Ch07.olsEstimator Y X n ω).ofLp (βt' n ω).ofLp ≤
        mdCriterion n (What' n ω) (Ch07.olsEstimator Y X n ω).ofLp b.ofLp := by
    intro n ω b hb
    by_cases hω : ω ∈ G n
    · rw [hWeq n ω hω, hβeq n ω hω]; exact h_min n ω hω b hb
    · rw [hWne n ω hω]; simp [mdCriterion]
  obtain ⟨hcons, hclt⟩ := (theorem_8_10.{_, _, 0} h7 h82' h83).1 h_aem' h_feas' h_min'
  refine ⟨theorem_8_10_tendstoInMeasure_of_eqOn_compl hG
    (fun n ω hω => (hβeq n ω hω).symm) hcons, ?_⟩
  intro Ω' _ P' _ Z hZ
  have h1 := hclt hZ
  have h0 : TendstoInMeasure P (fun (_ : ℕ) (_ : Ω) => (0 : EuclideanSpace ℝ (Fin k)))
      atTop 0 := by
    intro ε hε
    simp [hε.ne']
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ Z h1 ?_ ?_
  · refine theorem_8_10_tendstoInMeasure_of_eqOn_compl hG (fun n ω hω => ?_) h0
    simp [hβeq n ω hω, hβ]
  · intro n
    exact ((h_aem n).sub_const β).const_smul (Real.sqrt (n : ℝ))

/-- Nonlinear constrained least squares on events whose probabilities tend to one. -/
theorem theorem_8_10_cls_eventually {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {k q : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)}
    (h7 : Ch07.Assumption7_2 P Y X)
    (h83 : Assumption8_3 r (Ch07.projCoef P (Y 0) (X 0)))
    {βcls_nl : ℕ → Ω → EuclideanSpace ℝ (Fin k)} {G : ℕ → Set Ω}
    (hG_meas : ∀ n, MeasurableSet (G n))
    (hG : Tendsto (fun n => P ((G n)ᶜ)) atTop (𝓝 0))
    (hRank : ∀ n, ∀ ω ∈ G n, (Ch07.sampleGram X n ω).PosDef)
    (h_aem : ∀ n, AEMeasurable (βcls_nl n) P)
    (h_feas : ∀ n, ∀ ω ∈ G n, r (βcls_nl n ω) = 0)
    (h_min : ∀ n, ∀ ω ∈ G n, ∀ b : EuclideanSpace ℝ (Fin k), r b = 0 →
      Ch03.olsSSE (Matrix.of fun (i : Fin n) a => X i ω a) (fun (i : Fin n) => Y i ω)
        (βcls_nl n ω).ofLp ≤
      Ch03.olsSSE (Matrix.of fun (i : Fin n) a => X i ω a) (fun (i : Fin n) => Y i ω) b.ofLp) :
    TendstoInMeasure P βcls_nl atTop (fun _ => Ch07.projCoef P (Y 0) (X 0)) ∧
      ∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
        {Z : Ω' → EuclideanSpace ℝ (Fin k)},
        HasLaw Z (multivariateGaussian 0
          (mdAsympVar (Ch07.asympVarBeta P (Y 0) (X 0)) (Ch07.popGram P (X 0))
            (Ch07.gradTransposed r (Ch07.projCoef P (Y 0) (X 0))))) P' →
        TendstoInDistribution
          (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (βcls_nl n ω - Ch07.projCoef P (Y 0) (X 0)))
          atTop Z (fun _ => P) P' := by
  apply theorem_8_10_eventually h7 (assumption8_2_sampleGram h7.toAssumption7_1) h83
    hG_meas hG h_aem h_feas
  intro n ω hω b hb
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [mdCriterion]
  · have hQhat_pd := hRank n ω hω
    let R := Ch07.gradTransposed r (Ch07.projCoef P (Y 0) (X 0))
    set X_mat : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun (i : Fin n) a => X i ω a
    set Y_vec : Fin n → ℝ := fun (i : Fin n) => Y i ω
    have hgram_eq : Ch07.sampleGram X n ω = (n : ℝ)⁻¹ • (X_matᵀ * X_mat) := by
      ext c₁ c₂
      simp only [Ch07.sampleGram, X_mat, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply,
        Matrix.mul_apply, Matrix.transpose_apply]
      congr 1
      exact (Fin.sum_univ_eq_sum_range (fun c => X c ω c₁ * X c ω c₂) n).symm
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hXtX_pd : (X_matᵀ * X_mat).PosDef := by
      have h1 : X_matᵀ * X_mat = (n : ℝ) • Ch07.sampleGram X n ω := by
        rw [hgram_eq, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
      rw [h1]
      exact hQhat_pd.smul hn_pos
    have hX_inj : Function.Injective X_mat.mulVec :=
      (Ch03.posDef_transpose_mul_self_iff X_mat).mp hXtX_pd
    have hols_eq : (Ch07.olsEstimator Y X n ω).ofLp = Ch03.olsCoef X_mat Y_vec := by
      have hinv_ne : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero hn_pos.ne'
      have hcross : (Ch07.sampleCross X Y n ω).ofLp = (n : ℝ)⁻¹ • (X_matᵀ *ᵥ Y_vec) := by
        ext c₁
        have hsum : ∀ f : ℕ → EuclideanSpace ℝ (Fin k),
            (∑ i ∈ Finset.range n, f i).ofLp c₁ = ∑ i ∈ Finset.range n, (f i).ofLp c₁ := by
          intro f
          induction n with
          | zero => rfl
          | succ m _ => simp [Finset.sum_range_succ]
        simp only [Ch07.sampleCross, X_mat, Y_vec, PiLp.smul_apply, hsum, Matrix.mulVec,
          dotProduct, Matrix.transpose_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
        congr 1
        rw [Fin.sum_univ_eq_sum_range (fun c => (X c ω).ofLp c₁ * Y c ω) n]
        exact Finset.sum_congr rfl fun i _ => mul_comm (Y i ω) ((X i ω).ofLp c₁)
      change (Ch07.sampleGram X n ω)⁻¹ *ᵥ (Ch07.sampleCross X Y n ω).ofLp = _
      rw [hgram_eq, hcross, Ch07.matrix_smul_inv hinv_ne, inv_inv, Matrix.smul_mulVec,
        Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
      rfl
    have hdecomp := (result_8_5_cls_minimum_distance X_mat Y_vec R 0 hX_inj hn).1
    have hsse_le : Ch03.olsSSE X_mat Y_vec (βcls_nl n ω).ofLp ≤
        Ch03.olsSSE X_mat Y_vec b.ofLp := h_min n ω hω b hb
    have hd1 := hdecomp (βcls_nl n ω).ofLp
    have hd2 := hdecomp b.ofLp
    rw [← hgram_eq, ← hols_eq] at hd1 hd2
    linarith

/-! ### Result (8.15 inequality constraint at the boundary) -/

/-- ECON Result (8.15 inequality constraint at the boundary).
Asymptotic dichotomy for inequality-constrained minimum distance:
1. Strict interior regime: under `Assumption7_2 P Y X`, `Assumption8_2 P What W`,
   `ContinuousAt r β`, and `∀ j, 0 < r β j`, any a.e.-measurable sequence `βtilde` feasible for
   `r(b) ≥ 0` and minimizing `mdCriterion` over `{b | ∀ j, 0 ≤ r b j}` satisfies
   `P(βtilde_n ≠ β̂_n) → 0` and `√n (βtilde_n - β) →d N(0, V_β)`.
2. Scalar boundary regime (`k = 1`, `β = 0`): for `1 ≤ n` and `0 < w`, `max bhat 0` uniquely
   minimizes `n * w * (bhat - b)^2` on `{b : ℝ | 0 ≤ b}`. If `√n * β̂_n →d Z` with
   `Z ~ gaussianReal 0 v`, then `β̃_n := max (β̂_n) 0` satisfies `√n * β̃_n →d max Z 0`. -/
theorem result_8_15_inequality_constraint_boundary :
    (∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
       {k q : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
       {What : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ} {W : Matrix (Fin k) (Fin k) ℝ}
       {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)}
       {βtilde : ℕ → Ω → EuclideanSpace ℝ (Fin k)},
      Ch07.Assumption7_2 P Y X →
      Assumption8_2 P What W →
      ContinuousAt r (Ch07.projCoef P (Y 0) (X 0)) →
      (∀ j : Fin q, 0 < r (Ch07.projCoef P (Y 0) (X 0)) j) →
      (∀ n, AEMeasurable (βtilde n) P) →
      (∀ n ω (j : Fin q), 0 ≤ r (βtilde n ω) j) →
      (∀ n ω (b : EuclideanSpace ℝ (Fin k)), (∀ j : Fin q, 0 ≤ r b j) →
        mdCriterion n (What n ω) (Ch07.olsEstimator Y X n ω).ofLp (βtilde n ω).ofLp ≤
          mdCriterion n (What n ω) (Ch07.olsEstimator Y X n ω).ofLp b.ofLp) →
      Tendsto (fun n => P {ω | βtilde n ω ≠ Ch07.olsEstimator Y X n ω}) atTop (𝓝 0) ∧
        ∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
          {Z : Ω' → EuclideanSpace ℝ (Fin k)},
          HasLaw Z (multivariateGaussian 0 (Ch07.asympVarBeta P (Y 0) (X 0))) P' →
          TendstoInDistribution
            (fun (n : ℕ) ω =>
              Real.sqrt (n : ℝ) • (βtilde n ω - Ch07.projCoef P (Y 0) (X 0)))
            atTop Z (fun _ => P) P') ∧
    ((∀ {n : ℕ} {w : ℝ}, 1 ≤ n → 0 < w → ∀ bhat b : ℝ, 0 ≤ b →
        (n : ℝ) * w * (bhat - max bhat 0) ^ 2 ≤ (n : ℝ) * w * (bhat - b) ^ 2 ∧
          ((n : ℝ) * w * (bhat - b) ^ 2 = (n : ℝ) * w * (bhat - max bhat 0) ^ 2 ↔
            b = max bhat 0)) ∧
      ∀ {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
        {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
        {βhat : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {v : ℝ≥0},
        HasLaw Z (ProbabilityTheory.gaussianReal 0 v) P' →
        TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt (n : ℝ) * βhat n ω)
          atTop Z (fun _ => P) P' →
        TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt (n : ℝ) * max (βhat n ω) 0)
          atTop (fun ω' => max (Z ω') 0) (fun _ => P) P') := by
  constructor
  · -- Part 1: Strict interior regime
    intro Ω _ P _ k q Y X What W r βtilde h7 h82 hr_cont hr_pos h_aem _h_feas h_min
    set β := Ch07.projCoef P (Y 0) (X 0)
    obtain ⟨lam0, hlam_pos, hW_lb⟩ := exists_posDef_lower_eigenbound h82.posDef_W
    have hWhat_mat : TendstoInMeasure P What atTop (fun _ => W) :=
      Ch07.tendstoInMeasure_matrix_iff_entry.mpr h82.tendstoInMeasure_What
    have hW_bad : Tendsto (fun n => P {ω | lam0 / 2 ≤ ‖What n ω - W‖}) atTop (𝓝 0) :=
      (tendstoInMeasure_iff_norm.mp hWhat_mat) (lam0 / 2) (half_pos hlam_pos)
    -- Neighborhood U = ball β δ_r on which ∀ j, 0 < r b j
    have hev_pos : ∀ᶠ b in 𝓝 β, ∀ j : Fin q, 0 < r b j := by
      rw [eventually_all]
      intro j
      exact ((PiLp.continuous_apply 2 _ j).continuousAt.comp hr_cont).eventually
        (lt_mem_nhds (hr_pos j))
    obtain ⟨δ_r, hδr_pos, hδr_ball⟩ := Metric.mem_nhds_iff.mp hev_pos
    have hβ_inm := (Ch07.theorem_7_1 h7.toAssumption7_1).2.2.2.2
    have hols_out : Tendsto (fun n => P {ω | δ_r ≤ ‖Ch07.olsEstimator Y X n ω - β‖})
        atTop (𝓝 0) :=
      (tendstoInMeasure_iff_norm.mp hβ_inm) δ_r hδr_pos
    have hprob_neq : Tendsto (fun n => P {ω | βtilde n ω ≠ Ch07.olsEstimator Y X n ω})
        atTop (𝓝 0) := by
      have hsum_bad : Tendsto
          (fun n => P {ω | lam0 / 2 ≤ ‖What n ω - W‖} +
            P {ω | δ_r ≤ ‖Ch07.olsEstimator Y X n ω - β‖}) atTop (𝓝 0) := by
        simpa using Tendsto.add hW_bad hols_out
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_bad
        (Eventually.of_forall fun _ => zero_le) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hsub : {ω | βtilde n ω ≠ Ch07.olsEstimator Y X n ω} ⊆
          {ω | lam0 / 2 ≤ ‖What n ω - W‖} ∪ {ω | δ_r ≤ ‖Ch07.olsEstimator Y X n ω - β‖} := by
        intro ω hne
        by_contra hnot
        simp only [Set.mem_union, Set.mem_ofPred, not_or, not_le] at hnot
        obtain ⟨hW_ω, hb_ω⟩ := hnot
        have hW_pd : (What n ω).PosDef :=
          (posDef_and_quadForm_sandwich_of_close (h82.isHermitian_What n ω) hlam_pos
            hW_lb hW_ω.le).1
        have hmem_ball : Ch07.olsEstimator Y X n ω ∈ Metric.ball β δ_r := by
          simpa [Metric.mem_ball, dist_eq_norm] using hb_ω
        have hbhat_feas : ∀ j : Fin q, 0 ≤ r (Ch07.olsEstimator Y X n ω) j :=
          fun j => (hδr_ball hmem_ball j).le
        have hJ_le := h_min n ω (Ch07.olsEstimator Y X n ω) hbhat_feas
        have hJ_bhat : mdCriterion n (What n ω) (Ch07.olsEstimator Y X n ω).ofLp
            (Ch07.olsEstimator Y X n ω).ofLp = 0 := by
          simp [mdCriterion]
        rw [hJ_bhat] at hJ_le
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        dsimp only [mdCriterion] at hJ_le
        have hq_nonpos : ((Ch07.olsEstimator Y X n ω).ofLp - (βtilde n ω).ofLp) ⬝ᵥ
            (What n ω *ᵥ ((Ch07.olsEstimator Y X n ω).ofLp - (βtilde n ω).ofLp)) ≤ 0 :=
          nonpos_of_mul_nonpos_right hJ_le hn_pos
        have hdiff_ne : (Ch07.olsEstimator Y X n ω).ofLp - (βtilde n ω).ofLp ≠ 0 := by
          intro h0
          apply hne
          ext a
          exact (sub_eq_zero.mp (congrFun h0 a)).symm
        have hq_pos := hW_pd.dotProduct_mulVec_pos hdiff_ne
        rw [star_trivial] at hq_pos
        linarith
      exact (measure_mono hsub).trans (measure_union_le _ _)
    refine ⟨hprob_neq, ?_⟩
    intro Ω' _ P' _ Z hZ
    have hols_clt := Ch07.theorem_7_3 h7 hZ
    let diff_n : ℕ → Ω → EuclideanSpace ℝ (Fin k) := fun n ω =>
      Real.sqrt (n : ℝ) • (βtilde n ω - Ch07.olsEstimator Y X n ω)
    have hdiff_inm : TendstoInMeasure P diff_n atTop (fun _ => 0) := by
      rw [tendstoInMeasure_iff_norm]
      intro ε hε
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hprob_neq
        (fun _ => zero_le) fun n => ?_
      refine measure_mono fun ω hω => ?_
      intro heq
      simp [diff_n, heq, hε.not_ge] at hω
    have hols_aem : ∀ n, AEMeasurable (Ch07.olsEstimator Y X n) P := fun n => by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have h0 : Ch07.olsEstimator Y X 0 = fun _ => 0 := by
          ext ω a; simp [Ch07.olsEstimator, Ch07.sampleCross]
        rw [h0]; exact aemeasurable_const
      · have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
        have hsc := hols_clt.forall_aemeasurable n
        have hrec : Ch07.olsEstimator Y X n = fun ω =>
            (Real.sqrt (n : ℝ))⁻¹ • (Real.sqrt (n : ℝ) • (Ch07.olsEstimator Y X n ω - β)) + β := by
          ext ω a; simp [smul_smul, inv_mul_cancel₀ hsn]
        rw [hrec]
        exact (hsc.const_smul (Real.sqrt (n : ℝ))⁻¹).add_const β
    have hdiff_aem : ∀ n, AEMeasurable (diff_n n) P := fun n =>
      ((h_aem n).sub (hols_aem n)).const_smul (Real.sqrt (n : ℝ))
    have hsum := slutsky_vec_add hols_clt hdiff_inm hdiff_aem
    refine hsum.congr (fun n => Eventually.of_forall fun ω => ?_)
      (Eventually.of_forall fun ω' => by simp)
    ext a
    simp only [diff_n, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  · -- Part 2: Scalar boundary regime k = 1, β = 0
    refine ⟨?_, ?_⟩
    · intro n w hn hw bhat b hb
      have hnw_pos : 0 < (n : ℝ) * w := mul_pos (Nat.cast_pos.mpr hn) hw
      have hsq_le : (bhat - max bhat 0) ^ 2 ≤ (bhat - b) ^ 2 := by
        rcases le_or_gt 0 bhat with hbhat_nn | hbhat_neg
        · rw [max_eq_left hbhat_nn, sub_self]
          nlinarith [sq_nonneg (bhat - b)]
        · rw [max_eq_right hbhat_neg.le, sub_zero]
          nlinarith [sq_nonneg b]
      refine ⟨mul_le_mul_of_nonneg_left hsq_le hnw_pos.le, ?_⟩
      constructor
      · intro heq
        have hsq_eq : (bhat - b) ^ 2 = (bhat - max bhat 0) ^ 2 :=
          mul_left_cancel₀ hnw_pos.ne' heq
        rcases le_or_gt 0 bhat with hbhat_nn | hbhat_neg
        · rw [max_eq_left hbhat_nn] at hsq_eq ⊢
          have h0 : (bhat - b) ^ 2 = 0 := by linarith
          linarith [sq_eq_zero_iff.mp h0]
        · rw [max_eq_right hbhat_neg.le] at hsq_eq ⊢
          have hprod : b * (b - 2 * bhat) = 0 := by linarith
          rcases mul_eq_zero.mp hprod with hb0 | hb2
          · exact hb0
          · linarith
      · rintro rfl; rfl
    · intro Ω Ω' _ _ P _ P' _ βhat Z v _hZ hconv
      have hcomp := hconv.continuous_comp (g := fun x : ℝ => max x 0)
        (continuous_id.max (continuous_const (y := (0 : ℝ))))
      refine hcomp.congr (fun n => Eventually.of_forall fun ω => ?_)
        (Eventually.of_forall fun _ => rfl)
      dsimp only [Function.comp_apply, id_eq]
      have hsn_nn : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
      rcases le_or_gt 0 (βhat n ω) with hnn | hneg
      · rw [max_eq_left hnn, max_eq_left (mul_nonneg hsn_nn hnn)]
      · rw [max_eq_right hneg.le, mul_zero,
          max_eq_right (mul_nonpos_of_nonneg_of_nonpos hsn_nn hneg.le)]

/-- ECON Result (8.15 inequality constraint at the boundary).
Part 1 (strict interior regime) of `result_8_15_inequality_constraint_boundary` with the
feasibility and minimizer hypotheses required only on measurable events `G n` with
`P (G n)ᶜ → 0`, instead of at every `n` and every `ω`. -/
theorem result_8_15_inequality_constraint_boundary_eventually
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k q : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {What : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ} {W : Matrix (Fin k) (Fin k) ℝ}
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)}
    {βtilde : ℕ → Ω → EuclideanSpace ℝ (Fin k)} {G : ℕ → Set Ω}
    (h7 : Ch07.Assumption7_2 P Y X)
    (h82 : Assumption8_2 P What W)
    (hr_cont : ContinuousAt r (Ch07.projCoef P (Y 0) (X 0)))
    (hr_pos : ∀ j : Fin q, 0 < r (Ch07.projCoef P (Y 0) (X 0)) j)
    (hG_meas : ∀ n, MeasurableSet (G n))
    (hG : Tendsto (fun n => P ((G n)ᶜ)) atTop (𝓝 0))
    (h_aem : ∀ n, AEMeasurable (βtilde n) P)
    (h_feas : ∀ n, ∀ ω ∈ G n, ∀ j : Fin q, 0 ≤ r (βtilde n ω) j)
    (h_min : ∀ n, ∀ ω ∈ G n, ∀ b : EuclideanSpace ℝ (Fin k), (∀ j : Fin q, 0 ≤ r b j) →
      mdCriterion n (What n ω) (Ch07.olsEstimator Y X n ω).ofLp (βtilde n ω).ofLp ≤
        mdCriterion n (What n ω) (Ch07.olsEstimator Y X n ω).ofLp b.ofLp) :
    Tendsto (fun n => P {ω | βtilde n ω ≠ Ch07.olsEstimator Y X n ω}) atTop (𝓝 0) ∧
      ∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
        {Z : Ω' → EuclideanSpace ℝ (Fin k)},
        HasLaw Z (multivariateGaussian 0 (Ch07.asympVarBeta P (Y 0) (X 0))) P' →
        TendstoInDistribution
          (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (βtilde n ω - Ch07.projCoef P (Y 0) (X 0)))
          atTop Z (fun _ => P) P' := by
  classical
  set β := Ch07.projCoef P (Y 0) (X 0) with hβ
  let What' : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ := fun n => (G n).indicator (What n)
  let βt' : ℕ → Ω → EuclideanSpace ℝ (Fin k) :=
    fun n ω => (G n).indicator (fun ω => βtilde n ω - β) ω + β
  have hWeq : ∀ n, ∀ ω ∈ G n, What' n ω = What n ω := fun n ω hω =>
    Set.indicator_of_mem hω _
  have hWne : ∀ n, ∀ ω, ω ∉ G n → What' n ω = 0 := fun n ω hω =>
    Set.indicator_of_notMem hω _
  have hβeq : ∀ n, ∀ ω ∈ G n, βt' n ω = βtilde n ω := by
    intro n ω hω
    simp only [βt', Set.indicator_of_mem hω, sub_add_cancel]
  have hβne : ∀ n, ∀ ω, ω ∉ G n → βt' n ω = β := by
    intro n ω hω
    simp only [βt', Set.indicator_of_notMem hω, zero_add]
  have h82' : Assumption8_2 P What' W :=
    { aemeasurable_What := fun n => (h82.aemeasurable_What n).indicator (hG_meas n)
      isHermitian_What := fun n ω => by
        by_cases hω : ω ∈ G n
        · rw [hWeq n ω hω]; exact h82.isHermitian_What n ω
        · rw [hWne n ω hω]; exact Matrix.isHermitian_zero
      tendstoInMeasure_What := fun i j =>
        theorem_8_10_tendstoInMeasure_of_eqOn_compl hG
          (fun n ω hω => by
            show What' n ω i j = What n ω i j
            rw [hWeq n ω hω])
          (h82.tendstoInMeasure_What i j)
      posDef_W := h82.posDef_W }
  have h_aem' : ∀ n, AEMeasurable (βt' n) P := fun n =>
    (((h_aem n).sub_const β).indicator (hG_meas n)).add_const β
  have h_feas' : ∀ n ω (j : Fin q), 0 ≤ r (βt' n ω) j := by
    intro n ω j
    by_cases hω : ω ∈ G n
    · rw [hβeq n ω hω]; exact h_feas n ω hω j
    · rw [hβne n ω hω]; exact (hr_pos j).le
  have h_min' : ∀ n ω (b : EuclideanSpace ℝ (Fin k)), (∀ j : Fin q, 0 ≤ r b j) →
      mdCriterion n (What' n ω) (Ch07.olsEstimator Y X n ω).ofLp (βt' n ω).ofLp ≤
        mdCriterion n (What' n ω) (Ch07.olsEstimator Y X n ω).ofLp b.ofLp := by
    intro n ω b hb
    by_cases hω : ω ∈ G n
    · rw [hWeq n ω hω, hβeq n ω hω]; exact h_min n ω hω b hb
    · rw [hWne n ω hω]; simp [mdCriterion]
  obtain ⟨hne, hclt⟩ := result_8_15_inequality_constraint_boundary.{_, _, 0, 0}.1 h7 h82' hr_cont hr_pos
    h_aem' h_feas' h_min'
  refine ⟨?_, ?_⟩
  · have hsub : ∀ n, {ω | βtilde n ω ≠ Ch07.olsEstimator Y X n ω} ⊆
        {ω | βt' n ω ≠ Ch07.olsEstimator Y X n ω} ∪ (G n)ᶜ := by
      intro n ω hω
      by_cases hmem : ω ∈ G n
      · left
        show βt' n ω ≠ Ch07.olsEstimator Y X n ω
        rw [hβeq n ω hmem]
        exact hω
      · right
        exact hmem
    have hle : ∀ n, P {ω | βtilde n ω ≠ Ch07.olsEstimator Y X n ω} ≤
        P {ω | βt' n ω ≠ Ch07.olsEstimator Y X n ω} + P ((G n)ᶜ) :=
      fun n => (measure_mono (hsub n)).trans (measure_union_le _ _)
    have hsum : Tendsto (fun n => P {ω | βt' n ω ≠ Ch07.olsEstimator Y X n ω} + P ((G n)ᶜ))
        atTop (𝓝 0) := by
      simpa using hne.add hG
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => zero_le) hle
  · intro Ω' _ P' _ Z hZ
    have h1 := hclt hZ
    have h0 : TendstoInMeasure P (fun (_ : ℕ) (_ : Ω) => (0 : EuclideanSpace ℝ (Fin k)))
        atTop 0 := by
      intro ε hε
      simp [hε.ne']
    refine tendstoInDistribution_of_tendstoInMeasure_sub _ Z h1 ?_ ?_
    · refine theorem_8_10_tendstoInMeasure_of_eqOn_compl hG (fun n ω hω => ?_) h0
      simp [hβeq n ω hω, hβ]
    · intro n
      exact ((h_aem n).sub_const β).const_smul (Real.sqrt (n : ℝ))

end Hansen_METRICS.Ch08
