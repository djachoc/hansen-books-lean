import Hansen_METRICS.Ch29.LassoRates
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.StrongLaw
import Mathlib.Tactic

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory StatLean.HighDimensionalStatistics
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Hansen_METRICS.Ch29

/-- ECON Theorem 29.5. Transposing the design transfers an inner product to coefficient space. -/
theorem pr_inner_transpose {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (v : EuclideanSpace ℝ (Fin p)) (e : EuclideanSpace ℝ (Fin n)) :
    ⟪designMap X v, e⟫_ℝ = ⟪v, designMap Xᵀ e⟫_ℝ := by
  unfold designMap
  have h := Matrix.toEuclideanLin_conjTranspose_eq_adjoint X
  rw [conjTranspose_eq_transpose_of_trivial] at h
  rw [h, LinearMap.adjoint_inner_right]

/-- ECON Theorem 29.5. The fitted-score remainder splits into three score terms and two fitted-value products. -/
theorem pr_score_remainder {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (e v : EuclideanSpace ℝ (Fin n)) (a b : EuclideanSpace ℝ (Fin p)) (θ : ℝ) :
    let A := designMap X a
    let B := designMap X b
    |⟪v - A, e - B + θ • A⟫_ℝ - ⟪v, e⟫_ℝ| ≤
      l1Norm a * linfNorm (designMap Xᵀ e) +
      l1Norm b * linfNorm (designMap Xᵀ v) +
      |θ| * (l1Norm a * linfNorm (designMap Xᵀ v)) +
      ‖A‖ * ‖B‖ + |θ| * ‖A‖ ^ 2 := by
  dsimp
  let A := designMap X a
  let B := designMap X b
  change |⟪v - A, e - B + θ • A⟫_ℝ - ⟪v, e⟫_ℝ| ≤
    l1Norm a * linfNorm (designMap Xᵀ e) +
    l1Norm b * linfNorm (designMap Xᵀ v) +
    |θ| * (l1Norm a * linfNorm (designMap Xᵀ v)) +
    ‖A‖ * ‖B‖ + |θ| * ‖A‖ ^ 2
  have hexpand : ⟪v - A, e - B + θ • A⟫_ℝ - ⟪v, e⟫_ℝ =
      -⟪A, e⟫_ℝ - ⟪v, B⟫_ℝ + θ * ⟪v, A⟫_ℝ + ⟪A, B⟫_ℝ - θ * ⟪A, A⟫_ℝ := by
    simp only [inner_sub_left, inner_add_right, inner_sub_right, real_inner_smul_right]
    ring
  have he : |⟪A, e⟫_ℝ| ≤ l1Norm a * linfNorm (designMap Xᵀ e) := by
    rw [pr_inner_transpose X a e]
    exact abs_inner_le_l1Norm_mul_linfNorm _ _
  have hB : |⟪v, B⟫_ℝ| ≤ l1Norm b * linfNorm (designMap Xᵀ v) := by
    rw [← real_inner_comm v B, pr_inner_transpose X b v]
    exact abs_inner_le_l1Norm_mul_linfNorm _ _
  have hA : |θ * ⟪v, A⟫_ℝ| ≤ |θ| * (l1Norm a * linfNorm (designMap Xᵀ v)) := by
    rw [abs_mul, ← real_inner_comm v A, pr_inner_transpose X a v]
    exact mul_le_mul_of_nonneg_left (abs_inner_le_l1Norm_mul_linfNorm _ _) (abs_nonneg θ)
  have hAB : |⟪A, B⟫_ℝ| ≤ ‖A‖ * ‖B‖ := abs_real_inner_le_norm A B
  have hAA : |θ * ⟪A, A⟫_ℝ| = |θ| * ‖A‖ ^ 2 := by
    rw [abs_mul, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg ‖A‖)]
  have hsub (x y : ℝ) : |x - y| ≤ |x| + |y| := by
    simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le x 0 y
  rw [hexpand]
  apply le_trans (hsub _ _)
  apply add_le_add _ hAA.le
  apply le_trans (abs_add_le _ _)
  apply add_le_add _ hAB
  apply le_trans (abs_add_le _ _)
  apply add_le_add _ hA
  exact (hsub _ _).trans (add_le_add (by simpa only [abs_neg] using he) hB)

/-- ECON Theorem 29.5. The first n scalar observations form a Euclidean sample vector. -/
def euclideanRows {Ω : Type*} (r : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => r i.val ω

/-- ECON Theorem 29.5. The partially linear estimate regresses the residualized outcome on residualized treatment. -/
def partialLinearRegression {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (D Y : EuclideanSpace ℝ (Fin n)) (γhat ηhat : EuclideanSpace ℝ (Fin p)) : ℝ :=
  let V := D - designMap X γhat
  let U := Y - designMap X ηhat
  ⟪V, U⟫_ℝ / ⟪V, V⟫_ℝ

/-- ECON Theorem 29.5. A conditional error law with independent, jointly sub-Gaussian row pairs. -/
def jointlySubgaussianRows {n : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) (σ2 : ℝ≥0) : Prop :=
  iIndepFun (fun i : Fin n => fun z : EuclideanSpace ℝ (Fin n) ×
    EuclideanSpace ℝ (Fin n) => (z.1.ofLp i, z.2.ofLp i)) P ∧
  ∀ i : Fin n, ∀ a b : ℝ,
    HasSubgaussianMGF (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      a * z.1.ofLp i + b * z.2.ofLp i) (⟨a ^ 2 + b ^ 2, by positivity⟩ * σ2) P

/-- ECON Theorem 29.5. Independent sampling, exogeneity, conditional noise, and the sparse design assumptions for the partially linear model. -/
structure PartialLinearSample {Ω Ζ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ζ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : ℕ → ℕ) (Z : ℕ → Ω → Ζ)
    (e V : Ζ → ℝ) (x : ∀ n, Ζ → EuclideanSpace ℝ (Fin (p n)))
    (β γ : ∀ n, EuclideanSpace ℝ (Fin (p n))) (θ c : ℝ) (σ2 : ℝ≥0) : Prop where
  sample_measurable : ∀ i, Measurable (Z i)
  independent : iIndepFun Z μ
  identical : ∀ i, IdentDistrib (Z i) (Z 0) μ μ
  covariate_measurable : ∀ n, Measurable (x n)
  outcome_error_measurable : Measurable e
  treatment_error_measurable : Measurable V
  outcomes_square : MemLp (e ∘ Z 0) 2 μ
  treatment_square : MemLp (V ∘ Z 0) 2 μ
  score_square : MemLp (fun ω => V (Z 0 ω) * e (Z 0 ω)) 2 μ
  treatment_nonzero : 0 < ∫ ω, V (Z 0 ω) ^ 2 ∂μ
  treatment_exogeneity : ∀ n,
    μ[V ∘ Z 0 | MeasurableSpace.comap (x n ∘ Z 0) inferInstance] =ᵐ[μ] 0
  outcome_exogeneity : ∀ n,
    let XD := fun ω => (x n (Z 0 ω), ⟪γ n, x n (Z 0 ω)⟫_ℝ + V (Z 0 ω))
    μ[e ∘ Z 0 | MeasurableSpace.comap XD inferInstance] =ᵐ[μ] 0
  column_energy : ∀ n, ∀ᵐ ω ∂μ, ∀ j : Fin (p n),
    ∑ i : Fin n, ((x n (Z i.val ω)).ofLp j) ^ 2 ≤ n
  error_kernel : ∀ n,
    let X := fun ω : Ω => Matrix.of fun i : Fin n => fun j : Fin (p n) =>
      (x n (Z i.val ω)).ofLp j
    let F := fun ω => (euclideanRows (fun i => e ∘ Z i) n ω,
      euclideanRows (fun i => V ∘ Z i) n ω)
    ∀ᵐ A ∂(μ.map X), jointlySubgaussianRows (condDistrib F X μ A) σ2
  first_stage_RE :
    let X := fun n (ω : Ω) => Matrix.of fun i : Fin n => fun j : Fin (p n) =>
      (x n (Z i.val ω)).ofLp j
    Assumption29_1 μ p X γ c
  reduced_form_RE :
    let X := fun n (ω : Ω) => Matrix.of fun i : Fin n => fun j : Fin (p n) =>
      (x n (Z i.val ω)).ofLp j
    Assumption29_1 μ p X (fun n => β n + θ • γ n) c
  dimension_grows : Tendsto p atTop atTop
  sparse :
    Tendsto (fun n =>
      (((coefficientSupport (β n)).card + (coefficientSupport (γ n)).card : ℕ) : ℝ) *
        Real.log (p n) / Real.sqrt n) atTop (𝓝 0)

/-- ECON Theorem 29.5. The design, treatment, and outcome arrays generated by the partially linear model. -/
def partialLinearArrays {Ω Ζ : Type*} (Z : ℕ → Ω → Ζ)
    (e V : Ζ → ℝ) {p : ℕ → ℕ} (x : ∀ n, Ζ → EuclideanSpace ℝ (Fin (p n)))
    (β γ : ∀ n, EuclideanSpace ℝ (Fin (p n))) (θ : ℝ) (n : ℕ) (ω : Ω) :
    Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  let X := Matrix.of fun (i : Fin n) (j : Fin (p n)) => (x n (Z i.val ω)).ofLp j
  let D := designMap X (γ n) + euclideanRows (fun i => V ∘ Z i) n ω
  let Y := θ • D + designMap X (β n) + euclideanRows (fun i => e ∘ Z i) n ω
  (X, D, Y)

/-- ECON Theorem 29.5. The score second moment divided by the squared treatment-residual second moment. -/
def partialLinearLimitVariance {Ω Ζ : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Z : ℕ → Ω → Ζ) (e V : Ζ → ℝ) : ℝ≥0 :=
  ⟨(∫ ω, (V (Z 0 ω) * e (Z 0 ω)) ^ 2 ∂μ) / (∫ ω, V (Z 0 ω) ^ 2 ∂μ) ^ 2,
    div_nonneg (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)⟩

/-- ECON Theorem 29.5. Treatment residual times outcome error has zero expectation by conditional exogeneity. -/
theorem partialLinearMeanZero {Ω Ζ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ζ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℕ → ℕ} {Z : ℕ → Ω → Ζ}
    {e V : Ζ → ℝ} {x : ∀ n, Ζ → EuclideanSpace ℝ (Fin (p n))}
    {β γ : ∀ n, EuclideanSpace ℝ (Fin (p n))} {θ c : ℝ} {σ2 : ℝ≥0}
    (hModel : PartialLinearSample μ p Z e V x β γ θ c σ2) :
    ∫ ω, V (Z 0 ω) * e (Z 0 ω) ∂μ = 0 := by
  let M := fun (ω : Ω) => (x 0 (Z 0 ω), ⟪γ 0, x 0 (Z 0 ω)⟫_ℝ + V (Z 0 ω))
  have hf : Measurable (fun z : EuclideanSpace ℝ (Fin (p 0)) × ℝ => z.2 - ⟪γ 0, z.1⟫_ℝ) :=
    (continuous_snd.sub (continuous_const.inner continuous_fst)).measurable
  have hV : StronglyMeasurable[MeasurableSpace.comap M inferInstance] (V ∘ Z 0) := by
    apply Measurable.stronglyMeasurable
    have hc : @Measurable Ω ℝ (MeasurableSpace.comap M inferInstance) _ ((fun z => z.2 - ⟪γ 0, z.1⟫_ℝ) ∘ M) :=
      hf.comp (comap_measurable M)
    convert hc using 1
    ext ω
    simp [M]
  have hM : Measurable M :=
    ((hModel.covariate_measurable 0).comp (hModel.sample_measurable 0)).prodMk
      (((continuous_const.inner continuous_id).measurable.comp
        ((hModel.covariate_measurable 0).comp (hModel.sample_measurable 0))).add
          (hModel.treatment_error_measurable.comp (hModel.sample_measurable 0)))
  have hme : MeasurableSpace.comap M inferInstance ≤ mΩ := hM.comap_le
  have hTrim : IsFiniteMeasure (μ.trim hme) := isFiniteMeasure_trim hme
  have hex : μ[e ∘ Z 0 | MeasurableSpace.comap M inferInstance] =ᵐ[μ] 0 :=
    hModel.outcome_exogeneity 0
  change (∫ ω, ((V ∘ Z 0) * (e ∘ Z 0)) ω ∂μ) = 0
  rw [← integral_condExp hme]
  calc
    _ = ∫ ω, (V ∘ Z 0) ω * μ[e ∘ Z 0 | MeasurableSpace.comap M inferInstance] ω ∂μ :=
      integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hV
        (hModel.score_square.integrable one_le_two) (hModel.outcomes_square.integrable one_le_two))
    _ = ∫ _ω : Ω, (0 : ℝ) ∂μ := integral_congr_ae (by
      filter_upwards [hex] with ω hω
      simp [hω])
    _ = 0 := integral_zero _ _

/-- ECON Theorem 29.5. The infeasible score has the Gaussian limit dictated by the structural second moment. -/
theorem partialLinearIdealScoreCLT {Ω Ζ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ζ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℕ → ℕ} {Z : ℕ → Ω → Ζ}
    {e V : Ζ → ℝ} {x : ∀ n, Ζ → EuclideanSpace ℝ (Fin (p n))}
    {β γ : ∀ n, EuclideanSpace ℝ (Fin (p n))} {θ c : ℝ} {σ2 : ℝ≥0}
    (hModel : PartialLinearSample μ p Z e V x β γ θ c σ2) :
    TendstoInDistribution (fun (n : ℕ) ω =>
      (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, V (Z i ω) * e (Z i ω)) atTop
      (id : ℝ → ℝ) (fun _ => μ)
      (gaussianReal 0 (∫ ω, (V (Z 0 ω) * e (Z 0 ω)) ^ 2 ∂μ).toNNReal) := by
  let f := fun z => V z * e z
  let W := fun i => f ∘ Z i
  have hf : Measurable f := hModel.treatment_error_measurable.mul hModel.outcome_error_measurable
  have hm (i : ℕ) : Measurable (W i) := hf.comp (hModel.sample_measurable i)
  have hi : iIndepFun W μ := hModel.independent.comp (fun _ => f) (fun _ => hf)
  have hident (i : ℕ) : IdentDistrib (W i) (W 0) μ μ := (hModel.identical i).comp hf
  have hmean : ∫ ω, W 0 ω ∂μ = 0 := partialLinearMeanZero hModel
  have hvar : variance (W 0) μ = ∫ ω, (W 0 ω) ^ 2 ∂μ := by
    rw [variance_eq_integral (hm 0).aemeasurable, hmean]
    simp
  have hY : HasLaw (id : ℝ → ℝ) (gaussianReal 0 (variance (W 0) μ).toNNReal)
      (gaussianReal 0 (variance (W 0) μ).toNNReal) := ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have hL2 : MemLp (W 0) 2 μ := hModel.score_square
  have H := tendstoInDistribution_inv_sqrt_mul_sum_sub hY hL2 hi hident
  rw [hmean, hvar] at H
  simpa only [mul_zero, sub_zero, W, f, Function.comp_apply] using H

end Hansen_METRICS.Ch29
