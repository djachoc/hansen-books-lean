import Hansen_METRICS.Ch22.MEstimators
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.LinearAlgebra.Matrix.PosDef
import StatLean.AsymptoticStatistics.EmpiricalProcess.ZEstimatorNormality

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open InnerProductSpace
open scoped ENNReal Topology

namespace Hansen_METRICS.Ch23

def loss {X E : Type*} (m : X → E → ℝ) (z : ℝ × X) (θ : E) : ℝ :=
  (z.1 - m z.2 θ) ^ 2

/-- ECON Assumption 23.1. The iid, compactness, continuity, moment and identification
conditions for nonlinear least squares. The joint law of the response and covariate is `P`. -/
structure Assumption23_1 {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {k : ℕ}
    (μ : Measure Ω) (P : Measure (ℝ × X)) (Z : ℕ → Ω → ℝ × X)
    (Θ : Set (EuclideanSpace ℝ (Fin k))) (θ₀ : EuclideanSpace ℝ (Fin k))
    (m : X → EuclideanSpace ℝ (Fin k) → ℝ) : Prop where
  indep : iIndepFun Z μ
  ident : ∀ i, IdentDistrib (Z i) (Z 0) μ μ
  law : μ.map (Z 0) = P
  compact : IsCompact Θ
  true_mem : θ₀ ∈ Θ
  measurable_section : ∀ θ ∈ Θ, Measurable (fun x => m x θ)
  continuous_section : ∀ᵐ z ∂P, ContinuousOn (m z.2) Θ
  response_L2 : MemLp Prod.fst 2 P
  envelope : ∃ M : X → ℝ, Measurable M ∧ MemLp (fun z => M z.2) 2 P ∧
    ∀ᵐ z ∂P, ∀ θ ∈ Θ, |m z.2 θ| ≤ M z.2
  identified : ∀ θ ∈ Θ, θ ≠ θ₀ →
    Hansen_METRICS.Ch22.populationCriterion P (loss m) θ₀ <
      Hansen_METRICS.Ch22.populationCriterion P (loss m) θ

/-- ECON Theorem 23.1. Under Assumption 23.1, an empirical least-squares near-minimizer
with a vanishing criterion gap is consistent. -/
theorem theorem_23_1 {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {k : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure (ℝ × X)}
    {Z : ℕ → Ω → ℝ × X}
    {Θ : Set (EuclideanSpace ℝ (Fin k))} {θ₀ : EuclideanSpace ℝ (Fin k)}
    {m : X → EuclideanSpace ℝ (Fin k) → ℝ}
    (h : Assumption23_1 μ P Z Θ θ₀ m) {θhat : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (hmem : ∀ n, ∀ᵐ ω ∂μ, θhat n ω ∈ Θ)
    {R : ℕ → Ω → ℝ}
    (hnear : ∀ n, ∀ᵐ ω ∂μ,
      Hansen_METRICS.Ch22.sampleCriterion Z (loss m) n ω (θhat n ω) ≤
        Hansen_METRICS.Ch22.sampleCriterion Z (loss m) n ω θ₀ + R n ω)
    (hR : TendstoInMeasure μ R atTop (fun _ => 0)) :
    TendstoInMeasure μ θhat atTop (fun _ => θ₀) := by
  obtain ⟨M, _, hM, hbound⟩ := h.envelope
  refine Hansen_METRICS.Ch22.theorem_22_3 μ P h.indep h.ident h.law h.compact (loss m) ?_ ?_
    (G := fun z => 2 * z.1 ^ 2 + 2 * M z.2 ^ 2) ?_ ?_ h.true_mem h.identified hmem hnear hR
  · intro θ hθ
    exact (measurable_fst.sub ((h.measurable_section θ hθ).comp measurable_snd)).pow_const 2
  · filter_upwards [h.continuous_section] with z hz
    exact (continuousOn_const.sub hz).pow 2
  · exact (h.response_L2.integrable_sq.const_mul 2).add (hM.integrable_sq.const_mul 2)
  · filter_upwards [hbound] with z hz
    intro θ hθ
    rw [loss, abs_of_nonneg (sq_nonneg _)]
    have hm := hz θ hθ
    have hMa : 0 ≤ M z.2 := (abs_nonneg _).trans hm
    have hsq : (m z.2 θ) ^ 2 ≤ (M z.2) ^ 2 := by
      rw [← sq_abs (m z.2 θ)]
      exact pow_le_pow_left₀ (abs_nonneg _) hm 2
    nlinarith [sq_nonneg (z.1 + m z.2 θ)]

/-- ECON Assumption 23.2. Population Gram matrix of the gradients at the true parameter. -/
def gradientGram {X : Type*} [MeasurableSpace X] {k : ℕ}
    (P : Measure (ℝ × X)) (m : X → EuclideanSpace ℝ (Fin k) → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin k)) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j =>
    ∫ z, gradient (m z.2) θ₀ i * gradient (m z.2) θ₀ j ∂P

/-- ECON Assumption 23.2. Correct specification, fourth moments, local smoothness under
uniform fourth-moment envelopes, and a positive-definite population Gram matrix. -/
structure Assumption23_2 {X : Type*} [MeasurableSpace X] {k : ℕ}
    (P : Measure (ℝ × X)) (Θ : Set (EuclideanSpace ℝ (Fin k)))
    (θ₀ : EuclideanSpace ℝ (Fin k)) (m : X → EuclideanSpace ℝ (Fin k) → ℝ) : Prop where
  conditional_mean :
    P[fun z => z.1 - m z.2 θ₀ | MeasurableSpace.comap Prod.snd inferInstance] =ᵐ[P] 0
  response_L4 : MemLp Prod.fst 4 P
  local_smooth :
    ∃ r > 0, ∃ U : Set (EuclideanSpace ℝ (Fin k)), IsOpen U ∧
      Metric.closedBall θ₀ r ⊆ U ∧ Metric.closedBall θ₀ r ⊆ interior Θ ∧
      (∀ᵐ z ∂P, ContDiffOn ℝ 2 (m z.2) U) ∧
      ∃ M₀ M₁ M₂ : X → ℝ, Measurable M₀ ∧ Measurable M₁ ∧ Measurable M₂ ∧
        MemLp (fun z => M₀ z.2) 4 P ∧ MemLp (fun z => M₁ z.2) 4 P ∧
        MemLp (fun z => M₂ z.2) 4 P ∧
        ∀ᵐ z ∂P, ∀ θ ∈ Metric.closedBall θ₀ r,
          |m z.2 θ| ≤ M₀ z.2 ∧ ‖gradient (m z.2) θ‖ ≤ M₁ z.2 ∧
          ‖fderiv ℝ (gradient (m z.2)) θ‖ ≤ M₂ z.2
  gram_pos : (gradientGram P m θ₀).PosDef

/-- ECON Theorem 23.2. The score of half the squared-error loss. -/
def nllsScore {X : Type*} {k : ℕ}
    (m : X → EuclideanSpace ℝ (Fin k) → ℝ) (θ : EuclideanSpace ℝ (Fin k))
    (z : ℝ × X) : EuclideanSpace ℝ (Fin k) :=
  -(z.1 - m z.2 θ) • gradient (m z.2) θ

/-- ECON Theorem 23.2. The error-weighted second moment of the linearized regressors. -/
def errorWeightedGram {X : Type*} [MeasurableSpace X] {k : ℕ}
    (P : Measure (ℝ × X)) (m : X → EuclideanSpace ℝ (Fin k) → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin k)) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j =>
    ∫ z, gradient (m z.2) θ₀ i * gradient (m z.2) θ₀ j * (z.1 - m z.2 θ₀) ^ 2 ∂P

/-- ECON Theorem 23.2. The score second moment equals the error-weighted Gram matrix. -/
theorem nllsScore_cov {X : Type*} [MeasurableSpace X] {k : ℕ}
    (P : Measure (ℝ × X)) (m : X → EuclideanSpace ℝ (Fin k) → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin k)) :
    AsymptoticStatistics.EmpiricalProcess.psiCov P
      (Hansen_METRICS.Ch22.coordinateScore (nllsScore m)) θ₀ = errorWeightedGram P m θ₀ := by
  ext i j
  unfold AsymptoticStatistics.EmpiricalProcess.psiCov errorWeightedGram
  change (∫ z, (nllsScore m θ₀ z) i * (nllsScore m θ₀ z) j ∂P) = _
  apply integral_congr_ae
  exact .of_forall fun z => by
    simp only [nllsScore, PiLp.smul_apply, smul_eq_mul]
    ring

/-- ECON Theorem 23.2. The derivative of the score is the gradient outer product
plus the signed residual times the regression Hessian. -/
theorem nllsScore_hasFDerivAt {X : Type*} {k : ℕ}
    (m : X → EuclideanSpace ℝ (Fin k) → ℝ) (z : ℝ × X)
    (θ : EuclideanSpace ℝ (Fin k))
    (hm : DifferentiableAt ℝ (m z.2) θ) (hg : DifferentiableAt ℝ (gradient (m z.2)) θ) :
    HasFDerivAt (fun t => nllsScore m t z)
      ((m z.2 θ - z.1) • fderiv ℝ (gradient (m z.2)) θ +
        (toDual ℝ _ (gradient (m z.2) θ)).smulRight (gradient (m z.2) θ)) θ := by
  have hd := (hm.hasFDerivAt.sub_const z.1).smul hg.hasFDerivAt
  rw [← toDual_gradient] at hd
  change HasFDerivAt (fun t => (m z.2 t - z.1) • gradient (m z.2) t) _ θ at hd
  simpa only [nllsScore, neg_sub] using hd

/-- ECON Theorem 23.2. The uniform fourth-moment envelopes bound the norm of
the derivative of the nonlinear least-squares score. -/
theorem nllsScore_fderiv_bound {X : Type*} {k : ℕ}
    (m : X → EuclideanSpace ℝ (Fin k) → ℝ) (z : ℝ × X)
    (θ : EuclideanSpace ℝ (Fin k)) {M₀ M₁ M₂ : ℝ}
    (hm : DifferentiableAt ℝ (m z.2) θ) (hg : DifferentiableAt ℝ (gradient (m z.2)) θ)
    (h₀ : |m z.2 θ| ≤ M₀) (h₁ : ‖gradient (m z.2) θ‖ ≤ M₁)
    (h₂ : ‖fderiv ℝ (gradient (m z.2)) θ‖ ≤ M₂) :
    ‖fderiv ℝ (fun t => nllsScore m t z) θ‖ ≤ M₁ ^ 2 + M₂ * (|z.1| + M₀) := by
  rw [(nllsScore_hasFDerivAt m z θ hm hg).fderiv]
  calc
    _ ≤ ‖(m z.2 θ - z.1) • fderiv ℝ (gradient (m z.2)) θ‖ +
        ‖(toDual ℝ _ (gradient (m z.2) θ)).smulRight (gradient (m z.2) θ)‖ := norm_add_le _ _
    _ ≤ (|z.1| + M₀) * M₂ + M₁ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_smulRight_apply,
        (toDual ℝ (EuclideanSpace ℝ (Fin k))).norm_map, ← pow_two]
      apply add_le_add
      · exact mul_le_mul ((abs_sub _ _).trans (by linarith)) h₂ (norm_nonneg _)
          (add_nonneg (abs_nonneg _) ((abs_nonneg _).trans h₀))
      · exact pow_le_pow_left₀ (norm_nonneg _) h₁ 2
    _ = _ := by ring

private theorem four_four_two : ENNReal.HolderTriple 4 4 2 :=
  ⟨by rw [← two_mul, show (4 : ENNReal) = 2 * 2 by norm_num,
      ENNReal.mul_inv (by norm_num) (by norm_num), ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]⟩

/-- ECON Theorem 23.2. The derivative modulus derived from the regression envelopes
is square-integrable by Hölder's inequality. -/
theorem nllsScore_modulus_memLp {Z : Type*} [MeasurableSpace Z] {P : Measure Z}
    {Y M₀ M₁ M₂ : Z → ℝ} (hY : MemLp Y 4 P)
    (h₀ : MemLp M₀ 4 P) (h₁ : MemLp M₁ 4 P) (h₂ : MemLp M₂ 4 P) :
    MemLp (fun z => M₁ z ^ 2 + M₂ z * (|Y z| + M₀ z)) 2 P := by
  have := four_four_two
  have h1sq : MemLp (fun z => M₁ z ^ 2) 2 P := by
    simpa only [pow_two] using h₁.fun_mul (r := 2) h₁
  have hYa : MemLp (fun z => |Y z|) 4 P := by
    simpa only [Real.norm_eq_abs] using hY.norm
  have hsum : MemLp (fun z => |Y z| + M₀ z) 4 P := hYa.add h₀
  exact h1sq.add (h₂.fun_mul (r := 2) hsum)

/-- ECON Theorem 23.2. Under the conditional mean restriction, integrable products
of the regression error with covariate-measurable factors integrate to zero. -/
theorem nlls_residual_cross_zero {X : Type*} [MeasurableSpace X]
    {P : Measure (ℝ × X)} [IsProbabilityMeasure P]
    (e g : ℝ × X → ℝ)
    (he : Integrable e P) (hge : Integrable (g * e) P)
    (hg : AEStronglyMeasurable[MeasurableSpace.comap Prod.snd inferInstance] g P)
    (hcond : P[e | MeasurableSpace.comap Prod.snd inferInstance] =ᵐ[P] 0) :
    (∫ z, g z * e z ∂P) = 0 := by
  have hm : MeasurableSpace.comap (Prod.snd : ℝ × X → X) ‹MeasurableSpace X› ≤
      (inferInstance : MeasurableSpace (ℝ × X)) :=
    (show Measurable (Prod.snd : ℝ × X → X) from measurable_snd).comap_le
  let mX := MeasurableSpace.comap (Prod.snd : ℝ × X → X) ‹MeasurableSpace X›
  have hpull : P[g * e | mX] =ᵐ[P] g * P[e | mX] :=
    condExp_mul_of_aestronglyMeasurable_left hg hge he
  have hz : P[g * e | mX] =ᵐ[P] 0 := hpull.trans (hcond.mono fun z hz => by
    change g z * P[e | mX] z = 0
    change P[e | mX] z = 0 at hz
    rw [hz, mul_zero])
  change (∫ z, (g * e) z ∂P) = 0
  rw [← integral_condExp hm (f := g * e), integral_congr_ae hz]
  exact integral_zero _ _

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). The closed-form
critical value is positive and is the unique nonnegative solution at level `1 - α`. -/
theorem thresholdF_criticalValue {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    let c := -2 * Real.log (1 - Real.sqrt (1 - α))
    0 < c ∧ (1 - Real.exp (-c / 2)) ^ 2 = 1 - α ∧
      ∀ x : ℝ, 0 ≤ x → (1 - Real.exp (-x / 2)) ^ 2 = 1 - α → x = c := by
  let s := Real.sqrt (1 - α)
  have hs : 0 < s := Real.sqrt_pos_of_pos (by linarith)
  have hs_sq : s ^ 2 = 1 - α := Real.sq_sqrt (by linarith)
  have hs₁ : s < 1 := by nlinarith
  let c := -2 * Real.log (1 - s)
  change 0 < c ∧ (1 - Real.exp (-c / 2)) ^ 2 = 1 - α ∧
    ∀ x : ℝ, 0 ≤ x → (1 - Real.exp (-x / 2)) ^ 2 = 1 - α → x = c
  have hc : 0 < c := by
    dsimp only [c]
    have hl := Real.log_neg (show 0 < 1 - s by linarith) (show 1 - s < 1 by linarith)
    linarith
  have hec : Real.exp (-c / 2) = 1 - s := by
    rw [show -c / 2 = Real.log (1 - s) by dsimp only [c]; ring,
      Real.exp_log (by linarith)]
  refine ⟨hc, by simpa only [hec, sub_sub_cancel] using hs_sq, fun x hx heq => ?_⟩
  have hx' : 0 ≤ 1 - Real.exp (-x / 2) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have hxs : 1 - Real.exp (-x / 2) = s := by
    rw [← hs_sq] at heq
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp heq).resolve_right (by linarith)
  have harg : -x / 2 = -c / 2 := Real.exp_injective (by rw [hec]; linarith)
  linarith

end Hansen_METRICS.Ch23
