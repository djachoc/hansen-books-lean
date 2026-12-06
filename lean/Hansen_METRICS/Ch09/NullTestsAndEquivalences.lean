import Hansen_METRICS.Ch05
import Hansen_METRICS.Ch07
import Hansen_METRICS.Ch08
import Hansen_PSE.Ch08.DeltaMethodAndPlugin
import Hansen_PSE.Ch08.StochasticOrders
import StatLean.AsymptoticStatistics.EmpiricalProcess.HalfLineBridgeTransport
import StatLean.HypothesisTesting.ForMathlib.NoncentralChiSquared
import StatLean.MultipleTesting.ForMathlib.ChiSquared
import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
ECON Chapter 9, Part 1: Asymptotic Null Tests, Minimum Distance, F, Hausman, Score, and Reparameterization Invariance.

Formalizes Sections 9.1-9.17 of Bruce E. Hansen (2022), *Econometrics*.
Core Chapter 9 testing definitions (`asympPValue`, `varHatThetaGen`, `stdErrorGen`,
  `tStatisticGen`, `waldStatisticGen`, `mdStatInf`, `emdStat`, `homoMdStat`, `fStatMatrix`,
  `fStatisticLinear`, `hausmanStat`, `scoreStatNormal`).
`theorem_9_1` (`Theorem 9.1`),
`result_9_7_uniform_null_limit_p` (`Result (9.7 uniform null limit of the p-value)`),
`theorem_9_2` (`Theorem 9.2`),
`theorem_9_3` (`Theorem 9.3`),
`result_9_12_linear_minimum_distance_wald` (`Result (9.12 linear minimum distance and Wald equality)`),
`theorem_9_4` (`Theorem 9.4`),
`result_9_13_linear_homoskedastic_test_equality` (`Result (9.13 linear homoskedastic test equality)`),
`theorem_9_5` (`Theorem 9.5`),
`theorem_9_6` (`Theorem 9.6`),
`theorem_9_7` (`Theorem 9.7`),
`result_9_16_score_f_test_equivalence` (`Result (9.16 score and F test equivalence)`),
`result_9_17_invariance_minimum_distance_tests` (`Result (9.17 invariance of minimum distance tests)`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Matrix Real Finset Asymptotics
open scoped ENNReal NNReal Topology RealInnerProductSpace Matrix.Norms.Frobenius

namespace Hansen_METRICS.Ch09

open Hansen_PSE.Common

/-! ### Core Chapter 9 Test Statistic Definitions -/

/-- ECON Definition (9.7 asymptotic p-value).
Asymptotic p-value `p = 1 - cdf G t` computed from a reference asymptotic null distribution `G`. -/
def asympPValue (G : Measure ℝ) (t : ℝ) : ℝ :=
  1 - ProbabilityTheory.cdf G t

/-- ECON Definition (9.9 Wald statistic).
Plug-in asymptotic covariance matrix estimator `V̂_θ = R̂ᵀ V̂_β R̂` formed from an arbitrary
`k × k` asymptotic covariance estimator sequence `Vhat`. Specializes definitionally (`rfl`) to
`Ch07.varHatTheta hc Y X r` when `Vhat = Ch07.varHatHC hc Y X`. -/
def varHatThetaGen {Ω : Type*} {k q : ℕ}
    (Vhat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ)
    (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)) (n : ℕ) (ω : Ω) :
    Matrix (Fin q) (Fin q) ℝ :=
  (Ch07.gradTransposed r (Ch07.olsEstimator Y X n ω))ᵀ * Vhat n ω *
    Ch07.gradTransposed r (Ch07.olsEstimator Y X n ω)

/-- ECON Definition (9.2 absolute t-statistic).
Asymptotic standard error `s(θ̂) = √(n⁻¹ V̂_θ)` for a scalar transformation `r : ℝ^k → ℝ^1` and
covariance estimator `Vhat`. Specializes definitionally to `Ch07.stdError hc Y X r`. -/
def stdErrorGen {Ω : Type*} {k : ℕ}
    (Vhat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ)
    (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin 1)) (n : ℕ) (ω : Ω) : ℝ :=
  Real.sqrt ((n : ℝ)⁻¹ * varHatThetaGen Vhat Y X r n ω 0 0)

/-- ECON Definition (9.2 absolute t-statistic).
Studentized t-statistic `T(θ₀) = (θ̂ - θ₀) / s(θ̂)` using total division (`x / 0 = 0`) and
covariance estimator `Vhat`. Specializes definitionally to `Ch07.tStatistic hc Y X r θ₀`. -/
def tStatisticGen {Ω : Type*} {k : ℕ}
    (Vhat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ)
    (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin 1)) (θ₀ : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (r (Ch07.olsEstimator Y X n ω) 0 - θ₀) / stdErrorGen Vhat Y X r n ω

/-- ECON Definition (9.9 Wald statistic).
Wald statistic `W(θ₀) = n (θ̂ - θ₀)ᵀ V̂_θ⁻¹ (θ̂ - θ₀)` using total matrix inversion and covariance
estimator `Vhat`. Specializes definitionally to `Ch07.waldStatistic hc Y X r θ₀`. -/
def waldStatisticGen {Ω : Type*} {k q : ℕ}
    (Vhat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ)
    (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q))
    (θ₀ : EuclideanSpace ℝ (Fin q)) (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ) * ((r (Ch07.olsEstimator Y X n ω) - θ₀).ofLp ⬝ᵥ
    ((varHatThetaGen Vhat Y X r n ω)⁻¹ *ᵥ (r (Ch07.olsEstimator Y X n ω) - θ₀).ofLp))

/-- ECON Definition (9.12 minimum distance statistic).
Criterion-based minimum distance statistic `J = ⨅_{b ∈ B₀} n (bhat - b)ᵀ What (bhat - b)` indexed
over the subtype `↥B₀` so no measurable argmin selection is required. -/
def mdStatInf {k : ℕ} (n : ℕ) (What : Matrix (Fin k) (Fin k) ℝ)
    (bhat : EuclideanSpace ℝ (Fin k)) (B₀ : Set (EuclideanSpace ℝ (Fin k))) : ℝ :=
  ⨅ b : B₀, Ch08.mdCriterion n What bhat.ofLp b.1.ofLp

/-- ECON Definition (9.12 minimum distance statistic).
Efficient minimum distance test statistic `J* = ⨅_{b ∈ B₀} n (β̂ - b)ᵀ V̂_β⁻¹ (β̂ - b)` (9.10). -/
def emdStat {Ω : Type*} {k : ℕ}
    (Vhat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ)
    (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (B₀ : Set (EuclideanSpace ℝ (Fin k))) (n : ℕ) (ω : Ω) : ℝ :=
  mdStatInf n (Vhat n ω)⁻¹ (Ch07.olsEstimator Y X n ω) B₀

/-- ECON Definition (9.13 homoskedastic minimum distance statistic).
Homoskedastic minimum distance test statistic `J⁰ = ⨅_{b ∈ B₀} n (β̂ - b)ᵀ (s⁻² Q̂_{XX}) (β̂ - b)`. -/
def homoMdStat {Ω : Type*} {k : ℕ}
    (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (B₀ : Set (EuclideanSpace ℝ (Fin k))) (n : ℕ) (ω : Ω) : ℝ :=
  mdStatInf n ((Ch07.sSq Y X n ω)⁻¹ • Ch07.sampleGram X n ω) (Ch07.olsEstimator Y X n ω) B₀

/-- ECON Definition (9.14 F statistic).
Finite-sample matrix F statistic `F = (SSE(btilde) - SSE(β̂_ols)) / (q s²)` (9.13). -/
def fStatMatrix {n k : ℕ} (q : ℕ) (X : Matrix (Fin n) (Fin k) ℝ) (Y : Fin n → ℝ)
    (btilde : Fin k → ℝ) : ℝ :=
  (Ch03.olsSSE X Y btilde - Ch03.olsSSE X Y (Ch03.olsCoef X Y)) /
    ((q : ℝ) * (Ch03.olsSSE X Y (Ch03.olsCoef X Y) / ((n : ℝ) - (k : ℝ))))

/-- ECON Definition (9.14 F statistic).
Sample-indexed linear-hypothesis F statistic `F = (SSE(β̃_cls) - SSE(β̂_ols)) / (q s²)` (9.13). -/
def fStatisticLinear {Ω : Type*} {k q : ℕ}
    (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (R : Matrix (Fin k) (Fin q) ℝ) (θ₀ : Fin q → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (Ch03.olsSSE (Matrix.of fun (i : Fin n) a => X i ω a) (fun i : Fin n => Y i ω)
      (Ch08.clsEstimator Y X R θ₀ n ω).ofLp -
    Ch03.olsSSE (Matrix.of fun (i : Fin n) a => X i ω a) (fun i : Fin n => Y i ω)
      (Ch07.olsEstimator Y X n ω).ofLp) /
    ((q : ℝ) * Ch07.sSq Y X n ω)

/-- ECON Definition (9.15 Hausman statistic).
Quadratic Hausman test statistic `H = n (bhat - btilde)ᵀ R̂ (R̂ᵀ V̂ R̂)⁻¹ R̂ᵀ (bhat - btilde)`. -/
def hausmanStat {k q : ℕ} (n : ℕ) (Vhat : Matrix (Fin k) (Fin k) ℝ)
    (Rhat : Matrix (Fin k) (Fin q) ℝ)
    (bhat btilde : EuclideanSpace ℝ (Fin k)) : ℝ :=
  (n : ℝ) * ((bhat - btilde).ofLp ⬝ᵥ
    ((Rhat * (Rhatᵀ * Vhat * Rhat)⁻¹ * Rhatᵀ) *ᵥ (bhat - btilde).ofLp))

/-- ECON Definition (9.16 score statistic).
Normal-regression score (Lagrange multiplier) statistic `S = ((Xᵀ ẽ)ᵀ (Xᵀ X)⁻¹ (Xᵀ ẽ)) / σ̃²`. -/
def scoreStatNormal {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (etilde : Fin n → ℝ) (σtildeSq : ℝ) : ℝ :=
  ((Xᵀ *ᵥ etilde) ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ etilde))) / σtildeSq

/-! ### Internal Probability, Portmanteau, Matrix, and Measurability Helpers -/

private lemma posDef_fin_one_iff_ch09 (M : Matrix (Fin 1) (Fin 1) ℝ) :
    M.PosDef ↔ 0 < M 0 0 := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · intro h
    have hv : (fun _ : Fin 1 => (1 : ℝ)) ≠ 0 := fun hc => one_ne_zero (congrFun hc 0)
    simpa [dotProduct, Matrix.mulVec] using h.2 hv
  · intro hpos
    refine ⟨?_, fun v hv => ?_⟩
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
      ext i j; fin_cases i; fin_cases j; rfl
    · have hv0 : v 0 ≠ 0 := fun h0 => hv (funext fun i => by fin_cases i; exact h0)
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_one]
      nlinarith [mul_self_pos.mpr hv0]

private lemma chiSquared_singleton_zero {q : ℕ} (hq : 0 < q) (c : ℝ) :
    (StatLean.MultipleTesting.chiSquared q) {c} = 0 := by
  have : NeZero q := ⟨hq.ne'⟩
  change (gammaMeasure ((q : ℝ) / 2) (1 / 2)) {c} = 0
  rw [gammaMeasure, withDensity_apply _ (measurableSet_singleton c),
    Measure.restrict_eq_zero.mpr (measure_singleton c)]
  simp

private lemma dotProduct_transpose_mulVec_self {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (u : Fin d → ℝ) : u ⬝ᵥ (Mᵀ *ᵥ u) = u ⬝ᵥ (M *ᵥ u) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma dotProduct_mulVec_left {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) : (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma mdCriterion_smul {k : ℕ} (n : ℕ) (c : ℝ) (W : Matrix (Fin k) (Fin k) ℝ)
    (bhat b : Fin k → ℝ) :
    Ch08.mdCriterion n (c • W) bhat b = c * Ch08.mdCriterion n W bhat b := by
  dsimp [Ch08.mdCriterion]
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  ring

private lemma continuous_symmetrize_ch09 {d : ℕ} :
    Continuous (fun M : Matrix (Fin d) (Fin d) ℝ => (1 / 2 : ℝ) • (M + Mᵀ)) := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
  have h1 : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ => M a b) :=
    (continuous_apply b).comp (continuous_apply a)
  have h2 : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ => M b a) :=
    (continuous_apply a).comp (continuous_apply b)
  exact continuous_const.mul (h1.add h2)

private lemma map_map_aemeasurable_ch09 {Ω β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] [MeasurableSpace γ] {μ : Measure Ω} {f : Ω → β} {g : β → γ}
    (hg : Measurable g) (hf : AEMeasurable f μ) :
    (μ.map f).map g = μ.map (g ∘ f) := by
  ext s hs
  rw [Measure.map_apply hg hs, Measure.map_apply_of_aemeasurable hf (hg hs),
    Measure.map_apply_of_aemeasurable (hg.comp_aemeasurable hf) hs, Set.preimage_comp]

private lemma tendsto_probReal_Ioi_of_tendstoInDistribution
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : ℕ → Ω → ℝ} {W₀ : Ω' → ℝ}
    (hW : TendstoInDistribution W atTop W₀ P P')
    {c : ℝ} (hnull : (P'.map W₀) {c} = 0) :
    Tendsto (fun n => (P n).real {ω | c < W n ω}) atTop (𝓝 ((P'.map W₀).real (Ioi c))) := by
  have h1 : ∀ n, IsProbabilityMeasure ((P n).map (W n)) :=
    fun n => isProbabilityMeasure_map_of_aemeasurable (hW.forall_aemeasurable n)
  have h0 : IsProbabilityMeasure (P'.map W₀) :=
    isProbabilityMeasure_map_of_aemeasurable hW.aemeasurable_limit
  have hfr : (((⟨P'.map W₀, h0⟩ : ProbabilityMeasure ℝ) : Measure ℝ)) (frontier (Ioi c)) = 0 := by
    change (P'.map W₀) (frontier (Ioi c)) = 0
    rwa [frontier_Ioi]
  have hport := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hW.tendsto hfr
  have hreal : Tendsto
      (fun n => ((((⟨(P n).map (W n), h1 n⟩ : ProbabilityMeasure ℝ) : Measure ℝ)) (Ioi c)).toReal)
      atTop (𝓝 ((P'.map W₀).real (Ioi c))) := by
    have hfin : (((⟨P'.map W₀, h0⟩ : ProbabilityMeasure ℝ) : Measure ℝ)) (Ioi c) ≠ ⊤ :=
      measure_ne_top _ _
    simpa [Measure.real, Function.comp_def] using (ENNReal.tendsto_toReal hfin).comp hport
  refine hreal.congr fun n => ?_
  change (((P n).map (W n)) (Ioi c)).toReal = (P n).real {ω | c < W n ω}
  rw [Measure.map_apply_of_aemeasurable (hW.forall_aemeasurable n) measurableSet_Ioi,
    ← measureReal_def]
  rfl

private lemma aemeasurable_matrix_entry_ch09 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m k : ℕ} {M : Ω → Matrix (Fin m) (Fin k) ℝ} (hM : AEMeasurable M P)
    (a : Fin m) (b : Fin k) :
    AEMeasurable (fun ω => M ω a b) P :=
  (measurable_pi_apply (X := fun _ : Fin k => ℝ) b).comp_aemeasurable
    ((measurable_pi_apply (X := fun _ : Fin m => Fin k → ℝ) a).comp_aemeasurable hM)

private lemma aemeasurable_matrix_inv_ch09 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {M : Ω → Matrix (Fin d) (Fin d) ℝ} (hM : AEMeasurable M P) :
    AEMeasurable (fun ω => (M ω)⁻¹) P := by
  let vecToMat : EuclideanSpace ℝ (Fin d × Fin d) → Matrix (Fin d) (Fin d) ℝ :=
    fun v => Matrix.of fun a b => v (a, b)
  have hvm_cont : Continuous vecToMat :=
    continuous_pi fun a => continuous_pi fun b => PiLp.continuous_apply 2 _ (a, b)
  let M_vec : Ω → EuclideanSpace ℝ (Fin d × Fin d) :=
    fun ω => WithLp.toLp 2 fun p => M ω p.1 p.2
  have hM_vec : AEMeasurable M_vec P :=
    (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
      (AEMeasurable.of_eval fun p => aemeasurable_matrix_entry_ch09 hM p.1 p.2)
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

private lemma aemeasurable_olsEstimator_ch09 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h : Ch07.Assumption7_2 P Y X) (n : ℕ) :
    AEMeasurable (Ch07.olsEstimator Y X n) P := by
  let P_lim : Measure (EuclideanSpace ℝ (Fin k)) :=
    multivariateGaussian 0 (Ch07.asympVarBeta P (Y 0) (X 0))
  have hlaw : HasLaw (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) P_lim P_lim :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hclt := Ch07.theorem_7_3 h hlaw
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hconst : Ch07.olsEstimator Y X 0 = fun _ => 0 := by
      ext ω a
      simp [Ch07.olsEstimator, Ch07.sampleCross]
    rw [hconst]
    exact aemeasurable_const
  · have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)).ne'
    have hscaled := hclt.forall_aemeasurable n
    have hrec : Ch07.olsEstimator Y X n = fun ω =>
        (Real.sqrt (n : ℝ))⁻¹ • (Real.sqrt (n : ℝ) •
          (Ch07.olsEstimator Y X n ω - Ch07.projCoef P (Y 0) (X 0))) +
          Ch07.projCoef P (Y 0) (X 0) := by
      ext ω a
      simp [smul_smul, inv_mul_cancel₀ hsn]
    rw [hrec]
    exact (hscaled.const_smul (Real.sqrt (n : ℝ))⁻¹).add_const (Ch07.projCoef P (Y 0) (X 0))

private lemma tendstoInMeasure_varHatThetaGen {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k q : ℕ}
    {Vhat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ}
    {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h2 : Ch07.Assumption7_2 P Y X)
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)}
    (h3 : Ch07.Assumption7_3 r (Ch07.projCoef P (Y 0) (X 0)))
    (hV_inm : TendstoInMeasure P Vhat atTop (fun _ => Ch07.asympVarBeta P (Y 0) (X 0))) :
    TendstoInMeasure P (varHatThetaGen Vhat Y X r) atTop
      (fun _ => Ch07.asympVarTheta P (Y 0) (X 0) r) := by
  set β := Ch07.projCoef P (Y 0) (X 0)
  have hβ_inm := (Ch07.theorem_7_1 h2.toAssumption7_1).2.2.2.2
  have hR_inm : TendstoInMeasure P
      (fun n ω => Ch07.gradTransposed r (Ch07.olsEstimator Y X n ω)) atTop
      (fun _ => Ch07.gradTransposed r β) := by
    rw [Ch07.tendstoInMeasure_matrix_iff_entry]
    intro a j
    have hcont : ContinuousAt (fun b => clmToMatrix (fderiv ℝ r b) j a) β :=
      (continuous_clmToMatrix_apply j a).continuousAt.comp h3.continuousAt_fderiv
    exact tendstoInMeasure_comp_continuousAt_const
      (h := fun b => clmToMatrix (fderiv ℝ r b) j a) hcont hβ_inm
  let congMap : Matrix (Fin k) (Fin q) ℝ × Matrix (Fin k) (Fin k) ℝ → Matrix (Fin q) (Fin q) ℝ :=
    fun p => p.1ᵀ * p.2 * p.1
  have hcong_cont : Continuous congMap := by
    let PType := Matrix (Fin k) (Fin q) ℝ × Matrix (Fin k) (Fin k) ℝ
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [congMap, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    refine continuous_finsetSum Finset.univ fun a _ =>
      continuous_finsetSum Finset.univ fun b _ => ?_
    have h1 : Continuous (fun p : PType => p.1 b i) :=
      (continuous_apply i).comp ((continuous_apply b).comp continuous_fst)
    have h2 : Continuous (fun p : PType => p.2 b a) :=
      (continuous_apply a).comp ((continuous_apply b).comp continuous_snd)
    have h3 : Continuous (fun p : PType => p.1 a j) :=
      (continuous_apply j).comp ((continuous_apply a).comp continuous_fst)
    exact (h1.mul h2).mul h3
  have hm := tendstoInMeasure_comp_continuousAt_const (h := congMap) hcong_cont.continuousAt
    (tendstoInMeasure_prodMk_const hR_inm hV_inm)
  exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)

private lemma aemeasurable_varHatThetaGen {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k q : ℕ}
    {Vhat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ}
    (hV_aem : ∀ n, AEMeasurable (Vhat n) P)
    {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h2 : Ch07.Assumption7_2 P Y X)
    (r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)) (n : ℕ) :
    AEMeasurable (varHatThetaGen Vhat Y X r n) P := by
  have hols_aem := aemeasurable_olsEstimator_ch09 h2 n
  have hR_aem : ∀ (a : Fin k) (c : Fin q),
      AEMeasurable (fun ω => Ch07.gradTransposed r (Ch07.olsEstimator Y X n ω) a c) P := fun a c =>
    (measurable_clmToMatrix_fderiv_apply r c a).comp_aemeasurable hols_aem
  refine AEMeasurable.of_eval fun i => AEMeasurable.of_eval fun j => ?_
  simp only [varHatThetaGen, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.aemeasurable_fun_sum Finset.univ fun b _ =>
    (Finset.aemeasurable_fun_sum Finset.univ fun a _ =>
      (hR_aem a i).mul (aemeasurable_matrix_entry_ch09 (hV_aem n) a b)).mul (hR_aem b j)

private lemma cdf_stdGaussian_zero :
    ProbabilityTheory.cdf (gaussianReal 0 1) 0 = 1 / 2 := by
  set γ : Measure ℝ := gaussianReal 0 1
  have : NullSingletonClass γ := ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
  have hZ : HasLaw (id : ℝ → ℝ) γ γ := ⟨aemeasurable_id, Measure.map_id⟩
  have h0 := Ch07.result_7_12_distribution_absolute_standard_normal hZ (le_rfl : (0 : ℝ) ≤ 0)
  have hset : {x : ℝ | |id x| ≤ 0} = {0} := by
    ext x; simp [abs_nonpos_iff]
  rw [hset, measureReal_def, measure_singleton, ENNReal.toReal_zero] at h0
  linarith

private lemma iInf_eq_iInf_denseSeq {α : Type*} [TopologicalSpace α]
    [TopologicalSpace.SeparableSpace α] [Nonempty α] {g : α → ℝ} (hg : Continuous g) :
    (⨅ x : α, g x) = ⨅ m : ℕ, g (TopologicalSpace.denseSeq α m) := by
  set d := TopologicalSpace.denseSeq α
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq α
  have hlb : lowerBounds (Set.range g) = lowerBounds (Set.range (g ∘ d)) := by
    ext c
    simp only [mem_lowerBounds, forall_mem_range, Function.comp_apply]
    constructor
    · exact fun hc m => hc (d m)
    · intro hc x
      have hclosed : IsClosed {y : α | c ≤ g y} := isClosed_Ici.preimage hg
      have hsub : Set.range d ⊆ {y : α | c ≤ g y} := by
        rintro _ ⟨m, rfl⟩; exact hc m
      have hcl := closure_minimal hsub hclosed
      rw [hd.closure_eq] at hcl
      exact hcl trivial
  change sInf (Set.range g) = sInf (Set.range (g ∘ d))
  have hbdd_iff : BddBelow (Set.range g) ↔ BddBelow (Set.range (g ∘ d)) := by
    simp only [BddBelow, hlb]
  by_cases hbdd : BddBelow (Set.range g)
  · have hbdd' : BddBelow (Set.range (g ∘ d)) := hbdd_iff.mp hbdd
    apply le_antisymm
    · refine le_csInf (Set.range_nonempty (g ∘ d)) ?_
      rintro _ ⟨m, rfl⟩
      exact csInf_le hbdd ⟨d m, rfl⟩
    · refine le_csInf (Set.range_nonempty g) ?_
      have hmem : sInf (Set.range (g ∘ d)) ∈ lowerBounds (Set.range (g ∘ d)) :=
        (isGLB_csInf (Set.range_nonempty (g ∘ d)) hbdd').1
      rw [← hlb] at hmem
      exact hmem
  · have hbdd' : ¬ BddBelow (Set.range (g ∘ d)) := fun h => hbdd (hbdd_iff.mpr h)
    rw [Real.sInf_of_not_bddBelow hbdd, Real.sInf_of_not_bddBelow hbdd']

private lemma aemeasurable_mdStatInf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} (n : ℕ) {What : Ω → Matrix (Fin k) (Fin k) ℝ}
    {bhat : Ω → EuclideanSpace ℝ (Fin k)}
    (hW : AEMeasurable What P) (hb : AEMeasurable bhat P)
    (B₀ : Set (EuclideanSpace ℝ (Fin k))) :
    AEMeasurable (fun ω => mdStatInf n (What ω) (bhat ω) B₀) P := by
  by_cases hne : Nonempty B₀
  · have : Nonempty B₀ := hne
    have hcont : ∀ ω : Ω, Continuous (fun b : B₀ => Ch08.mdCriterion n (What ω) (bhat ω).ofLp b.1.ofLp) := by
      intro ω
      simp only [Ch08.mdCriterion, dotProduct, Matrix.mulVec, Pi.sub_apply]
      refine continuous_const.mul (continuous_finsetSum Finset.univ fun a _ => ?_)
      have ha : Continuous (fun b : B₀ => bhat ω a - b.1 a) :=
        continuous_const.sub ((PiLp.continuous_apply 2 _ a).comp continuous_subtype_val)
      refine ha.mul (continuous_finsetSum Finset.univ fun c _ => ?_)
      exact continuous_const.mul
        (continuous_const.sub ((PiLp.continuous_apply 2 _ c).comp continuous_subtype_val))
    have heq : (fun ω => mdStatInf n (What ω) (bhat ω) B₀) =
        fun ω => ⨅ m : ℕ, Ch08.mdCriterion n (What ω) (bhat ω).ofLp
          (TopologicalSpace.denseSeq B₀ m).1.ofLp := by
      ext ω
      exact iInf_eq_iInf_denseSeq (hcont ω)
    rw [heq]
    refine AEMeasurable.iInf fun m => ?_
    set bm := (TopologicalSpace.denseSeq B₀ m).1
    simp only [Ch08.mdCriterion, dotProduct, Matrix.mulVec, Pi.sub_apply]
    refine (Finset.aemeasurable_fun_sum Finset.univ fun a _ => ?_).const_mul (n : ℝ)
    have ha : AEMeasurable (fun ω => bhat ω a - bm a) P :=
      ((PiLp.continuous_apply 2 _ a).measurable.comp_aemeasurable hb).sub_const _
    refine ha.mul (Finset.aemeasurable_fun_sum Finset.univ fun c _ => ?_)
    exact (aemeasurable_matrix_entry_ch09 hW a c).mul
      (((PiLp.continuous_apply 2 _ c).measurable.comp_aemeasurable hb).sub_const _)
  · have : IsEmpty B₀ := not_nonempty_iff.mp hne
    have h0 : (fun ω => mdStatInf n (What ω) (bhat ω) B₀) = fun _ => 0 := by
      ext ω
      change sInf (Set.range fun b : B₀ => Ch08.mdCriterion n (What ω) (bhat ω).ofLp b.1.ofLp) = 0
      rw [Set.range_eq_empty, Real.sInf_empty]
    rw [h0]
    exact aemeasurable_const

/-! ### Theorem 9.1 -/

/-- ECON Theorem 9.1.
Asymptotic Null Distribution and Size of the Two-Sided t-Test: under `Assumption7_2 P Y X`,
measurable `r : ℝ^k → ℝ^1`, `Assumption7_3 r β`, `Assumption7_4 P (Y 0) (X 0) r`, a consistent
covariance estimator `Vhat →p V_β`, null hypothesis `r(β) 0 = θ₀`, `α ∈ (0, 1)`, and critical
value `c` satisfying `2 * (1 - cdf (gaussianReal 0 1) c) = α`:
1. `tStatisticGen Vhat Y X r θ₀ →d Z` (`Z ~ N(0, 1)`), and
2. `P.real {ω | c < |tStatisticGen Vhat Y X r θ₀ n ω|} → α`. -/
theorem theorem_9_1 {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {k : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h2 : Ch07.Assumption7_2 P Y X)
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin 1)} (hr_meas : Measurable r)
    (h3 : Ch07.Assumption7_3 r (Ch07.projCoef P (Y 0) (X 0)))
    (h4 : Ch07.Assumption7_4 P (Y 0) (X 0) r)
    {Vhat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ}
    (hV_aem : ∀ n, AEMeasurable (Vhat n) P)
    (hV_inm : TendstoInMeasure P Vhat atTop (fun _ => Ch07.asympVarBeta P (Y 0) (X 0)))
    {θ₀ : ℝ} (hH0 : r (Ch07.projCoef P (Y 0) (X 0)) 0 = θ₀)
    {α c : ℝ} (_hα0 : 0 < α) (hα1 : α < 1)
    (hc_crit : 2 * (1 - ProbabilityTheory.cdf (gaussianReal 0 1) c) = α)
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution (tStatisticGen Vhat Y X r θ₀) atTop Z (fun _ => P) P' ∧
      Tendsto (fun n => P.real {ω | c < |tStatisticGen Vhat Y X r θ₀ n ω|}) atTop (𝓝 α) := by
  set β := Ch07.projCoef P (Y 0) (X 0)
  set Vθ_mat := Ch07.asympVarTheta P (Y 0) (X 0) r
  set Vθ : ℝ := Vθ_mat 0 0
  have hVθ_pos : 0 < Vθ := (posDef_fin_one_iff_ch09 Vθ_mat).mp h4.posDef_Vθ
  have hsVθ_pos : 0 < Real.sqrt Vθ := Real.sqrt_pos.mpr hVθ_pos
  -- Step 1: Numerator √n * (r(β̂)_0 - θ₀) →d N(0, Vθ)
  let P_mv : Measure (EuclideanSpace ℝ (Fin 1)) := multivariateGaussian 0 Vθ_mat
  have hVθ_eq : clmToMatrix (fderiv ℝ r β) * Ch07.asympVarBeta P (Y 0) (X 0) *
      (clmToMatrix (fderiv ℝ r β))ᵀ = Vθ_mat := by
    simp [Vθ_mat, Ch07.asympVarTheta, Ch07.gradTransposed, β]
  have hY_law : HasLaw (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (multivariateGaussian 0
        (clmToMatrix (fderiv ℝ r β) * Ch07.asympVarBeta P (Y 0) (X 0) *
          (clmToMatrix (fderiv ℝ r β))ᵀ)) P_mv :=
    ⟨aemeasurable_id, by rw [Measure.map_id, hVθ_eq]⟩
  have hvec := Ch07.theorem_7_9 h2 hr_meas h3.differentiableAt.hasFDerivAt hY_law
  have hnum_raw : TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt (n : ℝ) * (r (Ch07.olsEstimator Y X n ω) 0 - r β 0))
      atTop (fun y : EuclideanSpace ℝ (Fin 1) => y 0) (fun _ => P) P_mv :=
    hvec.continuous_comp (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0)
  have hnum : TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt (n : ℝ) * (r (Ch07.olsEstimator Y X n ω) 0 - θ₀))
      atTop (fun y : EuclideanSpace ℝ (Fin 1) => y 0) (fun _ => P) P_mv := by
    simpa only [hH0] using hnum_raw
  have hy0_law : HasLaw (fun y : EuclideanSpace ℝ (Fin 1) => y 0)
      (gaussianReal 0 Vθ.toNNReal) P_mv := by
    have hmp := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin 1)))
      h4.posDef_Vθ.posSemidef (i := (0 : Fin 1))
    exact ⟨hmp.measurable.aemeasurable, by simpa using hmp.map_eq⟩
  -- Step 2: Denominator √(V̂_θ) →p √Vθ and Slutsky quotient
  have hVhat_inm : TendstoInMeasure P (fun n ω => varHatThetaGen Vhat Y X r n ω 0 0) atTop
      (fun _ => Vθ) :=
    (Ch07.tendstoInMeasure_matrix_iff_entry.mp (tendstoInMeasure_varHatThetaGen h2 h3 hV_inm)) 0 0
  have hsqrt_inm : TendstoInMeasure P
      (fun n ω => Real.sqrt (varHatThetaGen Vhat Y X r n ω 0 0)) atTop
      (fun _ => Real.sqrt Vθ) :=
    tendstoInMeasure_comp_continuousAt_const (h := Real.sqrt)
      Real.continuous_sqrt.continuousAt hVhat_inm
  have hsqrt_aem : ∀ n, AEMeasurable
      (fun ω => Real.sqrt (varHatThetaGen Vhat Y X r n ω 0 0)) P :=
    fun n => (aemeasurable_matrix_entry_ch09 (aemeasurable_varHatThetaGen hV_aem h2 r n) 0 0).sqrt
  have hquot := Hansen_PSE.Ch08.theorem_8_7_part3 hnum hsqrt_inm hsqrt_aem hsVθ_pos.ne'
  have hT_eq : ∀ᶠ n : ℕ in atTop,
      tStatisticGen Vhat Y X r θ₀ n =
        fun ω => (Real.sqrt (n : ℝ) * (r (Ch07.olsEstimator Y X n ω) 0 - θ₀)) /
          Real.sqrt (varHatThetaGen Vhat Y X r n ω 0 0) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    ext ω
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    dsimp [tStatisticGen, stdErrorGen]
    rw [Real.sqrt_mul (inv_nonneg.mpr hn_pos.le), Real.sqrt_inv]
    by_cases h0 : Real.sqrt (varHatThetaGen Vhat Y X r n ω 0 0) = 0
    · simp [h0]
    · field_simp [hsn_pos.ne', h0]
  have hT_aem : ∀ n, AEMeasurable (tStatisticGen Vhat Y X r θ₀ n) P := fun n =>
    (((PiLp.continuous_apply 2 _ 0).measurable.comp hr_meas).comp_aemeasurable
      (aemeasurable_olsEstimator_ch09 h2 n) |>.sub_const θ₀).div
      (((aemeasurable_matrix_entry_ch09
        (aemeasurable_varHatThetaGen hV_aem h2 r n) 0 0).const_mul _).sqrt)
  have hstd_law : P_mv.map (fun y : EuclideanSpace ℝ (Fin 1) => y 0 / Real.sqrt Vθ) =
      P'.map Z := by
    have hg_div := gaussianReal_div_const hy0_law (Real.sqrt Vθ)
    have hm0 : (0 : ℝ) / Real.sqrt Vθ = 0 := zero_div _
    have hv1 : Vθ.toNNReal / NNReal.mk (Real.sqrt Vθ ^ 2) (sq_nonneg _) = 1 := by
      apply NNReal.eq
      simp only [NNReal.coe_div, Real.coe_toNNReal _ hVθ_pos.le, NNReal.coe_mk, NNReal.coe_one,
        Real.sq_sqrt hVθ_pos.le, div_self hVθ_pos.ne']
    rw [hm0, hv1] at hg_div
    exact hg_div.map_eq.trans hZ.map_eq.symm
  have : IsProbabilityMeasure
      (P_mv.map (fun y : EuclideanSpace ℝ (Fin 1) => y 0 / Real.sqrt Vθ)) :=
    isProbabilityMeasure_map_of_aemeasurable hquot.aemeasurable_limit
  have : IsProbabilityMeasure (P'.map Z) :=
    isProbabilityMeasure_map_of_aemeasurable hZ.aemeasurable
  have ht_lim : TendstoInDistribution (tStatisticGen Vhat Y X r θ₀) atTop Z (fun _ => P) P' := by
    refine ⟨hT_aem, hZ.aemeasurable, ?_⟩
    have hpt : (⟨P_mv.map (fun y : EuclideanSpace ℝ (Fin 1) => y 0 / Real.sqrt Vθ),
        inferInstance⟩ : ProbabilityMeasure ℝ) = ⟨P'.map Z, inferInstance⟩ := Subtype.ext hstd_law
    rw [← hpt]
    refine hquot.tendsto.congr' ?_
    filter_upwards [hT_eq] with n hn
    ext B; simp [hn]
  -- Step 3: Deduce 0 ≤ c automatically from 0 < α and 2(1 - Φ(c)) = α, then Portmanteau on |T| > c
  set γ : Measure ℝ := gaussianReal 0 1
  have : NullSingletonClass γ := ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
  have hc_nonneg : 0 ≤ c := by
    by_contra hlt
    have hle0 : c ≤ 0 := (not_le.mp hlt).le
    have hmono : ProbabilityTheory.cdf γ c ≤ ProbabilityTheory.cdf γ 0 :=
      ProbabilityTheory.monotone_cdf γ hle0
    rw [cdf_stdGaussian_zero] at hmono
    linarith [hα1, hc_crit]
  have habs_clt : TendstoInDistribution
      (fun n ω => |tStatisticGen Vhat Y X r θ₀ n ω|) atTop (fun ω' => |Z ω'|)
      (fun _ => P) P' :=
    ht_lim.continuous_comp continuous_abs
  have hmap_abs : P'.map (fun ω' => |Z ω'|) = γ.map (fun x : ℝ => |x|) := by
    change P'.map ((fun x : ℝ => |x|) ∘ Z) = _
    rw [← map_map_aemeasurable_ch09 continuous_abs.measurable hZ.aemeasurable, hZ.map_eq]
  have hnull_c : (P'.map (fun ω' => |Z ω'|)) {c} = 0 := by
    rw [hmap_abs, Measure.map_apply continuous_abs.measurable (measurableSet_singleton c)]
    refine measure_mono_null (t := {c} ∪ {-c}) (fun x hx => ?_)
      (measure_union_null (measure_singleton (μ := γ) c) (measure_singleton (μ := γ) (-c)))
    rcases eq_or_eq_neg_of_abs_eq hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hport := tendsto_probReal_Ioi_of_tendstoInDistribution habs_clt hnull_c
  have htail_eq : (P'.map (fun ω' => |Z ω'|)).real (Ioi c) = α := by
    have : IsProbabilityMeasure (γ.map (fun x : ℝ => |x|)) :=
      isProbabilityMeasure_map_of_aemeasurable continuous_abs.measurable.aemeasurable
    rw [hmap_abs, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
    have hm : (γ.map (fun x : ℝ => |x|)).real (Iic c) = γ.real {x : ℝ | |x| ≤ c} := by
      rw [measureReal_def, Measure.map_apply continuous_abs.measurable measurableSet_Iic,
        ← measureReal_def]
      rfl
    have hZ_id : HasLaw (id : ℝ → ℝ) γ γ := ⟨aemeasurable_id, Measure.map_id⟩
    have hdist := Ch07.result_7_12_distribution_absolute_standard_normal hZ_id hc_nonneg
    dsimp only [id] at hdist
    rw [hm, hdist]
    linarith
  rw [htail_eq] at hport
  exact ⟨ht_lim, hport⟩

/-! ### Result (9.7 uniform null limit of the p-value) -/

private lemma uniform01_map_one_sub :
    AsymptoticStatistics.EmpiricalProcess.uniform01.map (fun u : ℝ => 1 - u) =
      AsymptoticStatistics.EmpiricalProcess.uniform01 := by
  set U := AsymptoticStatistics.EmpiricalProcess.uniform01
  have hm1 : Measurable (fun u : ℝ => 1 - u) := by fun_prop
  apply Measure.ext_of_Iic
  intro t
  rw [Measure.map_apply hm1 measurableSet_Iic]
  dsimp only [U, AsymptoticStatistics.EmpiricalProcess.uniform01]
  rw [Measure.restrict_apply (hm1 measurableSet_Iic),
    Measure.restrict_apply measurableSet_Iic]
  by_cases ht0 : t < 0
  · have h1 : ((fun u : ℝ => 1 - u) ⁻¹' Set.Iic t) ∩ Set.Icc 0 1 = ∅ := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Icc,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro hle _ hu1; linarith
    have h2 : Set.Iic t ∩ Set.Icc 0 1 = ∅ := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro hle hu0 _; linarith
    rw [h1, h2]
  · by_cases ht1 : 1 < t
    · have h1 : ((fun u : ℝ => 1 - u) ⁻¹' Set.Iic t) ∩ Set.Icc 0 1 = Set.Icc 0 1 := by
        ext u
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Icc]
        exact ⟨fun h => h.2, fun ⟨hu0, hu1⟩ => ⟨by linarith, hu0, hu1⟩⟩
      have h2 : Set.Iic t ∩ Set.Icc 0 1 = Set.Icc 0 1 := by
        ext u
        simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
        exact ⟨fun h => h.2, fun ⟨hu0, hu1⟩ => ⟨by linarith, hu0, hu1⟩⟩
      rw [h1, h2]
    · have ht_ge0 : 0 ≤ t := not_lt.mp ht0
      have ht_le1 : t ≤ 1 := not_lt.mp ht1
      have h1 : ((fun u : ℝ => 1 - u) ⁻¹' Set.Iic t) ∩ Set.Icc 0 1 = Set.Icc (1 - t) 1 := by
        ext u
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Icc]
        exact ⟨fun ⟨h, _, hu1⟩ => ⟨by linarith, hu1⟩,
          fun ⟨h1t, hu1⟩ => ⟨by linarith, by linarith, hu1⟩⟩
      have h2 : Set.Iic t ∩ Set.Icc 0 1 = Set.Icc 0 t := by
        ext u
        simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
        exact ⟨fun ⟨hut, hu0, _⟩ => ⟨hu0, hut⟩, fun ⟨hu0, hut⟩ => ⟨hut, hu0, by linarith⟩⟩
      rw [h1, h2, Real.volume_Icc, Real.volume_Icc]
      congr 1; ring

/-- ECON Result (9.7 uniform null limit of the p-value).
If `T_n →d ξ` and `G := cdf (P'.map ξ)` is continuous on `ℝ` (requiring no strict monotonicity),
then `p_n = 1 - G(T_n)` converges in distribution to `U[0, 1]`
(`AsymptoticStatistics.EmpiricalProcess.uniform01`). -/
theorem result_9_7_uniform_null_limit_p
    {Ω Ω' Ω'' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ω'']
    {P : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {T : ℕ → Ω → ℝ} {ξ : Ω' → ℝ} {U : Ω'' → ℝ}
    (hT : TendstoInDistribution T atTop ξ P P')
    (hG_cont : Continuous (ProbabilityTheory.cdf (P'.map ξ)))
    (hU : HasLaw U AsymptoticStatistics.EmpiricalProcess.uniform01 P'') :
    TendstoInDistribution (fun n ω => asympPValue (P'.map ξ) (T n ω)) atTop U P P'' := by
  set μ_ξ : Measure ℝ := P'.map ξ
  have : IsProbabilityMeasure μ_ξ :=
    isProbabilityMeasure_map_of_aemeasurable hT.aemeasurable_limit
  have hcomp : Continuous (fun x : ℝ => asympPValue μ_ξ x) :=
    continuous_const.sub hG_cont
  have hp_clt := hT.continuous_comp hcomp
  have hpit := AsymptoticStatistics.EmpiricalProcess.probabilityIntegralTransform μ_ξ hG_cont
  have hlaw_eq : P'.map (fun ω' => asympPValue μ_ξ (ξ ω')) = P''.map U := by
    have hm1 : Measurable (fun u : ℝ => 1 - u) := by fun_prop
    have h1 : P'.map (fun ω' => asympPValue μ_ξ (ξ ω')) =
        (μ_ξ.map (ProbabilityTheory.cdf μ_ξ)).map (fun u : ℝ => 1 - u) := by
      symm
      rw [Measure.map_map hm1 hG_cont.measurable]
      dsimp only [μ_ξ]
      rw [map_map_aemeasurable_ch09 (hm1.comp hG_cont.measurable) hT.aemeasurable_limit]
      rfl
    rw [h1, hpit, uniform01_map_one_sub, hU.map_eq]
  have : IsProbabilityMeasure (P'.map (fun ω' => asympPValue μ_ξ (ξ ω'))) :=
    isProbabilityMeasure_map_of_aemeasurable hp_clt.aemeasurable_limit
  have : IsProbabilityMeasure (P''.map U) :=
    isProbabilityMeasure_map_of_aemeasurable hU.aemeasurable
  refine ⟨hp_clt.forall_aemeasurable, hU.aemeasurable, ?_⟩
  have hpt : (⟨P'.map (fun ω' => asympPValue μ_ξ (ξ ω')), inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨P''.map U, inferInstance⟩ := Subtype.ext hlaw_eq
  rw [← hpt]
  exact hp_clt.tendsto

/-- ECON Result (9.7 uniform null limit of the p-value).
Necessity of continuity: if `1 - G(ξ)` with `G := cdf (P'.map ξ)` has the `U[0, 1]` law, then `G` is
continuous (the law of `ξ` has no atoms). -/
theorem result_9_7_uniform_null_limit_p_converse
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ : Ω' → ℝ} (hξ : AEMeasurable ξ P')
    (hunif : P'.map (fun ω' => asympPValue (P'.map ξ) (ξ ω')) =
      AsymptoticStatistics.EmpiricalProcess.uniform01) :
    Continuous (ProbabilityTheory.cdf (P'.map ξ)) := by
  have : IsProbabilityMeasure (P'.map ξ) := isProbabilityMeasure_map_of_aemeasurable hξ
  have hG_meas : Measurable (fun x : ℝ => asympPValue (P'.map ξ) x) := by
    unfold asympPValue
    exact measurable_const.sub (ProbabilityTheory.cdf (P'.map ξ)).mono.measurable
  have hatom : ∀ x : ℝ, (P'.map ξ) {x} = 0 := by
    intro x
    have h1 : (P'.map ξ) {x} ≤
        (P'.map (fun ω' => asympPValue (P'.map ξ) (ξ ω'))) {asympPValue (P'.map ξ) x} := by
      have hcomp : AEMeasurable (fun ω' => asympPValue (P'.map ξ) (ξ ω')) P' :=
        hG_meas.comp_aemeasurable hξ
      rw [Measure.map_apply_of_aemeasurable hξ (measurableSet_singleton x),
        Measure.map_apply_of_aemeasurable hcomp (measurableSet_singleton _)]
      apply measure_mono
      intro ω hω
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω ⊢
      rw [hω]
    rw [hunif] at h1
    have h2 : AsymptoticStatistics.EmpiricalProcess.uniform01 {asympPValue (P'.map ξ) x} = 0 := by
      unfold AsymptoticStatistics.EmpiricalProcess.uniform01
      rw [Measure.restrict_apply (measurableSet_singleton _)]
      exact measure_mono_null Set.inter_subset_left Real.volume_singleton
    exact nonpos_iff_eq_zero.mp (h1.trans h2.le)
  rw [continuous_iff_continuousAt]
  intro x
  have hmono := (ProbabilityTheory.cdf (P'.map ξ)).mono
  have hsing := (ProbabilityTheory.cdf (P'.map ξ)).measure_singleton x
  rw [ProbabilityTheory.measure_cdf, hatom x] at hsing
  have hle : Function.leftLim (ProbabilityTheory.cdf (P'.map ξ)) x ≤
      ProbabilityTheory.cdf (P'.map ξ) x := hmono.leftLim_le le_rfl
  have hge : ProbabilityTheory.cdf (P'.map ξ) x ≤
      Function.leftLim (ProbabilityTheory.cdf (P'.map ξ)) x := by
    have := ENNReal.ofReal_eq_zero.mp hsing.symm
    linarith
  rw [hmono.continuousAt_iff_leftLim_eq_rightLim, (ProbabilityTheory.cdf (P'.map ξ)).rightLim_eq]
  exact le_antisymm hle hge

/-! ### Theorem 9.2 -/

/-- ECON Theorem 9.2.
Asymptotic Chi-Square Null Distribution and Size of the Wald Test: under `0 < q`,
`Assumption7_2 P Y X`, measurable `r : ℝ^k → ℝ^q`, `Assumption7_3 r β`,
`Assumption7_4 P (Y 0) (X 0) r`, a consistent covariance estimator `Vhat →p V_β`, null hypothesis
`r(β) = θ₀`, and critical value `c` satisfying `(chiSquared q).real (Ioi c) = α`:
1. `waldStatisticGen Vhat Y X r θ₀ →d Q_lim` (`Q_lim ~ χ²_q`), and
2. `P.real {ω | c < waldStatisticGen Vhat Y X r θ₀ n ω} → α`. -/
theorem theorem_9_2 {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {k q : ℕ} (hq : 0 < q)
    {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h2 : Ch07.Assumption7_2 P Y X)
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)} (hr_meas : Measurable r)
    (h3 : Ch07.Assumption7_3 r (Ch07.projCoef P (Y 0) (X 0)))
    (h4 : Ch07.Assumption7_4 P (Y 0) (X 0) r)
    {Vhat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ}
    (hV_aem : ∀ n, AEMeasurable (Vhat n) P)
    (hV_inm : TendstoInMeasure P Vhat atTop (fun _ => Ch07.asympVarBeta P (Y 0) (X 0)))
    {θ₀ : EuclideanSpace ℝ (Fin q)} (hH0 : r (Ch07.projCoef P (Y 0) (X 0)) = θ₀)
    {α c : ℝ} (hc_crit : (StatLean.MultipleTesting.chiSquared q).real (Ioi c) = α)
    {Q_lim : Ω' → ℝ} (hQ_lim : HasLaw Q_lim (StatLean.MultipleTesting.chiSquared q) P') :
    TendstoInDistribution (waldStatisticGen Vhat Y X r θ₀) atTop Q_lim (fun _ => P) P' ∧
      Tendsto (fun n => P.real {ω | c < waldStatisticGen Vhat Y X r θ₀ n ω}) atTop (𝓝 α) := by
  set β := Ch07.projCoef P (Y 0) (X 0)
  set Vθ := Ch07.asympVarTheta P (Y 0) (X 0) r
  let P_mv : Measure (EuclideanSpace ℝ (Fin q)) := multivariateGaussian 0 Vθ
  have hVθ_eq : clmToMatrix (fderiv ℝ r β) * Ch07.asympVarBeta P (Y 0) (X 0) *
      (clmToMatrix (fderiv ℝ r β))ᵀ = Vθ := by
    simp [Vθ, Ch07.asympVarTheta, Ch07.gradTransposed, β]
  have hZ_law' : HasLaw (id : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q))
      (multivariateGaussian 0
        (clmToMatrix (fderiv ℝ r β) * Ch07.asympVarBeta P (Y 0) (X 0) *
          (clmToMatrix (fderiv ℝ r β))ᵀ)) P_mv :=
    ⟨aemeasurable_id, by rw [Measure.map_id, hVθ_eq]⟩
  let Zn : ℕ → Ω → EuclideanSpace ℝ (Fin q) :=
    fun n ω => Real.sqrt (n : ℝ) • (r (Ch07.olsEstimator Y X n ω) - θ₀)
  have hZn_clt : TendstoInDistribution Zn atTop id (fun _ => P) P_mv := by
    have hraw := Ch07.theorem_7_9 h2 hr_meas h3.differentiableAt.hasFDerivAt hZ_law'
    simpa only [Zn, β, hH0] using hraw
  have hVθ_hat_inm := tendstoInMeasure_varHatThetaGen h2 h3 hV_inm
  have hVhat_inv_inm : TendstoInMeasure P
      (fun n ω => (varHatThetaGen Vhat Y X r n ω)⁻¹) atTop (fun _ => Vθ⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
      (Ch07.continuousAt_inv_of_posDef h4.posDef_Vθ) hVθ_hat_inm
  let matToVec : Matrix (Fin q) (Fin q) ℝ → EuclideanSpace ℝ (Fin q × Fin q) :=
    fun M => WithLp.toLp 2 fun p => M p.1 p.2
  let vecToMat : EuclideanSpace ℝ (Fin q × Fin q) → Matrix (Fin q) (Fin q) ℝ :=
    fun v => Matrix.of fun i j => v (i, j)
  have hB_inm : TendstoInMeasure P
      (fun n ω => matToVec (varHatThetaGen Vhat Y X r n ω)⁻¹) atTop
      (fun _ => matToVec Vθ⁻¹) := by
    rw [tendstoInMeasure_euclideanSpace_iff_coord]
    intro p
    exact (Ch07.tendstoInMeasure_matrix_iff_entry.mp hVhat_inv_inm) p.1 p.2
  have hB_aem : ∀ n, AEMeasurable
      (fun ω => matToVec (varHatThetaGen Vhat Y X r n ω)⁻¹) P := fun n => by
    have hinv := aemeasurable_matrix_inv_ch09 (aemeasurable_varHatThetaGen hV_aem h2 r n)
    exact (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
      (AEMeasurable.of_eval fun p => aemeasurable_matrix_entry_ch09 hinv p.1 p.2)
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
  have hW_eq : (fun n ω => qform (Zn n ω, matToVec (varHatThetaGen Vhat Y X r n ω)⁻¹)) =
      waldStatisticGen Vhat Y X r θ₀ := by
    ext n ω
    simp only [qform, Zn, matToVec, vecToMat, waldStatisticGen, dotProduct, Matrix.mulVec,
      Matrix.of_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg n)
    calc (Real.sqrt (n : ℝ) * (r (Ch07.olsEstimator Y X n ω) - θ₀) i) *
            ((varHatThetaGen Vhat Y X r n ω)⁻¹ i j *
              (Real.sqrt (n : ℝ) * (r (Ch07.olsEstimator Y X n ω) - θ₀) j))
        = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) *
            ((r (Ch07.olsEstimator Y X n ω) - θ₀) i *
              ((varHatThetaGen Vhat Y X r n ω)⁻¹ i j *
                (r (Ch07.olsEstimator Y X n ω) - θ₀) j)) := by ring
      _ = (n : ℝ) * ((r (Ch07.olsEstimator Y X n ω) - θ₀) i *
            ((varHatThetaGen Vhat Y X r n ω)⁻¹ i j *
              (r (Ch07.olsEstimator Y X n ω) - θ₀) j)) := by rw [hsq]
  rw [hW_eq] at hqf_clt
  dsimp only [id] at hqf_clt
  have hlim_fn : (fun z : EuclideanSpace ℝ (Fin q) => qform (z, matToVec Vθ⁻¹)) =
      fun z => ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) Vθ⁻¹ z⟫ := by
    ext z
    rw [Matrix.inner_toEuclideanCLM]
    rfl
  rw [hlim_fn] at hqf_clt
  have hchi_map := StatLean.HypothesisTesting.multivariateGaussian_map_inner_inv_eq_chiSquared
    hq h4.posDef_Vθ
  have hmap_eq : P_mv.map (fun z => ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) Vθ⁻¹ z⟫) =
      P'.map Q_lim := hchi_map.trans hQ_lim.map_eq.symm
  have : IsProbabilityMeasure
      (P_mv.map (fun z => ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) Vθ⁻¹ z⟫)) :=
    isProbabilityMeasure_map_of_aemeasurable hqf_clt.aemeasurable_limit
  have : IsProbabilityMeasure (P'.map Q_lim) :=
    isProbabilityMeasure_map_of_aemeasurable hQ_lim.aemeasurable
  have hW_clt : TendstoInDistribution (waldStatisticGen Vhat Y X r θ₀)
      atTop Q_lim (fun _ => P) P' := by
    refine ⟨hqf_clt.forall_aemeasurable, hQ_lim.aemeasurable, ?_⟩
    have hpt : (⟨P_mv.map (fun z => ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) Vθ⁻¹ z⟫),
        inferInstance⟩ : ProbabilityMeasure ℝ) = ⟨P'.map Q_lim, inferInstance⟩ := Subtype.ext hmap_eq
    rw [← hpt]
    exact hqf_clt.tendsto
  have hnull : (P'.map Q_lim) {c} = 0 := by
    rw [hQ_lim.map_eq]
    exact chiSquared_singleton_zero hq c
  have hport := tendsto_probReal_Ioi_of_tendstoInDistribution hW_clt hnull
  rw [hQ_lim.map_eq, hc_crit] at hport
  exact ⟨hW_clt, hport⟩

/-! ### Theorem 9.3 -/

/-- ECON Theorem 9.3.
Asymptotic Chi-Square Null Distribution and Size of the Homoskedastic Wald Test: under `0 < q`,
`Assumption7_2 P Y X`, measurable `X 0` and `r`, `Assumption7_3 r β`, conditional homoskedasticity
`P[e_0² | σ(X_0)] =ᵐ[P] σ² > 0` (`Assumption 7.4` holds automatically), null `r(β) = θ₀`, and
critical value `c` with `(chiSquared q).real (Ioi c) = α`:
1. `Ch07.waldStatisticHomo Y X r θ₀ →d Q_lim` (`Q_lim ~ χ²_q`), and
2. `P.real {ω | c < Ch07.waldStatisticHomo Y X r θ₀ n ω} → α`. -/
theorem theorem_9_3 {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {k q : ℕ} (hq : 0 < q)
    {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h2 : Ch07.Assumption7_2 P Y X)
    (hX0_meas : Measurable (X 0))
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)} (hr_meas : Measurable r)
    (h3 : Ch07.Assumption7_3 r (Ch07.projCoef P (Y 0) (X 0)))
    {σ2 : ℝ} (hσ2_pos : 0 < σ2)
    (hhomo : P[fun ω => (Ch07.obsError P Y X 0 ω) ^ 2 |
      MeasurableSpace.comap (X 0) inferInstance] =ᵐ[P] fun _ => σ2)
    {θ₀ : EuclideanSpace ℝ (Fin q)} (hH0 : r (Ch07.projCoef P (Y 0) (X 0)) = θ₀)
    {α c : ℝ} (hc_crit : (StatLean.MultipleTesting.chiSquared q).real (Ioi c) = α)
    {Q_lim : Ω' → ℝ} (hQ_lim : HasLaw Q_lim (StatLean.MultipleTesting.chiSquared q) P') :
    TendstoInDistribution (Ch07.waldStatisticHomo Y X r θ₀) atTop Q_lim (fun _ => P) P' ∧
      Tendsto (fun n => P.real {ω | c < Ch07.waldStatisticHomo Y X r θ₀ n ω}) atTop (𝓝 α) := by
  have hW_raw := Ch07.theorem_7_14 hq h2 hX0_meas hr_meas h3 hσ2_pos hhomo hQ_lim
  rw [hH0] at hW_raw
  have hnull : (P'.map Q_lim) {c} = 0 := by
    rw [hQ_lim.map_eq]
    exact chiSquared_singleton_zero hq c
  have hport := tendsto_probReal_Ioi_of_tendstoInDistribution hW_raw hnull
  rw [hQ_lim.map_eq, hc_crit] at hport
  exact ⟨hW_raw, hport⟩

/-! ### Result (9.12 linear minimum distance and Wald equality) -/

private lemma matrix_inv_inv_of_posDef {d : ℕ} {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef) :
    (V⁻¹)⁻¹ = V := by
  have hVu : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV.isUnit
  have hViu : IsUnit (V⁻¹).det := (Matrix.isUnit_iff_isUnit_det V⁻¹).mp hV.inv.isUnit
  calc (V⁻¹)⁻¹ = (V * V⁻¹) * (V⁻¹)⁻¹ := by rw [Matrix.mul_nonsing_inv V hVu, Matrix.one_mul]
    _ = V * (V⁻¹ * (V⁻¹)⁻¹) := Matrix.mul_assoc _ _ _
    _ = V := by rw [Matrix.mul_nonsing_inv V⁻¹ hViu, Matrix.mul_one]

/-- ECON Result (9.12 linear minimum distance and Wald equality).
For symmetric positive definite `Vhat`, `k × q` restriction matrix `R` of full column rank
`R.rank = q`, `θ₀ : Fin q → ℝ`, `bhat : EuclideanSpace ℝ (Fin k)`, and `n : ℕ`, the linear
efficient minimum distance estimator `β̃_emd = Ch08.emdBeta Vhat R θ₀ bhat.ofLp` (8.25) attains
the `D-J` infimum `mdStatInf n Vhat⁻¹ bhat {b | Rᵀ *ᵥ b.ofLp = θ₀}` and satisfies the exact
identity `J* = n (bhat - β̃_emd)ᵀ Vhat⁻¹ (bhat - β̃_emd) = n (Rᵀ bhat - θ₀)ᵀ (Rᵀ Vhat R)⁻¹ (Rᵀ bhat - θ₀)`. -/
theorem result_9_12_linear_minimum_distance_wald {k q : ℕ}
    (n : ℕ) {Vhat : Matrix (Fin k) (Fin k) ℝ} (hV : Vhat.PosDef)
    {R : Matrix (Fin k) (Fin q) ℝ} (hR : R.rank = q)
    (θ₀ : Fin q → ℝ) (bhat : EuclideanSpace ℝ (Fin k)) :
    let βtilde := Ch08.emdBeta Vhat R θ₀ bhat.ofLp
    let B₀ : Set (EuclideanSpace ℝ (Fin k)) := {b | Rᵀ *ᵥ b.ofLp = θ₀}
    let W_lin : ℝ := (n : ℝ) * ((Rᵀ *ᵥ bhat.ofLp - θ₀) ⬝ᵥ
      ((Rᵀ * Vhat * R)⁻¹ *ᵥ (Rᵀ *ᵥ bhat.ofLp - θ₀)))
    Ch08.mdCriterion n Vhat⁻¹ bhat.ofLp βtilde = W_lin ∧
      mdStatInf n Vhat⁻¹ bhat B₀ = Ch08.mdCriterion n Vhat⁻¹ bhat.ofLp βtilde ∧
      mdStatInf n Vhat⁻¹ bhat B₀ = W_lin := by
  dsimp only
  have hR_inj : Function.Injective R.mulVec :=
    (Ch07.matrix_rank_eq_iff_injective_mulVec R).mp hR
  have hV_symm : Vhatᵀ = Vhat := hV.isHermitian.isSymm.eq
  have hHV_pd : (Rᵀ * Vhat * R).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hV.conjTranspose_mul_mul_same hR_inj
  have hVu : IsUnit Vhat.det := (Matrix.isUnit_iff_isUnit_det Vhat).mp hV.isUnit
  have hHVu : IsUnit (Rᵀ * Vhat * R).det := (Matrix.isUnit_iff_isUnit_det _).mp hHV_pd.isUnit
  have hHV_inv_symm : ((Rᵀ * Vhat * R)⁻¹)ᵀ = (Rᵀ * Vhat * R)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv]
    simp [Matrix.transpose_mul, hV_symm, Matrix.mul_assoc]
  set βtilde := Ch08.emdBeta Vhat R θ₀ bhat.ofLp
  set B₀ : Set (EuclideanSpace ℝ (Fin k)) := {b | Rᵀ *ᵥ b.ofLp = θ₀}
  set u := Rᵀ *ᵥ bhat.ofLp - θ₀
  set H := Rᵀ * Vhat * R
  -- Part 1: Direct quadratic-form simplification
  have hdiff : bhat.ofLp - βtilde = (Vhat * R * H⁻¹) *ᵥ u := by
    dsimp [βtilde, Ch08.emdBeta, H, u]
    exact sub_sub_cancel _ _
  have hquad : (bhat.ofLp - βtilde) ⬝ᵥ (Vhat⁻¹ *ᵥ (bhat.ofLp - βtilde)) =
      u ⬝ᵥ (H⁻¹ *ᵥ u) := by
    rw [hdiff, Matrix.mulVec_mulVec]
    have hmid : Vhat⁻¹ * (Vhat * R * H⁻¹) = R * H⁻¹ := by
      calc Vhat⁻¹ * (Vhat * R * H⁻¹)
          = (Vhat⁻¹ * Vhat) * (R * H⁻¹) := by simp only [Matrix.mul_assoc]
        _ = R * H⁻¹ := by rw [Matrix.nonsing_inv_mul Vhat hVu, Matrix.one_mul]
    rw [hmid, dotProduct_mulVec_left]
    have htr : (Vhat * R * H⁻¹)ᵀ * (R * H⁻¹) = H⁻¹ := by
      have h1 : (Vhat * R * H⁻¹)ᵀ = H⁻¹ * Rᵀ * Vhat := by
        simp only [Matrix.transpose_mul, hHV_inv_symm, hV_symm, Matrix.mul_assoc]
      rw [h1]
      calc (H⁻¹ * Rᵀ * Vhat) * (R * H⁻¹)
          = H⁻¹ * ((Rᵀ * Vhat * R) * H⁻¹) := by simp only [Matrix.mul_assoc]
        _ = H⁻¹ * 1 := by rw [show Rᵀ * Vhat * R = H from rfl, Matrix.mul_nonsing_inv H hHVu]
        _ = H⁻¹ := Matrix.mul_one _
    rw [Matrix.mulVec_mulVec, htr]
  have hp1 : Ch08.mdCriterion n Vhat⁻¹ bhat.ofLp βtilde = (n : ℝ) * (u ⬝ᵥ (H⁻¹ *ᵥ u)) := by
    dsimp [Ch08.mdCriterion]
    rw [hquad]
  -- Part 2: Attainment of D-J infimum on B₀
  have hmd_eq_emd : Ch08.mdBeta Vhat⁻¹ R θ₀ bhat.ofLp = βtilde := by
    dsimp [Ch08.mdBeta, βtilde, Ch08.emdBeta]
    rw [matrix_inv_inv_of_posDef hV]
  have hfeas : WithLp.toLp 2 βtilde ∈ B₀ := by
    change Rᵀ *ᵥ βtilde = θ₀
    dsimp [βtilde, Ch08.emdBeta]
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv H hHVu, Matrix.one_mulVec, sub_sub_cancel]
  have : Nonempty B₀ := ⟨⟨WithLp.toLp 2 βtilde, hfeas⟩⟩
  have hp2 : mdStatInf n Vhat⁻¹ bhat B₀ = Ch08.mdCriterion n Vhat⁻¹ bhat.ofLp βtilde := by
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · dsimp [mdStatInf, Ch08.mdCriterion]
      simp
    · have hsol := Ch08.result_8_5_minimum_distance_solution hn_pos hV.inv hR_inj θ₀ bhat.ofLp
      dsimp only at hsol
      rw [hmd_eq_emd] at hsol
      have hmin : ∀ b : B₀,
          Ch08.mdCriterion n Vhat⁻¹ bhat.ofLp βtilde ≤
            Ch08.mdCriterion n Vhat⁻¹ bhat.ofLp b.1.ofLp :=
        fun b => hsol.2.2.2.1 b.1.ofLp b.2
      have hbdd : BddBelow
          (Set.range fun b : B₀ => Ch08.mdCriterion n Vhat⁻¹ bhat.ofLp b.1.ofLp) := by
        refine ⟨Ch08.mdCriterion n Vhat⁻¹ bhat.ofLp βtilde, ?_⟩
        rintro _ ⟨b, rfl⟩
        exact hmin b
      exact le_antisymm
        (ciInf_le hbdd ⟨WithLp.toLp 2 βtilde, hfeas⟩)
        (le_ciInf hmin)
  exact ⟨hp1, hp2, hp2.trans hp1⟩

/-- ECON Result (9.12 linear minimum distance and Wald equality).
Statistic-level form: for a linear restriction `r b = Rᵀ b` with `R.rank = q` and a sample point where
`Vhat n ω` is positive definite, the efficient minimum distance statistic `emdStat` equals the Wald
statistic `waldStatisticGen` (9.6). -/
theorem result_9_12_linear_minimum_distance_wald_stat {Ω : Type*} {k q : ℕ}
    (Vhat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ)
    (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    {R : Matrix (Fin k) (Fin q) ℝ} (hR : R.rank = q)
    (θ₀ : EuclideanSpace ℝ (Fin q)) (n : ℕ) (ω : Ω) (hV : (Vhat n ω).PosDef) :
    emdStat Vhat Y X {b | ProbabilityTheory.matrixToEuclideanCLMRect Rᵀ b = θ₀} n ω =
      waldStatisticGen Vhat Y X (ProbabilityTheory.matrixToEuclideanCLMRect Rᵀ) θ₀ n ω := by
  have hgrad : ∀ b : EuclideanSpace ℝ (Fin k),
      Ch07.gradTransposed (ProbabilityTheory.matrixToEuclideanCLMRect Rᵀ) b = R := by
    intro b
    rw [Ch07.gradTransposed, (ProbabilityTheory.matrixToEuclideanCLMRect Rᵀ).hasFDerivAt.fderiv,
      clmToMatrix_matrixToEuclideanCLMRect, Matrix.transpose_transpose]
  have hset : {b : EuclideanSpace ℝ (Fin k) | ProbabilityTheory.matrixToEuclideanCLMRect Rᵀ b = θ₀} =
      {b | Rᵀ *ᵥ b.ofLp = θ₀.ofLp} := by
    ext b
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h
      rw [← h]
      rfl
    · intro h
      ext j
      simpa [ProbabilityTheory.ofLp_matrixToEuclideanCLMRect] using congrFun h j
  unfold emdStat
  rw [hset]
  have h912 := (result_9_12_linear_minimum_distance_wald n hV hR θ₀.ofLp
    (Ch07.olsEstimator Y X n ω)).2.2
  dsimp only at h912
  rw [h912]
  unfold waldStatisticGen varHatThetaGen
  rw [hgrad]
  rfl

/-! ### Unified Nonlinear Minimum-Distance Criterion Engine (Theorems 9.4, 9.5, 9.7) -/

private lemma surjective_iff_injective_transpose_ch09 {k q : ℕ}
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
      have h1 := hLA x; rw [hx] at h1; exact h1.symm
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
    rw [congrFun (hLA x) j]
    dsimp [x]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mulVec]

private lemma quadForm_abs_le_frobenius_ch09 {k : ℕ}
    (A : Matrix (Fin k) (Fin k) ℝ) (u : EuclideanSpace ℝ (Fin k)) :
    |u.ofLp ⬝ᵥ (A *ᵥ u.ofLp)| ≤ ‖A‖ * ‖u‖ ^ 2 := by
  have hcs_row : ∀ a : Fin k,
      (∑ b : Fin k, |A a b| * |u b|) ^ 2 ≤
        (∑ b : Fin k, |A a b| ^ 2) * (∑ b : Fin k, |u b| ^ 2) :=
    fun a => Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) Finset.univ
      (fun b => |A a b|) (fun b => |u b|)
  have hu_sq : ∑ b : Fin k, |u b| ^ 2 = ‖u‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp only [Real.norm_eq_abs]
  have hrow_le : ∀ a : Fin k,
      ∑ b : Fin k, |A a b| * |u b| ≤ Real.sqrt (∑ b : Fin k, |A a b| ^ 2) * ‖u‖ := by
    intro a
    have h1 := hcs_row a; rw [hu_sq] at h1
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
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]; simp only [Real.norm_eq_abs]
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
    _ = ∑ a : Fin k, |u a| * |(A *ᵥ u.ofLp) a| := Finset.sum_congr rfl fun _ _ => abs_mul _ _
    _ ≤ ∑ a : Fin k, |u a| * (∑ b : Fin k, |A a b| * |u b|) := by
        refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        dsimp only [Matrix.mulVec, dotProduct]
        exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
          (Finset.sum_congr rfl fun _ _ => abs_mul _ _)
    _ ≤ ∑ a : Fin k, |u a| * (Real.sqrt (∑ b : Fin k, |A a b| ^ 2) * ‖u‖) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hrow_le a) (abs_nonneg _)
    _ = (∑ a : Fin k, |u a| * Real.sqrt (∑ b : Fin k, |A a b| ^ 2)) * ‖u‖ := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ (‖u‖ * ‖A‖) * ‖u‖ := mul_le_mul_of_nonneg_right houter_le (norm_nonneg u)
    _ = ‖A‖ * ‖u‖ ^ 2 := by ring

private lemma exists_posDef_lower_eigenbound_ch09 {k : ℕ} {W : Matrix (Fin k) (Fin k) ℝ}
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
    have hS_ne : S.Nonempty := ⟨EuclideanSpace.single ⟨0, hk⟩ 1, by simp [S]⟩
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := (isCompact_sphere 0 1).exists_isMinOn hS_ne hqf_cont.continuousOn
    have hu₀_norm : ‖u₀‖ = 1 := by simpa [S] using hu₀_mem
    have hu₀_ne : u₀.ofLp ≠ 0 := fun h0 => by
      have : u₀ = 0 := by ext a; exact congrFun h0 a
      simp [this] at hu₀_norm
    have hlam_pos : 0 < qf u₀ := by simpa [qf, star_trivial] using hW.dotProduct_mulVec_pos hu₀_ne
    refine ⟨qf u₀, hlam_pos, fun u => ?_⟩
    by_cases hu : u = 0
    · simp [hu, qf]
    · have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
      let v : EuclideanSpace ℝ (Fin k) := (‖u‖)⁻¹ • u
      have hv_mem : v ∈ S := by simp [S, v, norm_smul, inv_mul_cancel₀ hun.ne']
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

private lemma posDef_and_sandwich_of_close_ch09 {k : ℕ}
    {W M : Matrix (Fin k) (Fin k) ℝ} {lam0 : ℝ}
    (hM_herm : M.IsHermitian) (hlam_pos : 0 < lam0)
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
    have herr' : |u.ofLp ⬝ᵥ ((M - W) *ᵥ u.ofLp)| ≤ (lam0 / 2) * ‖u‖ ^ 2 :=
      (quadForm_abs_le_frobenius_ch09 (M - W) u).trans
        (mul_le_mul_of_nonneg_right hclose (sq_nonneg ‖u‖))
    have hW_ub := (le_abs_self _).trans (quadForm_abs_le_frobenius_ch09 W u)
    have hlb_W := hW_lb u
    obtain ⟨h1, h2⟩ := abs_le.mp herr'
    constructor <;> linarith
  refine ⟨Matrix.PosDef.of_dotProduct_mulVec_pos hM_herm fun x hx => ?_, hbounds⟩
  let u : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 x
  have hu_ne : u ≠ 0 := fun h0 => hx (funext fun a => congrArg (fun v => v a) h0)
  have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
  rw [star_trivial]
  exact lt_of_lt_of_le (mul_pos (half_pos hlam_pos) hu_pos) (hbounds u).1

private lemma lagrange_kkt_diff_ch09 {k q : ℕ}
    {r₀ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)}
    {β bhat x₀ : EuclideanSpace ℝ (Fin k)}
    {W₀ : Matrix (Fin k) (Fin k) ℝ} {R : Matrix (Fin k) (Fin q) ℝ} {n : ℕ}
    (hn : 1 ≤ n)
    (hW₀ : W₀.PosDef)
    (hx₀_feas : r₀ x₀ = 0)
    (hx₀_min : ∀ b : EuclideanSpace ℝ (Fin k), r₀ b = 0 →
      Ch08.mdCriterion n W₀ bhat.ofLp x₀.ofLp ≤ Ch08.mdCriterion n W₀ bhat.ofLp b.ofLp)
    (hr_strict : HasStrictFDerivAt r₀ (fderiv ℝ r₀ x₀) x₀)
    (hr_surj : Function.Surjective (fderiv ℝ r₀ x₀))
    (hHR_unit : IsUnit (Rᵀ * W₀⁻¹ * Ch07.gradTransposed r₀ x₀)) :
    let R_x₀ := Ch07.gradTransposed r₀ x₀
    let H_n := Rᵀ * W₀⁻¹ * R_x₀
    (bhat - x₀).ofLp =
      (W₀⁻¹ * R_x₀ * H_n⁻¹) *ᵥ (Rᵀ *ᵥ (bhat - β).ofLp - Rᵀ *ᵥ (x₀ - β).ofLp) := by
  dsimp only
  set Dr_x₀ := fderiv ℝ r₀ x₀
  set R_x₀ := Ch07.gradTransposed r₀ x₀
  set H_n := Rᵀ * W₀⁻¹ * R_x₀
  have hW₀_symm : W₀ᵀ = W₀ := hW₀.isHermitian.isSymm.eq
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let L_W : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    ProbabilityTheory.matrixToEuclideanCLMRect W₀
  let φ : EuclideanSpace ℝ (Fin k) → ℝ := fun b => ⟪b - bhat, L_W (b - bhat)⟫
  have hmd_eq_φ : ∀ b : EuclideanSpace ℝ (Fin k),
      Ch08.mdCriterion n W₀ bhat.ofLp b.ofLp = (n : ℝ) * φ b := by
    intro b
    dsimp [Ch08.mdCriterion, φ, L_W]
    congr 1
    rw [PiLp.inner_apply]
    simp only [ProbabilityTheory.ofLp_matrixToEuclideanCLMRect, PiLp.sub_apply]
    have hneg : bhat.ofLp - b.ofLp = -(b.ofLp - bhat.ofLp) := by abel
    rw [hneg, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
    simp only [dotProduct, Matrix.mulVec, Pi.sub_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hextr : IsLocalExtrOn φ {x | r₀ x = r₀ x₀} x₀ := by
    refine Or.inl (eventually_nhdsWithin_of_forall fun b hb => ?_)
    have hb0 : r₀ b = 0 := hb.trans hx₀_feas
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
    simpa [h0] using hΛ_eq x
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
        have hcol : (∑ x : Fin k, W₀ a x * if x = i then (1 : ℝ) else 0) = W₀ a i := by simp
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
      rw [map_smul, smul_eq_mul]; rfl
    rw [hφ'_ei, smul_eq_mul] at h1
    have h2Λ₀ : 2 * Λ₀ ≠ 0 := mul_ne_zero two_ne_zero hΛ₀_ne
    have hsum_μ : (R_x₀ *ᵥ μ) i = -(Λ (Dr_x₀ e_i)) / (2 * Λ₀) := by
      rw [hΛ_ei]
      simp only [Matrix.mulVec, dotProduct, μ]
      have hpull : ∑ x : Fin q, R_x₀ i x * (-Λ (EuclideanSpace.single x 1) / (2 * Λ₀)) =
          (∑ x : Fin q, -(R_x₀ i x * Λ (EuclideanSpace.single x 1))) / (2 * Λ₀) := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hpull, Finset.sum_neg_distrib, neg_div]
    rw [hsum_μ]
    field_simp [h2Λ₀]
    linarith
  have hW₀_unit : IsUnit W₀.det := (Matrix.isUnit_iff_isUnit_det W₀).mp hW₀.isUnit
  have hH_unit : IsUnit H_n.det := (Matrix.isUnit_iff_isUnit_det H_n).mp hHR_unit
  have hdiff_bhat : (x₀ - bhat).ofLp = (W₀⁻¹ * R_x₀) *ᵥ μ := by
    have h1 : W₀⁻¹ *ᵥ (W₀ *ᵥ (x₀ - bhat).ofLp) = (x₀ - bhat).ofLp := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul W₀ hW₀_unit, Matrix.one_mulVec]
    rw [← h1, hfoc, Matrix.mulVec_mulVec]
  have hsplit_β : (x₀ - bhat).ofLp = (x₀ - β).ofLp - (bhat - β).ofLp := by ext a; simp
  have hH_μ : H_n *ᵥ μ = Rᵀ *ᵥ (x₀ - β).ofLp - Rᵀ *ᵥ (bhat - β).ofLp := by
    calc H_n *ᵥ μ
        = Rᵀ *ᵥ ((W₀⁻¹ * R_x₀) *ᵥ μ) := by dsimp [H_n]; rw [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = Rᵀ *ᵥ ((x₀ - β).ofLp - (bhat - β).ofLp) := by rw [← hdiff_bhat, hsplit_β]
      _ = Rᵀ *ᵥ (x₀ - β).ofLp - Rᵀ *ᵥ (bhat - β).ofLp := Matrix.mulVec_sub _ _ _
  have hμ_eq : -μ = H_n⁻¹ *ᵥ (Rᵀ *ᵥ (bhat - β).ofLp - Rᵀ *ᵥ (x₀ - β).ofLp) := by
    have h1 : H_n⁻¹ *ᵥ (H_n *ᵥ μ) = μ := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul H_n hH_unit, Matrix.one_mulVec]
    have hneg_H : H_n *ᵥ (-μ) = Rᵀ *ᵥ (bhat - β).ofLp - Rᵀ *ᵥ (x₀ - β).ofLp := by
      rw [Matrix.mulVec_neg, hH_μ, neg_sub]
    calc -μ = H_n⁻¹ *ᵥ (H_n *ᵥ (-μ)) := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul H_n hH_unit, Matrix.one_mulVec]
      _ = H_n⁻¹ *ᵥ (Rᵀ *ᵥ (bhat - β).ofLp - Rᵀ *ᵥ (x₀ - β).ofLp) := by rw [hneg_H]
  have hbx : (bhat - x₀).ofLp = (W₀⁻¹ * R_x₀) *ᵥ (-μ) := by
    have hneg : (bhat - x₀).ofLp = -(x₀ - bhat).ofLp := by ext a; simp
    rw [hneg, hdiff_bhat, ← Matrix.mulVec_neg]
  rw [hbx, hμ_eq, Matrix.mulVec_mulVec, Matrix.mul_assoc]

private lemma mulVec_norm_le_frobenius {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (u : EuclideanSpace ℝ (Fin k)) :
    ‖WithLp.toLp 2 (A *ᵥ u.ofLp)‖ ≤ ‖A‖ * ‖u‖ := by
  have hsq : ‖WithLp.toLp 2 (A *ᵥ u.ofLp)‖ ^ 2 ≤ (‖A‖ * ‖u‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hu_sq : ∑ b : Fin k, |u b| ^ 2 = ‖u‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp only [Real.norm_eq_abs]
    have hA_sq : ∑ a : Fin m, ∑ b : Fin k, |A a b| ^ 2 = ‖A‖ ^ 2 := by
      have h1 : ∑ a : Fin m, ∑ b : Fin k, |A a b| ^ 2 = ∑ a : Fin m, ∑ b : Fin k, ‖A a b‖ ^ 2 := by
        simp only [Real.norm_eq_abs]
      rw [h1, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
      simp_rw [Real.rpow_two]
      exact (Real.sq_sqrt
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
    calc ∑ a : Fin m, ‖(WithLp.toLp 2 (A *ᵥ u.ofLp)) a‖ ^ 2
        = ∑ a : Fin m, |∑ b : Fin k, A a b * u b| ^ 2 := by
            refine Finset.sum_congr rfl fun a _ => ?_
            simp [Matrix.mulVec, dotProduct, Real.norm_eq_abs]
      _ ≤ ∑ a : Fin m, (∑ b : Fin k, |A a b| * |u b|) ^ 2 := by
            refine Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (abs_nonneg _) ?_ 2
            exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
              (Finset.sum_congr rfl fun _ _ => abs_mul _ _)
      _ ≤ ∑ a : Fin m, (∑ b : Fin k, |A a b| ^ 2) * (∑ b : Fin k, |u b| ^ 2) :=
            Finset.sum_le_sum fun a _ =>
              Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) Finset.univ (fun b => |A a b|) (fun b => |u b|)
      _ = (∑ a : Fin m, ∑ b : Fin k, |A a b| ^ 2) * (∑ b : Fin k, |u b| ^ 2) :=
            (Finset.sum_mul _ _ _).symm
      _ = (‖A‖ * ‖u‖) ^ 2 := by rw [hA_sq, hu_sq, mul_pow]
  have hs := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (mul_nonneg (norm_nonneg A) (norm_nonneg u))] at hs

private lemma continuousAt_matrix_mul_ch09 {X : Type*} [TopologicalSpace X] {d₁ d₂ d₃ : ℕ}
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

private lemma mdStatInf_sub_quadForm_lt_of_close {k q : ℕ}
    {r₀ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)}
    {β bhat : EuclideanSpace ℝ (Fin k)}
    {W W_ω : Matrix (Fin k) (Fin k) ℝ}
    {G₀ : Matrix (Fin k) (Fin q) ℝ}
    {lam0 ε M₀ : ℝ} {n : ℕ}
    (hn1 : 1 ≤ n) (hε : 0 < ε) (hM₀_pos : 0 < M₀) (hlam_pos : 0 < lam0)
    (hr₀_zero : r₀ β = 0) (hr₀_cont : Continuous r₀)
    (hWω_herm : W_ω.IsHermitian)
    (hW_lb : ∀ u : EuclideanSpace ℝ (Fin k), lam0 * ‖u‖ ^ 2 ≤ u.ofLp ⬝ᵥ (W *ᵥ u.ofLp))
    (hz_le : ‖Real.sqrt (n : ℝ) • (bhat - β)‖ ≤ M₀)
    (hW_lam : ‖W_ω - W‖ ≤ lam0 / 2)
    (hW_lt : ‖W_ω - W‖ <
      ε / (4 * ((‖G₀‖ + 1) * (‖(Ch07.gradTransposed r₀ β)ᵀ‖ * M₀ + 1) + 1) ^ 2))
    (hx_loc : ∀ x : EuclideanSpace ℝ (Fin k),
      ‖x - β‖ ≤ (1 + Real.sqrt ((‖W‖ + lam0 / 2) / (lam0 / 2))) * ‖bhat - β‖ →
      let R := Ch07.gradTransposed r₀ β
      let K_u : ℝ := (‖G₀‖ + 1) * (‖Rᵀ‖ * M₀ + 1) + 1
      let η_u : ℝ := min 1 (ε / (4 * (‖W‖ + lam0 / 2 + 1) * (2 * K_u + 1)))
      let η_g : ℝ := min 1 (η_u / (2 * (‖Rᵀ‖ * M₀ + 1)))
      let η_d : ℝ := η_u / (2 * (‖G₀‖ + 1))
      let C_κ : ℝ := 1 + Real.sqrt ((‖W‖ + lam0 / 2) / (lam0 / 2))
      ContDiffAt ℝ 1 r₀ x ∧
        Function.Surjective (fderiv ℝ r₀ x) ∧
        ‖W_ω⁻¹ * Ch07.gradTransposed r₀ x *
            (Rᵀ * W_ω⁻¹ * Ch07.gradTransposed r₀ x)⁻¹ - G₀‖ < η_g ∧
        0 < (Rᵀ * W_ω⁻¹ * Ch07.gradTransposed r₀ x).det ∧
        ‖r₀ x - r₀ β - fderiv ℝ r₀ β (x - β)‖ ≤ (η_d / (C_κ * M₀ + 1)) * ‖x - β‖) :
    let R := Ch07.gradTransposed r₀ β
    let z_n : EuclideanSpace ℝ (Fin k) := Real.sqrt (n : ℝ) • (bhat - β)
    let u_0 : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (G₀ *ᵥ (Rᵀ *ᵥ z_n.ofLp))
    |mdStatInf n W_ω bhat {b | r₀ b = 0} - u_0.ofLp ⬝ᵥ (W *ᵥ u_0.ofLp)| < ε := by
  dsimp only
  set Dr := fderiv ℝ r₀ β
  set R := Ch07.gradTransposed r₀ β
  set B₀ : Set (EuclideanSpace ℝ (Fin k)) := {b | r₀ b = 0}
  set C_κ : ℝ := 1 + Real.sqrt ((‖W‖ + lam0 / 2) / (lam0 / 2))
  have hCκ_pos : 0 < C_κ := by dsimp [C_κ]; positivity
  set K_u : ℝ := (‖G₀‖ + 1) * (‖Rᵀ‖ * M₀ + 1) + 1
  have hKu_pos : 0 < K_u := by dsimp [K_u]; positivity
  set η_u : ℝ := min 1 (ε / (4 * (‖W‖ + lam0 / 2 + 1) * (2 * K_u + 1)))
  have hηu_pos : 0 < η_u := lt_min zero_lt_one (by positivity)
  set η_g : ℝ := min 1 (η_u / (2 * (‖Rᵀ‖ * M₀ + 1)))
  have hηg_pos : 0 < η_g := lt_min zero_lt_one (by positivity)
  set η_d : ℝ := η_u / (2 * (‖G₀‖ + 1))
  have hηd_pos : 0 < η_d := by dsimp [η_d]; positivity
  have hc_little_pos : 0 < η_d / (C_κ * M₀ + 1) := div_pos hηd_pos (by positivity)
  obtain ⟨hWω_pd, hsw⟩ := posDef_and_sandwich_of_close_ch09 hWω_herm hlam_pos hW_lb hW_lam
  set rad : ℝ := C_κ * ‖bhat - β‖
  let K_sub : Set (EuclideanSpace ℝ (Fin k)) := B₀ ∩ Metric.closedBall bhat rad
  have hB₀_closed : IsClosed B₀ := isClosed_singleton.preimage hr₀_cont
  have hK_comp : IsCompact K_sub := isCompact_closedBall bhat rad |>.inter_left hB₀_closed
  have hβ_in_K : β ∈ K_sub := by
    refine ⟨hr₀_zero, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
    have h1 : 1 ≤ C_κ := by dsimp [C_κ]; linarith [Real.sqrt_nonneg ((‖W‖ + lam0 / 2) / (lam0 / 2))]
    exact le_mul_of_one_le_left (norm_nonneg _) h1
  have hcrit_cont : Continuous (fun b : EuclideanSpace ℝ (Fin k) =>
      Ch08.mdCriterion n W_ω bhat.ofLp b.ofLp) := by
    simp only [Ch08.mdCriterion, dotProduct, Matrix.mulVec, Pi.sub_apply]
    refine continuous_const.mul (continuous_finsetSum Finset.univ fun a _ => ?_)
    refine (continuous_const.sub (PiLp.continuous_apply 2 _ a)).mul ?_
    exact continuous_finsetSum Finset.univ fun c _ =>
      continuous_const.mul (continuous_const.sub (PiLp.continuous_apply 2 _ c))
  obtain ⟨x₀, hx₀_K, hx₀_min_K⟩ := hK_comp.exists_isMinOn ⟨β, hβ_in_K⟩ hcrit_cont.continuousOn
  have hx₀_feas : r₀ x₀ = 0 := hx₀_K.1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hx₀_le_β : Ch08.mdCriterion n W_ω bhat.ofLp x₀.ofLp ≤
      Ch08.mdCriterion n W_ω bhat.ofLp β.ofLp := hx₀_min_K hβ_in_K
  have hx₀_global_min : ∀ b : EuclideanSpace ℝ (Fin k), r₀ b = 0 →
      Ch08.mdCriterion n W_ω bhat.ofLp x₀.ofLp ≤ Ch08.mdCriterion n W_ω bhat.ofLp b.ofLp := by
    intro b hb0
    by_cases hb_rad : b ∈ Metric.closedBall bhat rad
    · exact hx₀_min_K ⟨hb0, hb_rad⟩
    · have hgt : rad < ‖bhat - b‖ := by
        rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hb_rad
        exact hb_rad
      have hrad_ge : Real.sqrt ((‖W‖ + lam0 / 2) / (lam0 / 2)) * ‖bhat - β‖ ≤ rad := by
        dsimp [rad, C_κ]; nlinarith [norm_nonneg (bhat - β)]
      have hsq_gt : ((‖W‖ + lam0 / 2) / (lam0 / 2)) * ‖bhat - β‖ ^ 2 ≤ ‖bhat - b‖ ^ 2 := by
        have h1 := hrad_ge.trans hgt.le
        have h2 := pow_le_pow_left₀ (by positivity) h1 2
        rwa [mul_pow, Real.sq_sqrt (by positivity)] at h2
      have hhalf_pos : 0 < lam0 / 2 := half_pos hlam_pos
      have hq_β : (bhat - β).ofLp ⬝ᵥ (W_ω *ᵥ (bhat - β).ofLp) ≤
          (lam0 / 2) * ‖bhat - b‖ ^ 2 := by
        have hub := (hsw (bhat - β)).2
        have hm : (‖W‖ + lam0 / 2) * ‖bhat - β‖ ^ 2 ≤ (lam0 / 2) * ‖bhat - b‖ ^ 2 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hhalf_pos] at hsq_gt
          linarith
        linarith
      have hq_b := (hsw (bhat - b)).1
      have hcrit_β_b : Ch08.mdCriterion n W_ω bhat.ofLp β.ofLp ≤
          Ch08.mdCriterion n W_ω bhat.ofLp b.ofLp := by
        dsimp [Ch08.mdCriterion]
        exact mul_le_mul_of_nonneg_left (hq_β.trans hq_b) hn_pos.le
      exact hx₀_le_β.trans hcrit_β_b
  have : Nonempty B₀ := ⟨⟨x₀, hx₀_feas⟩⟩
  have hJ_eq_x₀ : mdStatInf n W_ω bhat B₀ = Ch08.mdCriterion n W_ω bhat.ofLp x₀.ofLp := by
    have hmin_sub : ∀ b : B₀,
        Ch08.mdCriterion n W_ω bhat.ofLp x₀.ofLp ≤
          Ch08.mdCriterion n W_ω bhat.ofLp b.1.ofLp :=
      fun b => hx₀_global_min b.1 b.2
    have hbdd : BddBelow
        (Set.range fun b : B₀ => Ch08.mdCriterion n W_ω bhat.ofLp b.1.ofLp) :=
      ⟨Ch08.mdCriterion n W_ω bhat.ofLp x₀.ofLp, by rintro _ ⟨b, rfl⟩; exact hmin_sub b⟩
    exact le_antisymm (ciInf_le hbdd ⟨x₀, hx₀_feas⟩) (le_ciInf hmin_sub)
  have hx₀_norm_le : ‖x₀ - β‖ ≤ C_κ * ‖bhat - β‖ := by
    have hq_le : (bhat - x₀).ofLp ⬝ᵥ (W_ω *ᵥ (bhat - x₀).ofLp) ≤
        (bhat - β).ofLp ⬝ᵥ (W_ω *ᵥ (bhat - β).ofLp) :=
      le_of_mul_le_mul_left hx₀_le_β hn_pos
    have hlb := (hsw (bhat - x₀)).1
    have hub := (hsw (bhat - β)).2
    have hhalf_pos : 0 < lam0 / 2 := half_pos hlam_pos
    have hsq_le : ‖bhat - x₀‖ ^ 2 ≤ ((‖W‖ + lam0 / 2) / (lam0 / 2)) * ‖bhat - β‖ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hhalf_pos]
      linarith [hlb.trans (hq_le.trans hub)]
    have h1 := Real.sqrt_le_sqrt hsq_le
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (norm_nonneg _)] at h1
    calc ‖x₀ - β‖ = ‖(x₀ - bhat) + (bhat - β)‖ := by congr 1; abel
      _ ≤ ‖x₀ - bhat‖ + ‖bhat - β‖ := norm_add_le _ _
      _ = ‖bhat - x₀‖ + ‖bhat - β‖ := by rw [norm_sub_rev]
      _ ≤ Real.sqrt ((‖W‖ + lam0 / 2) / (lam0 / 2)) * ‖bhat - β‖ + ‖bhat - β‖ := by linarith
      _ = C_κ * ‖bhat - β‖ := by dsimp [C_κ]; ring
  obtain ⟨hcd_x₀, hsurj_x₀, hgain_close, hHdet_pos, hlittle_x₀⟩ := hx_loc x₀ hx₀_norm_le
  set R_x₀ := Ch07.gradTransposed r₀ x₀
  have hH_unit : IsUnit (Rᵀ * W_ω⁻¹ * R_x₀) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hHdet_pos.ne')
  have hkkt := lagrange_kkt_diff_ch09 (β := β) (R := R) hn1 hWω_pd hx₀_feas hx₀_global_min
    (hcd_x₀.hasStrictFDerivAt one_ne_zero) hsurj_x₀ hH_unit
  set u_n : EuclideanSpace ℝ (Fin k) := Real.sqrt (n : ℝ) • (bhat - x₀)
  set z_n : EuclideanSpace ℝ (Fin k) := Real.sqrt (n : ℝ) • (bhat - β)
  set y_n : EuclideanSpace ℝ (Fin q) := WithLp.toLp 2 (Rᵀ *ᵥ z_n.ofLp)
  set d_n : EuclideanSpace ℝ (Fin q) := WithLp.toLp 2 (Rᵀ *ᵥ (Real.sqrt (n : ℝ) • (x₀ - β)).ofLp)
  set u_0 : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (G₀ *ᵥ y_n.ofLp)
  set G_ω : Matrix (Fin k) (Fin q) ℝ := W_ω⁻¹ * R_x₀ * (Rᵀ * W_ω⁻¹ * R_x₀)⁻¹
  have hun_eq' : u_n = WithLp.toLp 2 (G_ω *ᵥ (y_n.ofLp - d_n.ofLp)) := by
    ext a
    have ha := congrFun hkkt a
    dsimp only at ha
    have hsm1 : Rᵀ *ᵥ (z_n.ofLp) = Real.sqrt (n : ℝ) • (Rᵀ *ᵥ (bhat - β).ofLp) := by
      dsimp [z_n]; rw [← Matrix.mulVec_smul]
    have hsm2 : Rᵀ *ᵥ (Real.sqrt (n : ℝ) • (x₀ - β)).ofLp =
        Real.sqrt (n : ℝ) • (Rᵀ *ᵥ (x₀ - β).ofLp) := by
      rw [← Matrix.mulVec_smul]; rfl
    change Real.sqrt (n : ℝ) * (bhat - x₀).ofLp a =
      (G_ω *ᵥ (Rᵀ *ᵥ z_n.ofLp - Rᵀ *ᵥ (Real.sqrt (n : ℝ) • (x₀ - β)).ofLp)) a
    rw [hsm1, hsm2, ← smul_sub, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, ← ha]
  have hDr_mulVec : ∀ v : EuclideanSpace ℝ (Fin k),
      Dr v = WithLp.toLp 2 (Rᵀ *ᵥ v.ofLp) := by
    intro v; ext j
    have hRT : Rᵀ = clmToMatrix Dr := by simp [R, Dr, Ch07.gradTransposed]
    rw [hRT]
    conv_lhs => rw [← matrixToEuclideanCLMRect_clmToMatrix Dr]
    rw [ProbabilityTheory.ofLp_matrixToEuclideanCLMRect]
  have hdn_norm : ‖d_n‖ ≤ η_d := by
    have hd_eq : d_n = Real.sqrt (n : ℝ) • Dr (x₀ - β) := by
      rw [← map_smul, hDr_mulVec]
    have hDr_x₀ : Dr (x₀ - β) = -(r₀ x₀ - r₀ β - Dr (x₀ - β)) := by
      rw [hx₀_feas, hr₀_zero, sub_self, zero_sub, neg_neg]
    have hsn_nn : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
    have hsc_x₀ : Real.sqrt (n : ℝ) * ‖x₀ - β‖ ≤ C_κ * M₀ := by
      calc Real.sqrt (n : ℝ) * ‖x₀ - β‖
          ≤ Real.sqrt (n : ℝ) * (C_κ * ‖bhat - β‖) := mul_le_mul_of_nonneg_left hx₀_norm_le hsn_nn
        _ = C_κ * ‖z_n‖ := by
            dsimp [z_n]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hsn_nn]; ring
        _ ≤ C_κ * M₀ := mul_le_mul_of_nonneg_left hz_le hCκ_pos.le
    rw [hd_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hsn_nn, hDr_x₀, norm_neg]
    calc Real.sqrt (n : ℝ) * ‖r₀ x₀ - r₀ β - Dr (x₀ - β)‖
        ≤ Real.sqrt (n : ℝ) * ((η_d / (C_κ * M₀ + 1)) * ‖x₀ - β‖) :=
          mul_le_mul_of_nonneg_left hlittle_x₀ hsn_nn
      _ = (η_d / (C_κ * M₀ + 1)) * (Real.sqrt (n : ℝ) * ‖x₀ - β‖) := by ring
      _ ≤ (η_d / (C_κ * M₀ + 1)) * (C_κ * M₀) :=
          mul_le_mul_of_nonneg_left hsc_x₀ hc_little_pos.le
      _ ≤ η_d := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith [hηd_pos]
  have hyn_norm : ‖y_n‖ ≤ ‖Rᵀ‖ * M₀ :=
    le_trans (mulVec_norm_le_frobenius Rᵀ z_n) (mul_le_mul_of_nonneg_left hz_le (norm_nonneg Rᵀ))
  have hu0_norm : ‖u_0‖ ≤ K_u := by
    calc ‖u_0‖ ≤ ‖G₀‖ * ‖y_n‖ := mulVec_norm_le_frobenius G₀ y_n
      _ ≤ (‖G₀‖ + 1) * (‖Rᵀ‖ * M₀ + 1) :=
          mul_le_mul (by linarith) (by linarith) (norm_nonneg _) (by positivity)
      _ ≤ K_u := by dsimp [K_u]; linarith
  have hGω_norm : ‖G_ω‖ ≤ ‖G₀‖ + 1 := by
    have h1 : ‖G_ω‖ ≤ ‖G₀‖ + ‖G_ω - G₀‖ := norm_le_insert' G_ω G₀
    have h2 : η_g ≤ 1 := min_le_left _ _
    linarith [norm_sub_rev G_ω G₀]
  have hun_diff : ‖u_n - u_0‖ ≤ η_u := by
    have hsplit_u : u_n - u_0 =
        WithLp.toLp 2 ((G_ω - G₀) *ᵥ y_n.ofLp) - WithLp.toLp 2 (G_ω *ᵥ d_n.ofLp) := by
      ext a; rw [hun_eq']; simp [Matrix.mulVec_sub, Matrix.sub_mulVec]; ring
    have ht1 : ‖WithLp.toLp 2 ((G_ω - G₀) *ᵥ y_n.ofLp)‖ ≤ η_u / 2 := by
      calc ‖WithLp.toLp 2 ((G_ω - G₀) *ᵥ y_n.ofLp)‖
          ≤ ‖G_ω - G₀‖ * ‖y_n‖ := mulVec_norm_le_frobenius (G_ω - G₀) y_n
        _ ≤ η_g * (‖Rᵀ‖ * M₀ + 1) :=
            mul_le_mul hgain_close.le (by linarith) (norm_nonneg _) hηg_pos.le
        _ ≤ (η_u / (2 * (‖Rᵀ‖ * M₀ + 1))) * (‖Rᵀ‖ * M₀ + 1) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = η_u / 2 := by
            have hden : ‖Rᵀ‖ * M₀ + 1 ≠ 0 := by positivity
            field_simp [hden]
    have ht2 : ‖WithLp.toLp 2 (G_ω *ᵥ d_n.ofLp)‖ ≤ η_u / 2 := by
      calc ‖WithLp.toLp 2 (G_ω *ᵥ d_n.ofLp)‖
          ≤ ‖G_ω‖ * ‖d_n‖ := mulVec_norm_le_frobenius G_ω d_n
        _ ≤ (‖G₀‖ + 1) * η_d :=
            mul_le_mul hGω_norm hdn_norm (norm_nonneg _) (by positivity)
        _ = η_u / 2 := by
            dsimp [η_d]
            have hden : ‖G₀‖ + 1 ≠ 0 := by positivity
            field_simp [hden]
    calc ‖u_n - u_0‖
        ≤ ‖WithLp.toLp 2 ((G_ω - G₀) *ᵥ y_n.ofLp)‖ + ‖WithLp.toLp 2 (G_ω *ᵥ d_n.ofLp)‖ := by
          rw [hsplit_u]; exact norm_sub_le _ _
      _ ≤ η_u / 2 + η_u / 2 := add_le_add ht1 ht2
      _ = η_u := add_halves η_u
  have hJ_as_un : Ch08.mdCriterion n W_ω bhat.ofLp x₀.ofLp =
      u_n.ofLp ⬝ᵥ (W_ω *ᵥ u_n.ofLp) := by
    dsimp [Ch08.mdCriterion, u_n]
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg n)
    change (n : ℝ) * ((bhat - x₀).ofLp ⬝ᵥ (W_ω *ᵥ (bhat - x₀).ofLp)) =
      (Real.sqrt (n : ℝ) • (bhat - x₀).ofLp) ⬝ᵥ
        (W_ω *ᵥ (Real.sqrt (n : ℝ) • (bhat - x₀).ofLp))
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, hsq]
  rw [hJ_eq_x₀, hJ_as_un]
  set Δu := u_n - u_0
  have hWω_symm : W_ωᵀ = W_ω := hWω_herm.isSymm.eq
  have hexp : u_n.ofLp ⬝ᵥ (W_ω *ᵥ u_n.ofLp) - u_0.ofLp ⬝ᵥ (W *ᵥ u_0.ofLp) =
      (Δu.ofLp ⬝ᵥ (W_ω *ᵥ Δu.ofLp) + 2 * (Δu.ofLp ⬝ᵥ (W_ω *ᵥ u_0.ofLp))) +
        u_0.ofLp ⬝ᵥ ((W_ω - W) *ᵥ u_0.ofLp) := by
    have hu_sum : u_n.ofLp = u_0.ofLp + Δu.ofLp := by dsimp [Δu]; ext a; simp
    have hsym_cross : u_0.ofLp ⬝ᵥ (W_ω *ᵥ Δu.ofLp) = Δu.ofLp ⬝ᵥ (W_ω *ᵥ u_0.ofLp) := by
      rw [dotProduct_comm, dotProduct_mulVec_left, hWω_symm]
    rw [hu_sum, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      hsym_cross, Matrix.sub_mulVec, dotProduct_sub]
    ring
  have hWω_norm : ‖W_ω‖ ≤ ‖W‖ + lam0 / 2 := by
    calc ‖W_ω‖ = ‖W + (W_ω - W)‖ := by congr 1; abel
      _ ≤ ‖W‖ + ‖W_ω - W‖ := norm_add_le _ _
      _ ≤ ‖W‖ + lam0 / 2 := by linarith [hW_lam]
  have h1 : |Δu.ofLp ⬝ᵥ (W_ω *ᵥ Δu.ofLp)| ≤ ‖W_ω‖ * ‖Δu‖ ^ 2 :=
    quadForm_abs_le_frobenius_ch09 W_ω Δu
  have h2 : |Δu.ofLp ⬝ᵥ (W_ω *ᵥ u_0.ofLp)| ≤ ‖W_ω‖ * ‖Δu‖ * ‖u_0‖ := by
    have hcs : |Δu.ofLp ⬝ᵥ (W_ω *ᵥ u_0.ofLp)| ≤
        ‖Δu‖ * ‖WithLp.toLp 2 (W_ω *ᵥ u_0.ofLp)‖ := by
      simpa [PiLp.inner_apply, dotProduct, mul_comm] using
        abs_real_inner_le_norm Δu (WithLp.toLp 2 (W_ω *ᵥ u_0.ofLp))
    have hm := mulVec_norm_le_frobenius W_ω u_0
    calc |Δu.ofLp ⬝ᵥ (W_ω *ᵥ u_0.ofLp)|
        ≤ ‖Δu‖ * (‖W_ω‖ * ‖u_0‖) :=
          hcs.trans (mul_le_mul_of_nonneg_left hm (norm_nonneg Δu))
      _ = ‖W_ω‖ * ‖Δu‖ * ‖u_0‖ := by ring
  have h3 : |u_0.ofLp ⬝ᵥ ((W_ω - W) *ᵥ u_0.ofLp)| ≤ ‖W_ω - W‖ * ‖u_0‖ ^ 2 :=
    quadForm_abs_le_frobenius_ch09 (W_ω - W) u_0
  have hηu_le1 : ‖Δu‖ ≤ 1 := hun_diff.trans (min_le_left _ _)
  have hpart1 : |Δu.ofLp ⬝ᵥ (W_ω *ᵥ Δu.ofLp) + 2 * (Δu.ofLp ⬝ᵥ (W_ω *ᵥ u_0.ofLp))| ≤
      ε / 2 := by
    calc |Δu.ofLp ⬝ᵥ (W_ω *ᵥ Δu.ofLp) + 2 * (Δu.ofLp ⬝ᵥ (W_ω *ᵥ u_0.ofLp))|
        ≤ |Δu.ofLp ⬝ᵥ (W_ω *ᵥ Δu.ofLp)| + 2 * |Δu.ofLp ⬝ᵥ (W_ω *ᵥ u_0.ofLp)| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, show |(2 : ℝ)| = 2 from abs_of_pos two_pos]
      _ ≤ ‖W_ω‖ * ‖Δu‖ ^ 2 + 2 * (‖W_ω‖ * ‖Δu‖ * ‖u_0‖) := by linarith
      _ = ‖W_ω‖ * (‖Δu‖ + 2 * ‖u_0‖) * ‖Δu‖ := by ring
      _ ≤ (‖W‖ + lam0 / 2 + 1) * (2 * K_u + 1) * η_u := by
          have ha : ‖W_ω‖ * (‖Δu‖ + 2 * ‖u_0‖) ≤ (‖W‖ + lam0 / 2 + 1) * (2 * K_u + 1) :=
            mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
          exact mul_le_mul ha hun_diff (norm_nonneg Δu) (by positivity)
      _ ≤ (‖W‖ + lam0 / 2 + 1) * (2 * K_u + 1) *
            (ε / (4 * (‖W‖ + lam0 / 2 + 1) * (2 * K_u + 1))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = ε / 4 := by
          have hd1 : ‖W‖ + lam0 / 2 + 1 ≠ 0 := by positivity
          have hd2 : 2 * K_u + 1 ≠ 0 := by positivity
          field_simp [hd1, hd2]
      _ ≤ ε / 2 := by linarith
  have hpart2 : |u_0.ofLp ⬝ᵥ ((W_ω - W) *ᵥ u_0.ofLp)| < ε / 2 := by
    have hu0_sq : ‖u_0‖ ^ 2 ≤ K_u ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu0_norm 2
    calc |u_0.ofLp ⬝ᵥ ((W_ω - W) *ᵥ u_0.ofLp)|
        ≤ ‖W_ω - W‖ * K_u ^ 2 :=
          h3.trans (mul_le_mul_of_nonneg_left hu0_sq (norm_nonneg _))
      _ < (ε / (4 * K_u ^ 2)) * K_u ^ 2 :=
          mul_lt_mul_of_pos_right hW_lt (sq_pos_of_pos hKu_pos)
      _ = ε / 4 := by field_simp [hKu_pos.ne']
      _ < ε / 2 := by linarith
  rw [hexp]
  exact (abs_add_le _ _).trans_lt (by linarith)

private lemma nonlinear_mdStatInf_chiSquared
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {k q : ℕ} (hq : 0 < q)
    {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h2 : Ch07.Assumption7_2 P Y X)
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)}
    (hr_cont : Continuous r)
    (hr_cd : ContDiffAt ℝ 1 r (Ch07.projCoef P (Y 0) (X 0)))
    (hr_rank : (Ch07.gradTransposed r (Ch07.projCoef P (Y 0) (X 0))).rank = q)
    {θ₀ : EuclideanSpace ℝ (Fin q)}
    (hH0 : r (Ch07.projCoef P (Y 0) (X 0)) = θ₀)
    (hVβ_pd : (Ch07.asympVarBeta P (Y 0) (X 0)).PosDef)
    {What : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ}
    (hW_aem : ∀ n, AEMeasurable (What n) P)
    (hW_inm : TendstoInMeasure P What atTop (fun _ => (Ch07.asympVarBeta P (Y 0) (X 0))⁻¹))
    {Q_lim : Ω' → ℝ} (hQ_lim : HasLaw Q_lim (StatLean.MultipleTesting.chiSquared q) P') :
    TendstoInDistribution
      (fun n ω => mdStatInf n (What n ω) (Ch07.olsEstimator Y X n ω) {b | r b = θ₀})
      atTop Q_lim (fun _ => P) P' := by
  set β := Ch07.projCoef P (Y 0) (X 0)
  set Vβ := Ch07.asympVarBeta P (Y 0) (X 0)
  set W := Vβ⁻¹
  have hW_pd : W.PosDef := hVβ_pd.inv
  have hW_symm : Wᵀ = W := hW_pd.isHermitian.isSymm.eq
  have hWinv_eq : W⁻¹ = Vβ := matrix_inv_inv_of_posDef hVβ_pd
  let r₀ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q) := fun b => r b - θ₀
  have hr₀_zero : r₀ β = 0 := sub_eq_zero.mpr hH0
  have hr₀_cont : Continuous r₀ := hr_cont.sub continuous_const
  have hr₀_cd : ContDiffAt ℝ 1 r₀ β := hr_cd.sub (contDiffAt_const (c := θ₀))
  have hfderiv_eq : ∀ x : EuclideanSpace ℝ (Fin k), fderiv ℝ r₀ x = fderiv ℝ r x :=
    fun x => fderiv_sub_const θ₀
  have hgrad_eq : ∀ x : EuclideanSpace ℝ (Fin k),
      Ch07.gradTransposed r₀ x = Ch07.gradTransposed r x := by
    intro x; simp [Ch07.gradTransposed, hfderiv_eq]
  set Dr := fderiv ℝ r₀ β
  set R := Ch07.gradTransposed r₀ β
  have hR_inj : Function.Injective R.mulVec := by
    dsimp only [R]
    rw [hgrad_eq]
    exact (Ch07.matrix_rank_eq_iff_injective_mulVec _).mp hr_rank
  have hDr_surj : Function.Surjective Dr :=
    (surjective_iff_injective_transpose_ch09 Dr).mpr hR_inj
  have hB₀_eq : {b : EuclideanSpace ℝ (Fin k) | r b = θ₀} = {b | r₀ b = 0} := by
    ext b; simp [r₀, sub_eq_zero]
  set B₀ : Set (EuclideanSpace ℝ (Fin k)) := {b | r₀ b = 0}
  -- Symmetrize What_s n ω := (1/2) • (What n ω + (What n ω)ᵀ), preserving mdCriterion identically
  let What_s : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ :=
    fun n ω => (1 / 2 : ℝ) • (What n ω + (What n ω)ᵀ)
  have hWs_herm : ∀ n ω, (What_s n ω).IsHermitian := by
    intro n ω
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    ext a b
    simp [What_s, add_comm]
  have hWs_crit : ∀ n ω bhat b,
      Ch08.mdCriterion n (What_s n ω) bhat b = Ch08.mdCriterion n (What n ω) bhat b := by
    intro n ω bhat b
    dsimp [Ch08.mdCriterion, What_s]
    congr 1
    set u := bhat - b
    have htr : u ⬝ᵥ ((What n ω)ᵀ *ᵥ u) = u ⬝ᵥ (What n ω *ᵥ u) :=
      dotProduct_transpose_mulVec_self (What n ω) u
    rw [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add, htr, smul_eq_mul]
    ring
  have hWs_inf : ∀ n ω,
      mdStatInf n (What n ω) (Ch07.olsEstimator Y X n ω) {b | r b = θ₀} =
        mdStatInf n (What_s n ω) (Ch07.olsEstimator Y X n ω) B₀ := by
    intro n ω
    rw [hB₀_eq]
    dsimp [mdStatInf]
    congr 1; ext b; exact (hWs_crit n ω _ _).symm
  have hWs_inm : TendstoInMeasure P What_s atTop (fun _ => W) := by
    let symFn : Matrix (Fin k) (Fin k) ℝ → Matrix (Fin k) (Fin k) ℝ :=
      fun M => (1 / 2 : ℝ) • (M + Mᵀ)
    have hsym_cont : Continuous symFn := continuous_symmetrize_ch09
    have hsymW : symFn W = W := by
      dsimp [symFn]; rw [hW_symm]; ext a b; simp; ring
    have hm := tendstoInMeasure_comp_continuousAt_const (h := symFn) hsym_cont.continuousAt hW_inm
    exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl)
      (Eventually.of_forall fun _ => hsymW)
  -- Leading quadratic form Q_0 n ω := u_0(z_n) ⬝ᵥ W *ᵥ u_0(z_n) = (Rᵀ z_n)ᵀ (Rᵀ V_β R)⁻¹ (Rᵀ z_n)
  set H₀ : Matrix (Fin q) (Fin q) ℝ := Rᵀ * Vβ * R
  have hH₀_pd : H₀.PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hVβ_pd.conjTranspose_mul_mul_same hR_inj
  set G₀ : Matrix (Fin k) (Fin q) ℝ := Vβ * R * H₀⁻¹
  let z_ols : ℕ → Ω → EuclideanSpace ℝ (Fin k) :=
    fun n ω => Real.sqrt (n : ℝ) • (Ch07.olsEstimator Y X n ω - β)
  let Q₀ : ℕ → Ω → ℝ := fun n ω =>
    (Rᵀ *ᵥ (z_ols n ω).ofLp) ⬝ᵥ (H₀⁻¹ *ᵥ (Rᵀ *ᵥ (z_ols n ω).ofLp))
  -- Step 1: Q₀ →d χ²_q
  let P_β : Measure (EuclideanSpace ℝ (Fin k)) := multivariateGaussian 0 Vβ
  have hξ_law : HasLaw (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) P_β P_β :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hols_clt : TendstoInDistribution z_ols atTop id (fun _ => P) P_β :=
    Ch07.theorem_7_3 h2 hξ_law
  let q₀_fn : EuclideanSpace ℝ (Fin k) → ℝ :=
    fun z => (Rᵀ *ᵥ z.ofLp) ⬝ᵥ (H₀⁻¹ *ᵥ (Rᵀ *ᵥ z.ofLp))
  have hq₀_cont : Continuous q₀_fn := by
    simp only [q₀_fn, dotProduct, Matrix.mulVec, Matrix.transpose_apply]
    refine continuous_finsetSum Finset.univ fun i _ => ?_
    refine (continuous_finsetSum Finset.univ fun a _ =>
      continuous_const.mul (PiLp.continuous_apply 2 _ a)).mul ?_
    exact continuous_finsetSum Finset.univ fun j _ =>
      continuous_const.mul (continuous_finsetSum Finset.univ fun b _ =>
        continuous_const.mul (PiLp.continuous_apply 2 _ b))
  have hQ₀_clt := hols_clt.continuous_comp hq₀_cont
  -- Identify P_β.map q₀_fn = chiSquared q
  have hQ₀_law_eq : P_β.map q₀_fn = P'.map Q_lim := by
    let L_R : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin q) :=
      ProbabilityTheory.matrixToEuclideanCLMRect Rᵀ
    have hfactor : q₀_fn = (fun y : EuclideanSpace ℝ (Fin q) =>
        ⟪y, Matrix.toEuclideanCLM (𝕜 := ℝ) H₀⁻¹ y⟫) ∘ L_R := by
      ext z
      dsimp only [Function.comp_apply, q₀_fn, L_R]
      rw [Matrix.inner_toEuclideanCLM, ProbabilityTheory.ofLp_matrixToEuclideanCLMRect]
    have hmap_LR : P_β.map L_R = multivariateGaussian 0 H₀ := by
      dsimp [P_β]
      rw [multivariateGaussian_map_clm L_R 0 hVβ_pd.posSemidef, map_zero,
        clmToMatrix_matrixToEuclideanCLMRect, Matrix.transpose_transpose]
    rw [hfactor, ← Measure.map_map (by fun_prop) L_R.continuous.measurable, hmap_LR,
      StatLean.HypothesisTesting.multivariateGaussian_map_inner_inv_eq_chiSquared hq hH₀_pd,
      hQ_lim.map_eq]
  -- Step 2: Deterministic neighborhood + continuity setup to show J_n - Q₀ →p 0
  obtain ⟨lam0, hlam_pos, hW_lb⟩ := exists_posDef_lower_eigenbound_ch09 hW_pd
  set C_κ : ℝ := 1 + Real.sqrt ((‖W‖ + lam0 / 2) / (lam0 / 2))
  have hCκ_pos : 0 < C_κ := by dsimp [C_κ]; positivity
  -- Local C¹ + LICQ ball around β
  have hcont_fderiv : ContinuousAt (fderiv ℝ r₀) β :=
    hr₀_cd.continuousAt_fderiv (by norm_num)
  have hev_cd : ∀ᶠ x in 𝓝 β, ContDiffAt ℝ 1 r₀ x := hr₀_cd.eventually (by simp)
  have hRR_pos : 0 < (Rᵀ * R).det := by
    have hp := Matrix.PosDef.one.conjTranspose_mul_mul_same hR_inj
    simpa [conjTranspose_eq_transpose_of_trivial] using hp.det_pos
  have hR_cont_at : ContinuousAt (fun x => Ch07.gradTransposed r₀ x) β := by
    refine continuousAt_pi.mpr fun a => continuousAt_pi.mpr fun j => ?_
    exact (continuous_clmToMatrix_apply j a).continuousAt.comp hcont_fderiv
  have hRR_cont : ContinuousAt
      (fun x : EuclideanSpace ℝ (Fin k) =>
        ((Ch07.gradTransposed r₀ x)ᵀ * Ch07.gradTransposed r₀ x).det) β := by
    have hRT_cont : ContinuousAt (fun x => (Ch07.gradTransposed r₀ x)ᵀ) β := by
      refine continuousAt_pi.mpr fun j => continuousAt_pi.mpr fun a => ?_
      exact (continuous_clmToMatrix_apply j a).continuousAt.comp hcont_fderiv
    exact continuous_id.matrix_det.continuousAt.comp
      (continuousAt_matrix_mul_ch09 hRT_cont hR_cont_at)
  have hev_licq : ∀ᶠ x in 𝓝 β, Function.Surjective (fderiv ℝ r₀ x) := by
    refine (hRR_cont.eventually (lt_mem_nhds hRR_pos)).mono fun x hx => ?_
    rw [surjective_iff_injective_transpose_ch09]
    intro u v huv
    have h0 : Ch07.gradTransposed r₀ x *ᵥ (u - v) = 0 := by
      dsimp [Ch07.gradTransposed]; rw [Matrix.mulVec_sub, huv, sub_self]
    have hprod0 : ((Ch07.gradTransposed r₀ x)ᵀ * Ch07.gradTransposed r₀ x) *ᵥ (u - v) = 0 := by
      rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
    have hdet_u : IsUnit ((Ch07.gradTransposed r₀ x)ᵀ * Ch07.gradTransposed r₀ x).det :=
      Ne.isUnit hx.ne'
    have huv0 : u - v = 0 := by
      calc u - v
          = (((Ch07.gradTransposed r₀ x)ᵀ * Ch07.gradTransposed r₀ x)⁻¹ *
              ((Ch07.gradTransposed r₀ x)ᵀ * Ch07.gradTransposed r₀ x)) *ᵥ (u - v) := by
              rw [Matrix.nonsing_inv_mul _ hdet_u, Matrix.one_mulVec]
        _ = ((Ch07.gradTransposed r₀ x)ᵀ * Ch07.gradTransposed r₀ x)⁻¹ *ᵥ
              (((Ch07.gradTransposed r₀ x)ᵀ * Ch07.gradTransposed r₀ x) *ᵥ (u - v)) :=
              (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hprod0, Matrix.mulVec_zero]
    exact sub_eq_zero.mp huv0
  obtain ⟨δ₁, hδ₁_pos, hδ₁_ball⟩ := Metric.mem_nhds_iff.mp (hev_cd.and hev_licq)
  -- Continuity of gain map (M, Rx) ↦ M⁻¹ * Rx * (Rᵀ * M⁻¹ * Rx)⁻¹ and det(Rᵀ * M⁻¹ * Rx) at (W, R)
  let H_fn : Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin q) ℝ → Matrix (Fin q) (Fin q) ℝ :=
    fun p => Rᵀ * p.1⁻¹ * p.2
  have hH_at_WR : H_fn (W, R) = H₀ := by dsimp [H_fn, H₀]; rw [hWinv_eq]
  have hH_cont : ContinuousAt H_fn (W, R) :=
    continuousAt_matrix_mul_ch09
      (continuousAt_matrix_mul_ch09 continuousAt_const
        ((Ch07.continuousAt_inv_of_posDef hW_pd).comp continuous_fst.continuousAt))
      continuous_snd.continuousAt
  let gain_fn : Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin q) ℝ → Matrix (Fin k) (Fin q) ℝ :=
    fun p => p.1⁻¹ * p.2 * (H_fn p)⁻¹
  have hgain_at_WR : gain_fn (W, R) = G₀ := by dsimp [gain_fn, G₀]; rw [hWinv_eq, hH_at_WR]
  have hgain_cont : ContinuousAt gain_fn (W, R) := by
    have hHinv_cont : ContinuousAt (fun p => (H_fn p)⁻¹) (W, R) := by
      have hc := Ch07.continuousAt_inv_of_posDef hH₀_pd
      rw [← hH_at_WR] at hc
      exact ContinuousAt.comp (g := Inv.inv) hc hH_cont
    exact continuousAt_matrix_mul_ch09
      (continuousAt_matrix_mul_ch09
        ((Ch07.continuousAt_inv_of_posDef hW_pd).comp continuous_fst.continuousAt)
        continuous_snd.continuousAt)
      hHinv_cont
  have hHdet_cont : ContinuousAt (fun p => (H_fn p).det) (W, R) :=
    continuous_id.matrix_det.continuousAt.comp hH_cont
  -- Rewrite Q₀ n ω = u₀ ⬝ᵥ W *ᵥ u₀ where u₀ = G₀ *ᵥ (Rᵀ *ᵥ z_ols)
  have hQ₀_as_W : ∀ z : EuclideanSpace ℝ (Fin k),
      q₀_fn z = (G₀ *ᵥ (Rᵀ *ᵥ z.ofLp)) ⬝ᵥ (W *ᵥ (G₀ *ᵥ (Rᵀ *ᵥ z.ofLp))) := by
    intro z
    dsimp only [q₀_fn]
    set y := Rᵀ *ᵥ z.ofLp
    have hVβ_u : IsUnit Vβ.det := (Matrix.isUnit_iff_isUnit_det Vβ).mp hVβ_pd.isUnit
    have hH₀_u : IsUnit H₀.det := (Matrix.isUnit_iff_isUnit_det H₀).mp hH₀_pd.isUnit
    have hH₀_symm : (H₀⁻¹)ᵀ = H₀⁻¹ := hH₀_pd.inv.isHermitian.isSymm.eq
    have hVβ_symm : Vβᵀ = Vβ := hVβ_pd.isHermitian.isSymm.eq
    have hWG : W * G₀ = R * H₀⁻¹ := by
      dsimp [W, G₀]
      calc Vβ⁻¹ * (Vβ * R * H₀⁻¹)
          = (Vβ⁻¹ * Vβ) * (R * H₀⁻¹) := by simp only [Matrix.mul_assoc]
        _ = R * H₀⁻¹ := by rw [Matrix.nonsing_inv_mul Vβ hVβ_u, Matrix.one_mul]
    rw [Matrix.mulVec_mulVec y W G₀, hWG, dotProduct_mulVec_left G₀,
      Matrix.mulVec_mulVec y G₀ᵀ (R * H₀⁻¹)]
    have hGTR : G₀ᵀ * (R * H₀⁻¹) = H₀⁻¹ := by
      have hGT : G₀ᵀ = H₀⁻¹ * Rᵀ * Vβ := by
        dsimp [G₀]; simp only [Matrix.transpose_mul, hH₀_symm, hVβ_symm, Matrix.mul_assoc]
      rw [hGT]
      calc (H₀⁻¹ * Rᵀ * Vβ) * (R * H₀⁻¹)
          = H₀⁻¹ * ((Rᵀ * Vβ * R) * H₀⁻¹) := by simp only [Matrix.mul_assoc]
        _ = H₀⁻¹ * 1 := by rw [show Rᵀ * Vβ * R = H₀ from rfl, Matrix.mul_nonsing_inv H₀ hH₀_u]
        _ = H₀⁻¹ := Matrix.mul_one _
    rw [hGTR]
  -- Tightness of z_ols
  have hols_tight : BoundedInProbability (fun _ : ℕ => P) z_ols atTop 1 :=
    Hansen_PSE.Ch08.result_8_14_distributional_convergence_implies hols_clt
  have hβ_inm := (Ch07.theorem_7_1 h2.toAssumption7_1).2.2.2.2
  have hfderiv_r₀ : HasFDerivAt r₀ Dr β :=
    (hr₀_cd.differentiableAt (by norm_num)).hasFDerivAt
  -- Prove J_n - Q₀ →p 0
  let rem_J : ℕ → Ω → ℝ := fun n ω =>
    mdStatInf n (What n ω) (Ch07.olsEstimator Y X n ω) {b | r b = θ₀} - Q₀ n ω
  have hrem_J_inm : TendstoInMeasure P rem_J atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    refine ENNReal.tendsto_atTop_zero.mpr fun η hη => ?_
    rcases eq_or_ne η ⊤ with rfl | hη_top
    · exact ⟨0, fun _ _ => le_top⟩
    have hη_pos : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hη_top
    have hη4_pos : 0 < η.toReal / 4 := by positivity
    have hη8_pos : 0 < η.toReal / 8 := by positivity
    -- Choose M₀ ≥ 1 so P(‖z_ols n‖ > M₀) < η/3 eventually
    obtain ⟨M₀_raw, hM₀_nn, hls_tight⟩ := hols_tight (η.toReal / 8) hη8_pos
    simp only [Pi.one_apply, abs_one, mul_one] at hls_tight
    set M₀ : ℝ := max M₀_raw 1
    have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hlt_84 : ENNReal.ofReal (η.toReal / 8) < ENNReal.ofReal (η.toReal / 4) :=
      (ENNReal.ofReal_lt_ofReal_iff hη4_pos).mpr (by linarith)
    have htight_ev : ∀ᶠ n : ℕ in atTop,
        P {ω | M₀ < ‖z_ols n ω‖} ≤ ENNReal.ofReal (η.toReal / 4) := by
      refine (eventually_lt_of_limsup_lt (hls_tight.trans_lt hlt_84)).mono fun n hn => ?_
      have hsub : {ω | M₀ < ‖z_ols n ω‖} ⊆ {ω | M₀_raw < ‖z_ols n ω‖} :=
        fun ω (hω : M₀ < ‖z_ols n ω‖) => lt_of_le_of_lt (le_max_left _ _) hω
      exact (measure_mono hsub).trans hn.le
    -- Quantitative tolerance constants given M₀ and ε
    set K_u : ℝ := (‖G₀‖ + 1) * (‖Rᵀ‖ * M₀ + 1) + 1
    have hKu_pos : 0 < K_u := by dsimp [K_u]; positivity
    set η_u : ℝ := min 1 (ε / (4 * (‖W‖ + lam0 / 2 + 1) * (2 * K_u + 1)))
    have hηu_pos : 0 < η_u := lt_min zero_lt_one (by positivity)
    set η_g : ℝ := min 1 (η_u / (2 * (‖Rᵀ‖ * M₀ + 1)))
    have hηg_pos : 0 < η_g := lt_min zero_lt_one (by positivity)
    set η_d : ℝ := η_u / (2 * (‖G₀‖ + 1))
    have hηd_pos : 0 < η_d := by dsimp [η_d]; positivity
    -- Continuity neighborhood around (W, R) for gain_fn and H_fn.det
    have hev_gain : ∀ᶠ p : Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin q) ℝ in 𝓝 (W, R),
        ‖gain_fn p - G₀‖ < η_g ∧ 0 < (H_fn p).det := by
      have h1 : {p | ‖gain_fn p - G₀‖ < η_g} ∈ 𝓝 (W, R) := by
        have hc := hgain_cont.eventually (Metric.ball_mem_nhds (gain_fn (W, R)) hηg_pos)
        rwa [hgain_at_WR] at hc
      have h2 : {p | 0 < (H_fn p).det} ∈ 𝓝 (W, R) :=
        hHdet_cont.eventually (lt_mem_nhds (by dsimp only; rw [hH_at_WR]; exact hH₀_pd.det_pos))
      exact Filter.inter_mem h1 h2
    rw [nhds_prod_eq] at hev_gain
    obtain ⟨U_W, hUW_mem, U_R, hUR_mem, hU_prod⟩ := Filter.mem_prod_iff.mp hev_gain
    obtain ⟨δ_W1, hδW1_pos, hδW1_ball⟩ := Metric.mem_nhds_iff.mp hUW_mem
    obtain ⟨δ_R1, hδR1_pos, hδR1_ball⟩ := Metric.mem_nhds_iff.mp hUR_mem
    set δ_W : ℝ := min (lam0 / 2) (min δ_W1 (ε / (4 * K_u ^ 2)))
    have hδW_pos : 0 < δ_W := lt_min (half_pos hlam_pos) (lt_min hδW1_pos (by positivity))
    -- Ball around β where R_x ∈ ball R δ_R1 and little-o Taylor bound holds
    have hev_R_x : ∀ᶠ x in 𝓝 β, ‖Ch07.gradTransposed r₀ x - R‖ < δ_R1 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hR_cont_at.eventually (Metric.ball_mem_nhds R hδR1_pos)
    have hc_little_pos : 0 < η_d / (C_κ * M₀ + 1) := div_pos hηd_pos (by positivity)
    have hev_little : ∀ᶠ x in 𝓝 β,
        ‖r₀ x - r₀ β - Dr (x - β)‖ ≤ (η_d / (C_κ * M₀ + 1)) * ‖x - β‖ :=
      hfderiv_r₀.isLittleO.bound hc_little_pos
    obtain ⟨δ_x, hδx_pos, hδx_ball⟩ := Metric.mem_nhds_iff.mp (hev_R_x.and hev_little)
    set δ_b : ℝ := min δ₁ δ_x / C_κ
    have hδb_pos : 0 < δ_b := div_pos (lt_min hδ₁_pos hδx_pos) hCκ_pos
    -- Tail bounds on W and bhat
    have hW_ev := ((tendstoInMeasure_iff_norm.mp hWs_inm) δ_W hδW_pos).eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη4_pos))
    have hb_ev := ((tendstoInMeasure_iff_norm.mp hβ_inm) δ_b hδb_pos).eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη4_pos))
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
      ((eventually_ge_atTop 1).and (htight_ev.and (hW_ev.and hb_ev)))
    refine ⟨N₀, fun n hn => ?_⟩
    obtain ⟨hn1, ht_n, hW_n, hb_n⟩ := hN₀ n hn
    have hsub : {ω | ε ≤ ‖rem_J n ω - 0‖} ⊆
        ({ω | M₀ < ‖z_ols n ω‖} ∪ {ω | δ_W ≤ ‖What_s n ω - W‖}) ∪
          {ω | δ_b ≤ ‖Ch07.olsEstimator Y X n ω - β‖} := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred, not_or, not_lt, not_le] at hnot
      obtain ⟨⟨hz_ω, hW_ω⟩, hb_ω⟩ := hnot
      have hW_lam : ‖What_s n ω - W‖ ≤ lam0 / 2 :=
        hW_ω.le.trans (min_le_left _ _)
      have hW_lt : ‖What_s n ω - W‖ < ε / (4 * K_u ^ 2) :=
        hW_ω.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have hW_in_U : What_s n ω ∈ U_W := hδW1_ball (by
        rw [Metric.mem_ball, dist_eq_norm]
        exact hW_ω.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      have hx_loc : ∀ x : EuclideanSpace ℝ (Fin k),
          ‖x - β‖ ≤ C_κ * ‖Ch07.olsEstimator Y X n ω - β‖ →
          ContDiffAt ℝ 1 r₀ x ∧
            Function.Surjective (fderiv ℝ r₀ x) ∧
            ‖(What_s n ω)⁻¹ * Ch07.gradTransposed r₀ x *
                (Rᵀ * (What_s n ω)⁻¹ * Ch07.gradTransposed r₀ x)⁻¹ - G₀‖ < η_g ∧
            0 < (Rᵀ * (What_s n ω)⁻¹ * Ch07.gradTransposed r₀ x).det ∧
            ‖r₀ x - r₀ β - Dr (x - β)‖ ≤ (η_d / (C_κ * M₀ + 1)) * ‖x - β‖ := by
        intro x hx_le
        have hx_lt_min : ‖x - β‖ < min δ₁ δ_x := by
          calc ‖x - β‖ ≤ C_κ * ‖Ch07.olsEstimator Y X n ω - β‖ := hx_le
            _ < C_κ * δ_b := mul_lt_mul_of_pos_left hb_ω hCκ_pos
            _ = min δ₁ δ_x := mul_div_cancel₀ _ hCκ_pos.ne'
        obtain ⟨hcd_x, hsurj_x⟩ := hδ₁_ball (by
          rw [Metric.mem_ball, dist_eq_norm]; exact hx_lt_min.trans_le (min_le_left _ _))
        obtain ⟨hRx_close, hlittle_x⟩ := hδx_ball (by
          rw [Metric.mem_ball, dist_eq_norm]; exact hx_lt_min.trans_le (min_le_right _ _))
        have hR_in_U : Ch07.gradTransposed r₀ x ∈ U_R := hδR1_ball (by
          rw [Metric.mem_ball, dist_eq_norm]; exact hRx_close)
        obtain ⟨hgain_x, hHdet_x⟩ := hU_prod (Set.mk_mem_prod hW_in_U hR_in_U)
        exact ⟨hcd_x, hsurj_x, hgain_x, hHdet_x, hlittle_x⟩
      have hdet_lt := mdStatInf_sub_quadForm_lt_of_close hn1 hε hM₀_pos hlam_pos
        hr₀_zero hr₀_cont (hWs_herm n ω) hW_lb hz_ω hW_lam hW_lt hx_loc
      dsimp only at hdet_lt
      have hrem_lt : ‖rem_J n ω - 0‖ < ε := by
        rw [sub_zero, Real.norm_eq_abs]
        dsimp [rem_J]
        rwa [hWs_inf n ω, show Q₀ n ω = q₀_fn (z_ols n ω) from rfl, hQ₀_as_W (z_ols n ω)]
      exact hrem_lt.not_ge hω
    calc P {ω | ε ≤ ‖rem_J n ω - 0‖}
        ≤ (P {ω | M₀ < ‖z_ols n ω‖} + P {ω | δ_W ≤ ‖What_s n ω - W‖}) +
            P {ω | δ_b ≤ ‖Ch07.olsEstimator Y X n ω - β‖} :=
          (measure_mono hsub).trans
            ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
      _ ≤ (ENNReal.ofReal (η.toReal / 4) + ENNReal.ofReal (η.toReal / 4)) +
            ENNReal.ofReal (η.toReal / 4) :=
          add_le_add (add_le_add ht_n hW_n.le) hb_n.le
      _ ≤ ENNReal.ofReal η.toReal := by
          rw [← ENNReal.ofReal_add hη4_pos.le hη4_pos.le,
            ← ENNReal.ofReal_add (by positivity) hη4_pos.le]
          exact ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ η := ENNReal.ofReal_toReal_le
  -- Step 3: Slutsky Q₀ + rem_J →d Q_lim
  have hJ_aem : ∀ n, AEMeasurable
      (fun ω => mdStatInf n (What n ω) (Ch07.olsEstimator Y X n ω) {b | r b = θ₀}) P :=
    fun n => aemeasurable_mdStatInf n (hW_aem n) (aemeasurable_olsEstimator_ch09 h2 n) _
  have hrem_aem : ∀ n, AEMeasurable (rem_J n) P :=
    fun n => (hJ_aem n).sub (hQ₀_clt.forall_aemeasurable n)
  have hsum_clt := hQ₀_clt.add_of_tendstoInMeasure_const hrem_J_inm hrem_aem
  have hlhs : (fun n => (q₀_fn ∘ z_ols n) + rem_J n) =
      fun n ω => mdStatInf n (What n ω) (Ch07.olsEstimator Y X n ω) {b | r b = θ₀} := by
    ext n ω; dsimp [rem_J, Q₀, q₀_fn]; ring
  rw [hlhs] at hsum_clt
  have hlim_zero : P_β.map (fun z => (q₀_fn ∘ id) z + 0) = P'.map Q_lim := by
    simpa only [Function.comp_apply, id, add_zero] using hQ₀_law_eq
  have : IsProbabilityMeasure (P_β.map (fun z => (q₀_fn ∘ id) z + 0)) :=
    isProbabilityMeasure_map_of_aemeasurable hsum_clt.aemeasurable_limit
  have : IsProbabilityMeasure (P'.map Q_lim) :=
    isProbabilityMeasure_map_of_aemeasurable hQ_lim.aemeasurable
  refine ⟨hJ_aem, hQ_lim.aemeasurable, ?_⟩
  have hpt : (⟨P_β.map (fun z => (q₀_fn ∘ id) z + 0), inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨P'.map Q_lim, inferInstance⟩ := Subtype.ext hlim_zero
  rw [← hpt]
  exact hsum_clt.tendsto

/-! ### Theorem 9.4 -/

private lemma asympVarBeta_posDef_of_scoreCov_ch09 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} {Y₀ : Ω → ℝ} {X₀ : Ω → EuclideanSpace ℝ (Fin k)}
    (hQ : (Ch07.popGram P X₀).PosDef) (hΩ : (Ch07.scoreCov P Y₀ X₀).PosDef) :
    (Ch07.asympVarBeta P Y₀ X₀).PosDef := by
  set Q := Ch07.popGram P X₀
  have hQinv_symm : (Q⁻¹)ᵀ = Q⁻¹ := by
    have hs : Qᵀ = Q := by ext a b; simp [Q, Ch07.popGram, mul_comm]
    rw [Matrix.transpose_nonsing_inv, hs]
  have hQinv_inj : Function.Injective Q⁻¹.mulVec :=
    Matrix.mulVec_injective_of_isUnit hQ.inv.isUnit
  have hp := hΩ.conjTranspose_mul_mul_same hQinv_inj
  rwa [conjTranspose_eq_transpose_of_trivial, hQinv_symm] at hp

/-- ECON Theorem 9.4.
Asymptotic Chi-Square Null Distribution of the Efficient Minimum Distance Statistic: under `0 < q`,
`Assumption7_2 P Y X`, `r` continuous on `ℝ^k` with `ContDiffAt ℝ 1 r β` and
`(gradTransposed r β).rank = q`, `(scoreCov P (Y 0) (X 0)).PosDef` (so `V_β > 0`), `Vhat →p V_β`,
and `r(β) = θ₀`, `emdStat Vhat Y X {b | r b = θ₀} →d Q_lim` (`Q_lim ~ χ²_q`). -/
theorem theorem_9_4 {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {k q : ℕ} (hq : 0 < q)
    {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h2 : Ch07.Assumption7_2 P Y X)
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)}
    (hr_cont : Continuous r)
    (hr_cd : ContDiffAt ℝ 1 r (Ch07.projCoef P (Y 0) (X 0)))
    (hr_rank : (Ch07.gradTransposed r (Ch07.projCoef P (Y 0) (X 0))).rank = q)
    (hΩ : (Ch07.scoreCov P (Y 0) (X 0)).PosDef)
    {Vhat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ}
    (hV_aem : ∀ n, AEMeasurable (Vhat n) P)
    (hV_inm : TendstoInMeasure P Vhat atTop (fun _ => Ch07.asympVarBeta P (Y 0) (X 0)))
    {θ₀ : EuclideanSpace ℝ (Fin q)} (hH0 : r (Ch07.projCoef P (Y 0) (X 0)) = θ₀)
    {Q_lim : Ω' → ℝ} (hQ_lim : HasLaw Q_lim (StatLean.MultipleTesting.chiSquared q) P') :
    TendstoInDistribution (emdStat Vhat Y X {b | r b = θ₀}) atTop Q_lim (fun _ => P) P' := by
  have hVβ_pd : (Ch07.asympVarBeta P (Y 0) (X 0)).PosDef :=
    asympVarBeta_posDef_of_scoreCov_ch09 h2.posDef_Q hΩ
  have hWinv_inm : TendstoInMeasure P (fun n ω => (Vhat n ω)⁻¹) atTop
      (fun _ => (Ch07.asympVarBeta P (Y 0) (X 0))⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (Ch07.continuousAt_inv_of_posDef hVβ_pd) hV_inm
  have hWinv_aem : ∀ n, AEMeasurable (fun ω => (Vhat n ω)⁻¹) P :=
    fun n => aemeasurable_matrix_inv_ch09 (hV_aem n)
  exact nonlinear_mdStatInf_chiSquared hq h2 hr_cont hr_cd hr_rank hH0 hVβ_pd
    hWinv_aem hWinv_inm hQ_lim

/-! ### Result (9.13 linear homoskedastic test equality) -/

/-- ECON Result (9.13 linear homoskedastic test equality).
Under `k < n`, `X.rank = k`, `R.rank = q`, and `0 < s²` where
`s² = olsSSE X Y (olsCoef X Y) / (n - k)` and `Q̂ = n⁻¹ • (Xᵀ * X)`, the linear CLS estimator
`β̃_cls = Ch08.clsBeta X Y R θ₀` (8.9) attains the homoskedastic `D-J` infimum on
`{b | Rᵀ *ᵥ b.ofLp = θ₀}` and satisfies `J⁰ = W⁰`:
`mdStatInf n (s²⁻¹ • Q̂) β̂ {b | Rᵀ b = θ₀} = ((Rᵀ β̂ - θ₀)ᵀ (Rᵀ (Xᵀ X)⁻¹ R)⁻¹ (Rᵀ β̂ - θ₀)) / s²`. -/
theorem result_9_13_linear_homoskedastic_test_equality {n k q : ℕ}
    {X : Matrix (Fin n) (Fin k) ℝ} {Y : Fin n → ℝ}
    {R : Matrix (Fin k) (Fin q) ℝ} (θ₀ : Fin q → ℝ)
    (hkn : k < n) (hX : X.rank = k) (hR : R.rank = q)
    (hs2 : 0 < Ch03.olsSSE X Y (Ch03.olsCoef X Y) / ((n : ℝ) - (k : ℝ))) :
    let s2 : ℝ := Ch03.olsSSE X Y (Ch03.olsCoef X Y) / ((n : ℝ) - (k : ℝ))
    let Qhat : Matrix (Fin k) (Fin k) ℝ := (n : ℝ)⁻¹ • (Xᵀ * X)
    let bhat : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (Ch03.olsCoef X Y)
    let βcls : Fin k → ℝ := Ch08.clsBeta X Y R θ₀
    let B₀ : Set (EuclideanSpace ℝ (Fin k)) := {b | Rᵀ *ᵥ b.ofLp = θ₀}
    let W0_val : ℝ := ((Rᵀ *ᵥ bhat.ofLp - θ₀) ⬝ᵥ
      ((Rᵀ * (Xᵀ * X)⁻¹ * R)⁻¹ *ᵥ (Rᵀ *ᵥ bhat.ofLp - θ₀))) / s2
    Ch08.mdCriterion n (s2⁻¹ • Qhat) bhat.ofLp βcls = W0_val ∧
      mdStatInf n (s2⁻¹ • Qhat) bhat B₀ = Ch08.mdCriterion n (s2⁻¹ • Qhat) bhat.ofLp βcls ∧
      mdStatInf n (s2⁻¹ • Qhat) bhat B₀ = W0_val := by
  dsimp only
  have hn_pos : 0 < n := lt_of_le_of_lt (Nat.zero_le k) hkn
  have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hX_inj : Function.Injective X.mulVec :=
    (Ch07.matrix_rank_eq_iff_injective_mulVec X).mp hX
  have hXtX_pd : (Xᵀ * X).PosDef := (Ch03.posDef_transpose_mul_self_iff X).mpr hX_inj
  set s2 : ℝ := Ch03.olsSSE X Y (Ch03.olsCoef X Y) / ((n : ℝ) - (k : ℝ))
  set Qhat : Matrix (Fin k) (Fin k) ℝ := (n : ℝ)⁻¹ • (Xᵀ * X)
  set Vhat0 : Matrix (Fin k) (Fin k) ℝ := s2 • Qhat⁻¹
  have hQhat_pd : Qhat.PosDef := hXtX_pd.smul (inv_pos.mpr hn_rpos)
  have hVhat0_pd : Vhat0.PosDef := hQhat_pd.inv.smul hs2
  have hVhat0_inv : Vhat0⁻¹ = s2⁻¹ • Qhat := by
    dsimp [Vhat0]
    rw [Ch07.matrix_smul_inv hs2.ne', matrix_inv_inv_of_posDef hQhat_pd]
  have hemd_eq_cls : Ch08.emdBeta Vhat0 R θ₀ (Ch03.olsCoef X Y) = Ch08.clsBeta X Y R θ₀ := by
    have h1 : Ch08.emdBeta Vhat0 R θ₀ (Ch03.olsCoef X Y) =
        Ch08.mdBeta Vhat0⁻¹ R θ₀ (Ch03.olsCoef X Y) := by
      dsimp [Ch08.emdBeta, Ch08.mdBeta]
      rw [matrix_inv_inv_of_posDef hVhat0_pd]
    rw [h1, hVhat0_inv]
    have hc : s2⁻¹ * (n : ℝ)⁻¹ ≠ 0 := mul_ne_zero (inv_ne_zero hs2.ne') (inv_ne_zero hn_rpos.ne')
    dsimp [Qhat, Ch08.clsBeta, Ch08.mdBeta]
    rw [smul_smul, Ch07.matrix_smul_inv hc]
    have hinner : Rᵀ * ((s2⁻¹ * (n : ℝ)⁻¹)⁻¹ • (Xᵀ * X)⁻¹) * R =
        (s2⁻¹ * (n : ℝ)⁻¹)⁻¹ • (Rᵀ * (Xᵀ * X)⁻¹ * R) := by
      rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [hinner, Ch07.matrix_smul_inv (inv_ne_zero hc), inv_inv,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      mul_inv_cancel₀ hc, one_smul]
  have h912 := result_9_12_linear_minimum_distance_wald n hVhat0_pd hR θ₀
    (WithLp.toLp 2 (Ch03.olsCoef X Y))
  dsimp only at h912
  rw [hVhat0_inv, hemd_eq_cls] at h912
  -- Simplify (n : ℝ) * (u ⬝ᵥ (Rᵀ * Vhat0 * R)⁻¹ *ᵥ u) = (u ⬝ᵥ (Rᵀ * (Xᵀ * X)⁻¹ * R)⁻¹ *ᵥ u) / s2
  have hW_eq : (n : ℝ) * ((Rᵀ *ᵥ Ch03.olsCoef X Y - θ₀) ⬝ᵥ
      ((Rᵀ * Vhat0 * R)⁻¹ *ᵥ (Rᵀ *ᵥ Ch03.olsCoef X Y - θ₀))) =
      ((Rᵀ *ᵥ Ch03.olsCoef X Y - θ₀) ⬝ᵥ
        ((Rᵀ * (Xᵀ * X)⁻¹ * R)⁻¹ *ᵥ (Rᵀ *ᵥ Ch03.olsCoef X Y - θ₀))) / s2 := by
    have hVhat0_mat : Vhat0 = (s2 * (n : ℝ)) • (Xᵀ * X)⁻¹ := by
      dsimp [Vhat0, Qhat]
      rw [Ch07.matrix_smul_inv (inv_ne_zero hn_rpos.ne'), inv_inv, smul_smul]
    have hsand : Rᵀ * Vhat0 * R = (s2 * (n : ℝ)) • (Rᵀ * (Xᵀ * X)⁻¹ * R) := by
      rw [hVhat0_mat, Matrix.mul_smul, Matrix.smul_mul]
    have hsn_ne : s2 * (n : ℝ) ≠ 0 := mul_ne_zero hs2.ne' hn_rpos.ne'
    rw [hsand, Ch07.matrix_smul_inv hsn_ne, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    field_simp [hs2.ne', hn_rpos.ne']
  rw [hW_eq] at h912
  exact h912

/-- ECON Result (9.13 linear homoskedastic test equality).
Statistic-level form: for a linear restriction `r b = Rᵀ b` with `R.rank = q` and a sample point where
`Q̂_XX` is positive definite and `s² > 0`, the homoskedastic minimum distance statistic `homoMdStat`
equals the homoskedastic Wald statistic `Ch07.waldStatisticHomo` (9.7). -/
theorem result_9_13_linear_homoskedastic_test_equality_stat {Ω : Type*} {k q : ℕ}
    (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    {R : Matrix (Fin k) (Fin q) ℝ} (hR : R.rank = q)
    (θ₀ : EuclideanSpace ℝ (Fin q)) (n : ℕ) (ω : Ω)
    (hQ : (Ch07.sampleGram X n ω).PosDef) (hs2 : 0 < Ch07.sSq Y X n ω) :
    homoMdStat Y X {b | ProbabilityTheory.matrixToEuclideanCLMRect Rᵀ b = θ₀} n ω =
      Ch07.waldStatisticHomo Y X (ProbabilityTheory.matrixToEuclideanCLMRect Rᵀ) θ₀ n ω := by
  have hV : (Ch07.varHatHomo Y X n ω).PosDef := hQ.inv.smul hs2
  have hinvinv : ((Ch07.sampleGram X n ω)⁻¹)⁻¹ = Ch07.sampleGram X n ω := by
    have hVu : IsUnit (Ch07.sampleGram X n ω).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hQ.isUnit
    have hViu : IsUnit ((Ch07.sampleGram X n ω)⁻¹).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hQ.inv.isUnit
    calc ((Ch07.sampleGram X n ω)⁻¹)⁻¹
        = (Ch07.sampleGram X n ω * (Ch07.sampleGram X n ω)⁻¹) * ((Ch07.sampleGram X n ω)⁻¹)⁻¹ := by
          rw [Matrix.mul_nonsing_inv _ hVu, Matrix.one_mul]
      _ = Ch07.sampleGram X n ω * ((Ch07.sampleGram X n ω)⁻¹ * ((Ch07.sampleGram X n ω)⁻¹)⁻¹) :=
          Matrix.mul_assoc _ _ _
      _ = Ch07.sampleGram X n ω := by rw [Matrix.mul_nonsing_inv _ hViu, Matrix.mul_one]
  have hVinv : (Ch07.varHatHomo Y X n ω)⁻¹ = (Ch07.sSq Y X n ω)⁻¹ • Ch07.sampleGram X n ω := by
    unfold Ch07.varHatHomo
    rw [Ch07.matrix_smul_inv hs2.ne', hinvinv]
  have h := result_9_12_linear_minimum_distance_wald_stat (fun n ω => Ch07.varHatHomo Y X n ω)
    Y X hR θ₀ n ω hV
  simp only [emdStat] at h
  rw [hVinv] at h
  exact h

/-! ### Theorem 9.5 -/

/-- ECON Theorem 9.5.
Asymptotic Chi-Square Null Distribution of the Homoskedastic Minimum Distance Statistic: under
`0 < q`, `Assumption7_2 P Y X`, measurable `X 0`, `r` continuous on `ℝ^k` with
`ContDiffAt ℝ 1 r β` and `(gradTransposed r β).rank = q`, conditional homoskedasticity
`P[e_0² | σ(X_0)] =ᵐ[P] σ² > 0`, and `r(β) = θ₀`, `homoMdStat Y X {b | r b = θ₀} →d Q_lim`
(`Q_lim ~ χ²_q`). -/
theorem theorem_9_5 {Ω Ω' : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {k q : ℕ} (hq : 0 < q)
    {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h2 : Ch07.Assumption7_2 P Y X)
    (hX0_meas : Measurable (X 0))
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)}
    (hr_cont : Continuous r)
    (hr_cd : ContDiffAt ℝ 1 r (Ch07.projCoef P (Y 0) (X 0)))
    (hr_rank : (Ch07.gradTransposed r (Ch07.projCoef P (Y 0) (X 0))).rank = q)
    {σ2 : ℝ} (hσ2_pos : 0 < σ2)
    (hhomo : P[fun ω => (Ch07.obsError P Y X 0 ω) ^ 2 |
      MeasurableSpace.comap (X 0) inferInstance] =ᵐ[P] fun _ => σ2)
    {θ₀ : EuclideanSpace ℝ (Fin q)} (hH0 : r (Ch07.projCoef P (Y 0) (X 0)) = θ₀)
    {Q_lim : Ω' → ℝ} (hQ_lim : HasLaw Q_lim (StatLean.MultipleTesting.chiSquared q) P') :
    TendstoInDistribution (homoMdStat Y X {b | r b = θ₀}) atTop Q_lim (fun _ => P) P' := by
  let mX0 : Unit → MeasurableSpace Ω := fun _ => MeasurableSpace.comap (X 0) inferInstance
  have hmX0_le : mX0 () ≤ mΩ := hX0_meas.comap_le
  have he2_int : Integrable (fun ω => (Ch07.obsError P Y X 0 ω) ^ 2) P := by
    have h1 := h2.toAssumption7_1
    have hinner : MemLp (fun ω => ⟪X 0 ω, Ch07.projCoef P (Y 0) (X 0)⟫) 2 P := by
      have heq : (fun ω => ⟪X 0 ω, Ch07.projCoef P (Y 0) (X 0)⟫) =
          fun ω => ∑ a : Fin k, Ch07.projCoef P (Y 0) (X 0) a * X 0 ω a := by
        ext ω; simp [PiLp.inner_apply]
      rw [heq]
      exact memLp_finsetSum Finset.univ fun a _ => (h1.memLp_X.eval_piLp a).const_mul _
    exact (h1.memLp_Y.sub hinner).integrable_sq
  have hpop_var : Ch07.popErrorVar P (Y 0) (X 0) = σ2 := by
    change ∫ ω, (Ch07.obsError P Y X 0 ω) ^ 2 ∂P = σ2
    rw [← integral_condExp hmX0_le, integral_congr_ae hhomo, integral_const,
      probReal_univ, smul_eq_mul, one_mul]
  have hscore_eq : Ch07.scoreCov P (Y 0) (X 0) = σ2 • Ch07.popGram P (X 0) := by
    ext a b
    have hf_mX : StronglyMeasurable[mX0 ()] (fun ω => X 0 ω a * X 0 ω b) := by
      let pairFn : EuclideanSpace ℝ (Fin k) → ℝ := fun v => v a * v b
      have hp_meas : Measurable pairFn :=
        (PiLp.continuous_apply 2 _ a).measurable.mul (PiLp.continuous_apply 2 _ b).measurable
      exact (hp_meas.comp (@Measurable.of_comap_le Ω _ (mX0 ()) _ (X 0) le_rfl)).stronglyMeasurable
    let f_ab : Ω → ℝ := fun ω => X 0 ω a * X 0 ω b
    let g_e : Ω → ℝ := fun ω => (Ch07.obsError P Y X 0 ω) ^ 2
    have hpull := condExp_mul_of_stronglyMeasurable_left (m := mX0 ()) hf_mX
      ((Ch07.theorem_7_2.{_, 0} h2).1 a b) he2_int
    have hae : P[f_ab * g_e | mX0 ()] =ᵐ[P] fun ω => σ2 * (X 0 ω a * X 0 ω b) := by
      refine hpull.trans ?_
      filter_upwards [hhomo] with ω hω
      change f_ab ω * P[fun ω => (Ch07.obsError P Y X 0 ω) ^ 2 |
        MeasurableSpace.comap (X 0) inferInstance] ω = σ2 * (X 0 ω a * X 0 ω b)
      rw [hω]; dsimp only [f_ab]; ring
    change ∫ ω, (f_ab * g_e) ω ∂P = σ2 * ∫ ω, X 0 ω a * X 0 ω b ∂P
    rw [← integral_condExp hmX0_le, integral_congr_ae hae, integral_const_mul]
  have hVβ_eq : Ch07.asympVarBeta P (Y 0) (X 0) = σ2 • (Ch07.popGram P (X 0))⁻¹ := by
    have hs := (Ch07.result_7_3_covariance_simplification h2.memLp_Y h2.memLp_X h2.posDef_Q).2.mp
      (by rw [hscore_eq, hpop_var])
    simpa [Ch07.asympVarBetaHomo, hpop_var] using hs
  have hVβ_pd : (Ch07.asympVarBeta P (Y 0) (X 0)).PosDef :=
    asympVarBeta_posDef_of_scoreCov_ch09 h2.posDef_Q (by rw [hscore_eq]; exact h2.posDef_Q.smul hσ2_pos)
  have hVβ_inv : (Ch07.asympVarBeta P (Y 0) (X 0))⁻¹ = σ2⁻¹ • Ch07.popGram P (X 0) := by
    rw [hVβ_eq, Ch07.matrix_smul_inv hσ2_pos.ne', matrix_inv_inv_of_posDef h2.posDef_Q]
  -- Weight (sSq)⁻¹ • sampleGram →p σ2⁻¹ • popGram = V_β⁻¹
  have hsSq_inm : TendstoInMeasure P (Ch07.sSq Y X) atTop (fun _ => σ2) := by
    rw [← hpop_var]
    exact (Ch07.theorem_7_4 h2.toAssumption7_1).2
  have hsSq_inv_inm : TendstoInMeasure P (fun n ω => (Ch07.sSq Y X n ω)⁻¹) atTop
      (fun _ => σ2⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (continuousAt_inv₀ hσ2_pos.ne') hsSq_inm
  have hQ_inm := (Ch07.theorem_7_1 h2.toAssumption7_1).1
  have hW0_inm : TendstoInMeasure P
      (fun n ω => (Ch07.sSq Y X n ω)⁻¹ • Ch07.sampleGram X n ω) atTop
      (fun _ => (Ch07.asympVarBeta P (Y 0) (X 0))⁻¹) := by
    rw [hVβ_inv]
    have hm := tendstoInMeasure_comp_continuousAt_const
      (h := fun p : ℝ × Matrix (Fin k) (Fin k) ℝ => p.1 • p.2)
      (continuous_fst.smul continuous_snd).continuousAt
      (tendstoInMeasure_prodMk_const hsSq_inv_inm hQ_inm)
    exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl)
      (Eventually.of_forall fun _ => rfl)
  have hW0_aem : ∀ n, AEMeasurable
      (fun ω => (Ch07.sSq Y X n ω)⁻¹ • Ch07.sampleGram X n ω) P := by
    intro n
    have hY_aem : ∀ i, AEMeasurable (Y i) P :=
      fun i => ((h2.ident i).comp measurable_fst).aemeasurable_fst
    have hX_aem : ∀ i, AEMeasurable (X i) P :=
      fun i => ((h2.ident i).comp measurable_snd).aemeasurable_fst
    have hols_aem := aemeasurable_olsEstimator_ch09 h2 n
    have hres_aem : ∀ m, AEMeasurable (Ch07.olsResidual Y X n m) P := fun m =>
      (hY_aem m).sub <| Finset.aemeasurable_fun_sum Finset.univ fun c _ =>
        ((PiLp.continuous_apply 2 _ c).measurable.comp_aemeasurable hols_aem).mul
          ((PiLp.continuous_apply 2 _ c).measurable.comp_aemeasurable (hX_aem m))
    have hsSq_aem : AEMeasurable (Ch07.sSq Y X n) P :=
      (Finset.aemeasurable_fun_sum (Finset.range n) fun m _ =>
        (hres_aem m).pow_const 2).const_mul _
    refine AEMeasurable.of_eval fun a => AEMeasurable.of_eval fun b => ?_
    simp only [Ch07.sampleGram, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
    exact hsSq_aem.inv.mul ((Finset.aemeasurable_fun_sum (Finset.range n) fun m _ =>
      ((PiLp.continuous_apply 2 _ a).measurable.comp_aemeasurable (hX_aem m)).mul
        ((PiLp.continuous_apply 2 _ b).measurable.comp_aemeasurable (hX_aem m))).const_mul _)
  exact nonlinear_mdStatInf_chiSquared hq h2 hr_cont hr_cd hr_rank hH0 hVβ_pd
    hW0_aem hW0_inm hQ_lim

/-! ### Theorem 9.6 -/

/-- ECON Theorem 9.6.
Equivalence of the Linear F Statistic and Scaled Homoskedastic Wald Statistic, and Scaled
Chi-Square Null Distribution:
1. Deterministic finite-sample identity: for `k < n`, `X.rank = k`, `R.rank = q`, and `0 < s²`,
   `fStatMatrix q X Y (Ch08.clsBeta X Y R θ₀) = W⁰ / q`.
2. Asymptotic null distribution: under `0 < q`, `Assumption7_2 P Y X`, measurable `X 0`,
   `R.rank = q`, `P[e_0² | σ(X_0)] =ᵐ[P] σ² > 0`, and `Rᵀ *ᵥ β = θ₀`,
   `fStatisticLinear Y X R θ₀ →d Q_F` where `HasLaw Q_F ((chiSquared q).map (· / q)) P'`. -/
theorem theorem_9_6 :
    (∀ {n k q : ℕ} {X : Matrix (Fin n) (Fin k) ℝ} {Y : Fin n → ℝ}
       {R : Matrix (Fin k) (Fin q) ℝ} (θ₀ : Fin q → ℝ),
      k < n → X.rank = k → R.rank = q →
      0 < Ch03.olsSSE X Y (Ch03.olsCoef X Y) / ((n : ℝ) - (k : ℝ)) →
      let s2 : ℝ := Ch03.olsSSE X Y (Ch03.olsCoef X Y) / ((n : ℝ) - (k : ℝ))
      let W0_val : ℝ := ((Rᵀ *ᵥ Ch03.olsCoef X Y - θ₀) ⬝ᵥ
        ((Rᵀ * (Xᵀ * X)⁻¹ * R)⁻¹ *ᵥ (Rᵀ *ᵥ Ch03.olsCoef X Y - θ₀))) / s2
      fStatMatrix q X Y (Ch08.clsBeta X Y R θ₀) = W0_val / (q : ℝ)) ∧
    (∀ {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
       {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
       {k q : ℕ}, 0 < q →
      ∀ {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)},
      Ch07.Assumption7_2 P Y X → Measurable (X 0) →
      ∀ {R : Matrix (Fin k) (Fin q) ℝ}, R.rank = q →
      ∀ {σ2 : ℝ}, 0 < σ2 →
      (P[fun ω => (Ch07.obsError P Y X 0 ω) ^ 2 |
        MeasurableSpace.comap (X 0) inferInstance] =ᵐ[P] fun _ => σ2) →
      ∀ {θ₀ : Fin q → ℝ}, Rᵀ *ᵥ (Ch07.projCoef P (Y 0) (X 0)).ofLp = θ₀ →
      ∀ {Q_F : Ω' → ℝ},
      HasLaw Q_F ((StatLean.MultipleTesting.chiSquared q).map (fun x : ℝ => x / (q : ℝ))) P' →
      TendstoInDistribution (fStatisticLinear Y X R θ₀) atTop Q_F (fun _ => P) P') := by
  constructor
  · -- Part 1: Deterministic F = W⁰ / q
    intro n k q X Y R θ₀ hkn hX hR hs2
    dsimp only [fStatMatrix]
    set s2 : ℝ := Ch03.olsSSE X Y (Ch03.olsCoef X Y) / ((n : ℝ) - (k : ℝ))
    have hn_pos : 0 < n := lt_of_le_of_lt (Nat.zero_le k) hkn
    have hX_inj : Function.Injective X.mulVec :=
      (Ch07.matrix_rank_eq_iff_injective_mulVec X).mp hX
    have h85 := (Ch08.result_8_5_cls_minimum_distance X Y R θ₀ hX_inj hn_pos).1
      (Ch08.clsBeta X Y R θ₀)
    have hdiff_sse : Ch03.olsSSE X Y (Ch08.clsBeta X Y R θ₀) -
        Ch03.olsSSE X Y (Ch03.olsCoef X Y) =
        s2 * Ch08.mdCriterion n (s2⁻¹ • ((n : ℝ)⁻¹ • (Xᵀ * X)))
          (Ch03.olsCoef X Y) (Ch08.clsBeta X Y R θ₀) := by
      have h1 : Ch03.olsSSE X Y (Ch08.clsBeta X Y R θ₀) -
          Ch03.olsSSE X Y (Ch03.olsCoef X Y) =
          Ch08.mdCriterion n ((n : ℝ)⁻¹ • (Xᵀ * X))
            (Ch03.olsCoef X Y) (Ch08.clsBeta X Y R θ₀) := by linarith [h85]
      rw [h1, mdCriterion_smul n s2⁻¹, ← mul_assoc, mul_inv_cancel₀ hs2.ne', one_mul]
    have h913 := (result_9_13_linear_homoskedastic_test_equality θ₀ hkn hX hR hs2).1
    dsimp only at h913
    change (Ch03.olsSSE X Y (Ch08.clsBeta X Y R θ₀) - Ch03.olsSSE X Y (Ch03.olsCoef X Y)) /
      ((q : ℝ) * s2) = _
    rw [hdiff_sse, h913, mul_div_cancel₀ _ hs2.ne']
    by_cases hq0 : (q : ℝ) = 0
    · simp [hq0]
    · field_simp [hs2.ne', hq0]
  · -- Part 2: Asymptotic F →d χ²_q / q
    intro Ω Ω' _ _ P _ P' _ k q hq Y X h2 hX0_meas R hR σ2 hσ2_pos hhomo θ₀ hH0 Q_F hQ_F
    let r_lin : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin q) :=
      ProbabilityTheory.matrixToEuclideanCLMRect Rᵀ
    have hgrad_lin : ∀ b : EuclideanSpace ℝ (Fin k), Ch07.gradTransposed r_lin b = R := by
      intro b
      rw [Ch07.gradTransposed, r_lin.hasFDerivAt.fderiv, clmToMatrix_matrixToEuclideanCLMRect,
        Matrix.transpose_transpose]
    have h3 : Ch07.Assumption7_3 r_lin (Ch07.projCoef P (Y 0) (X 0)) := by
      have hc : Continuous (fun _ : EuclideanSpace ℝ (Fin k) => r_lin) := continuous_const
      refine ⟨r_lin.differentiableAt, hc.continuousAt.congr ?_, ?_⟩
      · exact Eventually.of_forall fun _ => r_lin.hasFDerivAt.fderiv.symm
      · rw [hgrad_lin]; exact hR
    have hH0' : r_lin (Ch07.projCoef P (Y 0) (X 0)) = WithLp.toLp 2 θ₀ := by
      ext j
      simpa [r_lin, ProbabilityTheory.ofLp_matrixToEuclideanCLMRect] using congrFun hH0 j
    have : NeZero q := ⟨hq.ne'⟩
    set χ : Measure ℝ := StatLean.MultipleTesting.chiSquared q
    have hQ_id : HasLaw (id : ℝ → ℝ) χ χ := ⟨aemeasurable_id, Measure.map_id⟩
    have hW0_clt := (theorem_9_3 hq h2 hX0_meas r_lin.continuous.measurable h3 hσ2_pos hhomo
      hH0' (c := 0) (α := χ.real (Ioi 0)) rfl hQ_id).1
    have hscaled_clt : TendstoInDistribution
        (fun n ω => Ch07.waldStatisticHomo Y X r_lin (WithLp.toLp 2 θ₀) n ω / (q : ℝ))
        atTop (fun x : ℝ => x / (q : ℝ)) (fun _ => P) χ :=
      hW0_clt.continuous_comp (continuous_id.div_const (q : ℝ))
    -- Show fStatisticLinear - W⁰ / q →p 0 via equality on {det(sampleGram) > 0 ∧ sSq > 0}
    let diff_F : ℕ → Ω → ℝ := fun n ω =>
      fStatisticLinear Y X R θ₀ n ω -
        Ch07.waldStatisticHomo Y X r_lin (WithLp.toLp 2 θ₀) n ω / (q : ℝ)
    have hQdet_inm : TendstoInMeasure P (fun n ω => (Ch07.sampleGram X n ω).det) atTop
        (fun _ => (Ch07.popGram P (X 0)).det) :=
      tendstoInMeasure_comp_continuousAt_const (h := Matrix.det)
        continuous_id.matrix_det.continuousAt (Ch07.theorem_7_1 h2.toAssumption7_1).1
    have hpop_var_pos : 0 < Ch07.popErrorVar P (Y 0) (X 0) := by
      have hmX0_le : MeasurableSpace.comap (X 0) inferInstance ≤ ‹MeasurableSpace Ω› :=
        hX0_meas.comap_le
      have h1 : Ch07.popErrorVar P (Y 0) (X 0) = σ2 := by
        change ∫ ω, (Ch07.obsError P Y X 0 ω) ^ 2 ∂P = σ2
        rw [← integral_condExp hmX0_le, integral_congr_ae hhomo, integral_const,
          probReal_univ, smul_eq_mul, one_mul]
      linarith
    have hsSq_inm := (Ch07.theorem_7_4 h2.toAssumption7_1).2
    have hdiff_inm : TendstoInMeasure P diff_F atTop (fun _ => 0) := by
      rw [tendstoInMeasure_iff_norm]
      intro ε hε
      have hb1 := (tendstoInMeasure_iff_norm.mp hQdet_inm)
        ((Ch07.popGram P (X 0)).det / 2) (half_pos h2.posDef_Q.det_pos)
      have hb2 := (tendstoInMeasure_iff_norm.mp hsSq_inm)
        (Ch07.popErrorVar P (Y 0) (X 0) / 2) (half_pos hpop_var_pos)
      have hbsum : Tendsto (fun n =>
          P {ω | (Ch07.popGram P (X 0)).det / 2 ≤
            ‖(Ch07.sampleGram X n ω).det - (Ch07.popGram P (X 0)).det‖} +
          P {ω | Ch07.popErrorVar P (Y 0) (X 0) / 2 ≤
            ‖Ch07.sSq Y X n ω - Ch07.popErrorVar P (Y 0) (X 0)‖}) atTop (𝓝 0) := by
        simpa using hb1.add hb2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbsum
        (Eventually.of_forall fun _ => zero_le) ?_
      filter_upwards [eventually_gt_atTop k] with n hkn
      refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred, not_or, not_le] at hnot
      obtain ⟨hd_lt, hs_lt⟩ := hnot
      have hn_pos : 0 < n := lt_of_le_of_lt (Nat.zero_le k) hkn
      have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      have hn_ne : n ≠ 0 := hn_pos.ne'
      have hdet_pos : 0 < (Ch07.sampleGram X n ω).det := by
        rw [Real.norm_eq_abs] at hd_lt
        linarith [(abs_lt.mp hd_lt).1, h2.posDef_Q.det_pos]
      have hsSq_pos : 0 < Ch07.sSq Y X n ω := by
        rw [Real.norm_eq_abs] at hs_lt
        linarith [(abs_lt.mp hs_lt).1, hpop_var_pos]
      set X_mat : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun (i : Fin n) a => X i ω a
      set Y_vec : Fin n → ℝ := fun i : Fin n => Y i ω
      have hgram_eq : Ch07.sampleGram X n ω = (n : ℝ)⁻¹ • (X_matᵀ * X_mat) := by
        ext a b
        simp only [Ch07.sampleGram, X_mat, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply,
          Matrix.mul_apply, Matrix.transpose_apply]
        congr 1
        exact (Fin.sum_univ_eq_sum_range (fun c => X c ω a * X c ω b) n).symm
      have hXtX_eq : X_matᵀ * X_mat = (n : ℝ) • Ch07.sampleGram X n ω := by
        rw [hgram_eq, smul_smul, mul_inv_cancel₀ hn_rpos.ne', one_smul]
      have hQhat_symm : (Ch07.sampleGram X n ω).IsHermitian := by
        rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
        ext a b; simp [Ch07.sampleGram, Matrix.sum_apply, mul_comm]
      have hX_inj : Function.Injective X_mat.mulVec := by
        intro u v huv
        have h0 : (X_matᵀ * X_mat) *ᵥ (u - v) = 0 := by
          rw [← Matrix.mulVec_mulVec, Matrix.mulVec_sub, huv, sub_self, Matrix.mulVec_zero]
        have hdu : IsUnit (X_matᵀ * X_mat).det := by
          rw [hXtX_eq, Matrix.det_smul, Fintype.card_fin]
          exact Ne.isUnit (mul_ne_zero (pow_ne_zero k hn_rpos.ne') hdet_pos.ne')
        have huv0 : u - v = 0 := by
          calc u - v = ((X_matᵀ * X_mat)⁻¹ * (X_matᵀ * X_mat)) *ᵥ (u - v) := by
                rw [Matrix.nonsing_inv_mul _ hdu, Matrix.one_mulVec]
            _ = (X_matᵀ * X_mat)⁻¹ *ᵥ ((X_matᵀ * X_mat) *ᵥ (u - v)) :=
                (Matrix.mulVec_mulVec _ _ _).symm
            _ = 0 := by rw [h0, Matrix.mulVec_zero]
        exact sub_eq_zero.mp huv0
      have hX_rank : X_mat.rank = k :=
        (Ch07.matrix_rank_eq_iff_injective_mulVec X_mat).mpr hX_inj
      have hols_eq : (Ch07.olsEstimator Y X n ω).ofLp = Ch03.olsCoef X_mat Y_vec := by
        have hcross : (Ch07.sampleCross X Y n ω).ofLp = (n : ℝ)⁻¹ • (X_matᵀ *ᵥ Y_vec) := by
          ext a
          have hsum : ∀ f : ℕ → EuclideanSpace ℝ (Fin k),
              (∑ i ∈ Finset.range n, f i).ofLp a = ∑ i ∈ Finset.range n, (f i).ofLp a := by
            intro f; induction n with
            | zero => rfl
            | succ m _ => simp [Finset.sum_range_succ]
          simp only [Ch07.sampleCross, X_mat, Y_vec, PiLp.smul_apply, hsum, Matrix.mulVec,
            dotProduct, Matrix.transpose_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
          congr 1
          rw [Fin.sum_univ_eq_sum_range (fun c => (X c ω).ofLp a * Y c ω) n]
          exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        change (Ch07.sampleGram X n ω)⁻¹ *ᵥ (Ch07.sampleCross X Y n ω).ofLp = _
        rw [hgram_eq, hcross, Ch07.matrix_smul_inv (inv_ne_zero hn_rpos.ne'), inv_inv,
          Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hn_rpos.ne', one_smul]
        rfl
      have hsSq_eq : Ch07.sSq Y X n ω =
          Ch03.olsSSE X_mat Y_vec (Ch03.olsCoef X_mat Y_vec) / ((n : ℝ) - (k : ℝ)) := by
        dsimp [Ch07.sSq, Ch03.olsSSE]
        rw [div_eq_inv_mul]
        congr 1
        rw [← Fin.sum_univ_eq_sum_range (fun i => (Ch07.olsResidual Y X n i ω) ^ 2) n]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        dsimp [Ch07.olsResidual, X_mat, Y_vec]
        rw [PiLp.inner_apply, hols_eq]
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, RCLike.inner_apply, conj_trivial]
        congr 1
        exact Finset.sum_congr rfl fun a _ => mul_comm _ _
      have hcls_eq : (Ch08.clsEstimator Y X R θ₀ n ω).ofLp = Ch08.clsBeta X_mat Y_vec R θ₀ := by
        simp [Ch08.clsEstimator, hn_ne, X_mat, Y_vec]
      -- Identify fStatisticLinear with fStatMatrix and waldStatisticHomo with W0_val
      have hF_mat : fStatisticLinear Y X R θ₀ n ω =
          fStatMatrix q X_mat Y_vec (Ch08.clsBeta X_mat Y_vec R θ₀) := by
        dsimp [fStatisticLinear, fStatMatrix]
        rw [hcls_eq, hols_eq, hsSq_eq]
      have hW_mat : Ch07.waldStatisticHomo Y X r_lin (WithLp.toLp 2 θ₀) n ω =
          ((Rᵀ *ᵥ Ch03.olsCoef X_mat Y_vec - θ₀) ⬝ᵥ
            ((Rᵀ * (X_matᵀ * X_mat)⁻¹ * R)⁻¹ *ᵥ (Rᵀ *ᵥ Ch03.olsCoef X_mat Y_vec - θ₀))) /
            (Ch03.olsSSE X_mat Y_vec (Ch03.olsCoef X_mat Y_vec) / ((n : ℝ) - (k : ℝ))) := by
        dsimp [Ch07.waldStatisticHomo, Ch07.varHatThetaHomo, Ch07.varHatHomo]
        rw [hgrad_lin, ← hsSq_eq]
        have hr_sub : (r_lin (Ch07.olsEstimator Y X n ω)).ofLp - θ₀ =
            Rᵀ *ᵥ Ch03.olsCoef X_mat Y_vec - θ₀ := by
          ext j
          simp [r_lin, ProbabilityTheory.ofLp_matrixToEuclideanCLMRect, hols_eq]
        rw [hr_sub, hgram_eq, Ch07.matrix_smul_inv (inv_ne_zero hn_rpos.ne'), inv_inv,
          smul_smul, Matrix.mul_smul, Matrix.smul_mul]
        have hsn_ne : Ch07.sSq Y X n ω * (n : ℝ) ≠ 0 := mul_ne_zero hsSq_pos.ne' hn_rpos.ne'
        rw [Ch07.matrix_smul_inv hsn_ne, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        field_simp [hsSq_pos.ne', hn_rpos.ne']
      -- Use deterministic part 1!
      have hs2_mat_pos : 0 < Ch03.olsSSE X_mat Y_vec (Ch03.olsCoef X_mat Y_vec) /
          ((n : ℝ) - (k : ℝ)) := by rwa [← hsSq_eq]
      have hp1 : fStatMatrix q X_mat Y_vec (Ch08.clsBeta X_mat Y_vec R θ₀) =
          (((Rᵀ *ᵥ Ch03.olsCoef X_mat Y_vec - θ₀) ⬝ᵥ
            ((Rᵀ * (X_matᵀ * X_mat)⁻¹ * R)⁻¹ *ᵥ (Rᵀ *ᵥ Ch03.olsCoef X_mat Y_vec - θ₀))) /
            (Ch03.olsSSE X_mat Y_vec (Ch03.olsCoef X_mat Y_vec) / ((n : ℝ) - (k : ℝ)))) /
            (q : ℝ) := by
        have h85 := (Ch08.result_8_5_cls_minimum_distance X_mat Y_vec R θ₀ hX_inj hn_pos).1
          (Ch08.clsBeta X_mat Y_vec R θ₀)
        have h913 := (result_9_13_linear_homoskedastic_test_equality θ₀ hkn hX_rank hR hs2_mat_pos).1
        dsimp only at h913
        set s2_m := Ch03.olsSSE X_mat Y_vec (Ch03.olsCoef X_mat Y_vec) / ((n : ℝ) - (k : ℝ))
        have hd_sse : Ch03.olsSSE X_mat Y_vec (Ch08.clsBeta X_mat Y_vec R θ₀) -
            Ch03.olsSSE X_mat Y_vec (Ch03.olsCoef X_mat Y_vec) =
            s2_m * Ch08.mdCriterion n (s2_m⁻¹ • ((n : ℝ)⁻¹ • (X_matᵀ * X_mat)))
              (Ch03.olsCoef X_mat Y_vec) (Ch08.clsBeta X_mat Y_vec R θ₀) := by
          have h1 : Ch03.olsSSE X_mat Y_vec (Ch08.clsBeta X_mat Y_vec R θ₀) -
              Ch03.olsSSE X_mat Y_vec (Ch03.olsCoef X_mat Y_vec) =
              Ch08.mdCriterion n ((n : ℝ)⁻¹ • (X_matᵀ * X_mat))
                (Ch03.olsCoef X_mat Y_vec) (Ch08.clsBeta X_mat Y_vec R θ₀) := by linarith [h85]
          rw [h1, mdCriterion_smul n s2_m⁻¹, ← mul_assoc, mul_inv_cancel₀ hs2_mat_pos.ne', one_mul]
        change (Ch03.olsSSE X_mat Y_vec (Ch08.clsBeta X_mat Y_vec R θ₀) -
            Ch03.olsSSE X_mat Y_vec (Ch03.olsCoef X_mat Y_vec)) / ((q : ℝ) * s2_m) = _
        rw [hd_sse, h913, mul_div_cancel₀ _ hs2_mat_pos.ne']
        have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
        field_simp [hs2_mat_pos.ne', hq_ne]
      have hz0 : diff_F n ω = 0 := by
        dsimp [diff_F]; rw [hF_mat, hW_mat, hp1, sub_self]
      simp [hz0, hε.not_ge] at hω
    -- AEMeasurable of fStatisticLinear
    have hF_aem : ∀ n, AEMeasurable (fStatisticLinear Y X R θ₀ n) P := by
      intro n
      have hY_aem : ∀ i, AEMeasurable (Y i) P :=
        fun i => ((h2.ident i).comp measurable_fst).aemeasurable_fst
      have hX_aem : ∀ i, AEMeasurable (X i) P :=
        fun i => ((h2.ident i).comp measurable_snd).aemeasurable_fst
      have hols_aem := aemeasurable_olsEstimator_ch09 h2 n
      have hcls_aem : AEMeasurable (Ch08.clsEstimator Y X R θ₀ n) P := by
        rcases Nat.eq_zero_or_pos n with rfl | hn_pos
        · have hc0 : Ch08.clsEstimator Y X R θ₀ 0 = fun _ => 0 := by
            ext ω a; simp [Ch08.clsEstimator]
          rw [hc0]; exact aemeasurable_const
        · have hgram_aem : AEMeasurable (Ch07.sampleGram X n) P := by
            refine AEMeasurable.of_eval fun a => AEMeasurable.of_eval fun b => ?_
            simp only [Ch07.sampleGram, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply,
              smul_eq_mul]
            exact (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ =>
              ((PiLp.continuous_apply 2 _ a).measurable.comp_aemeasurable (hX_aem i)).mul
                ((PiLp.continuous_apply 2 _ b).measurable.comp_aemeasurable (hX_aem i))).const_mul _
          have hWinv := aemeasurable_matrix_inv_ch09 hgram_aem
          have hH_aem : AEMeasurable (fun ω => Rᵀ * (Ch07.sampleGram X n ω)⁻¹ * R) P := by
            refine AEMeasurable.of_eval fun i => AEMeasurable.of_eval fun j => ?_
            simp only [Matrix.mul_apply, Matrix.transpose_apply]
            exact Finset.aemeasurable_fun_sum Finset.univ fun b _ =>
              (Finset.aemeasurable_fun_sum Finset.univ fun a _ =>
                (aemeasurable_matrix_entry_ch09 hWinv a b).const_mul (R a i)).mul_const (R b j)
          have hHinv := aemeasurable_matrix_inv_ch09 hH_aem
          have heq_cls : Ch08.clsEstimator Y X R θ₀ n = fun ω =>
              WithLp.toLp 2 (Ch08.mdBeta (Ch07.sampleGram X n ω) R θ₀
                (Ch07.olsEstimator Y X n ω).ofLp) := by
            ext ω a
            have hn_ne : n ≠ 0 := hn_pos.ne'
            have hn_cast : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_ne
            have hinv_ne : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero hn_cast
            simp only [Ch08.clsEstimator, hn_ne, ↓reduceIte]
            set X_mat : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun (i : Fin n) a => X i ω a
            set Y_vec : Fin n → ℝ := fun i : Fin n => Y i ω
            have hgram : Ch07.sampleGram X n ω = (n : ℝ)⁻¹ • (X_matᵀ * X_mat) := by
              ext c₁ c₂
              simp only [Ch07.sampleGram, X_mat, Matrix.smul_apply, Matrix.sum_apply,
                Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
              congr 1
              exact (Fin.sum_univ_eq_sum_range (fun c => X c ω c₁ * X c ω c₂) n).symm
            have hcross : (Ch07.sampleCross X Y n ω).ofLp = (n : ℝ)⁻¹ • (X_matᵀ *ᵥ Y_vec) := by
              ext c₁
              have hsum : ∀ f : ℕ → EuclideanSpace ℝ (Fin k),
                  (∑ i ∈ Finset.range n, f i).ofLp c₁ = ∑ i ∈ Finset.range n, (f i).ofLp c₁ := by
                intro f; induction n with
                | zero => rfl
                | succ m _ => simp [Finset.sum_range_succ]
              simp only [Ch07.sampleCross, X_mat, Y_vec, PiLp.smul_apply, hsum, Matrix.mulVec,
                dotProduct, Matrix.transpose_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
              congr 1
              rw [Fin.sum_univ_eq_sum_range (fun c => (X c ω).ofLp c₁ * Y c ω) n]
              exact Finset.sum_congr rfl fun i _ => mul_comm _ _
            have hols : (Ch07.olsEstimator Y X n ω).ofLp = Ch03.olsCoef X_mat Y_vec := by
              change (Ch07.sampleGram X n ω)⁻¹ *ᵥ (Ch07.sampleCross X Y n ω).ofLp = _
              rw [hgram, hcross, Ch07.matrix_smul_inv hinv_ne, inv_inv, Matrix.smul_mulVec,
                Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hn_cast, one_smul]; rfl
            rw [hols, hgram]
            dsimp [Ch08.clsBeta, Ch08.mdBeta]
            rw [Ch07.matrix_smul_inv hinv_ne, inv_inv]
            have hinner : Rᵀ * ((n : ℝ) • (X_matᵀ * X_mat)⁻¹) * R =
                (n : ℝ) • (Rᵀ * (X_matᵀ * X_mat)⁻¹ * R) := by
              rw [Matrix.mul_smul, Matrix.smul_mul]
            rw [hinner, Ch07.matrix_smul_inv hn_cast, Matrix.smul_mul, Matrix.mul_smul,
              Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hn_cast, one_smul]
          rw [heq_cls]
          refine (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
            (AEMeasurable.of_eval fun a => ?_)
          simp only [Ch08.mdBeta, Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
            Matrix.transpose_apply]
          refine ((PiLp.continuous_apply 2 _ a).measurable.comp_aemeasurable hols_aem).sub ?_
          refine Finset.aemeasurable_fun_sum Finset.univ fun j _ => ?_
          refine (Finset.aemeasurable_fun_sum Finset.univ fun c₁ _ =>
            (Finset.aemeasurable_fun_sum Finset.univ fun b _ =>
              (aemeasurable_matrix_entry_ch09 hWinv a b).mul_const (R b c₁)).mul
              (aemeasurable_matrix_entry_ch09 hHinv c₁ j)).mul ?_
          exact (Finset.aemeasurable_fun_sum Finset.univ fun b _ =>
            ((PiLp.continuous_apply 2 _ b).measurable.comp_aemeasurable hols_aem).const_mul
              (R b j)).sub_const (θ₀ j)
      have hsse_aem : ∀ b_fn : Ω → EuclideanSpace ℝ (Fin k),
          AEMeasurable b_fn P →
          AEMeasurable (fun ω => Ch03.olsSSE (Matrix.of fun (i : Fin n) a => X i ω a)
            (fun i : Fin n => Y i ω) (b_fn ω).ofLp) P := by
        intro b_fn hb_fn
        simp only [Ch03.olsSSE, Matrix.mulVec, dotProduct, Matrix.of_apply]
        exact Finset.aemeasurable_fun_sum Finset.univ fun i _ =>
          ((hY_aem i).sub (Finset.aemeasurable_fun_sum Finset.univ fun a _ =>
            ((PiLp.continuous_apply 2 _ a).measurable.comp_aemeasurable (hX_aem i)).mul
              ((PiLp.continuous_apply 2 _ a).measurable.comp_aemeasurable hb_fn))).pow_const 2
      have hres_aem : ∀ m, AEMeasurable (Ch07.olsResidual Y X n m) P := fun m =>
        (hY_aem m).sub <| Finset.aemeasurable_fun_sum Finset.univ fun c _ =>
          ((PiLp.continuous_apply 2 _ c).measurable.comp_aemeasurable hols_aem).mul
            ((PiLp.continuous_apply 2 _ c).measurable.comp_aemeasurable (hX_aem m))
      have hsSq_aem : AEMeasurable (Ch07.sSq Y X n) P :=
        (Finset.aemeasurable_fun_sum (Finset.range n) fun m _ =>
          (hres_aem m).pow_const 2).const_mul _
      exact ((hsse_aem _ hcls_aem).sub (hsse_aem _ hols_aem)).div (hsSq_aem.const_mul (q : ℝ))
    have hdiff_aem : ∀ n, AEMeasurable (diff_F n) P :=
      fun n => (hF_aem n).sub (hscaled_clt.forall_aemeasurable n)
    have hsum_clt := hscaled_clt.add_of_tendstoInMeasure_const hdiff_inm hdiff_aem
    have hlhs : (fun n =>
        (fun ω => Ch07.waldStatisticHomo Y X r_lin (WithLp.toLp 2 θ₀) n ω / (q : ℝ)) +
          diff_F n) =
        fStatisticLinear Y X R θ₀ := by
      ext n ω; dsimp [diff_F]; ring
    rw [hlhs] at hsum_clt
    have hmap_eq : χ.map (fun x : ℝ => x / (q : ℝ) + 0) = P'.map Q_F := by
      simpa only [add_zero] using hQ_F.map_eq.symm
    have : IsProbabilityMeasure (χ.map (fun x : ℝ => x / (q : ℝ) + 0)) :=
      isProbabilityMeasure_map_of_aemeasurable hsum_clt.aemeasurable_limit
    have : IsProbabilityMeasure (P'.map Q_F) :=
      isProbabilityMeasure_map_of_aemeasurable hQ_F.aemeasurable
    refine ⟨hF_aem, hQ_F.aemeasurable, ?_⟩
    have hpt : (⟨χ.map (fun x : ℝ => x / (q : ℝ) + 0), inferInstance⟩ : ProbabilityMeasure ℝ) =
        ⟨P'.map Q_F, inferInstance⟩ := Subtype.ext hmap_eq
    rw [← hpt]
    exact hsum_clt.tendsto

/-! ### Theorem 9.7 -/

private lemma hausman_chiSquared_of_Rhat
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {k q : ℕ} (hq : 0 < q)
    {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h2 : Ch07.Assumption7_2 P Y X)
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)}
    (hr_cont : Continuous r)
    (hr_cd : ContDiffAt ℝ 1 r (Ch07.projCoef P (Y 0) (X 0)))
    (hr_rank : (Ch07.gradTransposed r (Ch07.projCoef P (Y 0) (X 0))).rank = q)
    (hΩ : (Ch07.scoreCov P (Y 0) (X 0)).PosDef)
    {Vhat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ}
    (hV_aem : ∀ n, AEMeasurable (Vhat n) P)
    (hV_inm : TendstoInMeasure P Vhat atTop (fun _ => Ch07.asympVarBeta P (Y 0) (X 0)))
    {θ₀ : EuclideanSpace ℝ (Fin q)} (hH0 : r (Ch07.projCoef P (Y 0) (X 0)) = θ₀)
    {βtilde : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (hβ_aem : ∀ n, AEMeasurable (βtilde n) P)
    (hβ_feas : ∀ n ω, r (βtilde n ω) = θ₀)
    (hβ_min : ∀ n ω (b : EuclideanSpace ℝ (Fin k)), r b = θ₀ →
      Ch08.mdCriterion n (Vhat n ω)⁻¹ (Ch07.olsEstimator Y X n ω).ofLp (βtilde n ω).ofLp ≤
        Ch08.mdCriterion n (Vhat n ω)⁻¹ (Ch07.olsEstimator Y X n ω).ofLp b.ofLp)
    {Rhat : ℕ → Ω → Matrix (Fin k) (Fin q) ℝ}
    (hRhat_aem : ∀ n, AEMeasurable (Rhat n) P)
    (hRhat_inm : TendstoInMeasure P Rhat atTop
      (fun _ => Ch07.gradTransposed r (Ch07.projCoef P (Y 0) (X 0))))
    {Q_lim : Ω' → ℝ} (hQ_lim : HasLaw Q_lim (StatLean.MultipleTesting.chiSquared q) P') :
    TendstoInDistribution
      (fun n ω => hausmanStat n (Vhat n ω) (Rhat n ω) (Ch07.olsEstimator Y X n ω) (βtilde n ω))
      atTop Q_lim (fun _ => P) P' := by
  set β := Ch07.projCoef P (Y 0) (X 0)
  set Vβ := Ch07.asympVarBeta P (Y 0) (X 0)
  set R := Ch07.gradTransposed r β
  have hVβ_pd : Vβ.PosDef := asympVarBeta_posDef_of_scoreCov_ch09 h2.posDef_Q hΩ
  have hR_inj : Function.Injective R.mulVec :=
    (Ch07.matrix_rank_eq_iff_injective_mulVec R).mp hr_rank
  -- Symmetrized weight What_s n ω := (1/2) • ((Vhat n ω)⁻¹ + ((Vhat n ω)⁻¹)ᵀ) satisfies Assumption8_2
  let What_s : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ :=
    fun n ω => (1 / 2 : ℝ) • ((Vhat n ω)⁻¹ + ((Vhat n ω)⁻¹)ᵀ)
  have hWinv_inm : TendstoInMeasure P (fun n ω => (Vhat n ω)⁻¹) atTop (fun _ => Vβ⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (Ch07.continuousAt_inv_of_posDef hVβ_pd) hV_inm
  have hWs_inm : TendstoInMeasure P What_s atTop (fun _ => Vβ⁻¹) := by
    let symFn : Matrix (Fin k) (Fin k) ℝ → Matrix (Fin k) (Fin k) ℝ :=
      fun M => (1 / 2 : ℝ) • (M + Mᵀ)
    have hsym_cont : Continuous symFn := continuous_symmetrize_ch09
    have hsymW : symFn Vβ⁻¹ = Vβ⁻¹ := by
      dsimp [symFn]; rw [hVβ_pd.inv.isHermitian.isSymm.eq]; ext a b; simp; ring
    have hm := tendstoInMeasure_comp_continuousAt_const (h := symFn) hsym_cont.continuousAt hWinv_inm
    exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl)
      (Eventually.of_forall fun _ => hsymW)
  have hWs_aem : ∀ n, AEMeasurable (What_s n) P := by
    intro n
    have hinv := aemeasurable_matrix_inv_ch09 (hV_aem n)
    refine AEMeasurable.of_eval fun a => AEMeasurable.of_eval fun b => ?_
    simp only [What_s, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
    exact ((aemeasurable_matrix_entry_ch09 hinv a b).add
      (aemeasurable_matrix_entry_ch09 hinv b a)).const_mul _
  have h82 : Ch08.Assumption8_2 P What_s Vβ⁻¹ :=
    { aemeasurable_What := hWs_aem
      isHermitian_What := fun n ω => by
        rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
        ext a b; simp [What_s, add_comm]
      tendstoInMeasure_What := fun i j =>
        (Ch07.tendstoInMeasure_matrix_iff_entry.mp hWs_inm) i j
      posDef_W := hVβ_pd.inv }
  let r₀ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q) := fun b => r b - θ₀
  have h83 : Ch08.Assumption8_3 r₀ β :=
    { zero_at := sub_eq_zero.mpr hH0
      contDiffAt := hr_cd.sub (contDiffAt_const (c := θ₀))
      surjective_fderiv := by
        rw [fderiv_sub_const]
        exact (surjective_iff_injective_transpose_ch09 _).mpr hR_inj
      continuous_r := hr_cont.sub continuous_const }
  have hβ_min_s : ∀ n ω (b : EuclideanSpace ℝ (Fin k)), r₀ b = 0 →
      Ch08.mdCriterion n (What_s n ω) (Ch07.olsEstimator Y X n ω).ofLp (βtilde n ω).ofLp ≤
        Ch08.mdCriterion n (What_s n ω) (Ch07.olsEstimator Y X n ω).ofLp b.ofLp := by
    intro n ω b hb0
    have hcrit_eq : ∀ u : Fin k → ℝ,
        Ch08.mdCriterion n (What_s n ω) (Ch07.olsEstimator Y X n ω).ofLp u =
          Ch08.mdCriterion n (Vhat n ω)⁻¹ (Ch07.olsEstimator Y X n ω).ofLp u := by
      intro u
      dsimp [Ch08.mdCriterion, What_s]
      congr 1
      set v := (Ch07.olsEstimator Y X n ω).ofLp - u
      have htr : v ⬝ᵥ (((Vhat n ω)⁻¹)ᵀ *ᵥ v) = v ⬝ᵥ ((Vhat n ω)⁻¹ *ᵥ v) :=
        dotProduct_transpose_mulVec_self (Vhat n ω)⁻¹ v
      rw [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add, htr, smul_eq_mul]
      ring
    rw [hcrit_eq, hcrit_eq]
    exact hβ_min n ω b (sub_eq_zero.mp hb0)
  -- Consistency βtilde →p β from Theorem 8.10!
  have hβ_cons : TendstoInMeasure P βtilde atTop (fun _ => β) :=
    ((Ch08.theorem_8_10.{_, 0, 0} h2 h82 h83).1 hβ_aem
      (fun n ω => sub_eq_zero.mpr (hβ_feas n ω)) hβ_min_s).1
  -- Show u_n := √n(β̂ - βtilde) satisfies Rhat_nᵀ u_n - Rᵀ √n(β̂ - β) →p 0
  set H₀ : Matrix (Fin q) (Fin q) ℝ := Rᵀ * Vβ * R
  have hH₀_pd : H₀.PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hVβ_pd.conjTranspose_mul_mul_same hR_inj
  have hH₀_u : IsUnit H₀.det := (Matrix.isUnit_iff_isUnit_det H₀).mp hH₀_pd.isUnit
  set G₀ : Matrix (Fin k) (Fin q) ℝ := Vβ * R * H₀⁻¹
  let z_ols : ℕ → Ω → EuclideanSpace ℝ (Fin k) :=
    fun n ω => Real.sqrt (n : ℝ) • (Ch07.olsEstimator Y X n ω - β)
  let u_diff : ℕ → Ω → EuclideanSpace ℝ (Fin k) :=
    fun n ω => Real.sqrt (n : ℝ) • (Ch07.olsEstimator Y X n ω - βtilde n ω)
  let u_lin : ℕ → Ω → EuclideanSpace ℝ (Fin k) :=
    fun n ω => WithLp.toLp 2 ((G₀ * Rᵀ) *ᵥ (z_ols n ω).ofLp)
  -- Show u_diff - u_lin →p 0 via KKT
  obtain ⟨lam0, hlam_pos, hW_lb⟩ := exists_posDef_lower_eigenbound_ch09 hVβ_pd.inv
  have hcont_fderiv : ContinuousAt (fderiv ℝ r₀) β :=
    h83.contDiffAt.continuousAt_fderiv (by norm_num)
  have hev_cd : ∀ᶠ x in 𝓝 β, ContDiffAt ℝ 1 r₀ x := h83.contDiffAt.eventually (by simp)
  have hR₀_eq : Ch07.gradTransposed r₀ β = R := by
    simp [Ch07.gradTransposed, r₀, R, fderiv_sub_const]
  have hRR_pos : 0 < ((Ch07.gradTransposed r₀ β)ᵀ * Ch07.gradTransposed r₀ β).det := by
    rw [hR₀_eq]
    have hp := Matrix.PosDef.one.conjTranspose_mul_mul_same hR_inj
    simpa [conjTranspose_eq_transpose_of_trivial] using hp.det_pos
  have hR_cont_at : ContinuousAt (fun x => Ch07.gradTransposed r₀ x) β := by
    refine continuousAt_pi.mpr fun a => continuousAt_pi.mpr fun j => ?_
    exact (continuous_clmToMatrix_apply j a).continuousAt.comp hcont_fderiv
  have hRR_cont : ContinuousAt
      (fun x => ((Ch07.gradTransposed r₀ x)ᵀ * Ch07.gradTransposed r₀ x).det) β := by
    have hRT_cont : ContinuousAt (fun x => (Ch07.gradTransposed r₀ x)ᵀ) β := by
      refine continuousAt_pi.mpr fun j => continuousAt_pi.mpr fun a => ?_
      exact (continuous_clmToMatrix_apply j a).continuousAt.comp hcont_fderiv
    exact continuous_id.matrix_det.continuousAt.comp
      (continuousAt_matrix_mul_ch09 hRT_cont hR_cont_at)
  have hev_licq : ∀ᶠ x in 𝓝 β, Function.Surjective (fderiv ℝ r₀ x) := by
    refine (hRR_cont.eventually (lt_mem_nhds hRR_pos)).mono fun x hx => ?_
    rw [surjective_iff_injective_transpose_ch09]
    intro u v huv
    have h0 : Ch07.gradTransposed r₀ x *ᵥ (u - v) = 0 := by
      dsimp [Ch07.gradTransposed]; rw [Matrix.mulVec_sub, huv, sub_self]
    have hprod0 : ((Ch07.gradTransposed r₀ x)ᵀ * Ch07.gradTransposed r₀ x) *ᵥ (u - v) = 0 := by
      rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
    have hdu : IsUnit ((Ch07.gradTransposed r₀ x)ᵀ * Ch07.gradTransposed r₀ x).det := Ne.isUnit hx.ne'
    have huv0 : u - v = 0 := by
      calc u - v = (((Ch07.gradTransposed r₀ x)ᵀ * Ch07.gradTransposed r₀ x)⁻¹ *
              ((Ch07.gradTransposed r₀ x)ᵀ * Ch07.gradTransposed r₀ x)) *ᵥ (u - v) := by
              rw [Matrix.nonsing_inv_mul _ hdu, Matrix.one_mulVec]
        _ = ((Ch07.gradTransposed r₀ x)ᵀ * Ch07.gradTransposed r₀ x)⁻¹ *ᵥ
              (((Ch07.gradTransposed r₀ x)ᵀ * Ch07.gradTransposed r₀ x) *ᵥ (u - v)) :=
              (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hprod0, Matrix.mulVec_zero]
    exact sub_eq_zero.mp huv0
  obtain ⟨δ₁, hδ₁_pos, hδ₁_ball⟩ := Metric.mem_nhds_iff.mp (hev_cd.and hev_licq)
  -- Rtilde_n := gradTransposed r₀ (βtilde n ω) →p R
  let Rtilde : ℕ → Ω → Matrix (Fin k) (Fin q) ℝ := fun n ω => Ch07.gradTransposed r₀ (βtilde n ω)
  have hRtilde_inm : TendstoInMeasure P Rtilde atTop (fun _ => R) := by
    rw [← hR₀_eq, Ch07.tendstoInMeasure_matrix_iff_entry]
    intro a j
    have hcont_aj : ContinuousAt (fun b => clmToMatrix (fderiv ℝ r₀ b) j a) β :=
      (continuous_clmToMatrix_apply j a).continuousAt.comp hcont_fderiv
    exact tendstoInMeasure_comp_continuousAt_const
      (h := fun b => clmToMatrix (fderiv ℝ r₀ b) j a) hcont_aj hβ_cons
  let H_tilde : ℕ → Ω → Matrix (Fin q) (Fin q) ℝ := fun n ω => Rᵀ * (What_s n ω)⁻¹ * Rtilde n ω
  have hWs_inv_inm : TendstoInMeasure P (fun n ω => (What_s n ω)⁻¹) atTop (fun _ => Vβ) := by
    rw [← matrix_inv_inv_of_posDef hVβ_pd]
    exact tendstoInMeasure_comp_continuousAt_const
      (Ch07.continuousAt_inv_of_posDef hVβ_pd.inv) hWs_inm
  have hHt_inm : TendstoInMeasure P H_tilde atTop (fun _ => H₀) := by
    let hMap : Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin q) ℝ → Matrix (Fin q) (Fin q) ℝ :=
      fun p => Rᵀ * p.1 * p.2
    have hh_cont : ContinuousAt hMap (Vβ, R) :=
      continuousAt_matrix_mul_ch09
        (continuousAt_matrix_mul_ch09 continuousAt_const continuous_fst.continuousAt)
        continuous_snd.continuousAt
    exact (tendstoInMeasure_comp_continuousAt_const hh_cont
      (tendstoInMeasure_prodMk_const hWs_inv_inm hRtilde_inm)).congr
      (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
  let G_tilde : ℕ → Ω → Matrix (Fin k) (Fin q) ℝ :=
    fun n ω => (What_s n ω)⁻¹ * Rtilde n ω * (H_tilde n ω)⁻¹
  have hGt_inm : TendstoInMeasure P G_tilde atTop (fun _ => G₀) := by
    have hHt_inv_inm : TendstoInMeasure P (fun n ω => (H_tilde n ω)⁻¹) atTop (fun _ => H₀⁻¹) :=
      tendstoInMeasure_comp_continuousAt_const (Ch07.continuousAt_inv_of_posDef hH₀_pd) hHt_inm
    let gMap : (Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin q) ℝ) × Matrix (Fin q) (Fin q) ℝ →
        Matrix (Fin k) (Fin q) ℝ := fun p => p.1.1 * p.1.2 * p.2
    have hg_cont : ContinuousAt gMap ((Vβ, R), H₀⁻¹) :=
      continuousAt_matrix_mul_ch09
        (continuousAt_matrix_mul_ch09 (continuous_fst.comp continuous_fst).continuousAt
          (continuous_snd.comp continuous_fst).continuousAt)
        continuous_snd.continuousAt
    exact (tendstoInMeasure_comp_continuousAt_const hg_cont
      (tendstoInMeasure_prodMk_const (tendstoInMeasure_prodMk_const hWs_inv_inm hRtilde_inm)
        hHt_inv_inm)).congr
      (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
  -- Dr (√n (βtilde - β)) →p 0 using Theorem 8.10's CLT tightness of √n (βtilde - β)
  let P_emd : Measure (EuclideanSpace ℝ (Fin k)) :=
    multivariateGaussian 0 (Ch08.mdAsympVar Vβ Vβ⁻¹ R)
  have hemd_id : HasLaw (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) P_emd P_emd :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hβ_clt := ((Ch08.theorem_8_10.{_, 0, 0} h2 h82 h83).1 hβ_aem
    (fun n ω => sub_eq_zero.mpr (hβ_feas n ω)) hβ_min_s).2 (by rw [hR₀_eq]; exact hemd_id)
  have hβ_tight : BoundedInProbability (fun _ : ℕ => P)
      (fun n ω => Real.sqrt (n : ℝ) • (βtilde n ω - β)) atTop 1 :=
    Hansen_PSE.Ch08.result_8_14_distributional_convergence_implies hβ_clt
  have hDr_tilde_inm : TendstoInMeasure P
      (fun (n : ℕ) ω => WithLp.toLp 2 (Rᵀ *ᵥ (Real.sqrt (n : ℝ) • (βtilde n ω - β)).ofLp))
      atTop (fun _ => 0) := by
    have hfderiv : HasFDerivAt r₀ (fderiv ℝ r₀ β) β :=
      (h83.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    refine ENNReal.tendsto_atTop_zero.mpr fun η hη => ?_
    rcases eq_or_ne η ⊤ with rfl | hη_top
    · exact ⟨0, fun _ _ => le_top⟩
    have hη_pos : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hη_top
    have hη2_pos : 0 < η.toReal / 2 := half_pos hη_pos
    have hη4_pos : 0 < η.toReal / 4 := by positivity
    obtain ⟨M₁, _, hls⟩ := hβ_tight (η.toReal / 4) hη4_pos
    simp only [Pi.one_apply, abs_one, mul_one] at hls
    have hlt_42 : ENNReal.ofReal (η.toReal / 4) < ENNReal.ofReal (η.toReal / 2) :=
      (ENNReal.ofReal_lt_ofReal_iff hη2_pos).mpr (by linarith)
    have ht_ev : ∀ᶠ n : ℕ in atTop,
        P {ω | M₁ < ‖Real.sqrt (n : ℝ) • (βtilde n ω - β)‖} ≤ ENNReal.ofReal (η.toReal / 2) :=
      (eventually_lt_of_limsup_lt (hls.trans_lt hlt_42)).mono fun _ hn => hn.le
    set M₂ : ℝ := max M₁ 0 + 1
    have hM₂_pos : 0 < M₂ := by dsimp [M₂]; positivity
    obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.mem_nhds_iff.mp
      (hfderiv.isLittleO.bound (div_pos hε hM₂_pos))
    have hc_ev := ((tendstoInMeasure_iff_norm.mp hβ_cons) δ₀ hδ₀_pos).eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη2_pos))
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (ht_ev.and hc_ev)
    refine ⟨N₁, fun n hn => ?_⟩
    obtain ⟨ht_n, hc_n⟩ := hN₁ n hn
    have hsub : {ω | ε ≤ ‖WithLp.toLp 2 (Rᵀ *ᵥ (Real.sqrt (n : ℝ) • (βtilde n ω - β)).ofLp) - 0‖} ⊆
        {ω | M₁ < ‖Real.sqrt (n : ℝ) • (βtilde n ω - β)‖} ∪
          {ω | δ₀ ≤ ‖βtilde n ω - β‖} := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred, not_or, not_lt, not_le] at hnot
      obtain ⟨ht_ω, hd_ω⟩ := hnot
      have hmem : βtilde n ω ∈ Metric.ball β δ₀ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hd_ω
      have hrem_le := hδ₀_sub hmem
      have hDr_eq : WithLp.toLp 2 (Rᵀ *ᵥ (Real.sqrt (n : ℝ) • (βtilde n ω - β)).ofLp) =
          Real.sqrt (n : ℝ) • fderiv ℝ r₀ β (βtilde n ω - β) := by
        rw [← map_smul]
        ext j
        have hRT : Rᵀ = clmToMatrix (fderiv ℝ r₀ β) := by rw [← hR₀_eq]; rfl
        rw [hRT]
        conv_rhs => rw [← matrixToEuclideanCLMRect_clmToMatrix (fderiv ℝ r₀ β)]
        rw [ProbabilityTheory.ofLp_matrixToEuclideanCLMRect]
      have hDr_neg : fderiv ℝ r₀ β (βtilde n ω - β) =
          -(r₀ (βtilde n ω) - r₀ β - fderiv ℝ r₀ β (βtilde n ω - β)) := by
        have hr0_feas : r₀ (βtilde n ω) = 0 := sub_eq_zero.mpr (hβ_feas n ω)
        rw [hr0_feas, h83.zero_at, sub_self, zero_sub, neg_neg]
      have hsn_nn : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
      have hlt_ε : ‖WithLp.toLp 2 (Rᵀ *ᵥ (Real.sqrt (n : ℝ) • (βtilde n ω - β)).ofLp)‖ < ε := by
        rw [hDr_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hsn_nn, hDr_neg, norm_neg]
        calc Real.sqrt (n : ℝ) * ‖r₀ (βtilde n ω) - r₀ β - fderiv ℝ r₀ β (βtilde n ω - β)‖
            ≤ Real.sqrt (n : ℝ) * ((ε / M₂) * ‖βtilde n ω - β‖) :=
              mul_le_mul_of_nonneg_left hrem_le hsn_nn
          _ = (ε / M₂) * ‖Real.sqrt (n : ℝ) • (βtilde n ω - β)‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hsn_nn]; ring
          _ ≤ (ε / M₂) * max M₁ 0 :=
              mul_le_mul_of_nonneg_left (ht_ω.trans (le_max_left _ _)) (div_pos hε hM₂_pos).le
          _ < ε := by
              rw [div_mul_eq_mul_div, div_lt_iff₀ hM₂_pos]
              dsimp [M₂]; linarith
      simp only [Set.mem_ofPred, sub_zero] at hω
      linarith
    calc P {ω | ε ≤ ‖WithLp.toLp 2 (Rᵀ *ᵥ (Real.sqrt (n : ℝ) • (βtilde n ω - β)).ofLp) - 0‖}
        ≤ P {ω | M₁ < ‖Real.sqrt (n : ℝ) • (βtilde n ω - β)‖} +
            P {ω | δ₀ ≤ ‖βtilde n ω - β‖} :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal (η.toReal / 2) + ENNReal.ofReal (η.toReal / 2) := add_le_add ht_n hc_n.le
      _ = ENNReal.ofReal η.toReal := by rw [← ENNReal.ofReal_add hη2_pos.le hη2_pos.le, add_halves]
      _ ≤ η := ENNReal.ofReal_toReal_le
  -- Show u_diff - G_tilde *ᵥ (Rᵀ *ᵥ z_ols) →p 0 via lagrange_kkt_diff_ch09
  let u_kkt_approx : ℕ → Ω → EuclideanSpace ℝ (Fin k) :=
    fun n ω => WithLp.toLp 2 ((G_tilde n ω * Rᵀ) *ᵥ (z_ols n ω).ofLp)
  let u_kkt_rem : ℕ → Ω → EuclideanSpace ℝ (Fin k) :=
    fun n ω => WithLp.toLp 2
      (G_tilde n ω *ᵥ (Rᵀ *ᵥ (Real.sqrt (n : ℝ) • (βtilde n ω - β)).ofLp))
  have hukkt_rem_inm : TendstoInMeasure P u_kkt_rem atTop (fun _ => 0) := by
    let act : Matrix (Fin k) (Fin q) ℝ × EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin k) :=
      fun p => WithLp.toLp 2 (p.1 *ᵥ p.2.ofLp)
    have hact_cont : Continuous act := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => ?_)
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum Finset.univ fun j _ =>
        ((continuous_apply j).comp ((continuous_apply a).comp continuous_fst)).mul
          ((PiLp.continuous_apply 2 _ j).comp continuous_snd)
    have hm := tendstoInMeasure_comp_continuousAt_const (h := act) hact_cont.continuousAt
      (tendstoInMeasure_prodMk_const hGt_inm hDr_tilde_inm)
    exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl)
      (Eventually.of_forall fun _ => by ext a; simp [act])
  have hHt_det_inm : TendstoInMeasure P (fun n ω => (H_tilde n ω).det) atTop (fun _ => H₀.det) :=
    tendstoInMeasure_comp_continuousAt_const (h := Matrix.det)
      continuous_id.matrix_det.continuousAt hHt_inm
  have hukkt_zero_inm : TendstoInMeasure P
      (fun n ω => (u_diff n ω - u_kkt_approx n ω) + u_kkt_rem n ω) atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hb1 := (tendstoInMeasure_iff_norm.mp hWs_inm) (lam0 / 2) (half_pos hlam_pos)
    have hb2 := (tendstoInMeasure_iff_norm.mp hβ_cons) δ₁ hδ₁_pos
    have hb3 := (tendstoInMeasure_iff_norm.mp hHt_det_inm) (H₀.det / 2) (half_pos hH₀_pd.det_pos)
    have hbsum : Tendsto
        (fun n => (P {ω | lam0 / 2 ≤ ‖What_s n ω - Vβ⁻¹‖} + P {ω | δ₁ ≤ ‖βtilde n ω - β‖}) +
          P {ω | H₀.det / 2 ≤ ‖(H_tilde n ω).det - H₀.det‖}) atTop (𝓝 0) := by
      simpa using (hb1.add hb2).add hb3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbsum
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    refine (measure_mono fun ω hω => ?_).trans
      ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred, not_or, not_le] at hnot
    obtain ⟨⟨hW_ω, hδ_ω⟩, hH_ω⟩ := hnot
    have hW_pd_ω : (What_s n ω).PosDef :=
      (posDef_and_sandwich_of_close_ch09 (h82.isHermitian_What n ω) hlam_pos hW_lb hW_ω.le).1
    obtain ⟨hcd_ω, hsurj_ω⟩ := hδ₁_ball (by simpa [Metric.mem_ball, dist_eq_norm] using hδ_ω)
    have hH_pos_ω : 0 < (H_tilde n ω).det := by
      rw [Real.norm_eq_abs] at hH_ω
      linarith [(abs_lt.mp hH_ω).1, hH₀_pd.det_pos]
    have hH_unit_ω : IsUnit (H_tilde n ω) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hH_pos_ω.ne')
    have hkkt := lagrange_kkt_diff_ch09 (β := β) (R := R) hn1 hW_pd_ω
      (sub_eq_zero.mpr (hβ_feas n ω)) (hβ_min_s n ω)
      (hcd_ω.hasStrictFDerivAt one_ne_zero) hsurj_ω hH_unit_ω
    have hz0 : (u_diff n ω - u_kkt_approx n ω) + u_kkt_rem n ω = 0 := by
      ext a
      have ha : (Ch07.olsEstimator Y X n ω).ofLp a - (βtilde n ω).ofLp a =
          (((What_s n ω)⁻¹ * Ch07.gradTransposed r₀ (βtilde n ω) *
            (Rᵀ * (What_s n ω)⁻¹ * Ch07.gradTransposed r₀ (βtilde n ω))⁻¹) *ᵥ
            (Rᵀ *ᵥ (Ch07.olsEstimator Y X n ω - β).ofLp - Rᵀ *ᵥ (βtilde n ω - β).ofLp)) a :=
        congrFun hkkt a
      simp only [u_diff, u_kkt_approx, u_kkt_rem, G_tilde, H_tilde, Rtilde, z_ols,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
      have hsm1 : Rᵀ *ᵥ (Real.sqrt (n : ℝ) • (Ch07.olsEstimator Y X n ω - β)).ofLp =
          Real.sqrt (n : ℝ) • (Rᵀ *ᵥ (Ch07.olsEstimator Y X n ω - β).ofLp) := by
        rw [← Matrix.mulVec_smul]; rfl
      have hsm2 : Rᵀ *ᵥ (Real.sqrt (n : ℝ) • (βtilde n ω - β)).ofLp =
          Real.sqrt (n : ℝ) • (Rᵀ *ᵥ (βtilde n ω - β).ofLp) := by
        rw [← Matrix.mulVec_smul]; rfl
      rw [← Matrix.mulVec_mulVec, hsm1, hsm2, Matrix.mulVec_smul, Matrix.mulVec_smul,
        Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ha,
        Matrix.mulVec_sub, Pi.sub_apply]
      ring
    simp [hz0, hε.not_ge] at hω
  have hu_diff_approx_inm : TendstoInMeasure P
      (fun n ω => u_diff n ω - u_kkt_approx n ω) atTop (fun _ => 0) := by
    have hsub := tendstoInMeasure_comp_continuousAt_const
      (h := fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) => p.1 - p.2)
      (continuous_fst.sub continuous_snd).continuousAt
      (tendstoInMeasure_prodMk_const hukkt_zero_inm hukkt_rem_inm)
    exact hsub.congr (fun _ => Eventually.of_forall fun _ => by simp)
      (Eventually.of_forall fun _ => by simp)
  -- Rhat_nᵀ u_diff_n = Rᵀ z_ols_n + o_p(1) →d N(0, H₀)
  let P_β : Measure (EuclideanSpace ℝ (Fin k)) := multivariateGaussian 0 Vβ
  have hols_clt := Ch07.theorem_7_3 h2
    (⟨aemeasurable_id, Measure.map_id⟩ : HasLaw id P_β P_β)
  -- Since (G_tilde n ω - G₀) * Rᵀ →p 0 and z_ols is O_p(1), u_kkt_approx - u_lin →p 0
  have hGt_diff_inm : TendstoInMeasure P (fun n ω => (G_tilde n ω - G₀) * Rᵀ) atTop
      (fun _ => 0) := by
    let mFn : Matrix (Fin k) (Fin q) ℝ → Matrix (Fin k) (Fin k) ℝ := fun G => (G - G₀) * Rᵀ
    have hm_cont : Continuous mFn := (continuous_id.sub continuous_const).matrix_mul continuous_const
    have hm := tendstoInMeasure_comp_continuousAt_const hm_cont.continuousAt hGt_inm
    exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl)
      (Eventually.of_forall fun _ => by simp [mFn])
  have hols_tight : BoundedInProbability (fun _ : ℕ => P) z_ols atTop 1 :=
    Hansen_PSE.Ch08.result_8_14_distributional_convergence_implies hols_clt
  have happrox_lin_inm : TendstoInMeasure P
      (fun n ω => u_kkt_approx n ω - u_lin n ω) atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    refine ENNReal.tendsto_atTop_zero.mpr fun η hη => ?_
    rcases eq_or_ne η ⊤ with rfl | hη_top
    · exact ⟨0, fun _ _ => le_top⟩
    have hη_pos : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hη_top
    have hη2_pos : 0 < η.toReal / 2 := half_pos hη_pos
    have hη4_pos : 0 < η.toReal / 4 := by positivity
    obtain ⟨M₁, _, hls⟩ := hols_tight (η.toReal / 4) hη4_pos
    simp only [Pi.one_apply, abs_one, mul_one] at hls
    have hlt_42 : ENNReal.ofReal (η.toReal / 4) < ENNReal.ofReal (η.toReal / 2) :=
      (ENNReal.ofReal_lt_ofReal_iff hη2_pos).mpr (by linarith)
    have ht_ev : ∀ᶠ n : ℕ in atTop, P {ω | M₁ < ‖z_ols n ω‖} ≤ ENNReal.ofReal (η.toReal / 2) :=
      (eventually_lt_of_limsup_lt (hls.trans_lt hlt_42)).mono fun _ hn => hn.le
    set M₂ : ℝ := max M₁ 0 + 1
    have hM₂_pos : 0 < M₂ := by dsimp [M₂]; positivity
    have hg_ev := ((tendstoInMeasure_iff_norm.mp hGt_diff_inm)
      (ε / M₂) (div_pos hε hM₂_pos)).eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη2_pos))
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (ht_ev.and hg_ev)
    refine ⟨N₁, fun n hn => ?_⟩
    obtain ⟨ht_n, hg_n⟩ := hN₁ n hn
    have hsub : {ω | ε ≤ ‖(u_kkt_approx n ω - u_lin n ω) - 0‖} ⊆
        {ω | M₁ < ‖z_ols n ω‖} ∪ {ω | ε / M₂ ≤ ‖(G_tilde n ω - G₀) * Rᵀ - 0‖} := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred, not_or, not_lt, not_le, sub_zero] at hnot hω
      obtain ⟨hz_ω, hg_ω⟩ := hnot
      have heq_sub : u_kkt_approx n ω - u_lin n ω =
          WithLp.toLp 2 (((G_tilde n ω - G₀) * Rᵀ) *ᵥ (z_ols n ω).ofLp) := by
        ext a; simp [u_kkt_approx, u_lin, Matrix.sub_mul, Matrix.sub_mulVec]
      have hlt : ‖u_kkt_approx n ω - u_lin n ω‖ < ε := by
        rw [heq_sub]
        calc ‖WithLp.toLp 2 (((G_tilde n ω - G₀) * Rᵀ) *ᵥ (z_ols n ω).ofLp)‖
            ≤ ‖(G_tilde n ω - G₀) * Rᵀ‖ * ‖z_ols n ω‖ :=
              mulVec_norm_le_frobenius _ _
          _ ≤ (ε / M₂) * max M₁ 0 :=
              mul_le_mul hg_ω.le (hz_ω.trans (le_max_left _ _)) (norm_nonneg _)
                (div_pos hε hM₂_pos).le
          _ < ε := by rw [div_mul_eq_mul_div, div_lt_iff₀ hM₂_pos]; dsimp [M₂]; linarith
      linarith
    calc P {ω | ε ≤ ‖(u_kkt_approx n ω - u_lin n ω) - 0‖}
        ≤ P {ω | M₁ < ‖z_ols n ω‖} + P {ω | ε / M₂ ≤ ‖(G_tilde n ω - G₀) * Rᵀ - 0‖} :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal (η.toReal / 2) + ENNReal.ofReal (η.toReal / 2) := add_le_add ht_n hg_n.le
      _ = ENNReal.ofReal η.toReal := by rw [← ENNReal.ofReal_add hη2_pos.le hη2_pos.le, add_halves]
      _ ≤ η := ENNReal.ofReal_toReal_le
  have hu_diff_lin_inm : TendstoInMeasure P
      (fun n ω => u_diff n ω - u_lin n ω) atTop (fun _ => 0) := by
    have hadd := tendstoInMeasure_comp_continuousAt_const
      (h := fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) => p.1 + p.2)
      (continuous_fst.add continuous_snd).continuousAt
      (tendstoInMeasure_prodMk_const hu_diff_approx_inm happrox_lin_inm)
    exact hadd.congr (fun _ => Eventually.of_forall fun _ => by simp)
      (Eventually.of_forall fun _ => by simp)
  -- Now S_n := Rhat_nᵀ *ᵥ u_diff_n →d N(0, H₀)
  let S_n : ℕ → Ω → EuclideanSpace ℝ (Fin q) :=
    fun n ω => WithLp.toLp 2 ((Rhat n ω)ᵀ *ᵥ (u_diff n ω).ofLp)
  let L_R : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin q) :=
    ProbabilityTheory.matrixToEuclideanCLMRect Rᵀ
  have hS0_clt : TendstoInDistribution (fun n ω => L_R (z_ols n ω)) atTop L_R (fun _ => P) P_β :=
    hols_clt.continuous_comp L_R.continuous
  -- Show S_n - L_R (z_ols n) →p 0 using Rᵀ * G₀ * Rᵀ = Rᵀ!
  have hRT_G0 : Rᵀ * (G₀ * Rᵀ) = Rᵀ := by
    dsimp [G₀]
    calc Rᵀ * (Vβ * R * H₀⁻¹ * Rᵀ)
        = ((Rᵀ * Vβ * R) * H₀⁻¹) * Rᵀ := by simp only [Matrix.mul_assoc]
      _ = (1 : Matrix (Fin q) (Fin q) ℝ) * Rᵀ := by
          rw [show Rᵀ * Vβ * R = H₀ from rfl, Matrix.mul_nonsing_inv H₀ hH₀_u]
      _ = Rᵀ := Matrix.one_mul _
  have hS_rem_inm : TendstoInMeasure P
      (fun n ω => S_n n ω - L_R (z_ols n ω)) atTop (fun _ => 0) := by
    -- Split S_n - L_R z_ols = Rhat_nᵀ (u_diff - u_lin) + (Rhat_nᵀ - Rᵀ) u_lin
    let term1 : ℕ → Ω → EuclideanSpace ℝ (Fin q) :=
      fun n ω => WithLp.toLp 2 ((Rhat n ω)ᵀ *ᵥ (u_diff n ω - u_lin n ω).ofLp)
    let term2 : ℕ → Ω → EuclideanSpace ℝ (Fin q) :=
      fun n ω => WithLp.toLp 2 ((((Rhat n ω)ᵀ - Rᵀ) * (G₀ * Rᵀ)) *ᵥ (z_ols n ω).ofLp)
    have ht1_inm : TendstoInMeasure P term1 atTop (fun _ => 0) := by
      let PAct := Matrix (Fin k) (Fin q) ℝ × EuclideanSpace ℝ (Fin k)
      let act : PAct → EuclideanSpace ℝ (Fin q) :=
        fun p => WithLp.toLp 2 (p.1ᵀ *ᵥ p.2.ofLp)
      have hact_cont : Continuous act := by
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        refine continuous_finsetSum Finset.univ fun a _ => ?_
        have h1 : Continuous (fun p : PAct => p.1 a j) :=
          (continuous_apply j).comp ((continuous_apply a).comp continuous_fst)
        have h2 : Continuous (fun p : PAct => p.2 a) :=
          (PiLp.continuous_apply 2 _ a).comp continuous_snd
        exact h1.mul h2
      have hm := tendstoInMeasure_comp_continuousAt_const (h := act) hact_cont.continuousAt
        (tendstoInMeasure_prodMk_const hRhat_inm hu_diff_lin_inm)
      exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl)
        (Eventually.of_forall fun _ => by ext j; simp [act])
    have hRdiff_mat : TendstoInMeasure P
        (fun n ω => ((Rhat n ω)ᵀ - Rᵀ) * (G₀ * Rᵀ)) atTop (fun _ => 0) := by
      let mFn : Matrix (Fin k) (Fin q) ℝ → Matrix (Fin q) (Fin k) ℝ :=
        fun M => (Mᵀ - Rᵀ) * (G₀ * Rᵀ)
      have hm_cont : Continuous mFn :=
        (continuous_id.matrix_transpose.sub continuous_const).matrix_mul continuous_const
      have hm := tendstoInMeasure_comp_continuousAt_const (h := mFn) hm_cont.continuousAt hRhat_inm
      exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl)
        (Eventually.of_forall fun _ => by simp [mFn])
    have ht2_inm : TendstoInMeasure P term2 atTop (fun _ => 0) := by
      rw [tendstoInMeasure_iff_norm]
      intro ε hε
      refine ENNReal.tendsto_atTop_zero.mpr fun η hη => ?_
      rcases eq_or_ne η ⊤ with rfl | hη_top
      · exact ⟨0, fun _ _ => le_top⟩
      have hη_pos : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hη_top
      have hη2_pos : 0 < η.toReal / 2 := half_pos hη_pos
      have hη4_pos : 0 < η.toReal / 4 := by positivity
      obtain ⟨M₁, _, hls⟩ := hols_tight (η.toReal / 4) hη4_pos
      simp only [Pi.one_apply, abs_one, mul_one] at hls
      have hlt_42 : ENNReal.ofReal (η.toReal / 4) < ENNReal.ofReal (η.toReal / 2) :=
        (ENNReal.ofReal_lt_ofReal_iff hη2_pos).mpr (by linarith)
      have ht_ev : ∀ᶠ n : ℕ in atTop, P {ω | M₁ < ‖z_ols n ω‖} ≤ ENNReal.ofReal (η.toReal / 2) :=
        (eventually_lt_of_limsup_lt (hls.trans_lt hlt_42)).mono fun _ hn => hn.le
      set M₂ : ℝ := max M₁ 0 + 1
      have hM₂_pos : 0 < M₂ := by dsimp [M₂]; positivity
      have hg_ev := ((tendstoInMeasure_iff_norm.mp hRdiff_mat)
        (ε / M₂) (div_pos hε hM₂_pos)).eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη2_pos))
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (ht_ev.and hg_ev)
      refine ⟨N₁, fun n hn => ?_⟩
      obtain ⟨ht_n, hg_n⟩ := hN₁ n hn
      have hsub : {ω | ε ≤ ‖term2 n ω - 0‖} ⊆
          {ω | M₁ < ‖z_ols n ω‖} ∪ {ω | ε / M₂ ≤ ‖((Rhat n ω)ᵀ - Rᵀ) * (G₀ * Rᵀ) - 0‖} := by
        intro ω hω
        by_contra hnot
        simp only [Set.mem_union, Set.mem_ofPred, not_or, not_lt, not_le, sub_zero] at hnot hω
        obtain ⟨hz_ω, hg_ω⟩ := hnot
        have hlt : ‖term2 n ω‖ < ε := by
          calc ‖term2 n ω‖
              ≤ ‖((Rhat n ω)ᵀ - Rᵀ) * (G₀ * Rᵀ)‖ * ‖z_ols n ω‖ :=
                mulVec_norm_le_frobenius _ _
            _ ≤ (ε / M₂) * max M₁ 0 :=
                mul_le_mul hg_ω.le (hz_ω.trans (le_max_left _ _)) (norm_nonneg _)
                  (div_pos hε hM₂_pos).le
            _ < ε := by rw [div_mul_eq_mul_div, div_lt_iff₀ hM₂_pos]; dsimp [M₂]; linarith
        linarith
      calc P {ω | ε ≤ ‖term2 n ω - 0‖}
          ≤ P {ω | M₁ < ‖z_ols n ω‖} + P {ω | ε / M₂ ≤ ‖((Rhat n ω)ᵀ - Rᵀ) * (G₀ * Rᵀ) - 0‖} :=
            (measure_mono hsub).trans (measure_union_le _ _)
        _ ≤ ENNReal.ofReal (η.toReal / 2) + ENNReal.ofReal (η.toReal / 2) := add_le_add ht_n hg_n.le
        _ = ENNReal.ofReal η.toReal := by rw [← ENNReal.ofReal_add hη2_pos.le hη2_pos.le, add_halves]
        _ ≤ η := ENNReal.ofReal_toReal_le
    have hadd := tendstoInMeasure_comp_continuousAt_const
      (h := fun p : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q) => p.1 + p.2)
      (continuous_fst.add continuous_snd).continuousAt
      (tendstoInMeasure_prodMk_const ht1_inm ht2_inm)
    refine hadd.congr (fun n => Eventually.of_forall fun ω => ?_)
      (Eventually.of_forall fun _ => by simp)
    ext j
    have h1 : ((Rhat n ω)ᵀ *ᵥ (u_diff n ω).ofLp) j =
        ((Rhat n ω)ᵀ *ᵥ (u_diff n ω - u_lin n ω).ofLp) j +
          ((((Rhat n ω)ᵀ - Rᵀ) * (G₀ * Rᵀ)) *ᵥ (z_ols n ω).ofLp) j +
          (Rᵀ *ᵥ (z_ols n ω).ofLp) j := by
      have hu : (u_diff n ω).ofLp = (u_diff n ω - u_lin n ω).ofLp + (u_lin n ω).ofLp := by
        ext a; simp
      rw [hu, Matrix.mulVec_add, Pi.add_apply]
      have h2 : (Rhat n ω)ᵀ *ᵥ (u_lin n ω).ofLp =
          (((Rhat n ω)ᵀ - Rᵀ) * (G₀ * Rᵀ)) *ᵥ (z_ols n ω).ofLp + Rᵀ *ᵥ (z_ols n ω).ofLp := by
        dsimp [u_lin]
        rw [Matrix.sub_mul, Matrix.sub_mulVec, hRT_G0, Matrix.mulVec_mulVec, sub_add_cancel]
      rw [congrFun h2 j, Pi.add_apply, add_assoc]
    simp only [S_n, L_R, term1, term2, PiLp.add_apply, PiLp.sub_apply,
      ProbabilityTheory.ofLp_matrixToEuclideanCLMRect]
    linarith
  have hS_aem : ∀ n, AEMeasurable (S_n n) P := by
    intro n
    have hu_aem : AEMeasurable (u_diff n) P :=
      ((aemeasurable_olsEstimator_ch09 h2 n).sub (hβ_aem n)).const_smul (Real.sqrt (n : ℝ))
    refine (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
      (AEMeasurable.of_eval fun j => ?_)
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.aemeasurable_fun_sum Finset.univ fun a _ =>
      (aemeasurable_matrix_entry_ch09 (hRhat_aem n) a j).mul
        ((PiLp.continuous_apply 2 _ a).measurable.comp_aemeasurable hu_aem)
  have hS_rem_aem : ∀ n, AEMeasurable (fun ω => S_n n ω - L_R (z_ols n ω)) P :=
    fun n => (hS_aem n).sub (hS0_clt.forall_aemeasurable n)
  have hSn_clt_raw := hS0_clt.add_of_tendstoInMeasure_const hS_rem_inm hS_rem_aem
  have hSn_clt : TendstoInDistribution S_n atTop (fun z => L_R z + 0) (fun _ => P) P_β :=
    hSn_clt_raw.congr (fun n => Eventually.of_forall fun ω => by simp)
      (Eventually.of_forall fun _ => rfl)
  -- Weight ((Rhat_n)ᵀ * Vhat_n * Rhat_n)⁻¹ →p H₀⁻¹
  let H_haus : ℕ → Ω → Matrix (Fin q) (Fin q) ℝ :=
    fun n ω => (Rhat n ω)ᵀ * Vhat n ω * Rhat n ω
  have hH_haus_inm : TendstoInMeasure P H_haus atTop (fun _ => H₀) := by
    let PCong := Matrix (Fin k) (Fin q) ℝ × Matrix (Fin k) (Fin k) ℝ
    let cMap : PCong → Matrix (Fin q) (Fin q) ℝ :=
      fun p => p.1ᵀ * p.2 * p.1
    have hc_cont : Continuous cMap := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      simp only [cMap, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      refine continuous_finsetSum Finset.univ fun a _ =>
        continuous_finsetSum Finset.univ fun b _ => ?_
      have h1 : Continuous (fun p : PCong => p.1 b i) :=
        (continuous_apply i).comp ((continuous_apply b).comp continuous_fst)
      have h2 : Continuous (fun p : PCong => p.2 b a) :=
        (continuous_apply a).comp ((continuous_apply b).comp continuous_snd)
      have h3 : Continuous (fun p : PCong => p.1 a j) :=
        (continuous_apply j).comp ((continuous_apply a).comp continuous_fst)
      exact (h1.mul h2).mul h3
    have hm := tendstoInMeasure_comp_continuousAt_const (h := cMap) hc_cont.continuousAt
      (tendstoInMeasure_prodMk_const hRhat_inm hV_inm)
    exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl)
      (Eventually.of_forall fun _ => rfl)
  have hH_haus_inv_inm : TendstoInMeasure P (fun n ω => (H_haus n ω)⁻¹) atTop (fun _ => H₀⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (Ch07.continuousAt_inv_of_posDef hH₀_pd) hH_haus_inm
  let matToVec : Matrix (Fin q) (Fin q) ℝ → EuclideanSpace ℝ (Fin q × Fin q) :=
    fun M => WithLp.toLp 2 fun p => M p.1 p.2
  let vecToMat : EuclideanSpace ℝ (Fin q × Fin q) → Matrix (Fin q) (Fin q) ℝ :=
    fun v => Matrix.of fun i j => v (i, j)
  have hB_inm : TendstoInMeasure P (fun n ω => matToVec (H_haus n ω)⁻¹) atTop
      (fun _ => matToVec H₀⁻¹) := by
    rw [tendstoInMeasure_euclideanSpace_iff_coord]
    intro p
    exact (Ch07.tendstoInMeasure_matrix_iff_entry.mp hH_haus_inv_inm) p.1 p.2
  have hB_aem : ∀ n, AEMeasurable (fun ω => matToVec (H_haus n ω)⁻¹) P := fun n => by
    have hH_aem : AEMeasurable (H_haus n) P := by
      refine AEMeasurable.of_eval fun i => AEMeasurable.of_eval fun j => ?_
      simp only [H_haus, Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.aemeasurable_fun_sum Finset.univ fun b _ =>
        (Finset.aemeasurable_fun_sum Finset.univ fun a _ =>
          (aemeasurable_matrix_entry_ch09 (hRhat_aem n) a i).mul
            (aemeasurable_matrix_entry_ch09 (hV_aem n) a b)).mul
          (aemeasurable_matrix_entry_ch09 (hRhat_aem n) b j)
    have hinv := aemeasurable_matrix_inv_ch09 hH_aem
    exact (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
      (AEMeasurable.of_eval fun p => aemeasurable_matrix_entry_ch09 hinv p.1 p.2)
  let qform : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q × Fin q) → ℝ :=
    fun p => p.1.ofLp ⬝ᵥ ((vecToMat p.2) *ᵥ p.1.ofLp)
  have hqf_cont : Continuous qform := by
    simp only [qform, vecToMat, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
    refine continuous_finsetSum Finset.univ fun i _ =>
      continuous_finsetSum Finset.univ fun j _ => ?_
    exact ((PiLp.continuous_apply 2 _ i).comp continuous_fst).mul
      (((PiLp.continuous_apply 2 _ (i, j)).comp continuous_snd).mul
        ((PiLp.continuous_apply 2 _ j).comp continuous_fst))
  have hqf_clt := hSn_clt.continuous_comp_prodMk_of_tendstoInMeasure_const hqf_cont hB_inm hB_aem
  -- Identify qform(S_n, matToVec H_haus⁻¹) = hausmanStat n Vhat Rhat β̂ βtilde
  have hH_eq : (fun n ω => qform (S_n n ω, matToVec (H_haus n ω)⁻¹)) =
      fun n ω => hausmanStat n (Vhat n ω) (Rhat n ω) (Ch07.olsEstimator Y X n ω) (βtilde n ω) := by
    ext n ω
    dsimp [qform, S_n, u_diff, H_haus, hausmanStat, matToVec, vecToMat]
    set d_vec := (Ch07.olsEstimator Y X n ω - βtilde n ω).ofLp
    set M_inv := ((Rhat n ω)ᵀ * Vhat n ω * Rhat n ω)⁻¹
    have h1 : (Rhat n ω)ᵀ *ᵥ (Real.sqrt (n : ℝ) • d_vec) =
        Real.sqrt (n : ℝ) • ((Rhat n ω)ᵀ *ᵥ d_vec) := Matrix.mulVec_smul _ _ _
    change ((Rhat n ω)ᵀ *ᵥ (Real.sqrt (n : ℝ) • d_vec)) ⬝ᵥ
        (M_inv *ᵥ ((Rhat n ω)ᵀ *ᵥ (Real.sqrt (n : ℝ) • d_vec))) =
      (n : ℝ) * (d_vec ⬝ᵥ ((Rhat n ω * M_inv * (Rhat n ω)ᵀ) *ᵥ d_vec))
    rw [h1, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)]
    congr 1
    rw [dotProduct_mulVec_left (Rhat n ω)ᵀ, Matrix.transpose_transpose,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [hH_eq] at hqf_clt
  have hlim_law : P_β.map (fun z => qform (L_R z + 0, matToVec H₀⁻¹)) = P'.map Q_lim := by
    have hfn : (fun z : EuclideanSpace ℝ (Fin k) => qform (L_R z + 0, matToVec H₀⁻¹)) =
        (fun y : EuclideanSpace ℝ (Fin q) => ⟪y, Matrix.toEuclideanCLM (𝕜 := ℝ) H₀⁻¹ y⟫) ∘ L_R := by
      ext z
      dsimp only [Function.comp_apply, qform, matToVec, vecToMat]
      rw [add_zero, Matrix.inner_toEuclideanCLM]
      rfl
    have hmap_LR : P_β.map L_R = multivariateGaussian 0 H₀ := by
      dsimp [P_β]
      rw [multivariateGaussian_map_clm L_R 0 hVβ_pd.posSemidef, map_zero,
        clmToMatrix_matrixToEuclideanCLMRect, Matrix.transpose_transpose]
    rw [hfn, ← Measure.map_map (by fun_prop) L_R.continuous.measurable, hmap_LR,
      StatLean.HypothesisTesting.multivariateGaussian_map_inner_inv_eq_chiSquared hq hH₀_pd,
      hQ_lim.map_eq]
  have : IsProbabilityMeasure (P_β.map (fun z => qform (L_R z + 0, matToVec H₀⁻¹))) :=
    isProbabilityMeasure_map_of_aemeasurable hqf_clt.aemeasurable_limit
  have : IsProbabilityMeasure (P'.map Q_lim) :=
    isProbabilityMeasure_map_of_aemeasurable hQ_lim.aemeasurable
  refine ⟨hqf_clt.forall_aemeasurable, hQ_lim.aemeasurable, ?_⟩
  have hpt : (⟨P_β.map (fun z => qform (L_R z + 0, matToVec H₀⁻¹)), inferInstance⟩ :
      ProbabilityMeasure ℝ) = ⟨P'.map Q_lim, inferInstance⟩ := Subtype.ext hlim_law
  rw [← hpt]
  exact hqf_clt.tendsto

/-- ECON Theorem 9.7.
Hausman Test Quadratic Representation, Generalized-Inverse Invariance, and Asymptotic Chi-Square
Null Distribution:
1. Generalized-inverse representation and invariance: for `Vhat.PosDef` and `Rhat.rank = q`,
   `A_H := Vhat * Rhat * (Rhatᵀ * Vhat * Rhat)⁻¹ * Rhatᵀ * Vhat` and
   `G_H := Rhat * (Rhatᵀ * Vhat * Rhat)⁻¹ * Rhatᵀ` satisfy `A_H * G_H * A_H = A_H` and
   `G_H * A_H * G_H = G_H`, and whenever `Vhat⁻¹ *ᵥ (bhat - btilde) = Rhat *ᵥ lamTilde`,
   the column-space witness `bhat - btilde = A_H *ᵥ (Rhat *ᵥ lamTilde)` yields
   `n * ((bhat - btilde) ⬝ᵥ (G *ᵥ (bhat - btilde))) = hausmanStat n Vhat Rhat bhat btilde`
   for every generalized inverse `G` satisfying `A_H * G * A_H = A_H`.
2. Asymptotic null distribution: under `0 < q`, the hypotheses of `Theorem 9.4`, and any
   a.e.-measurable restricted minimizer `βtilde`, `hausmanStat` converges in distribution to
   `χ²_q` whether `R̂` is evaluated at `β̂_ols` or at `βtilde`. -/
theorem theorem_9_7 :
    (∀ {k q : ℕ} (n : ℕ) {Vhat : Matrix (Fin k) (Fin k) ℝ} {Rhat : Matrix (Fin k) (Fin q) ℝ}
       (bhat btilde : EuclideanSpace ℝ (Fin k)) (lamTilde : Fin q → ℝ),
      Vhat.PosDef → Rhat.rank = q →
      Vhat⁻¹ *ᵥ (bhat - btilde).ofLp = Rhat *ᵥ lamTilde →
      let A_H := Vhat * Rhat * (Rhatᵀ * Vhat * Rhat)⁻¹ * Rhatᵀ * Vhat
      let G_H := Rhat * (Rhatᵀ * Vhat * Rhat)⁻¹ * Rhatᵀ
      A_H * G_H * A_H = A_H ∧
        G_H * A_H * G_H = G_H ∧
        (bhat - btilde).ofLp = A_H *ᵥ (Rhat *ᵥ lamTilde) ∧
        ∀ G : Matrix (Fin k) (Fin k) ℝ, A_H * G * A_H = A_H →
          (n : ℝ) * ((bhat - btilde).ofLp ⬝ᵥ (G *ᵥ (bhat - btilde).ofLp)) =
            hausmanStat n Vhat Rhat bhat btilde) ∧
    (∀ {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
       {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
       {k q : ℕ}, 0 < q →
      ∀ {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)},
      Ch07.Assumption7_2 P Y X →
      ∀ {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)},
      Continuous r →
      ContDiffAt ℝ 1 r (Ch07.projCoef P (Y 0) (X 0)) →
      (Ch07.gradTransposed r (Ch07.projCoef P (Y 0) (X 0))).rank = q →
      (Ch07.scoreCov P (Y 0) (X 0)).PosDef →
      ∀ {Vhat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ},
      (∀ n, AEMeasurable (Vhat n) P) →
      TendstoInMeasure P Vhat atTop (fun _ => Ch07.asympVarBeta P (Y 0) (X 0)) →
      ∀ {θ₀ : EuclideanSpace ℝ (Fin q)}, r (Ch07.projCoef P (Y 0) (X 0)) = θ₀ →
      ∀ {βtilde : ℕ → Ω → EuclideanSpace ℝ (Fin k)},
      (∀ n, AEMeasurable (βtilde n) P) →
      (∀ n ω, r (βtilde n ω) = θ₀) →
      (∀ n ω (b : EuclideanSpace ℝ (Fin k)), r b = θ₀ →
        Ch08.mdCriterion n (Vhat n ω)⁻¹ (Ch07.olsEstimator Y X n ω).ofLp (βtilde n ω).ofLp ≤
          Ch08.mdCriterion n (Vhat n ω)⁻¹ (Ch07.olsEstimator Y X n ω).ofLp b.ofLp) →
      ∀ {Q_lim : Ω' → ℝ}, HasLaw Q_lim (StatLean.MultipleTesting.chiSquared q) P' →
      TendstoInDistribution
        (fun n ω => hausmanStat n (Vhat n ω)
          (Ch07.gradTransposed r (Ch07.olsEstimator Y X n ω))
          (Ch07.olsEstimator Y X n ω) (βtilde n ω))
        atTop Q_lim (fun _ => P) P' ∧
      TendstoInDistribution
        (fun n ω => hausmanStat n (Vhat n ω)
          (Ch07.gradTransposed r (βtilde n ω))
          (Ch07.olsEstimator Y X n ω) (βtilde n ω))
        atTop Q_lim (fun _ => P) P') := by
  constructor
  · -- Part 1: Generalized-inverse identities and witness A_H *ᵥ (R̂ *ᵥ λ̃)
    intro k q n Vhat Rhat bhat btilde lamTilde hV hR hfoc
    dsimp only
    have hR_inj : Function.Injective Rhat.mulVec :=
      (Ch07.matrix_rank_eq_iff_injective_mulVec Rhat).mp hR
    have hVu : IsUnit Vhat.det := (Matrix.isUnit_iff_isUnit_det Vhat).mp hV.isUnit
    set M := Rhatᵀ * Vhat * Rhat
    have hM_pd : M.PosDef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using hV.conjTranspose_mul_mul_same hR_inj
    have hMu : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM_pd.isUnit
    set A_H := Vhat * Rhat * M⁻¹ * Rhatᵀ * Vhat
    set G_H := Rhat * M⁻¹ * Rhatᵀ
    have hAGA : A_H * G_H * A_H = A_H := by
      dsimp [A_H, G_H]
      have h1 : (Vhat * Rhat * M⁻¹ * Rhatᵀ * Vhat) * (Rhat * M⁻¹ * Rhatᵀ) =
          Vhat * Rhat * (M⁻¹ * M) * M⁻¹ * Rhatᵀ := by
        dsimp [M]; simp only [Matrix.mul_assoc]
      rw [h1, Matrix.nonsing_inv_mul M hMu, Matrix.mul_one]
      have h2 : (Vhat * Rhat * M⁻¹ * Rhatᵀ) * (Vhat * Rhat * M⁻¹ * Rhatᵀ * Vhat) =
          Vhat * Rhat * (M⁻¹ * M) * M⁻¹ * Rhatᵀ * Vhat := by
        dsimp [M]; simp only [Matrix.mul_assoc]
      rw [h2, Matrix.nonsing_inv_mul M hMu, Matrix.mul_one]
    have hGAG : G_H * A_H * G_H = G_H := by
      dsimp [A_H, G_H]
      have h1 : (Rhat * M⁻¹ * Rhatᵀ) * (Vhat * Rhat * M⁻¹ * Rhatᵀ * Vhat) * (Rhat * M⁻¹ * Rhatᵀ) =
          Rhat * (M⁻¹ * M) * (M⁻¹ * M) * M⁻¹ * Rhatᵀ := by
        dsimp [M]; simp only [Matrix.mul_assoc]
      rw [h1, Matrix.nonsing_inv_mul M hMu, Matrix.mul_one, Matrix.mul_one]
    have hwitness : (bhat - btilde).ofLp = A_H *ᵥ (Rhat *ᵥ lamTilde) := by
      have hd : (bhat - btilde).ofLp = Vhat *ᵥ (Rhat *ᵥ lamTilde) := by
        calc (bhat - btilde).ofLp
            = (Vhat * Vhat⁻¹) *ᵥ (bhat - btilde).ofLp := by
              rw [Matrix.mul_nonsing_inv Vhat hVu, Matrix.one_mulVec]
          _ = Vhat *ᵥ (Vhat⁻¹ *ᵥ (bhat - btilde).ofLp) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = Vhat *ᵥ (Rhat *ᵥ lamTilde) := by rw [hfoc]
      rw [hd, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      congr 1
      dsimp [A_H]
      calc Vhat * Rhat
          = Vhat * Rhat * (M⁻¹ * M) := by rw [Matrix.nonsing_inv_mul M hMu, Matrix.mul_one]
        _ = Vhat * Rhat * M⁻¹ * Rhatᵀ * Vhat * Rhat := by dsimp [M]; simp only [Matrix.mul_assoc]
    have hAH_symm : A_Hᵀ = A_H := by
      have hVs : Vhatᵀ = Vhat := hV.isHermitian.isSymm.eq
      have hMs : (M⁻¹)ᵀ = M⁻¹ := hM_pd.inv.isHermitian.isSymm.eq
      dsimp [A_H]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hVs, hMs, Matrix.mul_assoc]
    refine ⟨hAGA, hGAG, hwitness, fun G hG => ?_⟩
    set w := Rhat *ᵥ lamTilde
    have hquad_eq : ∀ B : Matrix (Fin k) (Fin k) ℝ, A_H * B * A_H = A_H →
        (A_H *ᵥ w) ⬝ᵥ (B *ᵥ (A_H *ᵥ w)) = w ⬝ᵥ (A_H *ᵥ w) := by
      intro B hB
      rw [dotProduct_mulVec_left, hAH_symm,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hB]
    unfold hausmanStat
    rw [hwitness, hquad_eq G hG, hquad_eq G_H hAGA]
  · -- Part 2: Asymptotic χ²_q distribution for both R̂(β̂_ols) and R̂(βtilde)
    intro Ω Ω' _ _ P _ P' _ k q hq Y X h2 r hr_cont hr_cd hr_rank hΩ Vhat hV_aem hV_inm
      θ₀ hH0 βtilde hβ_aem hβ_feas hβ_min Q_lim hQ_lim
    set β := Ch07.projCoef P (Y 0) (X 0)
    have hcont_fderiv : ContinuousAt (fderiv ℝ r) β := hr_cd.continuousAt_fderiv (by norm_num)
    -- R̂₁ := gradTransposed r (olsEstimator Y X n ω)
    have hR1_aem : ∀ n, AEMeasurable
        (fun ω => Ch07.gradTransposed r (Ch07.olsEstimator Y X n ω)) P := fun n =>
      AEMeasurable.of_eval fun a => AEMeasurable.of_eval fun j =>
        (measurable_clmToMatrix_fderiv_apply r j a).comp_aemeasurable
          (aemeasurable_olsEstimator_ch09 h2 n)
    have hR1_inm : TendstoInMeasure P
        (fun n ω => Ch07.gradTransposed r (Ch07.olsEstimator Y X n ω)) atTop
        (fun _ => Ch07.gradTransposed r β) := by
      rw [Ch07.tendstoInMeasure_matrix_iff_entry]
      intro a j
      have hcont_aj : ContinuousAt (fun b => clmToMatrix (fderiv ℝ r b) j a) β :=
        (continuous_clmToMatrix_apply j a).continuousAt.comp hcont_fderiv
      exact tendstoInMeasure_comp_continuousAt_const
        (h := fun b => clmToMatrix (fderiv ℝ r b) j a) hcont_aj
        (Ch07.theorem_7_1 h2.toAssumption7_1).2.2.2.2
    -- R̂₂ := gradTransposed r (βtilde n ω): obtain βtilde →p β from Theorem 8.10
    have hVβ_pd : (Ch07.asympVarBeta P (Y 0) (X 0)).PosDef :=
      asympVarBeta_posDef_of_scoreCov_ch09 h2.posDef_Q hΩ
    have hR2_aem : ∀ n, AEMeasurable (fun ω => Ch07.gradTransposed r (βtilde n ω)) P := fun n =>
      AEMeasurable.of_eval fun a => AEMeasurable.of_eval fun j =>
        (measurable_clmToMatrix_fderiv_apply r j a).comp_aemeasurable (hβ_aem n)
    have hR2_inm : TendstoInMeasure P
        (fun n ω => Ch07.gradTransposed r (βtilde n ω)) atTop
        (fun _ => Ch07.gradTransposed r β) := by
      -- Deduce βtilde →p β via symmetrized weight and Theorem 8.10
      let What_s : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ :=
        fun n ω => (1 / 2 : ℝ) • ((Vhat n ω)⁻¹ + ((Vhat n ω)⁻¹)ᵀ)
      have hWinv_inm : TendstoInMeasure P (fun n ω => (Vhat n ω)⁻¹) atTop
          (fun _ => (Ch07.asympVarBeta P (Y 0) (X 0))⁻¹) :=
        tendstoInMeasure_comp_continuousAt_const (Ch07.continuousAt_inv_of_posDef hVβ_pd) hV_inm
      have hWs_inm : TendstoInMeasure P What_s atTop
          (fun _ => (Ch07.asympVarBeta P (Y 0) (X 0))⁻¹) := by
        let symFn : Matrix (Fin k) (Fin k) ℝ → Matrix (Fin k) (Fin k) ℝ :=
          fun M => (1 / 2 : ℝ) • (M + Mᵀ)
        have hsym_cont : Continuous symFn := continuous_symmetrize_ch09
        have hsymW : symFn (Ch07.asympVarBeta P (Y 0) (X 0))⁻¹ =
            (Ch07.asympVarBeta P (Y 0) (X 0))⁻¹ := by
          dsimp [symFn]; rw [hVβ_pd.inv.isHermitian.isSymm.eq]; ext a b; simp; ring
        have hm := tendstoInMeasure_comp_continuousAt_const (h := symFn) hsym_cont.continuousAt
          hWinv_inm
        exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl)
          (Eventually.of_forall fun _ => hsymW)
      have hWs_aem : ∀ n, AEMeasurable (What_s n) P := by
        intro n
        have hinv := aemeasurable_matrix_inv_ch09 (hV_aem n)
        refine AEMeasurable.of_eval fun a => AEMeasurable.of_eval fun b => ?_
        simp only [What_s, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
        exact ((aemeasurable_matrix_entry_ch09 hinv a b).add
          (aemeasurable_matrix_entry_ch09 hinv b a)).const_mul _
      have h82 : Ch08.Assumption8_2 P What_s (Ch07.asympVarBeta P (Y 0) (X 0))⁻¹ :=
        { aemeasurable_What := hWs_aem
          isHermitian_What := fun n ω => by
            rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
            ext a b; simp [What_s, add_comm]
          tendstoInMeasure_What := fun i j =>
            (Ch07.tendstoInMeasure_matrix_iff_entry.mp hWs_inm) i j
          posDef_W := hVβ_pd.inv }
      have h83 : Ch08.Assumption8_3 (fun b => r b - θ₀) β :=
        { zero_at := sub_eq_zero.mpr hH0
          contDiffAt := hr_cd.sub (contDiffAt_const (c := θ₀))
          surjective_fderiv := by
            rw [fderiv_sub_const]
            exact (surjective_iff_injective_transpose_ch09 _).mpr
              ((Ch07.matrix_rank_eq_iff_injective_mulVec _).mp hr_rank)
          continuous_r := hr_cont.sub continuous_const }
      have hβ_min_s : ∀ n ω (b : EuclideanSpace ℝ (Fin k)), r b - θ₀ = 0 →
          Ch08.mdCriterion n (What_s n ω) (Ch07.olsEstimator Y X n ω).ofLp (βtilde n ω).ofLp ≤
            Ch08.mdCriterion n (What_s n ω) (Ch07.olsEstimator Y X n ω).ofLp b.ofLp := by
        intro n ω b hb0
        have hcrit_eq : ∀ u : Fin k → ℝ,
            Ch08.mdCriterion n (What_s n ω) (Ch07.olsEstimator Y X n ω).ofLp u =
              Ch08.mdCriterion n (Vhat n ω)⁻¹ (Ch07.olsEstimator Y X n ω).ofLp u := by
          intro u
          dsimp [Ch08.mdCriterion, What_s]
          congr 1
          set v := (Ch07.olsEstimator Y X n ω).ofLp - u
          have htr : v ⬝ᵥ (((Vhat n ω)⁻¹)ᵀ *ᵥ v) = v ⬝ᵥ ((Vhat n ω)⁻¹ *ᵥ v) :=
            dotProduct_transpose_mulVec_self (Vhat n ω)⁻¹ v
          rw [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add, htr,
            smul_eq_mul]
          ring
        rw [hcrit_eq, hcrit_eq]
        exact hβ_min n ω b (sub_eq_zero.mp hb0)
      have hβ_cons := ((Ch08.theorem_8_10.{_, 0, 0} h2 h82 h83).1 hβ_aem
        (fun n ω => sub_eq_zero.mpr (hβ_feas n ω)) hβ_min_s).1
      rw [Ch07.tendstoInMeasure_matrix_iff_entry]
      intro a j
      have hcont_aj : ContinuousAt (fun b => clmToMatrix (fderiv ℝ r b) j a) β :=
        (continuous_clmToMatrix_apply j a).continuousAt.comp hcont_fderiv
      exact tendstoInMeasure_comp_continuousAt_const
        (h := fun b => clmToMatrix (fderiv ℝ r b) j a) hcont_aj hβ_cons
    exact ⟨hausman_chiSquared_of_Rhat hq h2 hr_cont hr_cd hr_rank hΩ hV_aem hV_inm hH0
        hβ_aem hβ_feas hβ_min hR1_aem hR1_inm hQ_lim,
      hausman_chiSquared_of_Rhat hq h2 hr_cont hr_cd hr_rank hΩ hV_aem hV_inm hH0
        hβ_aem hβ_feas hβ_min hR2_aem hR2_inm hQ_lim⟩

set_option maxHeartbeats 2000000 in
/-- Hausman limits at both derivative evaluations, with minimization on events of
probability tending to one. -/
theorem theorem_9_7_eventually :
    ∀ {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
       {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
       {k q : ℕ}, 0 < q →
      ∀ {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)},
      Ch07.Assumption7_2 P Y X →
      ∀ {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)},
      Continuous r →
      ContDiffAt ℝ 1 r (Ch07.projCoef P (Y 0) (X 0)) →
      (Ch07.gradTransposed r (Ch07.projCoef P (Y 0) (X 0))).rank = q →
      (Ch07.scoreCov P (Y 0) (X 0)).PosDef →
      ∀ {Vhat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ},
      (∀ n, AEMeasurable (Vhat n) P) →
      TendstoInMeasure P Vhat atTop (fun _ => Ch07.asympVarBeta P (Y 0) (X 0)) →
      ∀ {θ₀ : EuclideanSpace ℝ (Fin q)}, r (Ch07.projCoef P (Y 0) (X 0)) = θ₀ →
      ∀ {βtilde : ℕ → Ω → EuclideanSpace ℝ (Fin k)} {G : ℕ → Set Ω},
      (∀ n, MeasurableSet (G n)) →
      Tendsto (fun n => P ((G n)ᶜ)) atTop (𝓝 0) →
      (∀ n, AEMeasurable (βtilde n) P) →
      (∀ n, ∀ ω ∈ G n, r (βtilde n ω) = θ₀) →
      (∀ n, ∀ ω ∈ G n, ∀ b : EuclideanSpace ℝ (Fin k), r b = θ₀ →
        Ch08.mdCriterion n (Vhat n ω)⁻¹ (Ch07.olsEstimator Y X n ω).ofLp (βtilde n ω).ofLp ≤
          Ch08.mdCriterion n (Vhat n ω)⁻¹ (Ch07.olsEstimator Y X n ω).ofLp b.ofLp) →
      ∀ {Q_lim : Ω' → ℝ}, HasLaw Q_lim (StatLean.MultipleTesting.chiSquared q) P' →
      TendstoInDistribution
        (fun n ω => hausmanStat n (Vhat n ω)
          (Ch07.gradTransposed r (Ch07.olsEstimator Y X n ω))
          (Ch07.olsEstimator Y X n ω) (βtilde n ω))
        atTop Q_lim (fun _ => P) P' ∧
      TendstoInDistribution
        (fun n ω => hausmanStat n (Vhat n ω)
          (Ch07.gradTransposed r (βtilde n ω))
          (Ch07.olsEstimator Y X n ω) (βtilde n ω))
        atTop Q_lim (fun _ => P) P' := by
  classical
  intro Ω Ω' _ _ P _ P' _ k q hq Y X h2 r hr_cont hr_cd hr_rank hΩ Vhat hV_aem hV_inm
    θ₀ hH0 βtilde G hG_meas hG hβ_aem hβ_feas hβ_min Q_lim hQ_lim
  let β := Ch07.projCoef P (Y 0) (X 0)
  let V' := fun n => (G n).indicator (Vhat n)
  let b' := fun n ω => (G n).indicator (fun ω => βtilde n ω - β) ω + β
  have hVeq n ω (hω : ω ∈ G n) : V' n ω = Vhat n ω := Set.indicator_of_mem hω _
  have hbeq n ω (hω : ω ∈ G n) : b' n ω = βtilde n ω := by
    simp [b', Set.indicator_of_mem hω]
  have hVa n : AEMeasurable (V' n) P := (hV_aem n).indicator (hG_meas n)
  have hba n : AEMeasurable (b' n) P := ((hβ_aem n).sub_const β).indicator (hG_meas n) |>.add_const β
  have hVi : TendstoInMeasure P V' atTop (fun _ => Ch07.asympVarBeta P (Y 0) (X 0)) :=
    Ch08.theorem_8_10_tendstoInMeasure_of_eqOn_compl hG
      hVeq hV_inm
  have hfeas n ω : r (b' n ω) = θ₀ := by
    by_cases hω : ω ∈ G n
    · rw [hbeq n ω hω]; exact hβ_feas n ω hω
    · simp [b', Set.indicator_of_notMem hω, β, hH0]
  have hmin n ω b (hb : r b = θ₀) :
      Ch08.mdCriterion n (V' n ω)⁻¹ (Ch07.olsEstimator Y X n ω).ofLp (b' n ω).ofLp ≤
        Ch08.mdCriterion n (V' n ω)⁻¹ (Ch07.olsEstimator Y X n ω).ofLp b.ofLp := by
    by_cases hω : ω ∈ G n
    · rw [hVeq n ω hω, hbeq n ω hω]
      exact hβ_min n ω hω b hb
    · simp [V', Set.indicator_of_notMem hω, Ch08.mdCriterion]
  obtain ⟨h₁, h₂⟩ := theorem_9_7.2 hq h2 hr_cont hr_cd hr_rank hΩ hVa hVi
    hH0 hba hfeas hmin hQ_lim
  have transfer {F F' : ℕ → Ω → ℝ}
      (h : TendstoInDistribution F' atTop Q_lim (fun _ => P) P')
      (ha : ∀ n, AEMeasurable (F n) P)
      (heq : ∀ n, ∀ ω ∈ G n, F n ω = F' n ω) :
      TendstoInDistribution F atTop Q_lim (fun _ => P) P' := by
    refine tendstoInDistribution_of_tendstoInMeasure_sub _ Q_lim h ?_ ha
    have hzero : TendstoInMeasure P (fun (_ : ℕ) (_ : Ω) => (0 : ℝ)) atTop 0 := by
      intro ε hε
      simp [hε.ne']
    exact Ch08.theorem_8_10_tendstoInMeasure_of_eqOn_compl hG
      (fun n ω hω => sub_eq_zero.mpr (heq n ω hω)) hzero
  have hMeas (n : ℕ) (B : Ω → EuclideanSpace ℝ (Fin k)) (hB : AEMeasurable B P) :
      AEMeasurable (fun ω => hausmanStat n (Vhat n ω) (Ch07.gradTransposed r (B ω))
        (Ch07.olsEstimator Y X n ω) (βtilde n ω)) P := by
    let R := fun ω => Ch07.gradTransposed r (B ω)
    have hR : AEMeasurable R P :=
      AEMeasurable.of_eval fun a => AEMeasurable.of_eval fun j =>
        (measurable_clmToMatrix_fderiv_apply r j a).comp_aemeasurable hB
    have hRt : AEMeasurable (fun ω => (R ω)ᵀ) P :=
      AEMeasurable.of_eval fun a => AEMeasurable.of_eval fun b =>
        aemeasurable_matrix_entry_ch09 hR b a
    have hMul {a b c : ℕ}
        {A : Ω → Matrix (Fin a) (Fin b) ℝ} {D : Ω → Matrix (Fin b) (Fin c) ℝ}
        (ha : AEMeasurable A P) (hd : AEMeasurable D P) :
        AEMeasurable (fun ω => A ω * D ω) P :=
      AEMeasurable.of_eval fun i => AEMeasurable.of_eval fun j => by
        simpa only [Matrix.mul_apply, Pi.mul_apply] using
          Finset.aemeasurable_fun_sum Finset.univ fun l _ =>
          (aemeasurable_matrix_entry_ch09 ha i l).mul (aemeasurable_matrix_entry_ch09 hd l j)
    have hG := hMul (hMul hR (aemeasurable_matrix_inv_ch09 (hMul (hMul hRt (hV_aem n)) hR))) hRt
    have hv (a : Fin k) : AEMeasurable
        (fun ω => (Ch07.olsEstimator Y X n ω - βtilde n ω).ofLp a) P :=
      (PiLp.continuous_apply 2 _ a).measurable.comp_aemeasurable
        ((aemeasurable_olsEstimator_ch09 h2 n).sub (hβ_aem n))
    change AEMeasurable (fun ω => hausmanStat n (Vhat n ω) (R ω)
      (Ch07.olsEstimator Y X n ω) (βtilde n ω)) P
    unfold hausmanStat dotProduct Matrix.mulVec
    exact (Finset.aemeasurable_fun_sum _ fun i _ => (hv i).mul
      (Finset.aemeasurable_fun_sum _ fun j _ =>
        (aemeasurable_matrix_entry_ch09 hG i j).mul (hv j))).const_mul _
  exact ⟨transfer h₁ (fun n => hMeas n _ (aemeasurable_olsEstimator_ch09 h2 n))
      (fun n ω hω => by rw [hVeq n ω hω, hbeq n ω hω]),
    transfer h₂ (fun n => hMeas n _ (hβ_aem n))
      (fun n ω hω => by rw [hVeq n ω hω, hbeq n ω hω])⟩

/-- ECON Theorem 9.7.
Finite-sample identity `H = J*`: for `Vhat.PosDef`, `Rhat.rank = q` and the Lagrange first-order
condition `Vhat⁻¹ (bhat - btilde) = Rhat λ̃`, the Hausman statistic equals the minimum distance
criterion `n (bhat - btilde)ᵀ Vhat⁻¹ (bhat - btilde)` at `btilde`. If moreover `btilde` is a feasible
minimizer of that criterion on a null set `B₀`, it equals the `D-J` infimum `J*` over `B₀`. -/
theorem theorem_9_7_hausman_eq_md {k q : ℕ} (n : ℕ)
    {Vhat : Matrix (Fin k) (Fin k) ℝ} {Rhat : Matrix (Fin k) (Fin q) ℝ}
    (bhat btilde : EuclideanSpace ℝ (Fin k)) (lamTilde : Fin q → ℝ)
    (hV : Vhat.PosDef) (hR : Rhat.rank = q)
    (hfoc : Vhat⁻¹ *ᵥ (bhat - btilde).ofLp = Rhat *ᵥ lamTilde) :
    hausmanStat n Vhat Rhat bhat btilde = Ch08.mdCriterion n Vhat⁻¹ bhat.ofLp btilde.ofLp ∧
      ∀ B₀ : Set (EuclideanSpace ℝ (Fin k)), btilde ∈ B₀ →
        (∀ b ∈ B₀, Ch08.mdCriterion n Vhat⁻¹ bhat.ofLp btilde.ofLp ≤
          Ch08.mdCriterion n Vhat⁻¹ bhat.ofLp b.ofLp) →
        hausmanStat n Vhat Rhat bhat btilde = mdStatInf n Vhat⁻¹ bhat B₀ := by
  have hR_inj : Function.Injective Rhat.mulVec :=
    (Ch07.matrix_rank_eq_iff_injective_mulVec Rhat).mp hR
  have hVu : IsUnit Vhat.det := (Matrix.isUnit_iff_isUnit_det Vhat).mp hV.isUnit
  have hH_pd : (Rhatᵀ * Vhat * Rhat).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hV.conjTranspose_mul_mul_same hR_inj
  have hHu : IsUnit (Rhatᵀ * Vhat * Rhat).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hH_pd.isUnit
  have hd : (bhat - btilde).ofLp = Vhat *ᵥ (Rhat *ᵥ lamTilde) := by
    rw [← hfoc, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hVu, Matrix.one_mulVec]
  have h1 : Rhatᵀ *ᵥ (bhat - btilde).ofLp = (Rhatᵀ * Vhat * Rhat) *ᵥ lamTilde := by
    rw [hd, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hkey : (Rhat * (Rhatᵀ * Vhat * Rhat)⁻¹ * Rhatᵀ) *ᵥ (bhat - btilde).ofLp =
      Vhat⁻¹ *ᵥ (bhat - btilde).ofLp := by
    calc (Rhat * (Rhatᵀ * Vhat * Rhat)⁻¹ * Rhatᵀ) *ᵥ (bhat - btilde).ofLp
        = (Rhat * (Rhatᵀ * Vhat * Rhat)⁻¹) *ᵥ (Rhatᵀ *ᵥ (bhat - btilde).ofLp) := by
          rw [Matrix.mulVec_mulVec]
      _ = (Rhat * (Rhatᵀ * Vhat * Rhat)⁻¹) *ᵥ ((Rhatᵀ * Vhat * Rhat) *ᵥ lamTilde) := by rw [h1]
      _ = (Rhat * ((Rhatᵀ * Vhat * Rhat)⁻¹ * (Rhatᵀ * Vhat * Rhat))) *ᵥ lamTilde := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = Rhat *ᵥ lamTilde := by rw [Matrix.nonsing_inv_mul _ hHu, Matrix.mul_one]
      _ = Vhat⁻¹ *ᵥ (bhat - btilde).ofLp := hfoc.symm
  have hmain : hausmanStat n Vhat Rhat bhat btilde =
      Ch08.mdCriterion n Vhat⁻¹ bhat.ofLp btilde.ofLp := by
    unfold hausmanStat Ch08.mdCriterion
    rw [hkey]
    rfl
  refine ⟨hmain, fun B₀ hmem hmin => ?_⟩
  rw [hmain]
  have : Nonempty B₀ := ⟨⟨btilde, hmem⟩⟩
  have hmin' : ∀ b : B₀, Ch08.mdCriterion n Vhat⁻¹ bhat.ofLp btilde.ofLp ≤
      Ch08.mdCriterion n Vhat⁻¹ bhat.ofLp b.1.ofLp := fun b => hmin b.1 b.2
  have hbdd : BddBelow
      (Set.range fun b : B₀ => Ch08.mdCriterion n Vhat⁻¹ bhat.ofLp b.1.ofLp) := by
    refine ⟨Ch08.mdCriterion n Vhat⁻¹ bhat.ofLp btilde.ofLp, ?_⟩
    rintro _ ⟨b, rfl⟩
    exact hmin' b
  show _ = ⨅ b : B₀, Ch08.mdCriterion n Vhat⁻¹ bhat.ofLp b.1.ofLp
  exact le_antisymm (le_ciInf hmin') (ciInf_le hbdd ⟨btilde, hmem⟩)

/-! ### Result (9.16 score and F test equivalence) -/

/-- ECON Result (9.16 score and F test equivalence).
Normal-Regression Score and Hessian Derivatives and Exact Monotone Score-F Equivalence:
1. For any `0 < v` and `b₀ : EuclideanSpace ℝ (Fin k)`, the normal log-likelihood
   `Ch05.normalLogLik X Y b.ofLp v` has Fréchet score vector `v⁻¹ • (Xᵀ *ᵥ (Y - X *ᵥ b₀.ofLp))`
   and negative Hessian matrix `v⁻¹ • (Xᵀ * X)` (`S = scoreStatNormal X ẽ σ̃²`).
2. At the linear CLS fit (`k < n`, `0 < q`, `X.rank = k`, `R.rank = q`, `0 < σ̂²`),
   `0 < σ̃²`, `0 ≤ F`,
   `S = ((Rᵀ β̂ - c)ᵀ (Rᵀ (Xᵀ X)⁻¹ R)⁻¹ (Rᵀ β̂ - c)) / σ̃² = n (σ̃² - σ̂²) / σ̃² = ψ(F)` where
   `ψ(u) = n q u / (n - k + q u)` is `StrictMonoOn` on `[0, ∞)`, so `{S > ψ(c_F)} ↔ {F > c_F}`
   for every `c_F ≥ 0`. -/
theorem result_9_16_score_f_test_equivalence {n k q : ℕ}
    {X : Matrix (Fin n) (Fin k) ℝ} {Y : Fin n → ℝ}
    {R : Matrix (Fin k) (Fin q) ℝ} (c : Fin q → ℝ)
    (hkn : k < n) (hq : 0 < q) (hX : X.rank = k) (hR : R.rank = q)
    (hσhat : 0 < (n : ℝ)⁻¹ * Ch03.olsSSE X Y (Ch03.olsCoef X Y)) :
    let βhat := Ch03.olsCoef X Y
    let βtilde := Ch08.clsBeta X Y R c
    let etilde := Ch08.clsResid X Y R c
    let σhatSq : ℝ := (n : ℝ)⁻¹ * Ch03.olsSSE X Y βhat
    let σtildeSq : ℝ := (n : ℝ)⁻¹ * Ch03.olsSSE X Y βtilde
    let F : ℝ := fStatMatrix q X Y βtilde
    let S : ℝ := scoreStatNormal X etilde σtildeSq
    let ψ : ℝ → ℝ := fun u => (n : ℝ) * (q : ℝ) * u / (((n : ℝ) - (k : ℝ)) + (q : ℝ) * u)
    (∀ (v : ℝ), 0 < v → ∀ b₀ : EuclideanSpace ℝ (Fin k),
      let grad_v : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) :=
        fun b => WithLp.toLp 2 (v⁻¹ • (Xᵀ *ᵥ (Y - X *ᵥ b.ofLp)))
      HasFDerivAt (fun b : EuclideanSpace ℝ (Fin k) => Ch05.normalLogLik X Y b.ofLp v)
        (innerSL ℝ (grad_v b₀)) b₀ ∧
      HasFDerivAt grad_v
        (-ProbabilityTheory.matrixToEuclideanCLMRect (v⁻¹ • (Xᵀ * X))) b₀) ∧
    0 < σtildeSq ∧
    0 ≤ F ∧
    S = ((Rᵀ *ᵥ βhat - c) ⬝ᵥ ((Rᵀ * (Xᵀ * X)⁻¹ * R)⁻¹ *ᵥ (Rᵀ *ᵥ βhat - c))) / σtildeSq ∧
    S = (n : ℝ) * (σtildeSq - σhatSq) / σtildeSq ∧
    S = ψ F ∧
    StrictMonoOn ψ (Set.Ici 0) ∧
    ∀ c_F : ℝ, 0 ≤ c_F → (ψ c_F < S ↔ c_F < F) := by
  dsimp only
  have hn_pos : 0 < n := lt_of_le_of_lt (Nat.zero_le k) hkn
  have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hnk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hkn)
  have hq_rpos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hX_inj : Function.Injective X.mulVec :=
    (Ch07.matrix_rank_eq_iff_injective_mulVec X).mp hX
  have hR_inj : Function.Injective R.mulVec :=
    (Ch07.matrix_rank_eq_iff_injective_mulVec R).mp hR
  have hG_pd : (Xᵀ * X).PosDef := (Ch03.posDef_transpose_mul_self_iff X).mpr hX_inj
  have hGu : IsUnit (Xᵀ * X).det := (Matrix.isUnit_iff_isUnit_det _).mp hG_pd.isUnit
  -- Part 1: Fréchet score and Hessian of Ch05.normalLogLik X Y
  have hderivs : ∀ (v : ℝ), 0 < v → ∀ b₀ : EuclideanSpace ℝ (Fin k),
      let grad_v : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) :=
        fun b => WithLp.toLp 2 (v⁻¹ • (Xᵀ *ᵥ (Y - X *ᵥ b.ofLp)))
      HasFDerivAt (fun b : EuclideanSpace ℝ (Fin k) => Ch05.normalLogLik X Y b.ofLp v)
        (innerSL ℝ (grad_v b₀)) b₀ ∧
      HasFDerivAt grad_v
        (-ProbabilityTheory.matrixToEuclideanCLMRect (v⁻¹ • (Xᵀ * X))) b₀ := by
    intro v hv b₀
    dsimp only
    let L_X : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      ProbabilityTheory.matrixToEuclideanCLMRect X
    let y_lp : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 Y
    -- SSE(b) = ⟪y_lp - L_X b, y_lp - L_X b⟫
    have hll_eq : (fun b : EuclideanSpace ℝ (Fin k) => Ch05.normalLogLik X Y b.ofLp v) =
        fun b => -((n : ℝ) / 2) * Real.log (2 * Real.pi * v) -
          (1 / (2 * v)) * ⟪y_lp - L_X b, y_lp - L_X b⟫ := by
      ext b
      dsimp [Ch05.normalLogLik, y_lp, L_X]
      congr 2
      rw [PiLp.inner_apply]
      simp only [PiLp.sub_apply, ProbabilityTheory.ofLp_matrixToEuclideanCLMRect,
        RCLike.inner_apply, conj_trivial, sq]
    have hsub_d : HasFDerivAt (fun b => y_lp - L_X b) (-L_X) b₀ :=
      L_X.hasFDerivAt.const_sub y_lp
    have hinner_d := hsub_d.inner ℝ hsub_d
    have hll_d := (hinner_d.const_mul (1 / (2 * v))).const_sub
      (-((n : ℝ) / 2) * Real.log (2 * Real.pi * v))
    rw [hll_eq]
    refine ⟨hll_d.congr_fderiv ?_, ?_⟩
    · ext u
      simp only [_root_.neg_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, innerSL_apply_apply, smul_eq_mul]
      rw [inner_neg_right, inner_neg_left, real_inner_comm (y_lp - L_X b₀) (L_X u)]
      have hxt : ⟪y_lp - L_X b₀, L_X u⟫ =
          v * ⟪WithLp.toLp 2 (v⁻¹ • (Xᵀ *ᵥ (Y - X *ᵥ b₀.ofLp))), u⟫ := by
        rw [PiLp.inner_apply, PiLp.inner_apply]
        simp only [y_lp, L_X, PiLp.sub_apply, ProbabilityTheory.ofLp_matrixToEuclideanCLMRect,
          Pi.smul_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul]
        have hdot : (X *ᵥ u.ofLp) ⬝ᵥ (Y - X *ᵥ b₀.ofLp) =
            u.ofLp ⬝ᵥ (Xᵀ *ᵥ (Y - X *ᵥ b₀.ofLp)) :=
          dotProduct_mulVec_left X u.ofLp (Y - X *ᵥ b₀.ofLp)
        change (X *ᵥ u.ofLp) ⬝ᵥ (Y - X *ᵥ b₀.ofLp) =
          v * ∑ a : Fin k, u a * (v⁻¹ * (Xᵀ *ᵥ (Y - X *ᵥ b₀.ofLp)) a)
        rw [hdot, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        field_simp [hv.ne']
      rw [hxt]
      field_simp [hv.ne']
      ring
    · -- Derivative of affine map grad_v
      let H_clm : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
        ProbabilityTheory.matrixToEuclideanCLMRect (v⁻¹ • (Xᵀ * X))
      have hgrad_aff : (fun b : EuclideanSpace ℝ (Fin k) =>
          WithLp.toLp 2 (v⁻¹ • (Xᵀ *ᵥ (Y - X *ᵥ b.ofLp)))) =
          fun b => WithLp.toLp 2 (v⁻¹ • (Xᵀ *ᵥ Y)) - H_clm b := by
        ext b a
        simp only [H_clm, PiLp.sub_apply, ProbabilityTheory.ofLp_matrixToEuclideanCLMRect,
          Matrix.mulVec_sub, Matrix.mulVec_mulVec, smul_sub, Matrix.smul_mulVec, Pi.sub_apply]
      rw [hgrad_aff]
      exact H_clm.hasFDerivAt.const_sub (WithLp.toLp 2 (v⁻¹ • (Xᵀ *ᵥ Y)))
  -- Part 2: Identities for S, σ̃², and F at the CLS fit
  set βhat := Ch03.olsCoef X Y
  set βtilde := Ch08.clsBeta X Y R c
  set etilde := Ch08.clsResid X Y R c
  set σhatSq : ℝ := (n : ℝ)⁻¹ * Ch03.olsSSE X Y βhat
  set σtildeSq : ℝ := (n : ℝ)⁻¹ * Ch03.olsSSE X Y βtilde
  set F : ℝ := fStatMatrix q X Y βtilde
  set S : ℝ := scoreStatNormal X etilde σtildeSq
  set ψ : ℝ → ℝ := fun u => (n : ℝ) * (q : ℝ) * u / (((n : ℝ) - (k : ℝ)) + (q : ℝ) * u)
  -- Pythagoras: SSE(βtilde) = SSE(βhat) + (βtilde - βhat)ᵀ (Xᵀ X) (βtilde - βhat)
  have hpyth := Ch03.olsSSE_eq_olsSSE_olsCoef_add hG_pd Y βtilde
  have hquad_nn : 0 ≤ (βtilde - βhat) ⬝ᵥ ((Xᵀ * X) *ᵥ (βtilde - βhat)) := by
    simpa only [star_trivial] using hG_pd.posSemidef.dotProduct_mulVec_nonneg (βtilde - βhat)
  have hsse_hat_pos : 0 < Ch03.olsSSE X Y βhat := by
    have h1 : (n : ℝ) * σhatSq = Ch03.olsSSE X Y βhat := by
      dsimp [σhatSq]; rw [← mul_assoc, mul_inv_cancel₀ hn_rpos.ne', one_mul]
    nlinarith [mul_pos hn_rpos hσhat]
  have hsse_tilde_ge : Ch03.olsSSE X Y βhat ≤ Ch03.olsSSE X Y βtilde := by linarith [hpyth]
  have hσtilde_pos : 0 < σtildeSq :=
    mul_pos (inv_pos.mpr hn_rpos) (lt_of_lt_of_le hsse_hat_pos hsse_tilde_ge)
  have hs2_pos : 0 < Ch03.olsSSE X Y βhat / ((n : ℝ) - (k : ℝ)) :=
    div_pos hsse_hat_pos hnk_pos
  have hF_nn : 0 ≤ F := by
    dsimp [F, fStatMatrix]
    exact div_nonneg (sub_nonneg.mpr hsse_tilde_ge) (mul_nonneg hq_rpos.le hs2_pos.le)
  -- Normal equations Xᵀ *ᵥ (Y - X *ᵥ βhat) = 0, so Xᵀ *ᵥ etilde = (Xᵀ * X) *ᵥ (βhat - βtilde)
  have hXte_tilde : Xᵀ *ᵥ etilde = (Xᵀ * X) *ᵥ (βhat - βtilde) := by
    dsimp [etilde, Ch08.clsResid, βhat, Ch03.olsCoef]
    have h1 : Xᵀ *ᵥ (Y - X *ᵥ βtilde) = Xᵀ *ᵥ Y - (Xᵀ * X) *ᵥ βtilde := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    have h2 : (Xᵀ * X) *ᵥ (((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ Y)) - βtilde) =
        Xᵀ *ᵥ Y - (Xᵀ * X) *ᵥ βtilde := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hGu, Matrix.one_mulVec]
    rw [h1, ← h2]
  -- Score quadratic form (Xᵀ ẽ)ᵀ (Xᵀ X)⁻¹ (Xᵀ ẽ) = (βhat - βtilde)ᵀ (Xᵀ X) (βhat - βtilde) = SSE(βtilde) - SSE(βhat)
  have hscore_num_sse : (Xᵀ *ᵥ etilde) ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ etilde)) =
      Ch03.olsSSE X Y βtilde - Ch03.olsSSE X Y βhat := by
    rw [hXte_tilde, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hGu, Matrix.one_mulVec,
      dotProduct_comm]
    have hneg : βtilde - βhat = -(βhat - βtilde) := by abel
    have hsym_q : (βtilde - βhat) ⬝ᵥ ((Xᵀ * X) *ᵥ (βtilde - βhat)) =
        (βhat - βtilde) ⬝ᵥ ((Xᵀ * X) *ᵥ (βhat - βtilde)) := by
      rw [hneg, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
    linarith [hpyth, hsym_q]
  -- Also equals (Rᵀ βhat - c)ᵀ (Rᵀ (Xᵀ X)⁻¹ R)⁻¹ (Rᵀ βhat - c) via Result 9.13!
  have hscore_num_wald : Ch03.olsSSE X Y βtilde - Ch03.olsSSE X Y βhat =
      (Rᵀ *ᵥ βhat - c) ⬝ᵥ ((Rᵀ * (Xᵀ * X)⁻¹ * R)⁻¹ *ᵥ (Rᵀ *ᵥ βhat - c)) := by
    have h85 := (Ch08.result_8_5_cls_minimum_distance X Y R c hX_inj hn_pos).1 βtilde
    have h913 := (result_9_13_linear_homoskedastic_test_equality c hkn hX hR hs2_pos).1
    dsimp only at h913
    set s2 := Ch03.olsSSE X Y βhat / ((n : ℝ) - (k : ℝ))
    have h1 : Ch03.olsSSE X Y βtilde - Ch03.olsSSE X Y βhat =
        s2 * Ch08.mdCriterion n (s2⁻¹ • ((n : ℝ)⁻¹ • (Xᵀ * X))) βhat βtilde := by
      have ha : Ch03.olsSSE X Y βtilde - Ch03.olsSSE X Y βhat =
          Ch08.mdCriterion n ((n : ℝ)⁻¹ • (Xᵀ * X)) βhat βtilde := by linarith [h85]
      rw [ha, mdCriterion_smul n s2⁻¹, ← mul_assoc, mul_inv_cancel₀ hs2_pos.ne', one_mul]
    rw [h1, h913, mul_div_cancel₀ _ hs2_pos.ne']
  have hS_wald : S =
      ((Rᵀ *ᵥ βhat - c) ⬝ᵥ ((Rᵀ * (Xᵀ * X)⁻¹ * R)⁻¹ *ᵥ (Rᵀ *ᵥ βhat - c))) / σtildeSq := by
    dsimp [S, scoreStatNormal]
    rw [hscore_num_sse, hscore_num_wald]
  have hS_sigma : S = (n : ℝ) * (σtildeSq - σhatSq) / σtildeSq := by
    dsimp [S, scoreStatNormal]
    rw [hscore_num_sse]
    congr 1
    dsimp [σtildeSq, σhatSq]
    field_simp [hn_rpos.ne']
  have hS_psi : S = ψ F := by
    rw [hS_sigma]
    dsimp [ψ, F, fStatMatrix, σtildeSq, σhatSq]
    set sse_t := Ch03.olsSSE X Y βtilde
    set sse_h := Ch03.olsSSE X Y βhat
    have hsse_t_pos : 0 < sse_t := lt_of_lt_of_le hsse_hat_pos hsse_tilde_ge
    have hden_psi : ((n : ℝ) - (k : ℝ)) +
        (q : ℝ) * ((sse_t - sse_h) / ((q : ℝ) * (sse_h / ((n : ℝ) - (k : ℝ))))) =
        ((n : ℝ) - (k : ℝ)) * sse_t / sse_h := by
      field_simp [hq_rpos.ne', hsse_hat_pos.ne', hnk_pos.ne']
      ring
    rw [hden_psi]
    field_simp [hn_rpos.ne', hsse_t_pos.ne', hsse_hat_pos.ne', hnk_pos.ne', hq_rpos.ne']
  have hpsi_mono : StrictMonoOn ψ (Set.Ici 0) := by
    intro u₁ hu₁ u₂ hu₂ hlt
    dsimp [ψ]
    have hd1 : 0 < ((n : ℝ) - (k : ℝ)) + (q : ℝ) * u₁ := by
      nlinarith [mem_Ici.mp hu₁]
    have hd2 : 0 < ((n : ℝ) - (k : ℝ)) + (q : ℝ) * u₂ := by
      nlinarith [mem_Ici.mp hu₂]
    rw [div_lt_div_iff₀ hd1 hd2]
    have hdiff : (n : ℝ) * (q : ℝ) * u₂ * (((n : ℝ) - (k : ℝ)) + (q : ℝ) * u₁) -
        (n : ℝ) * (q : ℝ) * u₁ * (((n : ℝ) - (k : ℝ)) + (q : ℝ) * u₂) =
        (n : ℝ) * (q : ℝ) * ((n : ℝ) - (k : ℝ)) * (u₂ - u₁) := by ring
    have hpos : 0 < (n : ℝ) * (q : ℝ) * ((n : ℝ) - (k : ℝ)) * (u₂ - u₁) :=
      mul_pos (mul_pos (mul_pos hn_rpos hq_rpos) hnk_pos) (sub_pos.mpr hlt)
    linarith
  refine ⟨hderivs, hσtilde_pos, hF_nn, hS_wald, hS_sigma, hS_psi, hpsi_mono, fun c_F hc_F => ?_⟩
  rw [hS_psi]
  exact hpsi_mono.lt_iff_lt hc_F hF_nn

/-- ECON Result (9.16 score and F test equivalence).
Deterministic finite-sample ordering `S ≤ LR ≤ W⁰_MLE` at the linear CLS fit, where
`LR = n log(σ̃² / σ̂²)` and `W⁰_MLE = n (σ̃² - σ̂²) / σ̂²` (from `t / (1 + t) ≤ log (1 + t) ≤ t`). -/
theorem result_9_16_score_f_test_equivalence_lr_order {n k q : ℕ}
    {X : Matrix (Fin n) (Fin k) ℝ} {Y : Fin n → ℝ}
    {R : Matrix (Fin k) (Fin q) ℝ} (c : Fin q → ℝ)
    (hkn : k < n) (hq : 0 < q) (hX : X.rank = k) (hR : R.rank = q)
    (hσhat : 0 < (n : ℝ)⁻¹ * Ch03.olsSSE X Y (Ch03.olsCoef X Y)) :
    let σhatSq : ℝ := (n : ℝ)⁻¹ * Ch03.olsSSE X Y (Ch03.olsCoef X Y)
    let σtildeSq : ℝ := (n : ℝ)⁻¹ * Ch03.olsSSE X Y (Ch08.clsBeta X Y R c)
    let S : ℝ := scoreStatNormal X (Ch08.clsResid X Y R c) σtildeSq
    let LR : ℝ := (n : ℝ) * Real.log (σtildeSq / σhatSq)
    let W_mle : ℝ := (n : ℝ) * (σtildeSq - σhatSq) / σhatSq
    S ≤ LR ∧ LR ≤ W_mle := by
  dsimp only
  have h := result_9_16_score_f_test_equivalence c hkn hq hX hR hσhat
  dsimp only at h
  obtain ⟨-, hσt, -, -, hSσ, -⟩ := h
  rw [hSσ]
  set a : ℝ := (n : ℝ)⁻¹ * Ch03.olsSSE X Y (Ch03.olsCoef X Y) with ha_def
  set b : ℝ := (n : ℝ)⁻¹ * Ch03.olsSSE X Y (Ch08.clsBeta X Y R c) with hb_def
  have hx : 0 < b / a := div_pos hσt hσhat
  have h1 := Real.one_sub_inv_le_log_of_pos hx
  have h2 := Real.log_le_sub_one_of_pos hx
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  constructor
  · have e : (n : ℝ) * (b - a) / b = n * (1 - (b / a)⁻¹) := by
      rw [inv_div, one_sub_div hσt.ne', mul_div_assoc]
    rw [e]
    exact mul_le_mul_of_nonneg_left h1 hn
  · have e : (n : ℝ) * (b - a) / a = n * (b / a - 1) := by
      rw [div_sub_one hσhat.ne', mul_div_assoc]
    rw [e]
    exact mul_le_mul_of_nonneg_left h2 hn

/-! ### Result (9.17 invariance of minimum distance tests) -/

/-- ECON Result (9.17 invariance of minimum distance tests).
If two constraint formulations `r₁(b) = θ₁` and `r₂(b) = θ₂` (possibly nonlinear and of different
dimensions) define the same null parameter subset `{b | r₁ b = θ₁} = {b | r₂ b = θ₂}`, then the
minimum distance test statistics `mdStatInf n What bhat` coincide identically for every sample size
`n`, weighting matrix `What`, and unconstrained estimator `bhat` (specializing in particular to
`J*` and `J⁰`). -/
theorem result_9_17_invariance_minimum_distance_tests
    {k : ℕ} {α₁ α₂ : Type*}
    {r₁ : EuclideanSpace ℝ (Fin k) → α₁} {θ₁ : α₁}
    {r₂ : EuclideanSpace ℝ (Fin k) → α₂} {θ₂ : α₂}
    (hset : {b : EuclideanSpace ℝ (Fin k) | r₁ b = θ₁} =
      {b : EuclideanSpace ℝ (Fin k) | r₂ b = θ₂})
    (n : ℕ) (What : Matrix (Fin k) (Fin k) ℝ) (bhat : EuclideanSpace ℝ (Fin k)) :
    mdStatInf n What bhat {b | r₁ b = θ₁} = mdStatInf n What bhat {b | r₂ b = θ₂} := by
  rw [hset]

end Hansen_METRICS.Ch09
