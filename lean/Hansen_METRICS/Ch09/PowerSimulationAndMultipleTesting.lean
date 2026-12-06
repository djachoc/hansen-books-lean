import Hansen_METRICS.Ch09.NullTestsAndEquivalences
import Hansen_PSE.Common.NoncentralChiSq
import Hansen_PSE.Ch09.LindebergAndMultivariate
import Hansen_PSE.Ch09.UniformIntegrabilityAndMoments
import Mathlib.Probability.Moments.Variance

/-!
ECON Chapter 9, Part 2: Monte Carlo Precision, Test Inversion, Bonferroni Multiple Testing, Fixed-Alternative Consistency, and Pitman Local Asymptotic Power.

Formalizes Sections 9.18-9.23 of Bruce E. Hansen (2022), *Econometrics*.
Core definitions (`invertedConfSet`, `TendstoInProbAtTop`, `TendstoInProbAtBot`,
  `LocalAlternativeArray`).
`result_9_18_precision_simulated_rejection_probabilities`
  (`Result (9.18 precision of simulated rejection probabilities)`),
`result_9_19_coverage_inverted_test` (`Result (9.19 coverage of an inverted test)`),
`result_9_20_bonferroni_correction` (`Result (9.20 Bonferroni correction)`),
`theorem_9_8` (`Theorem 9.8`),
`theorem_9_9` (`Theorem 9.9`),
`result_9_22_standardized_local_departure` (`Result (9.22 standardized local departure)`),
`theorem_9_10` (`Theorem 9.10`),
`theorem_9_11` (`Theorem 9.11`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Matrix Real Finset
open scoped ENNReal NNReal Topology RealInnerProductSpace Matrix.Norms.Frobenius

namespace Hansen_METRICS.Ch09

open Hansen_PSE.Common

/-! ### Core Definitions (Sections 9.19-9.23) -/

/-- ECON Definition (9.19 test statistic inversion).
Confidence set `Ĉ(ω) = {θ | T(ω, θ) ≤ c}` obtained by inverting the acceptance region of a
parameterized test statistic `T(ω, θ)` at critical value `c`. -/
def invertedConfSet {Ω Θ : Type*} (T : Ω → Θ → ℝ) (c : ℝ) (ω : Ω) : Set Θ :=
  {θ | T ω θ ≤ c}

/-- ECON Definition 9.4.
Divergence in probability to `+∞`: `T_n →p +∞` iff `∀ M : ℝ, P_n[T_n ≤ M] → 0` as `n → ∞`. -/
def TendstoInProbAtTop {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) (T : ℕ → Ω → ℝ) : Prop :=
  ∀ M : ℝ, Tendsto (fun n => (P n).real {ω | T n ω ≤ M}) atTop (𝓝 0)

/-- ECON Definition 9.4.
Divergence in probability to `-∞`: `T_n →p -∞` iff `∀ M : ℝ, P_n[-M ≤ T_n] → 0` as `n → ∞`. -/
def TendstoInProbAtBot {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) (T : ℕ → Ω → ℝ) : Prop :=
  ∀ M : ℝ, Tendsto (fun n => (P n).real {ω | -M ≤ T n ω}) atTop (𝓝 0)

/-- ECON Definition (9.23 vector local alternatives).
Row-wise i.i.d. regression triangular array `(Y_{n,i}, X_{n,i}, e_{n,i})` along Pitman local
alternatives `r(β_n) = θ₀ + n^{-1/2} h` (`√n(β_n - β₀) → d`), with `E_n[X_{n,0} e_{n,0}] = 0`,
uniform integrability of `‖X_{n,0}‖⁴ + e_{n,0}⁴`, `Q_n → Q ≻ 0`, `Ω_n → Ω_mat`, and `r`
continuously differentiable near `β₀` with `(gradTransposed r β₀).rank = q`. -/
structure LocalAlternativeArray {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {k q : ℕ}
    (Y_arr : ℕ → ℕ → Ω → ℝ)
    (X_arr : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (e_arr : ℕ → ℕ → Ω → ℝ)
    (β_seq : ℕ → EuclideanSpace ℝ (Fin k))
    (β₀ d : EuclideanSpace ℝ (Fin k))
    (Q Ω_mat : Matrix (Fin k) (Fin k) ℝ)
    (r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q))
    (θ₀ h : EuclideanSpace ℝ (Fin q)) : Prop where
  measurable_X : ∀ n i, Measurable (X_arr n i)
  measurable_e : ∀ n i, Measurable (e_arr n i)
  indep_row : ∀ n : ℕ,
    iIndepFun (fun i : Fin n => fun ω => (e_arr n i.1 ω, X_arr n i.1 ω)) P
  ident_row : ∀ (n i : ℕ), i < n →
    IdentDistrib (fun ω => (e_arr n i ω, X_arr n i ω))
      (fun ω => (e_arr n 0 ω, X_arr n 0 ω)) P P
  linear_eq : ∀ n i ω, Y_arr n i ω = ⟪X_arr n i ω, β_seq n⟫ + e_arr n i ω
  orthog : ∀ n (a : Fin k), ∫ ω, X_arr n 0 ω a * e_arr n 0 ω ∂P = 0
  uniformIntegrable_fourth :
    UniformIntegrable (fun n ω => ‖X_arr n 0 ω‖ ^ 4 + (e_arr n 0 ω) ^ 4) 1 P
  posDef_Q : Q.PosDef
  tendsto_Q : Tendsto (fun n => Ch07.popGram P (X_arr n 0)) atTop (𝓝 Q)
  tendsto_Ω : Tendsto
    (fun n => Matrix.of fun a b => ∫ ω, X_arr n 0 ω a * X_arr n 0 ω b * (e_arr n 0 ω) ^ 2 ∂P)
    atTop (𝓝 Ω_mat)
  local_r : ∀ᶠ n : ℕ in atTop, r (β_seq n) = θ₀ + (Real.sqrt (n : ℝ))⁻¹ • h
  tendsto_local_beta : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) • (β_seq n - β₀)) atTop (𝓝 d)
  measurable_r : Measurable r
  contDiffAt_r : ContDiffAt ℝ 1 r β₀
  rank_R : (Ch07.gradTransposed r β₀).rank = q

/-! ### Module-Local Internal Helpers -/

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

private lemma map_map_aemeasurable_ch09 {Ω β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] [MeasurableSpace γ] {μ : Measure Ω} {f : Ω → β} {g : β → γ}
    (hg : Measurable g) (hf : AEMeasurable f μ) :
    (μ.map f).map g = μ.map (g ∘ f) := by
  ext s hs
  rw [Measure.map_apply hg hs, Measure.map_apply_of_aemeasurable hf (hg hs),
    Measure.map_apply_of_aemeasurable (hg.comp_aemeasurable hf) hs, Set.preimage_comp]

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

/-! ### Result (9.18 precision of simulated rejection probabilities) -/

/-- ECON Result (9.18 precision of simulated rejection probabilities).
Across `B` (`0 < B`) independent and identically distributed Monte Carlo simulation replications
`T_b` (`b < B`), the simulated rejection indicators `I_b = 1{c ≤ T_b}` (e.g. `c = 1.96`) and
sample rejection frequency `P̂ = B⁻¹ ∑_{b < B} I_b` satisfy `E[P̂] = p` and
`Var[P̂] = p * (1 - p) / B` (hence standard error `√(Var[P̂]) = √(p * (1 - p) / B)`), where
`p = P.real {ω | c ≤ T 0 ω}`. -/
theorem result_9_18_precision_simulated_rejection_probabilities
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℕ} (hB : 0 < B)
    {T : ℕ → Ω → ℝ} (hT_meas : ∀ b, Measurable (T b))
    (hindep : iIndepFun T P)
    (hident : ∀ b : ℕ, IdentDistrib (T b) (T 0) P P)
    (c : ℝ := (196 : ℝ) / 100) :
    let I : ℕ → Ω → ℝ := fun b => ({ω | c ≤ T b ω}).indicator (fun _ => (1 : ℝ))
    let Phat : Ω → ℝ := fun ω => (B : ℝ)⁻¹ * ∑ b ∈ Finset.range B, I b ω
    let p : ℝ := P.real {ω | c ≤ T 0 ω}
    (∫ ω, Phat ω ∂P) = p ∧
      Var[Phat; P] = p * (1 - p) / (B : ℝ) ∧
      Real.sqrt (Var[Phat; P]) = Real.sqrt (p * (1 - p) / (B : ℝ)) := by
  dsimp only
  have hB_rpos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  let g_ind : ℝ → ℝ := (Set.Ici c).indicator (fun _ => (1 : ℝ))
  have hg_meas : Measurable g_ind := measurable_const.indicator measurableSet_Ici
  let I : ℕ → Ω → ℝ := fun b => ({ω | c ≤ T b ω}).indicator (fun _ => (1 : ℝ))
  have hI_eq_comp : ∀ b, I b = g_ind ∘ T b := by
    intro b; ext ω
    by_cases h : c ≤ T b ω <;> simp [I, g_ind, h]
  have hI_meas : ∀ b, Measurable (I b) := fun b => by
    rw [hI_eq_comp b]; exact hg_meas.comp (hT_meas b)
  have hI_L2 : ∀ b, MemLp (I b) 2 P := fun b => by
    refine memLp_of_bounded (a := 0) (b := 1) (ae_of_all P fun ω => ?_)
      (hI_meas b).aestronglyMeasurable 2
    by_cases h : c ≤ T b ω <;> simp [I, h]
  set p : ℝ := P.real {ω | c ≤ T 0 ω}
  have hp_prob_b : ∀ b, P.real {ω | c ≤ T b ω} = p := by
    intro b
    have hm : P (T b ⁻¹' Ici c) = P (T 0 ⁻¹' Ici c) :=
      (hident b).measure_mem_eq measurableSet_Ici
    simp only [p, measureReal_def]
    exact congrArg ENNReal.toReal hm
  have hI_mean : ∀ b, (∫ ω, I b ω ∂P) = p := by
    intro b
    have hm : MeasurableSet {ω : Ω | c ≤ T b ω} := (hT_meas b) measurableSet_Ici
    rw [show I b = {ω : Ω | c ≤ T b ω}.indicator (fun _ => (1 : ℝ)) from rfl,
      integral_indicator_const (1 : ℝ) hm, smul_eq_mul, mul_one]
    exact hp_prob_b b
  have hI_sq : ∀ b, (I b) ^ 2 = I b := by
    intro b; ext ω
    by_cases h : c ≤ T b ω <;> simp [I, h]
  have hI_var : ∀ b, Var[I b; P] = p * (1 - p) := by
    intro b
    rw [variance_eq_sub (hI_L2 b), hI_sq b, hI_mean b]
    ring
  -- Mean of Phat
  have hmean_Phat : (∫ ω, (B : ℝ)⁻¹ * ∑ b ∈ Finset.range B, I b ω ∂P) = p := by
    rw [integral_const_mul,
      integral_finsetSum (Finset.range B) fun b _ => (hI_L2 b).integrable one_le_two]
    simp only [hI_mean, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hB_rpos.ne']
  -- Variance of Phat
  have hI_indep : Pairwise fun b₁ b₂ => IndepFun (I b₁) (I b₂) P := by
    intro b₁ b₂ hne
    rw [hI_eq_comp b₁, hI_eq_comp b₂]
    exact (hindep.indepFun hne).comp hg_meas hg_meas
  have hvar_Phat : Var[fun ω => (B : ℝ)⁻¹ * ∑ b ∈ Finset.range B, I b ω; P] =
      p * (1 - p) / (B : ℝ) := by
    have hsum_fn : (fun ω => (B : ℝ)⁻¹ * ∑ b ∈ Finset.range B, I b ω) =
        (B : ℝ)⁻¹ • ∑ b ∈ Finset.range B, I b := by
      ext ω; simp [Finset.sum_apply]
    rw [hsum_fn, variance_smul, IndepFun.variance_sum (fun b _ => hI_L2 b)
      (fun b₁ _ b₂ _ hne => hI_indep hne)]
    simp only [hI_var, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hB_rpos.ne']
  exact ⟨hmean_Phat, hvar_Phat, congrArg Real.sqrt hvar_Phat⟩

/-! ### Result (9.19 coverage of an inverted test) -/

/-- ECON Result (9.19 coverage of an inverted test).
For the inverted confidence set `Ĉ(ω) = invertedConfSet T c ω = {θ | T(ω, θ) ≤ c}`:
1. `{ω | θ ∈ Ĉ(ω)} = {ω | T(ω, θ) ≤ c}` holds identically, and
2. whenever `{ω | c < T(ω, θ)}` is measurable, `P {ω | θ ∈ Ĉ(ω)} = 1 - P {ω | c < T(ω, θ)}` and
   `P.real {ω | θ ∈ Ĉ(ω)} = 1 - P.real {ω | c < T(ω, θ)}`. -/
theorem result_9_19_coverage_inverted_test
    {Ω Θ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (T : Ω → Θ → ℝ) (c : ℝ) (θ : Θ) :
    {ω : Ω | θ ∈ invertedConfSet T c ω} = {ω : Ω | T ω θ ≤ c} ∧
      (MeasurableSet {ω : Ω | c < T ω θ} →
        P {ω : Ω | θ ∈ invertedConfSet T c ω} = 1 - P {ω : Ω | c < T ω θ} ∧
          P.real {ω : Ω | θ ∈ invertedConfSet T c ω} = 1 - P.real {ω : Ω | c < T ω θ}) := by
  refine ⟨rfl, fun hm => ?_⟩
  have hcompl : {ω : Ω | θ ∈ invertedConfSet T c ω} = {ω : Ω | c < T ω θ}ᶜ := by
    ext ω; simp [invertedConfSet, not_lt]
  rw [hcompl]
  exact ⟨prob_compl_eq_one_sub hm, probReal_compl_eq_one_sub hm⟩

/-! ### Result (9.20 Bonferroni correction) -/

/-- ECON Result (9.20 Bonferroni correction).
For a fixed finite family of `k` (`0 < k`) tests with p-values `p_{n,j}` (`j : Fin k`), if
`lim_{n → ∞} P.real {ω | p n j ω < u} = u` for every `j : Fin k` and `u ∈ {α, α / k}` (`0 ≤ α`),
then:
1. `limsup_{n → ∞} P.real {ω | min_j p_{n,j}(ω) < α} ≤ k * α`, and
2. `limsup_{n → ∞} P.real {ω | min_j p_{n,j}(ω) < α / k} ≤ α`. -/
theorem result_9_20_bonferroni_correction
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ} (hk : 0 < k)
    {p : ℕ → Fin k → Ω → ℝ}
    {α : ℝ}
    (hlim_α : ∀ j : Fin k, Tendsto (fun n => P.real {ω | p n j ω < α}) atTop (𝓝 α))
    (hlim_bonf : ∀ j : Fin k,
      Tendsto (fun n => P.real {ω | p n j ω < α / (k : ℝ)}) atTop (𝓝 (α / (k : ℝ)))) :
    let hne : (Finset.univ : Finset (Fin k)).Nonempty :=
      ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    Filter.limsup
        (fun n => P.real {ω | Finset.inf' Finset.univ hne (fun j => p n j ω) < α})
        atTop ≤ (k : ℝ) * α ∧
      Filter.limsup
        (fun n => P.real {ω | Finset.inf' Finset.univ hne (fun j => p n j ω) < α / (k : ℝ)})
        atTop ≤ α := by
  dsimp only
  set hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have hbonf_gen : ∀ u : ℝ,
      (∀ j : Fin k, Tendsto (fun n => P.real {ω | p n j ω < u}) atTop (𝓝 u)) →
      Filter.limsup
        (fun n => P.real {ω | Finset.inf' Finset.univ hne (fun j => p n j ω) < u})
        atTop ≤ (k : ℝ) * u := by
    intro u hlim_u
    let a_seq : ℕ → ℝ :=
      fun n => P.real {ω | Finset.inf' Finset.univ hne (fun j => p n j ω) < u}
    let b_seq : ℕ → ℝ := fun n => ∑ j : Fin k, P.real {ω | p n j ω < u}
    have hle : ∀ n, a_seq n ≤ b_seq n := by
      intro n
      have hset : {ω : Ω | Finset.inf' Finset.univ hne (fun j => p n j ω) < u} =
          ⋃ j ∈ (Finset.univ : Finset (Fin k)), {ω : Ω | p n j ω < u} := by
        ext ω
        simp [Finset.inf'_lt_iff]
      dsimp [a_seq, b_seq]
      rw [hset]
      exact measureReal_biUnion_finset_le Finset.univ (fun j => {ω | p n j ω < u})
    have hb_lim : Tendsto b_seq atTop (𝓝 ((k : ℝ) * u)) := by
      have hs := tendsto_finsetSum (Finset.univ : Finset (Fin k)) fun j _ => hlim_u j
      simpa [b_seq, Finset.sum_const, Fintype.card_fin, nsmul_eq_mul] using hs
    have ha_cobdd : IsCoboundedUnder (· ≤ ·) atTop a_seq :=
      IsCoboundedUnder.of_frequently_ge (Frequently.of_forall fun _ => measureReal_nonneg)
    have hls_le := Filter.limsup_le_limsup (Eventually.of_forall hle) ha_cobdd
      hb_lim.isBoundedUnder_le
    rwa [hb_lim.limsup_eq] at hls_le
  refine ⟨hbonf_gen α hlim_α, ?_⟩
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have h2 := hbonf_gen (α / (k : ℝ)) hlim_bonf
  rwa [mul_div_cancel₀ _ hk_ne] at h2

/-- ECON Result (9.20 Bonferroni correction).
Strong familywise error control under arbitrary dependence: for any fixed set `I₀` of true
nulls among `k` tests and any threshold `u`, if `limsup_n P[p_{n,j} < u] ≤ u` for every
`j ∈ I₀`, then `limsup_n P[∃ j ∈ I₀, p_{n,j} < u] ≤ |I₀| * u`. No independence and no
measurability of the p-values is required. -/
theorem result_9_20_bonferroni_correction_strong
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ} {p : ℕ → Fin k → Ω → ℝ} {u : ℝ} (I₀ : Finset (Fin k))
    (hlimsup : ∀ j ∈ I₀,
      Filter.limsup (fun n => P.real {ω | p n j ω < u}) atTop ≤ u) :
    Filter.limsup (fun n => P.real {ω | ∃ j ∈ I₀, p n j ω < u}) atTop ≤ (I₀.card : ℝ) * u := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set m : ℝ := (I₀.card : ℝ)
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  set ε' : ℝ := ε / (m + 1)
  have hε' : 0 < ε' := div_pos hε (by linarith)
  have hbdd : ∀ j : Fin k, IsBoundedUnder (· ≤ ·) atTop (fun n => P.real {ω | p n j ω < u}) :=
    fun j => isBoundedUnder_of_eventually_le (a := 1) (Eventually.of_forall fun _ => measureReal_le_one)
  have hev : ∀ᶠ n in atTop, ∀ j ∈ I₀, P.real {ω | p n j ω < u} < u + ε' :=
    (Filter.eventually_all_finset I₀).mpr fun j hj =>
      Filter.eventually_lt_add_pos_of_limsup_le (hbdd j) (hlimsup j hj) hε'
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop
      (fun n => P.real {ω | ∃ j ∈ I₀, p n j ω < u}) :=
    IsCoboundedUnder.of_frequently_ge (Frequently.of_forall fun _ => measureReal_nonneg)
  refine Filter.limsup_le_of_le hcobdd (hev.mono fun n hn => ?_)
  have hset : {ω | ∃ j ∈ I₀, p n j ω < u} = ⋃ j ∈ I₀, {ω | p n j ω < u} := by
    ext ω; simp
  calc P.real {ω | ∃ j ∈ I₀, p n j ω < u}
      ≤ ∑ j ∈ I₀, P.real {ω | p n j ω < u} := by
        rw [hset]; exact measureReal_biUnion_finset_le I₀ (fun j => {ω | p n j ω < u})
    _ ≤ ∑ _j ∈ I₀, (u + ε') := Finset.sum_le_sum fun j hj => (hn j hj).le
    _ = m * u + m * ε' := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ m * u + ε := by
        have : m * ε' ≤ ε := by
          rw [show m * ε' = ε * (m / (m + 1)) by simp only [ε']; ring]
          have hfrac : m / (m + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          nlinarith
        linarith

/-- ECON Result (9.20 Bonferroni correction).
Bonferroni strong familywise error control at level `α ≥ 0`: if `limsup_n P[p_{n,j} < α / k] ≤ α / k`
for every true null `j ∈ I₀ ⊆ {0, …, k-1}`, then the asymptotic probability of falsely rejecting
at least one true null with the rule `p_{n,j} < α / k` is at most `α`, under arbitrary
dependence among the p-values. -/
theorem result_9_20_bonferroni_correction_fwer
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ} {p : ℕ → Fin k → Ω → ℝ} {α : ℝ} (hα : 0 ≤ α) (I₀ : Finset (Fin k))
    (hlimsup : ∀ j ∈ I₀,
      Filter.limsup (fun n => P.real {ω | p n j ω < α / (k : ℝ)}) atTop ≤ α / (k : ℝ)) :
    Filter.limsup (fun n => P.real {ω | ∃ j ∈ I₀, p n j ω < α / (k : ℝ)}) atTop ≤ α := by
  refine (result_9_20_bonferroni_correction_strong I₀ hlimsup).trans ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [hα]
  · have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hcard : (I₀.card : ℝ) ≤ k := by
      exact_mod_cast (Finset.card_le_univ I₀).trans (by simp)
    calc (I₀.card : ℝ) * (α / k) ≤ (k : ℝ) * (α / k) :=
          mul_le_mul_of_nonneg_right hcard (div_nonneg hα hk'.le)
      _ = α := mul_div_cancel₀ α hk'.ne'

/-! ### Theorem 9.8 -/

/-- ECON Theorem 9.8.
Divergence in Probability and Consistency of the Two-Sided t-Test Against Fixed Alternatives:
under `Assumption7_2 P Y X`, measurable `r : ℝ^k → ℝ^1`, `Assumption7_3 r β`,
`Assumption7_4 P (Y 0) (X 0) r`, `Vhat →p V_β`, and fixed alternative `r(β) 0 ≠ θ₀`:
1. `|tStatisticGen Vhat Y X r θ₀| →p +∞` (`TendstoInProbAtTop`), and
2. for every finite critical value `c : ℝ`, `P.real {ω | c < |tStatisticGen Vhat Y X r θ₀ n ω|} → 1`. -/
theorem theorem_9_8 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h2 : Ch07.Assumption7_2 P Y X)
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin 1)} (hr_meas : Measurable r)
    (h3 : Ch07.Assumption7_3 r (Ch07.projCoef P (Y 0) (X 0)))
    (h4 : Ch07.Assumption7_4 P (Y 0) (X 0) r)
    {Vhat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ}
    (hV_aem : ∀ n, AEMeasurable (Vhat n) P)
    (hV_inm : TendstoInMeasure P Vhat atTop (fun _ => Ch07.asympVarBeta P (Y 0) (X 0)))
    {θ₀ : ℝ} (hH1 : r (Ch07.projCoef P (Y 0) (X 0)) 0 ≠ θ₀) :
    TendstoInProbAtTop (fun _ => P) (fun n ω => |tStatisticGen Vhat Y X r θ₀ n ω|) ∧
      ∀ c : ℝ, Tendsto (fun n => P.real {ω | c < |tStatisticGen Vhat Y X r θ₀ n ω|})
        atTop (𝓝 1) := by
  set β := Ch07.projCoef P (Y 0) (X 0)
  set θ := r β 0
  set Δ : ℝ := |θ - θ₀|
  have hΔ_pos : 0 < Δ := abs_pos.mpr (sub_ne_zero.mpr hH1)
  set Vθ : ℝ := Ch07.asympVarTheta P (Y 0) (X 0) r 0 0
  have hVθ_pos : 0 < Vθ := (posDef_fin_one_iff_ch09 _).mp h4.posDef_Vθ
  -- Consistency r(β̂) 0 →p θ and V̂_θ 0 0 →p Vθ
  have hθ_inm : TendstoInMeasure P (fun n ω => r (Ch07.olsEstimator Y X n ω) 0) atTop
      (fun _ => θ) := by
    have hr_inm := Ch07.theorem_7_8 h2.toAssumption7_1 h3.differentiableAt.continuousAt
    exact (tendstoInMeasure_euclideanSpace_iff_coord.mp hr_inm) 0
  have hVθ_inm : TendstoInMeasure P (fun n ω => varHatThetaGen Vhat Y X r n ω 0 0) atTop
      (fun _ => Vθ) :=
    (Ch07.tendstoInMeasure_matrix_iff_entry.mp (tendstoInMeasure_varHatThetaGen h2 h3 hV_inm)) 0 0
  have hdiv_prob : TendstoInProbAtTop (fun _ => P)
      (fun n ω => |tStatisticGen Vhat Y X r θ₀ n ω|) := by
    intro M
    set M_p : ℝ := max M 1
    have hMp_pos : 0 < M_p := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    -- Show P {|T| ≤ M} → 0 in ENNReal, then toReal
    have henn : Tendsto (fun n => P {ω | |tStatisticGen Vhat Y X r θ₀ n ω| ≤ M}) atTop (𝓝 0) := by
      have hb1 := (tendstoInMeasure_iff_norm.mp hθ_inm) (Δ / 2) (half_pos hΔ_pos)
      have hb2 := (tendstoInMeasure_iff_norm.mp hVθ_inm) (Vθ / 2) (half_pos hVθ_pos)
      have hbsum : Tendsto (fun n =>
          P {ω | Δ / 2 ≤ ‖r (Ch07.olsEstimator Y X n ω) 0 - θ‖} +
            P {ω | Vθ / 2 ≤ ‖varHatThetaGen Vhat Y X r n ω 0 0 - Vθ‖}) atTop (𝓝 0) := by
        simpa using hb1.add hb2
      obtain ⟨N_big, hN_big⟩ := exists_nat_gt (8 * Vθ * M_p ^ 2 / Δ ^ 2)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbsum
        (Eventually.of_forall fun _ => zero_le) ?_
      filter_upwards [eventually_ge_atTop (max N_big 1)] with n hn
      refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred, not_or, not_le, Real.norm_eq_abs] at hnot hω
      obtain ⟨hθ_lt, hV_lt⟩ := hnot
      have hn1 : 1 ≤ n := (le_max_right N_big 1).trans hn
      have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hn_gt : 8 * Vθ * M_p ^ 2 / Δ ^ 2 < (n : ℝ) :=
        lt_of_lt_of_le hN_big (Nat.cast_le.mpr ((le_max_left N_big 1).trans hn))
      have hVhat_pos : 0 < varHatThetaGen Vhat Y X r n ω 0 0 := by
        linarith [(abs_lt.mp hV_lt).1, hVθ_pos]
      have hVhat_ub : varHatThetaGen Vhat Y X r n ω 0 0 < 2 * Vθ := by
        linarith [(abs_lt.mp hV_lt).2, hVθ_pos]
      have hnum_lb : Δ / 2 ≤ |r (Ch07.olsEstimator Y X n ω) 0 - θ₀| := by
        have htri : |θ - θ₀| ≤ |r (Ch07.olsEstimator Y X n ω) 0 - θ₀| +
            |r (Ch07.olsEstimator Y X n ω) 0 - θ| := by
          have heq : θ - θ₀ = (r (Ch07.olsEstimator Y X n ω) 0 - θ₀) -
              (r (Ch07.olsEstimator Y X n ω) 0 - θ) := by ring
          rw [heq]; exact abs_sub _ _
        linarith
      have hse_pos : 0 < stdErrorGen Vhat Y X r n ω :=
        Real.sqrt_pos.mpr (mul_pos (inv_pos.mpr hn_rpos) hVhat_pos)
      have hse_sq : (stdErrorGen Vhat Y X r n ω) ^ 2 ≤ 2 * Vθ / (n : ℝ) := by
        dsimp [stdErrorGen]
        rw [Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hn_rpos.le) hVhat_pos.le), div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left hVhat_ub.le (inv_nonneg.mpr hn_rpos.le)
      -- Compare squares: |T|² = |θ̂ - θ₀|² / se² ≥ (Δ/2)² / (2 Vθ / n) = n Δ² / (8 Vθ) > M_p²
      have hT_sq_gt : M_p ^ 2 < |tStatisticGen Vhat Y X r θ₀ n ω| ^ 2 := by
        dsimp [tStatisticGen]
        rw [abs_div, abs_of_pos hse_pos, div_pow, lt_div_iff₀ (sq_pos_of_pos hse_pos)]
        have h1 : M_p ^ 2 * (stdErrorGen Vhat Y X r n ω) ^ 2 ≤ M_p ^ 2 * (2 * Vθ / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hse_sq (sq_nonneg M_p)
        have h2 : M_p ^ 2 * (2 * Vθ / (n : ℝ)) < (Δ / 2) ^ 2 := by
          rw [mul_div_assoc', div_lt_iff₀ hn_rpos]
          have hm := (div_lt_iff₀ (sq_pos_of_pos hΔ_pos)).mp hn_gt
          nlinarith
        have h3 : (Δ / 2) ^ 2 ≤ |r (Ch07.olsEstimator Y X n ω) 0 - θ₀| ^ 2 :=
          pow_le_pow_left₀ (by positivity) hnum_lb 2
        linarith
      have hT_gt : M_p < |tStatisticGen Vhat Y X r θ₀ n ω| := by
        have habs := sq_lt_sq.mp hT_sq_gt
        rwa [abs_of_pos hMp_pos, abs_abs] at habs
      have hM_le : M ≤ M_p := le_max_left M 1
      linarith
    simpa [Measure.real, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp henn
  refine ⟨hdiv_prob, fun c => ?_⟩
  -- Deduce P.real {c < |T|} = 1 - P.real {|T| ≤ c} → 1 using AEMeasurable |T|
  have hT_abs_aem : ∀ n, AEMeasurable (fun ω => |tStatisticGen Vhat Y X r θ₀ n ω|) P := by
    intro n
    have hnum_aem := (((PiLp.continuous_apply 2 _ 0).measurable.comp hr_meas).comp_aemeasurable
      (aemeasurable_olsEstimator_ch09 h2 n)).sub_const θ₀
    have hV_aem_00 : AEMeasurable (fun ω => varHatThetaGen Vhat Y X r n ω 0 0) P := by
      have hols_aem := aemeasurable_olsEstimator_ch09 h2 n
      have hR_aem : ∀ a : Fin k,
          AEMeasurable (fun ω => Ch07.gradTransposed r (Ch07.olsEstimator Y X n ω) a 0) P :=
        fun a => (measurable_clmToMatrix_fderiv_apply r 0 a).comp_aemeasurable hols_aem
      simp only [varHatThetaGen, Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.aemeasurable_fun_sum Finset.univ fun b _ =>
        (Finset.aemeasurable_fun_sum Finset.univ fun a _ =>
          (hR_aem a).mul (aemeasurable_matrix_entry_ch09 (hV_aem n) a b)).mul (hR_aem b)
    exact (hnum_aem.div ((hV_aem_00.const_mul _).sqrt)).abs
  have hcompl_eq : ∀ n,
      P.real {ω | c < |tStatisticGen Vhat Y X r θ₀ n ω|} =
        1 - P.real {ω | |tStatisticGen Vhat Y X r θ₀ n ω| ≤ c} := by
    intro n
    have hnm : NullMeasurableSet {ω | c < |tStatisticGen Vhat Y X r θ₀ n ω|} P :=
      (hT_abs_aem n).nullMeasurable measurableSet_Ioi
    have hc_set : {ω | |tStatisticGen Vhat Y X r θ₀ n ω| ≤ c} =
        {ω | c < |tStatisticGen Vhat Y X r θ₀ n ω|}ᶜ := by
      ext ω; simp [not_lt]
    simp only [hc_set, measureReal_def]
    rw [prob_compl_eq_one_sub₀ hnm,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one, sub_sub_cancel]
  have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub (hdiv_prob c)
  rw [sub_zero] at hlim
  exact hlim.congr fun n => (hcompl_eq n).symm

/-- ECON Theorem 9.8.
One-sided consistency against fixed alternatives: under the hypotheses of `theorem_9_8`, if
`θ = r(β) > θ₀` then `T(θ₀) →p +∞` (`TendstoInProbAtTop`), and if `θ < θ₀` then
`T(θ₀) →p -∞` (`TendstoInProbAtBot`). -/
theorem theorem_9_8_one_sided {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {k : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h2 : Ch07.Assumption7_2 P Y X)
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin 1)} (hr_meas : Measurable r)
    (h3 : Ch07.Assumption7_3 r (Ch07.projCoef P (Y 0) (X 0)))
    (h4 : Ch07.Assumption7_4 P (Y 0) (X 0) r)
    {Vhat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ}
    (hV_aem : ∀ n, AEMeasurable (Vhat n) P)
    (hV_inm : TendstoInMeasure P Vhat atTop (fun _ => Ch07.asympVarBeta P (Y 0) (X 0)))
    {θ₀ : ℝ} :
    (θ₀ < r (Ch07.projCoef P (Y 0) (X 0)) 0 →
        TendstoInProbAtTop (fun _ => P) (tStatisticGen Vhat Y X r θ₀)) ∧
      (r (Ch07.projCoef P (Y 0) (X 0)) 0 < θ₀ →
        TendstoInProbAtBot (fun _ => P) (tStatisticGen Vhat Y X r θ₀)) := by
  set θ := r (Ch07.projCoef P (Y 0) (X 0)) 0 with hθ_def
  set θhat : ℕ → Ω → ℝ := fun n ω => r (Ch07.olsEstimator Y X n ω) 0 with hθhat_def
  have hθ_inm : TendstoInMeasure P θhat atTop (fun _ => θ) :=
    (tendstoInMeasure_euclideanSpace_iff_coord.mp
      (Ch07.theorem_7_8 h2.toAssumption7_1 h3.differentiableAt.continuousAt)) 0
  -- `P[ε ≤ |θ̂ - θ|] → 0` in real form
  have hdev : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => P.real {ω | ε ≤ dist (θhat n ω) θ}) atTop (𝓝 0) := by
    intro ε hε
    have h := (tendstoInMeasure_iff_dist.mp hθ_inm) ε hε
    have h' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    simpa [Function.comp_def, measureReal_def] using h'
  have hT_eq : ∀ n ω, tStatisticGen Vhat Y X r θ₀ n ω =
      (θhat n ω - θ₀) / stdErrorGen Vhat Y X r n ω := fun _ _ => rfl
  have hs_nn : ∀ n ω, 0 ≤ stdErrorGen Vhat Y X r n ω := fun _ _ => Real.sqrt_nonneg _
  refine ⟨fun hgt => ?_, fun hlt => ?_⟩
  · have habs := (theorem_9_8 h2 hr_meas h3 h4 hV_aem hV_inm (ne_of_gt hgt)).1
    intro M
    have hbad := hdev (θ - θ₀) (sub_pos.mpr hgt)
    have hsum := (habs M).add hbad
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => measureReal_nonneg) fun n => ?_
    refine (measureReal_mono (s₂ := {ω | |tStatisticGen Vhat Y X r θ₀ n ω| ≤ M} ∪
      {ω | θ - θ₀ ≤ dist (θhat n ω) θ}) fun ω hω => ?_).trans (measureReal_union_le _ _)
    simp only [Set.mem_ofPred_eq] at hω
    by_cases hpos : θ₀ < θhat n ω
    · left
      have hT0 : 0 ≤ tStatisticGen Vhat Y X r θ₀ n ω := by
        rw [hT_eq]; exact div_nonneg (by linarith) (hs_nn n ω)
      simp only [Set.mem_ofPred_eq, abs_of_nonneg hT0]
      exact hω
    · right
      simp only [Set.mem_ofPred_eq, Real.dist_eq]
      have hpos' : θhat n ω ≤ θ₀ := not_lt.mp hpos
      rw [abs_sub_comm]
      exact (by linarith : θ - θ₀ ≤ θ - θhat n ω).trans (le_abs_self _)
  · have habs := (theorem_9_8 h2 hr_meas h3 h4 hV_aem hV_inm (ne_of_lt hlt)).1
    intro M
    have hbad := hdev (θ₀ - θ) (sub_pos.mpr hlt)
    have hsum := (habs M).add hbad
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => measureReal_nonneg) fun n => ?_
    refine (measureReal_mono (s₂ := {ω | |tStatisticGen Vhat Y X r θ₀ n ω| ≤ M} ∪
      {ω | θ₀ - θ ≤ dist (θhat n ω) θ}) fun ω hω => ?_).trans (measureReal_union_le _ _)
    simp only [Set.mem_ofPred_eq] at hω
    by_cases hneg : θhat n ω < θ₀
    · left
      have hT0 : tStatisticGen Vhat Y X r θ₀ n ω ≤ 0 := by
        rw [hT_eq]
        have h0 : 0 ≤ (θ₀ - θhat n ω) / stdErrorGen Vhat Y X r n ω :=
          div_nonneg (by linarith) (hs_nn n ω)
        rw [show θhat n ω - θ₀ = -(θ₀ - θhat n ω) by ring, neg_div]
        linarith
      simp only [Set.mem_ofPred_eq, abs_of_nonpos hT0]
      linarith
    · right
      simp only [Set.mem_ofPred_eq, Real.dist_eq]
      have hneg' : θ₀ ≤ θhat n ω := not_lt.mp hneg
      exact (by linarith : θ₀ - θ ≤ θhat n ω - θ).trans (le_abs_self _)

/-! ### Theorem 9.9 -/

/-- ECON Theorem 9.9.
Divergence in Probability and Consistency of the Wald Test Against Fixed Alternatives:
under `Assumption7_2 P Y X`, measurable `r : ℝ^k → ℝ^q`, `Assumption7_3 r β`,
`Assumption7_4 P (Y 0) (X 0) r`, `Vhat →p V_β`, and fixed alternative `r(β) ≠ θ₀`:
1. `waldStatisticGen Vhat Y X r θ₀ →p +∞` (`TendstoInProbAtTop`), and
2. for every finite critical value `c : ℝ`, `P.real {ω | c < waldStatisticGen Vhat Y X r θ₀ n ω} → 1`. -/
theorem theorem_9_9 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k q : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h2 : Ch07.Assumption7_2 P Y X)
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)} (hr_meas : Measurable r)
    (h3 : Ch07.Assumption7_3 r (Ch07.projCoef P (Y 0) (X 0)))
    (h4 : Ch07.Assumption7_4 P (Y 0) (X 0) r)
    {Vhat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ}
    (hV_aem : ∀ n, AEMeasurable (Vhat n) P)
    (hV_inm : TendstoInMeasure P Vhat atTop (fun _ => Ch07.asympVarBeta P (Y 0) (X 0)))
    {θ₀ : EuclideanSpace ℝ (Fin q)} (hH1 : r (Ch07.projCoef P (Y 0) (X 0)) ≠ θ₀) :
    TendstoInProbAtTop (fun _ => P) (waldStatisticGen Vhat Y X r θ₀) ∧
      ∀ c : ℝ, Tendsto (fun n => P.real {ω | c < waldStatisticGen Vhat Y X r θ₀ n ω})
        atTop (𝓝 1) := by
  set β := Ch07.projCoef P (Y 0) (X 0)
  set θ := r β
  set Vθ := Ch07.asympVarTheta P (Y 0) (X 0) r
  have hdiff_ne : (θ - θ₀).ofLp ≠ 0 := by
    intro h0
    apply hH1
    ext j; exact sub_eq_zero.mp (congrFun h0 j)
  set μ : ℝ := (θ - θ₀).ofLp ⬝ᵥ (Vθ⁻¹ *ᵥ (θ - θ₀).ofLp)
  have hμ_pos : 0 < μ := by
    simpa [μ, star_trivial] using h4.posDef_Vθ.inv.dotProduct_mulVec_pos hdiff_ne
  -- Q_n := n⁻¹ W_n = (r(β̂) - θ₀)ᵀ V̂_θ⁻¹ (r(β̂) - θ₀) →p μ > 0
  have hr_inm := Ch07.theorem_7_8 h2.toAssumption7_1 h3.differentiableAt.continuousAt
  have hVθ_inv_inm : TendstoInMeasure P
      (fun n ω => (varHatThetaGen Vhat Y X r n ω)⁻¹) atTop (fun _ => Vθ⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
      (Ch07.continuousAt_inv_of_posDef h4.posDef_Vθ) (tendstoInMeasure_varHatThetaGen h2 h3 hV_inm)
  let Q_n : ℕ → Ω → ℝ := fun n ω =>
    (r (Ch07.olsEstimator Y X n ω) - θ₀).ofLp ⬝ᵥ
      ((varHatThetaGen Vhat Y X r n ω)⁻¹ *ᵥ (r (Ch07.olsEstimator Y X n ω) - θ₀).ofLp)
  have hQn_inm : TendstoInMeasure P Q_n atTop (fun _ => μ) := by
    let PQ := EuclideanSpace ℝ (Fin q) × Matrix (Fin q) (Fin q) ℝ
    let qMap : PQ → ℝ :=
      fun p => (p.1 - θ₀).ofLp ⬝ᵥ (p.2 *ᵥ (p.1 - θ₀).ofLp)
    have hq_cont : Continuous qMap := by
      simp only [qMap, dotProduct, Matrix.mulVec, PiLp.sub_apply, Finset.mul_sum]
      refine continuous_finsetSum Finset.univ fun i _ =>
        continuous_finsetSum Finset.univ fun j _ => ?_
      have h1 : Continuous (fun p : PQ => p.1 i - θ₀ i) :=
        ((PiLp.continuous_apply 2 _ i).comp continuous_fst).sub continuous_const
      have h2 : Continuous (fun p : PQ => p.2 i j) :=
        (continuous_apply j).comp ((continuous_apply i).comp continuous_snd)
      have h3 : Continuous (fun p : PQ => p.1 j - θ₀ j) :=
        ((PiLp.continuous_apply 2 _ j).comp continuous_fst).sub continuous_const
      exact h1.mul (h2.mul h3)
    have hm := tendstoInMeasure_comp_continuousAt_const (h := qMap) hq_cont.continuousAt
      (tendstoInMeasure_prodMk_const hr_inm hVθ_inv_inm)
    exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl)
      (Eventually.of_forall fun _ => rfl)
  have hdiv_W : TendstoInProbAtTop (fun _ => P) (waldStatisticGen Vhat Y X r θ₀) := by
    intro M
    set M_p : ℝ := max M 1
    have hMp_pos : 0 < M_p := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    have henn : Tendsto (fun n => P {ω | waldStatisticGen Vhat Y X r θ₀ n ω ≤ M}) atTop (𝓝 0) := by
      have hb := (tendstoInMeasure_iff_norm.mp hQn_inm) (μ / 2) (half_pos hμ_pos)
      obtain ⟨N_big, hN_big⟩ := exists_nat_gt (2 * M_p / μ)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
        (Eventually.of_forall fun _ => zero_le) ?_
      filter_upwards [eventually_ge_atTop (max N_big 1)] with n hn
      refine measure_mono fun ω hω => ?_
      by_contra hlt
      simp only [Set.mem_ofPred, not_le, Real.norm_eq_abs] at hlt hω
      have hQ_gt : μ / 2 < Q_n n ω := by linarith [(abs_lt.mp hlt).1]
      have hn_gt : 2 * M_p / μ < (n : ℝ) :=
        lt_of_lt_of_le hN_big (Nat.cast_le.mpr ((le_max_left N_big 1).trans hn))
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr ((le_max_right N_big 1).trans hn)
      have hW_gt : M_p < waldStatisticGen Vhat Y X r θ₀ n ω := by
        change M_p < (n : ℝ) * Q_n n ω
        have h1 : 2 * M_p < (n : ℝ) * μ := (div_lt_iff₀ hμ_pos).mp hn_gt
        have h2 : (n : ℝ) * (μ / 2) < (n : ℝ) * Q_n n ω :=
          mul_lt_mul_of_pos_left hQ_gt hn_pos
        linarith
      linarith [le_max_left M 1]
    simpa [Measure.real, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp henn
  refine ⟨hdiv_W, fun c => ?_⟩
  have hW_aem : ∀ n, AEMeasurable (fun ω => waldStatisticGen Vhat Y X r θ₀ n ω) P := by
    intro n
    have hols_aem := aemeasurable_olsEstimator_ch09 h2 n
    have hVinv := aemeasurable_matrix_inv_ch09 (aemeasurable_varHatThetaGen hV_aem h2 r n)
    have hr_sub : ∀ i : Fin q,
        AEMeasurable (fun ω => (r (Ch07.olsEstimator Y X n ω) - θ₀) i) P := fun i =>
      (((PiLp.continuous_apply 2 _ i).measurable.comp hr_meas).comp_aemeasurable hols_aem).sub_const
        (θ₀ i)
    simp only [waldStatisticGen, dotProduct, Matrix.mulVec]
    exact (Finset.aemeasurable_fun_sum Finset.univ fun i _ =>
      (hr_sub i).mul (Finset.aemeasurable_fun_sum Finset.univ fun j _ =>
        (aemeasurable_matrix_entry_ch09 hVinv i j).mul (hr_sub j))).const_mul (n : ℝ)
  have hcompl_eq : ∀ n,
      P.real {ω | c < waldStatisticGen Vhat Y X r θ₀ n ω} =
        1 - P.real {ω | waldStatisticGen Vhat Y X r θ₀ n ω ≤ c} := by
    intro n
    have hnm : NullMeasurableSet {ω | c < waldStatisticGen Vhat Y X r θ₀ n ω} P :=
      (hW_aem n).nullMeasurable measurableSet_Ioi
    have hc_set : {ω | waldStatisticGen Vhat Y X r θ₀ n ω ≤ c} =
        {ω | c < waldStatisticGen Vhat Y X r θ₀ n ω}ᶜ := by
      ext ω; simp [not_lt]
    simp only [hc_set, measureReal_def]
    rw [prob_compl_eq_one_sub₀ hnm,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one, sub_sub_cancel]
  have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub (hdiv_W c)
  rw [sub_zero] at hlim
  exact hlim.congr fun n => (hcompl_eq n).symm

/-- ECON Theorem 9.9.
Wald-test consistency under second moments only (`Assumption7_1` in place of `Assumption7_2`),
with no measurability of `r` or `Vhat`, plus the exact linear divergence rate: under
`Assumption7_1`, `Assumption7_3`, `Assumption7_4`, `Vhat →p V_β` and `r(β) ≠ θ₀`, setting
`μ = (θ - θ₀)ᵀ V_θ⁻¹ (θ - θ₀)`:
1. `0 < μ`,
2. `n⁻¹ W →p μ`,
3. `W →p +∞` (`TendstoInProbAtTop`), and
4. `P[c < W] → 1` for every `c : ℝ`. -/
theorem theorem_9_9_of_assumption7_1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {k q : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h1 : Ch07.Assumption7_1 P Y X)
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)}
    (h3 : Ch07.Assumption7_3 r (Ch07.projCoef P (Y 0) (X 0)))
    (h4 : Ch07.Assumption7_4 P (Y 0) (X 0) r)
    {Vhat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ}
    (hV_inm : TendstoInMeasure P Vhat atTop (fun _ => Ch07.asympVarBeta P (Y 0) (X 0)))
    {θ₀ : EuclideanSpace ℝ (Fin q)} (hH1 : r (Ch07.projCoef P (Y 0) (X 0)) ≠ θ₀) :
    let μ : ℝ := (r (Ch07.projCoef P (Y 0) (X 0)) - θ₀).ofLp ⬝ᵥ
      ((Ch07.asympVarTheta P (Y 0) (X 0) r)⁻¹ *ᵥ (r (Ch07.projCoef P (Y 0) (X 0)) - θ₀).ofLp)
    0 < μ ∧
      TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * waldStatisticGen Vhat Y X r θ₀ n ω) atTop
        (fun _ => μ) ∧
      TendstoInProbAtTop (fun _ => P) (waldStatisticGen Vhat Y X r θ₀) ∧
      ∀ c : ℝ, Tendsto (fun n => P.real {ω | c < waldStatisticGen Vhat Y X r θ₀ n ω})
        atTop (𝓝 1) := by
  dsimp only
  set β := Ch07.projCoef P (Y 0) (X 0)
  set θ := r β
  set Vθ := Ch07.asympVarTheta P (Y 0) (X 0) r
  set μ : ℝ := (θ - θ₀).ofLp ⬝ᵥ (Vθ⁻¹ *ᵥ (θ - θ₀).ofLp) with hμ_def
  have hdiff_ne : (θ - θ₀).ofLp ≠ 0 := by
    intro h0
    apply hH1
    ext j; exact sub_eq_zero.mp (congrFun h0 j)
  have hμ_pos : 0 < μ := by
    simpa [μ, star_trivial] using h4.posDef_Vθ.inv.dotProduct_mulVec_pos hdiff_ne
  -- `V̂_θ →p V_θ` under Assumption 7.1 (continuous mapping applied to `R̂ →p R` and `V̂ →p V_β`)
  have hβ_inm := (Ch07.theorem_7_1 h1).2.2.2.2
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
    have c1 : Continuous (fun p : PType => p.1 b i) :=
      (continuous_apply i).comp ((continuous_apply b).comp continuous_fst)
    have c2 : Continuous (fun p : PType => p.2 b a) :=
      (continuous_apply a).comp ((continuous_apply b).comp continuous_snd)
    have c3 : Continuous (fun p : PType => p.1 a j) :=
      (continuous_apply j).comp ((continuous_apply a).comp continuous_fst)
    exact (c1.mul c2).mul c3
  have hVθ_inm : TendstoInMeasure P (varHatThetaGen Vhat Y X r) atTop (fun _ => Vθ) := by
    have hm := tendstoInMeasure_comp_continuousAt_const (h := congMap) hcong_cont.continuousAt
      (tendstoInMeasure_prodMk_const hR_inm hV_inm)
    exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
  have hr_inm := Ch07.theorem_7_8 h1 h3.differentiableAt.continuousAt
  have hVθ_inv_inm : TendstoInMeasure P
      (fun n ω => (varHatThetaGen Vhat Y X r n ω)⁻¹) atTop (fun _ => Vθ⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
      (Ch07.continuousAt_inv_of_posDef h4.posDef_Vθ) hVθ_inm
  let Q_n : ℕ → Ω → ℝ := fun n ω =>
    (r (Ch07.olsEstimator Y X n ω) - θ₀).ofLp ⬝ᵥ
      ((varHatThetaGen Vhat Y X r n ω)⁻¹ *ᵥ (r (Ch07.olsEstimator Y X n ω) - θ₀).ofLp)
  have hQn_inm : TendstoInMeasure P Q_n atTop (fun _ => μ) := by
    let PQ := EuclideanSpace ℝ (Fin q) × Matrix (Fin q) (Fin q) ℝ
    let qMap : PQ → ℝ :=
      fun p => (p.1 - θ₀).ofLp ⬝ᵥ (p.2 *ᵥ (p.1 - θ₀).ofLp)
    have hq_cont : Continuous qMap := by
      simp only [qMap, dotProduct, Matrix.mulVec, PiLp.sub_apply, Finset.mul_sum]
      refine continuous_finsetSum Finset.univ fun i _ =>
        continuous_finsetSum Finset.univ fun j _ => ?_
      have c1 : Continuous (fun p : PQ => p.1 i - θ₀ i) :=
        ((PiLp.continuous_apply 2 _ i).comp continuous_fst).sub continuous_const
      have c2 : Continuous (fun p : PQ => p.2 i j) :=
        (continuous_apply j).comp ((continuous_apply i).comp continuous_snd)
      have c3 : Continuous (fun p : PQ => p.1 j - θ₀ j) :=
        ((PiLp.continuous_apply 2 _ j).comp continuous_fst).sub continuous_const
      exact c1.mul (c2.mul c3)
    have hm := tendstoInMeasure_comp_continuousAt_const (h := qMap) hq_cont.continuousAt
      (tendstoInMeasure_prodMk_const hr_inm hVθ_inv_inm)
    exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl)
      (Eventually.of_forall fun _ => rfl)
  have hW_eq : ∀ n ω, waldStatisticGen Vhat Y X r θ₀ n ω = (n : ℝ) * Q_n n ω :=
    fun _ _ => rfl
  -- (2) the linear rate
  have hrate : TendstoInMeasure P
      (fun (n : ℕ) ω => (n : ℝ)⁻¹ * waldStatisticGen Vhat Y X r θ₀ n ω) atTop (fun _ => μ) := by
    refine hQn_inm.congr' ?_ (Eventually.of_forall fun _ => rfl)
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine Eventually.of_forall fun ω => ?_
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    show Q_n n ω = (n : ℝ)⁻¹ * waldStatisticGen Vhat Y X r θ₀ n ω
    rw [hW_eq, ← mul_assoc, inv_mul_cancel₀ hn', one_mul]
  -- (3) divergence
  have hdev : Tendsto (fun n => P.real {ω | μ / 2 ≤ dist (Q_n n ω) μ}) atTop (𝓝 0) := by
    have h := (tendstoInMeasure_iff_dist.mp hQn_inm) (μ / 2) (half_pos hμ_pos)
    have h' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    simpa [Function.comp_def, measureReal_def] using h'
  have hdiv : TendstoInProbAtTop (fun _ => P) (waldStatisticGen Vhat Y X r θ₀) := by
    intro M
    set M_p : ℝ := max M 1
    have hMp_pos : 0 < M_p := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * M_p / μ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdev
      (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    refine measureReal_mono fun ω hω => ?_
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [hW_eq] at hω
    have hnN : 2 * M_p / μ < n := lt_of_lt_of_le hN (by exact_mod_cast hn)
    have hn_big : M_p < (n : ℝ) * (μ / 2) := by
      rw [div_lt_iff₀ hμ_pos] at hnN; linarith
    have hn_pos : (0 : ℝ) < n := by
      have : (0 : ℝ) < (n : ℝ) * (μ / 2) := hMp_pos.trans hn_big
      exact pos_of_mul_pos_left this (by linarith)
    have hQ_lt : Q_n n ω < μ / 2 := by
      by_contra hcon
      have hge : μ / 2 ≤ Q_n n ω := not_lt.mp hcon
      have : (n : ℝ) * (μ / 2) ≤ (n : ℝ) * Q_n n ω := mul_le_mul_of_nonneg_left hge hn_pos.le
      have hMle : M ≤ M_p := le_max_left M 1
      linarith
    rw [Real.dist_eq, abs_sub_comm]
    exact (by linarith : μ / 2 ≤ μ - Q_n n ω).trans (le_abs_self _)
  -- (4) consistency, without measurability (subadditivity of the outer measure)
  have hcons : ∀ c : ℝ, Tendsto (fun n => P.real {ω | c < waldStatisticGen Vhat Y X r θ₀ n ω})
      atTop (𝓝 1) := by
    intro c
    have hlow : Tendsto (fun n => 1 - P.real {ω | waldStatisticGen Vhat Y X r θ₀ n ω ≤ c})
        atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hdiv c)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun n => ?_)
      (fun _ => measureReal_le_one)
    have hU : {ω | c < waldStatisticGen Vhat Y X r θ₀ n ω} ∪
        {ω | waldStatisticGen Vhat Y X r θ₀ n ω ≤ c} = Set.univ := by
      ext ω
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact lt_or_ge c _
    have hsub := measureReal_union_le (μ := P) {ω | c < waldStatisticGen Vhat Y X r θ₀ n ω}
      {ω | waldStatisticGen Vhat Y X r θ₀ n ω ≤ c}
    rw [hU, probReal_univ] at hsub
    linarith
  exact ⟨hμ_pos, hrate, hdiv, hcons⟩

/-! ### Triangular-Array Local-Alternatives Engine (Result 9.22, Theorem 9.10, Theorem 9.11) -/

private lemma uniformIntegrable_of_dominated {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G Z : ℕ → Ω → ℝ}
    (hG : UniformIntegrable G 1 P)
    (hZ_m : ∀ n, AEStronglyMeasurable (Z n) P)
    (hdom : ∀ n ω, |Z n ω| ≤ |G n ω|) :
    UniformIntegrable Z 1 P := by
  refine ⟨hG.1.ae_mono hZ_m fun n => ae_of_all P fun ω => ?_, ?_⟩
  · simpa [enorm_le_iff_norm_le, Real.norm_eq_abs] using hdom n ω
  · obtain ⟨C, hC⟩ := hG.2
    refine ⟨C, fun n => (eLpNorm_mono (hZ_m n) fun ω => ?_).trans (hC n)⟩
    simpa [Real.norm_eq_abs] using hdom n ω

private lemma uniformIntegrable_const_add_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℕ → Ω → ℝ}
    (hW : UniformIntegrable W 1 P) (_hW_nn : ∀ n ω, 0 ≤ W n ω) (C : ℝ) (hC : 0 ≤ C) :
    UniformIntegrable (fun n ω => C * (1 + W n ω)) 1 P := by
  have hc1 : UniformIntegrable (fun _ : ℕ => fun _ : Ω => (1 : ℝ)) 1 P :=
    uniformIntegrable_const le_rfl ENNReal.one_ne_top (memLp_const (1 : ℝ))
  have hsum_u : UnifIntegrable (fun n ω => 1 + W n ω) 1 P := hc1.1.add hW.1 le_rfl
  obtain ⟨K1, hK1⟩ := hc1.2
  obtain ⟨K2, hK2⟩ := hW.2
  refine ⟨unifIntegrable_iff.2 fun ε hε => ?_, ⟨Real.toNNReal C * (K1 + K2), fun n => ?_⟩⟩
  · by_cases hε_top : ε = ∞
    · subst hε_top
      exact ⟨1, zero_lt_one, fun _ _ _ => le_top⟩
    · by_cases hC0 : C = 0
      · subst hC0
        refine ⟨1, zero_lt_one, fun n s _ => ?_⟩
        have hz : (fun ω : Ω => (0 : ℝ) * (1 + W n ω)) = 0 := by ext ω; simp
        rw [hz, eLpNorm_zero]; exact zero_le
      · have hCp : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
        have hε_rpos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
        obtain ⟨δ, hδ_pos, hδ⟩ := (unifIntegrable_iff.1 hsum_u)
          (ENNReal.ofReal (ε.toReal / C)) (ENNReal.ofReal_pos.mpr (div_pos hε_rpos hCp))
        refine ⟨δ, hδ_pos, fun n s hPs => ?_⟩
        change eLpNorm (C • fun ω => 1 + W n ω) 1 (P.restrict s) ≤ ε
        rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hCp.le]
        calc ENNReal.ofReal C * eLpNorm (fun ω => 1 + W n ω) 1 (P.restrict s)
            ≤ ENNReal.ofReal C * ENNReal.ofReal (ε.toReal / C) :=
              mul_le_mul_of_nonneg_left (hδ n s hPs) zero_le
          _ = ENNReal.ofReal ε.toReal := by
              rw [← ENNReal.ofReal_mul hCp.le, mul_div_cancel₀ _ hCp.ne']
          _ = ε := ENNReal.ofReal_toReal hε_top
  · change eLpNorm (C • ((fun _ : Ω => (1 : ℝ)) + W n)) 1 P ≤ _
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hC, ENNReal.ofReal_eq_coe_nnreal hC,
      Real.toNNReal_of_nonneg hC, ENNReal.coe_mul, ENNReal.coe_add]
    exact mul_le_mul_of_nonneg_left
      ((eLpNorm_add_le le_rfl).trans (add_le_add (hK1 n) (hK2 n))) zero_le

private lemma tendstoInMeasure_rowMean_of_uniformIntegrable
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → ℕ → Ω → ℝ} {m : ℝ}
    (hZ_meas : ∀ n i, Measurable (Z n i))
    (hindep : ∀ n : ℕ, iIndepFun (fun i : Fin n => Z n i.1) P)
    (hident : ∀ (n i : ℕ), i < n → IdentDistrib (Z n i) (Z n 0) P P)
    (hUI : UniformIntegrable (fun n => Z n 0) 1 P)
    (hmean : Tendsto (fun n => ∫ ω, Z n 0 ω ∂P) atTop (𝓝 m)) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z n i ω)
      atTop (fun _ => m) := by
  have hZ0_int : ∀ n, Integrable (Z n 0) P :=
    fun n => memLp_one_iff_integrable.mp (hUI.memLp n)
  have hZi_int : ∀ n i, i < n → Integrable (Z n i) P :=
    fun n i hi => (hident n i hi).symm.integrable_iff.mp (hZ0_int n)
  -- Show centered row mean D_n → 0 in L¹ via truncation at M, then Markov + mean convergence
  let D : ℕ → Ω → ℝ := fun n ω =>
    (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, Z n i ω) - ∫ ω', Z n 0 ω' ∂P
  have hL1 : Tendsto (fun n => ∫ ω, |D n ω| ∂P) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hε4 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 4) := ENNReal.ofReal_pos.mpr (by positivity)
    obtain ⟨M_nn, hM_spec⟩ := hUI.spec one_ne_zero ENNReal.one_ne_top hε4
    set M : ℝ := (M_nn : ℝ)
    have hM_nn : 0 ≤ M := M_nn.coe_nonneg
    let tB : ℝ → ℝ := fun x => if |x| < M then x else 0
    let tA : ℝ → ℝ := fun x => if M ≤ |x| then x else 0
    have hm_B : Measurable tB :=
      Measurable.ite (measurableSet_lt measurable_id.abs measurable_const) measurable_id measurable_const
    have hm_A : Measurable tA :=
      Measurable.ite (measurableSet_le measurable_const measurable_id.abs) measurable_id measurable_const
    have hsplit_x : ∀ x : ℝ, x = tB x + tA x := by
      intro x; dsimp [tB, tA]; split_ifs with h1 h2 <;> [exfalso; ring; ring; exfalso] <;> linarith
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((2 * M / ε) ^ 2)
    refine ⟨max N₀ 1, fun n hn => ?_⟩
    have hn1 : 1 ≤ n := (le_max_right N₀ 1).trans hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hn_gt : (2 * M / ε) ^ 2 < (n : ℝ) :=
      lt_of_lt_of_le hN₀ (Nat.cast_le.mpr ((le_max_left N₀ 1).trans hn))
    let Y_r : Fin n → Ω → ℝ := fun i ω => tB (Z n i.1 ω)
    let W_r : Fin n → Ω → ℝ := fun i ω => tA (Z n i.1 ω)
    have hY_L2 : ∀ i : Fin n, MemLp (Y_r i) 2 P := fun i =>
      memLp_of_bounded (a := -M) (b := M)
        (ae_of_all P fun ω => abs_le.mp (by dsimp [Y_r, tB]; split_ifs with h; exact h.le; simp [hM_nn]))
        (hm_B.comp (hZ_meas n i.1)).aestronglyMeasurable 2
    have hY_int : ∀ i : Fin n, Integrable (Y_r i) P := fun i => (hY_L2 i).integrable one_le_two
    have hW_int : ∀ i : Fin n, Integrable (W_r i) P := fun i => by
      refine (hZi_int n i.1 i.2).abs.mono' (hm_A.comp (hZ_meas n i.1)).aestronglyMeasurable
        (ae_of_all P fun ω => ?_)
      dsimp [W_r, tA]; split_ifs <;> simp
    -- Identical distribution transfers tail integral ∫ |W_r i| = ∫ |tA (Z n 0)| ≤ ε / 4
    have hW0_tail : (∫ ω, |tA (Z n 0 ω)| ∂P) ≤ ε / 4 := by
      have hind_eq : (fun ω => tA (Z n 0 ω)) = {ω | M_nn ≤ ‖Z n 0 ω‖₊}.indicator (Z n 0) := by
        ext ω; dsimp [tA]
        by_cases h : ω ∈ {ω' : Ω | M_nn ≤ ‖Z n 0 ω'‖₊}
        · have hr : M ≤ |Z n 0 ω| := by exact_mod_cast h
          rw [Set.indicator_of_mem h]; simp [hr]
        · have hr : ¬ M ≤ |Z n 0 ω| := by exact_mod_cast h
          rw [Set.indicator_of_notMem h]; simp [hr]
      have hW0_int : Integrable (fun ω => tA (Z n 0 ω)) P := hW_int ⟨0, hn1⟩
      have hlint : ENNReal.ofReal (∫ ω, |tA (Z n 0 ω)| ∂P) =
          eLpNorm ({ω | M_nn ≤ ‖Z n 0 ω‖₊}.indicator (Z n 0)) 1 P := by
        rw [← hind_eq, eLpNorm_one_eq_lintegral_enorm hW0_int.aestronglyMeasurable,
          ← ofReal_integral_norm_eq_lintegral_enorm hW0_int]
        simp [Real.norm_eq_abs]
      have hle := hM_spec n
      rw [← hlint] at hle
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
    have hWi_tail : ∀ i : Fin n, (∫ ω, |W_r i ω| ∂P) ≤ ε / 4 := by
      intro i
      have hid_W : IdentDistrib (fun ω => |W_r i ω|) (fun ω => |tA (Z n 0 ω)|) P P :=
        (hident n i.1 i.2).comp hm_A.abs
      rw [hid_W.integral_eq]
      exact hW0_tail
    have hZ_mean_i : ∀ i : Fin n, (∫ ω, Z n i.1 ω ∂P) = ∫ ω, Z n 0 ω ∂P :=
      fun i => (hident n i.1 i.2).integral_eq
    let DY : Ω → ℝ := fun ω => (n : ℝ)⁻¹ * ∑ i : Fin n, (Y_r i ω - ∫ ω', Y_r i ω' ∂P)
    let DW : Ω → ℝ := fun ω => (n : ℝ)⁻¹ * ∑ i : Fin n, (W_r i ω - ∫ ω', W_r i ω' ∂P)
    have hD_eq : ∀ ω, D n ω = DY ω + DW ω := by
      intro ω
      have hsum_range : ∑ i ∈ Finset.range n, Z n i ω = ∑ i : Fin n, Z n i.1 ω :=
        (Fin.sum_univ_eq_sum_range (fun j => Z n j ω) n).symm
      have hmean_split : ∫ ω', Z n 0 ω' ∂P =
          (n : ℝ)⁻¹ * ∑ i : Fin n, ((∫ ω', Y_r i ω' ∂P) + ∫ ω', W_r i ω' ∂P) := by
        have h1 : ∀ i : Fin n, ∫ ω', Z n 0 ω' ∂P = (∫ ω', Y_r i ω' ∂P) + ∫ ω', W_r i ω' ∂P := by
          intro i
          rw [← hZ_mean_i i, ← integral_add (hY_int i) (hW_int i)]
          exact integral_congr_ae (ae_of_all P fun ω' => hsplit_x (Z n i.1 ω'))
        simp_rw [← h1]
        simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul, hn_pos.ne']
      dsimp [D, DY, DW]
      rw [hsum_range, hmean_split, ← mul_sub, ← mul_add, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have hx := hsplit_x (Z n i.1 ω)
      dsimp [Y_r, W_r]
      linarith
    have hDY_int : Integrable DY P :=
      (integrable_finsetSum _ fun i _ => (hY_int i).sub (integrable_const _)).const_mul _
    have hDW_int : Integrable DW P :=
      (integrable_finsetSum _ fun i _ => (hW_int i).sub (integrable_const _)).const_mul _
    have hDW_le : (∫ ω, |DW ω| ∂P) ≤ ε / 2 := by
      have hpt : ∀ ω, |DW ω| ≤
          (n : ℝ)⁻¹ * ∑ i : Fin n, (|W_r i ω| + ∫ ω', |W_r i ω'| ∂P) := by
        intro ω; dsimp [DW]
        rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn_pos.le)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        have h1 := abs_sub (W_r i ω) (∫ ω', W_r i ω' ∂P)
        have h2 : |∫ ω', W_r i ω' ∂P| ≤ ∫ ω', |W_r i ω'| ∂P := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (W_r i)
        linarith
      have hIt : ∀ i : Fin n, Integrable (fun a => |W_r i a| + ∫ ω', |W_r i ω'| ∂P) P :=
        fun i => (hW_int i).abs.add (integrable_const _)
      calc (∫ ω, |DW ω| ∂P)
          ≤ ∫ ω, (n : ℝ)⁻¹ * ∑ i : Fin n, (|W_r i ω| + ∫ ω', |W_r i ω'| ∂P) ∂P :=
            integral_mono hDW_int.abs ((integrable_finsetSum _ fun i _ => hIt i).const_mul _) hpt
        _ = (n : ℝ)⁻¹ * ∑ i : Fin n, (2 * ∫ ω, |W_r i ω| ∂P) := by
            rw [integral_const_mul, integral_finsetSum _ fun i _ => hIt i]
            congr 1; refine Finset.sum_congr rfl fun i _ => ?_
            rw [integral_add (hW_int i).abs (integrable_const _), integral_const,
              probReal_univ, smul_eq_mul, one_mul]; ring
        _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (ε / 2) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (inv_nonneg.mpr hn_pos.le)
            linarith [hWi_tail i]
        _ = ε / 2 := by simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul, hn_pos.ne']
    have hDY_lt : (∫ ω, |DY ω| ∂P) < ε / 2 := by
      have hDY_L2 : MemLp DY 2 P :=
        (memLp_finsetSum _ fun i _ => (hY_L2 i).sub (memLp_const _)).const_mul _
      have hjensen : (∫ ω, |DY ω| ∂P) ^ 2 ≤ ∫ ω, (DY ω) ^ 2 ∂P := by
        have h := ConvexOn.map_integral_le (convexOn_pow 2) (continuous_pow 2).continuousOn
          isClosed_Ici (ae_of_all P fun ω => abs_nonneg (DY ω)) hDY_int.abs
          (by convert hDY_L2.integrable_sq using 1; ext x; exact sq_abs (DY x))
        simpa [sq_abs] using h
      have hDY_mean0 : (∫ ω, DY ω ∂P) = 0 := by
        dsimp [DY]
        rw [integral_const_mul,
          integral_finsetSum Finset.univ (f := fun i ω => Y_r i ω - ∫ ω', Y_r i ω' ∂P)
            (fun i _ => (hY_int i).sub (integrable_const _))]
        have hz : ∀ i ∈ (Finset.univ : Finset (Fin n)),
            (∫ ω, (Y_r i ω - ∫ ω', Y_r i ω' ∂P) ∂P) = 0 := by
          intro i _
          rw [integral_sub (hY_int i) (integrable_const _), integral_const, probReal_univ,
            smul_eq_mul, one_mul, sub_self]
        rw [Finset.sum_eq_zero hz, mul_zero]
      have hDY_var : (∫ ω, (DY ω) ^ 2 ∂P) = Var[DY; P] := by
        rw [variance_eq_integral hDY_L2.aemeasurable, hDY_mean0]; simp
      have hY_indep : Pairwise fun i j : Fin n => IndepFun (Y_r i) (Y_r j) P := by
        intro i j hij
        exact ((hindep n).indepFun hij).comp hm_B hm_B
      have hDY_var_eq : Var[DY; P] = (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, Var[Y_r i; P] := by
        let S_Y : Ω → ℝ := fun ω => ∑ i : Fin n, Y_r i ω
        have hS_aem : AEStronglyMeasurable (fun ω => (n : ℝ)⁻¹ * S_Y ω) P := by
          have h1 : AEStronglyMeasurable (∑ i : Fin n, Y_r i) P :=
            Finset.aestronglyMeasurable_sum Finset.univ fun i _ => (hY_L2 i).aestronglyMeasurable
          have h2 : (∑ i : Fin n, Y_r i) = S_Y := by ext ω; simp [S_Y]
          rw [h2] at h1; exact h1.const_mul _
        have hshift : DY = fun ω => ((n : ℝ)⁻¹ * S_Y ω) +
            (-(n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω', Y_r i ω' ∂P) := by
          ext ω; dsimp [DY, S_Y]; rw [Finset.sum_sub_distrib]; ring
        have hsum_fn : S_Y = ∑ i : Fin n, Y_r i := by ext ω; simp [S_Y]
        rw [hshift, variance_add_const hS_aem, variance_const_mul, hsum_fn,
          IndepFun.variance_sum (fun i _ => hY_L2 i) (fun i _ j _ hij => hY_indep hij)]
      have hY_var_le : ∀ i : Fin n, Var[Y_r i; P] ≤ M ^ 2 := fun i => by
        calc Var[Y_r i; P] ≤ ∫ ω, (Y_r i ω) ^ 2 ∂P :=
              variance_le_expectation_sq (hY_L2 i).aestronglyMeasurable
          _ ≤ ∫ _ω, M ^ 2 ∂P := by
              refine integral_mono (hY_L2 i).integrable_sq (integrable_const _) fun ω => ?_
              rw [← sq_abs]
              refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
              dsimp [Y_r, tB]; split_ifs with h; exact h.le; simp [hM_nn]
          _ = M ^ 2 := by simp
      have hsq_lt : (∫ ω, |DY ω| ∂P) ^ 2 < (ε / 2) ^ 2 := by
        calc (∫ ω, |DY ω| ∂P) ^ 2 ≤ Var[DY; P] := hjensen.trans_eq hDY_var
          _ = (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, Var[Y_r i; P] := hDY_var_eq
          _ ≤ (n : ℝ)⁻¹ ^ 2 * ((n : ℝ) * M ^ 2) := by
              refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
              calc (∑ i : Fin n, Var[Y_r i; P]) ≤ ∑ _i : Fin n, M ^ 2 :=
                    Finset.sum_le_sum fun i _ => hY_var_le i
                _ = (n : ℝ) * M ^ 2 := by simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]
          _ = M ^ 2 / (n : ℝ) := by field_simp [hn_pos.ne']
          _ < (ε / 2) ^ 2 := by
              rw [div_lt_iff₀ hn_pos]
              have h1 := mul_lt_mul_of_pos_left hn_gt (sq_pos_of_pos (half_pos hε))
              have h2 : (ε / 2) ^ 2 * (2 * M / ε) ^ 2 = M ^ 2 := by field_simp [hε.ne']
              linarith
      have habs_lt := sq_lt_sq.mp hsq_lt
      rwa [abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _), abs_of_pos (half_pos hε)] at habs_lt
    have hD_int : Integrable (D n) P :=
      (hDY_int.add hDW_int).congr (ae_of_all P fun ω => (hD_eq ω).symm)
    have htri : (∫ ω, |D n ω| ∂P) ≤ (∫ ω, |DY ω| ∂P) + ∫ ω, |DW ω| ∂P := by
      rw [← integral_add hDY_int.abs hDW_int.abs]
      refine integral_mono hD_int.abs (hDY_int.abs.add hDW_int.abs) fun ω => ?_
      dsimp only; rw [hD_eq ω]; exact abs_add_le _ _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
    linarith
  -- Combine Markov on D_n with deterministic convergence ∫ Z n 0 → m
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hD_int : ∀ n, Integrable (D n) P := fun n =>
    ((integrable_finsetSum (Finset.range n) fun i hi =>
      hZi_int n i (Finset.mem_range.mp hi)).const_mul _).sub (integrable_const _)
  have hlim_r : Tendsto (fun n => ENNReal.ofReal ((∫ ω, |D n ω| ∂P) / (ε / 2))) atTop (𝓝 0) := by
    have h1 := hL1.div_const (ε / 2)
    rw [zero_div] at h1
    simpa using ENNReal.tendsto_ofReal h1
  have hm_ev : ∀ᶠ n : ℕ in atTop, |∫ ω, Z n 0 ω ∂P - m| < ε / 2 := by
    simpa [Real.dist_eq] using hmean.eventually (Metric.ball_mem_nhds m (half_pos hε))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_r
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hm_ev] with n hmn
  have hsub : {ω : Ω | ε ≤ ‖(n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, Z n i ω) - m‖} ⊆
      {ω : Ω | ε / 2 ≤ |D n ω|} := by
    intro ω hω
    rw [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω
    rw [Set.mem_ofPred_eq]
    have htri : |(n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, Z n i ω) - m| ≤
        |D n ω| + |∫ ω', Z n 0 ω' ∂P - m| := by
      have heq : (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, Z n i ω) - m =
          D n ω + (∫ ω', Z n 0 ω' ∂P - m) := by dsimp [D]; ring
      rw [heq]; exact abs_add_le _ _
    linarith
  refine (measure_mono hsub).trans ?_
  have hmarkov := mul_meas_ge_le_lintegral₀
    (hD_int n).aestronglyMeasurable.enorm (ENNReal.ofReal (ε / 2))
  have hset_eq : {ω : Ω | ENNReal.ofReal (ε / 2) ≤ ‖D n ω‖ₑ} = {ω : Ω | ε / 2 ≤ |D n ω|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, ← ofReal_norm, Real.norm_eq_abs,
      ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)]
  have hlint_eq : (∫⁻ ω, ‖D n ω‖ₑ ∂P) = ENNReal.ofReal (∫ ω, |D n ω| ∂P) := by
    rw [← ofReal_integral_norm_eq_lintegral_enorm (hD_int n)]
    simp [Real.norm_eq_abs]
  rw [hset_eq, hlint_eq] at hmarkov
  have hdiv : P {ω : Ω | ε / 2 ≤ |D n ω|} ≤
      ENNReal.ofReal (∫ ω, |D n ω| ∂P) / ENNReal.ofReal (ε / 2) :=
    (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (half_pos hε)).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mpr (by rwa [mul_comm])
  exact hdiv.trans_eq (ENNReal.ofReal_div_of_pos (half_pos hε)).symm

private lemma tendstoInDistribution_rowSum_of_uniformSquareIntegrable
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ} {G : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {S : Matrix (Fin k) (Fin k) ℝ}
    (hG_meas : ∀ n i, Measurable (G n i))
    (hindep : ∀ n : ℕ, iIndepFun (fun i : Fin n => G n i.1) P)
    (hident : ∀ (n i : ℕ), i < n → IdentDistrib (G n i) (G n 0) P P)
    (hmean : ∀ (n : ℕ) (a : Fin k), ∫ ω, G n 0 ω a ∂P = 0)
    (hUI_sq : UniformIntegrable (fun n ω => ‖G n 0 ω‖ ^ 2) 1 P)
    (hcov : Tendsto (fun n => Matrix.of fun a b => ∫ ω, G n 0 ω a * G n 0 ω b ∂P) atTop (𝓝 S)) :
    S.PosSemidef ∧
      TendstoInDistribution
        (fun (n : ℕ) ω => (Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, G n i ω)
        atTop (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
        (fun _ => P) (multivariateGaussian 0 S) := by
  have hG0_L2 : ∀ n, MemLp (G n 0) 2 P := fun n => by
    have hint := memLp_one_iff_integrable.mp (hUI_sq.memLp n)
    exact (memLp_two_iff_integrable_sq_norm (hG_meas n 0).aestronglyMeasurable).mpr hint
  have hGi_L2 : ∀ n (i : Fin n), MemLp (G n i.1) 2 P :=
    fun n i => (hident n i.1 i.2).symm.memLp_snd (hG0_L2 n)
  -- Step 1: S.PosSemidef as limit of positive semidefinite second-moment matrices
  have hS_psd : S.PosSemidef := by
    have hpsd_n : ∀ n : ℕ,
        (Matrix.of fun a b => ∫ ω, G n 0 ω a * G n 0 ω b ∂P).PosSemidef := by
      intro n
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
      · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
        ext a b
        simp only [Matrix.transpose_apply, Matrix.of_apply]
        exact integral_congr_ae (ae_of_all P fun _ => mul_comm _ _)
      · rw [star_trivial]
        have hGa : ∀ a : Fin k, MemLp (fun ω => G n 0 ω a) 2 P := (hG0_L2 n).eval_piLp
        have hterm_int : ∀ a b : Fin k,
            Integrable (fun ω => v a * (G n 0 ω a * G n 0 ω b * v b)) P :=
          fun a b => (((hGa a).integrable_mul (hGa b)).mul_const (v b)).const_mul (v a)
        have heq : v ⬝ᵥ ((Matrix.of fun a b => ∫ ω, G n 0 ω a * G n 0 ω b ∂P) *ᵥ v) =
            ∫ ω, (∑ a : Fin k, v a * G n 0 ω a) ^ 2 ∂P := by
          simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
          have h1 : (∑ a : Fin k, v a * ∑ b : Fin k, (∫ ω, G n 0 ω a * G n 0 ω b ∂P) * v b) =
              ∑ a : Fin k, ∑ b : Fin k, ∫ ω, v a * (G n 0 ω a * G n 0 ω b * v b) ∂P := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [← integral_mul_const, ← integral_const_mul]
          rw [h1]
          have h2 : (∑ a : Fin k, ∑ b : Fin k, ∫ ω, v a * (G n 0 ω a * G n 0 ω b * v b) ∂P) =
              ∫ ω, ∑ a : Fin k, ∑ b : Fin k, v a * (G n 0 ω a * G n 0 ω b * v b) ∂P := by
            calc ∑ a : Fin k, ∑ b : Fin k, ∫ ω, v a * (G n 0 ω a * G n 0 ω b * v b) ∂P
                = ∑ a : Fin k, ∫ ω, ∑ b : Fin k, v a * (G n 0 ω a * G n 0 ω b * v b) ∂P :=
                  Finset.sum_congr rfl fun a _ =>
                    (integral_finsetSum Finset.univ fun b _ => hterm_int a b).symm
              _ = _ := (integral_finsetSum Finset.univ fun a _ =>
                  integrable_finsetSum Finset.univ fun b _ => hterm_int a b).symm
          rw [h2]
          refine integral_congr_ae (ae_of_all P fun _ => ?_)
          simp only [sq, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        rw [heq]
        exact integral_nonneg fun _ => sq_nonneg _
    exact Matrix.posSemidef_is_closed.mem_of_tendsto hcov (Eventually.of_forall hpsd_n)
  -- Step 2: Cramér-Wold + 1D Lindeberg CLT (Hansen_PSE.Ch09.theorem_9_1_eventually)
  let W_vec : ℕ → Ω → EuclideanSpace ℝ (Fin k) :=
    fun n ω => (Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, G n i ω
  have hW_meas : ∀ n, Measurable (W_vec n) := fun n => by
    have hs : Measurable (fun ω => ∑ i ∈ Finset.range n, G n i ω) :=
      Finset.measurable_sum (Finset.range n) fun i _ => hG_meas n i
    exact hs.const_smul (Real.sqrt (n : ℝ))⁻¹
  refine ⟨hS_psd, ?_⟩
  rw [tendstoInDistribution_iff_weakConverges
    (fun n => (hW_meas n).aemeasurable) aemeasurable_id, Measure.map_id]
  have : ∀ n, IsProbabilityMeasure (P.map (W_vec n)) :=
    fun n => isProbabilityMeasure_map_of_aemeasurable (hW_meas n).aemeasurable
  refine AsymptoticStatistics.ForMathlib.cramerWold_weakConverges_euclidean fun lam => ?_
  have hproj_m : Measurable (fun v : EuclideanSpace ℝ (Fin k) => ⟪lam, v⟫) :=
    (continuous_const.inner continuous_id).measurable
  have hmap_n : ∀ n, (P.map (W_vec n)).map (fun v => ⟪lam, v⟫) =
      P.map (fun ω => ⟪lam, W_vec n ω⟫) :=
    fun n => Measure.map_map hproj_m (hW_meas n)
  set σ_lam : ℝ := lam.ofLp ⬝ᵥ (S *ᵥ lam.ofLp)
  have hσ_nn : 0 ≤ σ_lam := by
    simpa [σ_lam, star_trivial] using hS_psd.dotProduct_mulVec_nonneg lam.ofLp
  have hmap_lim : (multivariateGaussian 0 S).map (fun v => ⟪lam, v⟫) =
      gaussianReal 0 σ_lam.toNNReal :=
    ProbabilityTheory.multivariateGaussian_map_inner_eq_gaussianReal lam hS_psd
  simp_rw [hmap_n, hmap_lim]
  let U : ∀ n : ℕ, Fin n → Ω → ℝ := fun n i ω => ⟪lam, G n i.1 ω⟫
  have hU_meas : ∀ n i, Measurable (U n i) := fun n i => hproj_m.comp (hG_meas n i.1)
  have hU_indep : ∀ n, iIndepFun (U n) P :=
    fun n => (hindep n).comp (fun _ v => ⟪lam, v⟫) (fun _ => hproj_m)
  have hU_L2 : ∀ n i, MemLp (U n i) 2 P := fun n i => by
    have heq : U n i = fun ω => ∑ a : Fin k, lam a * G n i.1 ω a := by
      ext ω; simp [U, PiLp.inner_apply, mul_comm]
    rw [heq]
    exact memLp_finsetSum Finset.univ fun a _ => ((hGi_L2 n i).eval_piLp a).const_mul _
  have hU_mean : ∀ n i, (∫ ω, U n i ω ∂P) = 0 := by
    intro n i
    have hid_i : IdentDistrib (U n i) (fun ω => ⟪lam, G n 0 ω⟫) P P :=
      (hident n i.1 i.2).comp hproj_m
    rw [hid_i.integral_eq]
    have heq : (fun ω => ⟪lam, G n 0 ω⟫) = fun ω => ∑ a : Fin k, lam a * G n 0 ω a := by
      ext ω; simp [PiLp.inner_apply, mul_comm]
    rw [heq, integral_finsetSum Finset.univ fun a _ =>
      (((hG0_L2 n).eval_piLp a).integrable one_le_two).const_mul _]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [integral_const_mul, hmean n a, mul_zero]
  -- Variance of U n 0 converges to σ_lam
  let v0 : ℕ → ℝ := fun n => ∫ ω, (⟪lam, G n 0 ω⟫) ^ 2 ∂P
  have hv0_var : ∀ n (i : Fin n), Var[U n i; P] = v0 n := by
    intro n i
    rw [variance_eq_sub (hU_L2 n i), hU_mean n i]
    simp only [Pi.pow_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
    have hid_sq : IdentDistrib (fun ω => (U n i ω) ^ 2) (fun ω => (⟪lam, G n 0 ω⟫) ^ 2) P P :=
      (hident n i.1 i.2).comp (hproj_m.pow_const 2)
    exact hid_sq.integral_eq
  have hv0_lim : Tendsto v0 atTop (𝓝 σ_lam) := by
    have hq_cont : Continuous (fun M : Matrix (Fin k) (Fin k) ℝ => lam.ofLp ⬝ᵥ (M *ᵥ lam.ofLp)) := by
      simp only [dotProduct, Matrix.mulVec]; fun_prop
    refine ((hq_cont.tendsto S).comp hcov).congr fun n => ?_
    dsimp only [Function.comp_apply, v0]
    have hGa : ∀ a : Fin k, MemLp (fun ω => G n 0 ω a) 2 P := (hG0_L2 n).eval_piLp
    have ht_int : ∀ a b : Fin k,
        Integrable (fun ω => lam a * (G n 0 ω a * G n 0 ω b * lam b)) P :=
      fun a b => (((hGa a).integrable_mul (hGa b)).mul_const (lam b)).const_mul (lam a)
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
    symm
    calc (∫ ω, ⟪lam, G n 0 ω⟫ ^ 2 ∂P)
        = ∫ ω, ∑ a : Fin k, ∑ b : Fin k, lam a * (G n 0 ω a * G n 0 ω b * lam b) ∂P := by
            refine integral_congr_ae (ae_of_all P fun ω => ?_)
            dsimp only
            rw [PiLp.inner_apply]
            simp only [RCLike.inner_apply, conj_trivial, sq, Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ a : Fin k, ∫ ω, ∑ b : Fin k, lam a * (G n 0 ω a * G n 0 ω b * lam b) ∂P :=
            integral_finsetSum Finset.univ fun a _ =>
              integrable_finsetSum Finset.univ fun b _ => ht_int a b
      _ = ∑ a : Fin k, ∑ b : Fin k, ∫ ω, lam a * (G n 0 ω a * G n 0 ω b * lam b) ∂P :=
            Finset.sum_congr rfl fun a _ => integral_finsetSum Finset.univ fun b _ => ht_int a b
      _ = ∑ a : Fin k, ∑ b : Fin k, lam a * ((∫ ω, G n 0 ω a * G n 0 ω b ∂P) * lam b) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
              rw [integral_const_mul, integral_mul_const]
  -- Identify ⟪lam, W_vec n ω⟫ = (√n)⁻¹ * ∑_{i : Fin n} U n i ω
  have hW_lam_eq : ∀ n ω, ⟪lam, W_vec n ω⟫ = (Real.sqrt (n : ℝ))⁻¹ * ∑ i : Fin n, U n i ω := by
    intro n ω
    dsimp [W_vec, U]
    rw [real_inner_smul_right, inner_sum,
      ← Fin.sum_univ_eq_sum_range (fun j => ⟪lam, G n j ω⟫) n]
  rcases eq_or_lt_of_le hσ_nn with hσ0 | hσ_pos
  · -- Degenerate case σ_lam = 0: L² norm = v0 n → 0 ⇒ →p 0 ⇒ WeakConverges to dirac 0
    have hnn0 : σ_lam.toNNReal = 0 := by rw [← hσ0]; simp
    rw [hnn0]
    have hinm0 : TendstoInMeasure P (fun n ω => ⟪lam, W_vec n ω⟫) atTop (fun _ => (0 : ℝ)) := by
      rw [tendstoInMeasure_iff_norm]
      intro ε hε
      have hcheb_lim : Tendsto (fun n => ENNReal.ofReal (v0 n / ε ^ 2)) atTop (𝓝 0) := by
        have h1 := hv0_lim.div_const (ε ^ 2)
        rw [← hσ0, zero_div] at h1
        simpa using ENNReal.tendsto_ofReal h1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcheb_lim
        (fun _ => zero_le) fun n => ?_
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · have hempty : {ω : Ω | ε ≤ ‖⟪lam, W_vec 0 ω⟫ - 0‖} = ∅ := by
          ext ω; simp [W_vec, hε.not_ge]
        rw [hempty, measure_empty]; exact zero_le
      · have hWL2 : MemLp (fun ω => ⟪lam, W_vec n ω⟫) 2 P := by
          have heq : (fun ω => ⟪lam, W_vec n ω⟫) =
              (Real.sqrt (n : ℝ))⁻¹ • fun ω => ∑ i : Fin n, U n i ω := by
            ext ω; simp [hW_lam_eq]
          rw [heq]
          exact (memLp_finsetSum Finset.univ fun i _ => hU_L2 n i).const_smul (Real.sqrt (n : ℝ))⁻¹
        have hWmean0 : P[fun ω => ⟪lam, W_vec n ω⟫] = 0 := by
          simp_rw [hW_lam_eq]
          rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ =>
            (hU_L2 n i).integrable one_le_two]
          simp [hU_mean]
        have hWvar : Var[fun ω => ⟪lam, W_vec n ω⟫; P] = v0 n := by
          have heq : (fun ω => ⟪lam, W_vec n ω⟫) =
              (Real.sqrt (n : ℝ))⁻¹ • ∑ i : Fin n, U n i := by
            ext ω; simp [hW_lam_eq, Finset.sum_apply]
          have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
          rw [heq, variance_smul, IndepFun.variance_sum (fun i _ => hU_L2 n i)
            (fun i _ j _ hij => (hU_indep n).indepFun hij)]
          simp only [hv0_var, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            inv_pow, Real.sq_sqrt hn_rpos.le]
          field_simp [hn_rpos.ne']
        have hch := meas_ge_le_variance_div_sq hWL2 hε
        rw [hWmean0, hWvar] at hch
        simpa [Real.norm_eq_abs] using hch
    have hconst0 : TendstoInDistribution (fun (_ : ℕ) (_ : Ω) => (0 : ℝ)) atTop
        (fun _ : ℝ => (0 : ℝ)) (fun _ => P) (gaussianReal 0 0) :=
      ⟨fun _ => aemeasurable_const, aemeasurable_const, by
        have hmap_eq : ∀ n : ℕ, (⟨P.map (fun _ : Ω => (0 : ℝ)),
            isProbabilityMeasure_map_of_aemeasurable aemeasurable_const⟩ : ProbabilityMeasure ℝ) =
            ⟨(gaussianReal 0 0).map (fun _ : ℝ => (0 : ℝ)),
              isProbabilityMeasure_map_of_aemeasurable aemeasurable_const⟩ :=
          fun _ => Subtype.ext (by simp [Measure.map_const, measure_univ])
        exact tendsto_const_nhds.congr fun n => (hmap_eq n).symm⟩
    have h0_raw := hconst0.add_of_tendstoInMeasure_const hinm0
      (fun n => (hproj_m.comp (hW_meas n)).aemeasurable)
    have h0_clt : TendstoInDistribution (fun n ω => ⟪lam, W_vec n ω⟫) atTop
        (fun _ : ℝ => (0 : ℝ)) (fun _ => P) (gaussianReal 0 0) :=
      h0_raw.congr (fun _ => Eventually.of_forall fun _ => zero_add _)
        (Eventually.of_forall fun _ => zero_add _)
    have hw := (tendstoInDistribution_iff_weakConverges
      h0_clt.forall_aemeasurable h0_clt.aemeasurable_limit).mp h0_clt
    have hdir : (gaussianReal 0 0).map (fun _ : ℝ => (0 : ℝ)) = gaussianReal 0 0 := by
      rw [gaussianReal_zero_var, Measure.map_const, measure_univ, one_smul]
    rwa [hdir] at hw
  · -- Nondegenerate case 0 < σ_lam: apply Hansen_PSE.Ch09.theorem_9_1_eventually!
    have hvar_sum_lim : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i : Fin n, Var[U n i; P])
        atTop (𝓝 σ_lam) := by
      refine hv0_lim.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn1
      have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      simp only [hv0_var, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn_rpos.ne']
    have hvar_lb : ∀ᶠ n : ℕ in atTop,
        σ_lam / 2 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, Var[U n i; P] :=
      (hvar_sum_lim.eventually (lt_mem_nhds (half_lt_self hσ_pos))).mono fun _ h => h.le
    -- Uniform square integrability of U n i from hUI_sq
    have hU2_ui : UniformIntegrable (fun n ω => (⟪lam, G n 0 ω⟫) ^ 2) 1 P := by
      have hdom_G : UniformIntegrable
          (fun n ω => (‖lam‖ ^ 2 + 1) * (1 + ‖G n 0 ω‖ ^ 2)) 1 P :=
        uniformIntegrable_const_add_mul hUI_sq (fun _ _ => sq_nonneg _) _ (by positivity)
      refine uniformIntegrable_of_dominated hdom_G
        (fun n => ((hproj_m.comp (hG_meas n 0)).pow_const 2).aestronglyMeasurable) fun n ω => ?_
      rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (by positivity)]
      have hcs : (⟪lam, G n 0 ω⟫) ^ 2 ≤ ‖lam‖ ^ 2 * ‖G n 0 ω‖ ^ 2 := by
        rw [← sq_abs, ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
      nlinarith [sq_nonneg ‖G n 0 ω‖, sq_nonneg ‖lam‖]
    have husi : Tendsto (fun M : ℝ => Filter.limsup (fun n : ℕ =>
        ⨆ i : Fin n, ENNReal.ofReal
          (∫ ω in {ω | M < (U n i ω) ^ 2}, (U n i ω) ^ 2 ∂P)) atTop) atTop (𝓝 0) := by
      rw [ENNReal.tendsto_atTop_zero]
      intro η hη
      rcases eq_or_ne η ⊤ with rfl | hη_top
      · exact ⟨0, fun _ _ => le_top⟩
      have hη_pos : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hη_top
      have hη2 : (0 : ℝ≥0∞) < ENNReal.ofReal (η.toReal / 2) :=
        ENNReal.ofReal_pos.mpr (half_pos hη_pos)
      obtain ⟨M_nn, hM_spec⟩ := hU2_ui.spec one_ne_zero ENNReal.one_ne_top hη2
      refine ⟨(M_nn : ℝ), fun M hM => ?_⟩
      have hbd_all : ∀ (n : ℕ) (i : Fin n),
          ENNReal.ofReal (∫ ω in {ω | M < (U n i ω) ^ 2}, (U n i ω) ^ 2 ∂P) ≤
            ENNReal.ofReal (η.toReal / 2) := by
        intro n i
        -- Transfer from i to 0 by IdentDistrib
        have hid_ind : IdentDistrib
            (({ω | M < (U n i ω) ^ 2}).indicator (fun ω => (U n i ω) ^ 2))
            (({ω | M < (⟪lam, G n 0 ω⟫) ^ 2}).indicator (fun ω => (⟪lam, G n 0 ω⟫) ^ 2)) P P := by
          let indM : ℝ → ℝ := (Ioi M).indicator id
          have hm_ind : Measurable indM := measurable_id.indicator measurableSet_Ioi
          have h1 : ({ω | M < (U n i ω) ^ 2}).indicator (fun ω => (U n i ω) ^ 2) =
              (indM ∘ fun x : ℝ => x ^ 2) ∘ U n i := by
            ext ω; by_cases h : M < (U n i ω) ^ 2 <;> simp [indM, h]
          have h2 : ({ω | M < (⟪lam, G n 0 ω⟫) ^ 2}).indicator (fun ω => (⟪lam, G n 0 ω⟫) ^ 2) =
              (indM ∘ fun x : ℝ => x ^ 2) ∘ (fun ω => ⟪lam, G n 0 ω⟫) := by
            ext ω; by_cases h : M < (⟪lam, G n 0 ω⟫) ^ 2 <;> simp [indM, h]
          rw [h1, h2]
          exact ((hident n i.1 i.2).comp hproj_m).comp (hm_ind.comp (measurable_id.pow_const 2))
        have hint0 : Integrable (fun ω => (⟪lam, G n 0 ω⟫) ^ 2) P :=
          memLp_one_iff_integrable.mp (hU2_ui.memLp n)
        have hset_eq_i : ∫ ω in {ω | M < (U n i ω) ^ 2}, (U n i ω) ^ 2 ∂P =
            ∫ ω in {ω | M < (⟪lam, G n 0 ω⟫) ^ 2}, (⟪lam, G n 0 ω⟫) ^ 2 ∂P := by
          have hm_i : MeasurableSet {ω | M < (U n i ω) ^ 2} :=
            measurableSet_lt measurable_const ((hU_meas n i).pow_const 2)
          have hm_0 : MeasurableSet {ω | M < (⟪lam, G n 0 ω⟫) ^ 2} :=
            measurableSet_lt measurable_const ((hproj_m.comp (hG_meas n 0)).pow_const 2)
          rw [← integral_indicator hm_i, hid_ind.integral_eq, integral_indicator hm_0]
        rw [hset_eq_i]
        have hsub_M : {ω | M < (⟪lam, G n 0 ω⟫) ^ 2} ⊆
            {ω | M_nn ≤ ‖(⟪lam, G n 0 ω⟫) ^ 2‖₊} := by
          intro ω hω
          rw [Set.mem_ofPred_eq] at hω ⊢
          rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact hM.trans hω.le
        have hmono := setIntegral_mono_set hint0.integrableOn
          (ae_of_all (P.restrict _) fun ω => sq_nonneg ⟪lam, G n 0 ω⟫)
          (Eventually.of_forall hsub_M)
        have hlint0 : ENNReal.ofReal
            (∫ ω in {ω | M_nn ≤ ‖(⟪lam, G n 0 ω⟫) ^ 2‖₊}, (⟪lam, G n 0 ω⟫) ^ 2 ∂P) =
            eLpNorm ({ω | M_nn ≤ ‖(⟪lam, G n 0 ω⟫) ^ 2‖₊}.indicator
              (fun ω => (⟪lam, G n 0 ω⟫) ^ 2)) 1 P := by
          have hm_s : MeasurableSet {ω | M_nn ≤ ‖(⟪lam, G n 0 ω⟫) ^ 2‖₊} :=
            measurableSet_le measurable_const ((hproj_m.comp (hG_meas n 0)).pow_const 2).nnnorm
          rw [← integral_indicator hm_s,
            eLpNorm_one_eq_lintegral_enorm (hint0.indicator hm_s).aestronglyMeasurable,
            ← ofReal_integral_norm_eq_lintegral_enorm (hint0.indicator hm_s)]
          congr 1; refine integral_congr_ae (ae_of_all P fun ω => ?_)
          exact (Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ => sq_nonneg _) ω)).symm
        calc ENNReal.ofReal (∫ ω in {ω | M < (⟪lam, G n 0 ω⟫) ^ 2}, (⟪lam, G n 0 ω⟫) ^ 2 ∂P)
            ≤ ENNReal.ofReal
                (∫ ω in {ω | M_nn ≤ ‖(⟪lam, G n 0 ω⟫) ^ 2‖₊}, (⟪lam, G n 0 ω⟫) ^ 2 ∂P) :=
              ENNReal.ofReal_le_ofReal hmono
          _ ≤ ENNReal.ofReal (η.toReal / 2) := by rw [hlint0]; exact hM_spec n
      have hsup_le : ∀ n : ℕ,
          (⨆ i : Fin n, ENNReal.ofReal
            (∫ ω in {ω | M < (U n i ω) ^ 2}, (U n i ω) ^ 2 ∂P)) ≤
            ENNReal.ofReal (η.toReal / 2) :=
        fun n => iSup_le (hbd_all n)
      calc Filter.limsup (fun n : ℕ =>
              ⨆ i : Fin n, ENNReal.ofReal
                (∫ ω in {ω | M < (U n i ω) ^ 2}, (U n i ω) ^ 2 ∂P)) atTop
          ≤ Filter.limsup (fun _ : ℕ => ENNReal.ofReal (η.toReal / 2)) atTop :=
            Filter.limsup_le_limsup (Eventually.of_forall hsup_le)
        _ = ENNReal.ofReal (η.toReal / 2) := Filter.limsup_const _
        _ ≤ ENNReal.ofReal η.toReal := ENNReal.ofReal_le_ofReal (by linarith)
        _ ≤ η := ENNReal.ofReal_toReal_le
    have hlin := Hansen_PSE.Ch09.result_9_5_uniform_square_integrability_ennreal
      (P := fun _ => P) (half_pos hσ_pos) hU_L2 hU_mean husi hvar_lb
    have hσ_ev_pos : ∀ᶠ n : ℕ in atTop, 0 < ∑ i : Fin n, Var[U n i; P] := by
      filter_upwards [eventually_ge_atTop 1, hvar_lb] with n hn1 hlb
      have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hmul := mul_le_mul_of_nonneg_left hlb hn_rpos.le
      rw [← mul_assoc, mul_inv_cancel₀ hn_rpos.ne', one_mul] at hmul
      linarith [mul_pos hn_rpos (half_pos hσ_pos)]
    have hZ01 : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) :=
      ⟨aemeasurable_id, Measure.map_id⟩
    have hclt_std := Hansen_PSE.Ch09.theorem_9_1_eventually
      (P := fun _ => P) (r := id) hU_meas hU_indep hU_L2 hU_mean hσ_ev_pos hlin hZ01
    -- Multiply standardized sum by √(n⁻¹ ∑ Var[U n i]) → √σ_lam via Slutsky!
    let scale_n : ℕ → Ω → ℝ := fun n _ => Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, Var[U n i; P])
    have hscale_lim : Tendsto (fun (n : ℕ) => Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, Var[U n i; P]))
        atTop (𝓝 (Real.sqrt σ_lam)) :=
      (Real.continuous_sqrt.tendsto σ_lam).comp hvar_sum_lim
    have hscale_inm : TendstoInMeasure P scale_n atTop (fun _ => Real.sqrt σ_lam) := by
      rw [tendstoInMeasure_iff_norm]
      intro ε hε
      have hev : ∀ᶠ n : ℕ in atTop,
          |Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, Var[U n i; P]) - Real.sqrt σ_lam| < ε := by
        simpa [Real.dist_eq] using hscale_lim.eventually (Metric.ball_mem_nhds _ hε)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with n hn
      have hempty : {ω : Ω | ε ≤ ‖scale_n n ω - Real.sqrt σ_lam‖} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        simpa [scale_n, Real.norm_eq_abs] using hn
      rw [hempty, measure_empty]
    have hprod_clt := hclt_std.continuous_comp_prodMk_of_tendstoInMeasure_const
      (g := fun p : ℝ × ℝ => p.2 * p.1) (continuous_snd.mul continuous_fst)
      hscale_inm (fun _ => aemeasurable_const)
    -- For n ≥ 1 with ∑ Var > 0, scale_n * (∑ U / √(∑ Var)) = ⟪lam, W_vec n ω⟫!
    have hlhs_ev : ∀ᶠ n : ℕ in atTop,
        (fun ω => scale_n n ω * ((∑ i : Fin n, U n i ω) /
          Real.sqrt (∑ j : Fin n, Var[U n j; P]))) =
        fun ω => ⟪lam, W_vec n ω⟫ := by
      filter_upwards [eventually_ge_atTop 1, hσ_ev_pos] with n hn1 hsp
      ext ω
      rw [hW_lam_eq]
      dsimp [scale_n, id]
      have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hsn_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_rpos).ne'
      have hsv_ne : Real.sqrt (∑ j : Fin n, Var[U n j; P]) ≠ 0 := (Real.sqrt_pos.mpr hsp).ne'
      rw [Real.sqrt_mul (inv_nonneg.mpr hn_rpos.le), Real.sqrt_inv]
      field_simp [hsn_ne, hsv_ne]
    have hmap_scale : (gaussianReal 0 1).map (fun z : ℝ => Real.sqrt σ_lam * id z) =
        gaussianReal 0 σ_lam.toNNReal := by
      have hm := ProbabilityTheory.gaussianReal_map_const_mul (μ := 0) (v := 1) (Real.sqrt σ_lam)
      have hv_eq : NNReal.mk (Real.sqrt σ_lam ^ 2) (sq_nonneg _) * 1 = σ_lam.toNNReal := by
        apply NNReal.eq
        simp [Real.sq_sqrt hσ_pos.le, Real.coe_toNNReal _ hσ_pos.le]
      simpa [mul_zero, hv_eq] using hm
    have hw := (tendstoInDistribution_iff_weakConverges
      hprod_clt.forall_aemeasurable hprod_clt.aemeasurable_limit).mp hprod_clt
    rw [hmap_scale] at hw
    intro f
    refine (hw f).congr' (hlhs_ev.mono fun n hn => ?_)
    dsimp only
    congr 2
    ext ω
    rw [← div_eq_inv_mul]
    exact congrFun hn ω

private lemma local_array_ols_asymptotics
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k q : ℕ}
    {Y_arr : ℕ → ℕ → Ω → ℝ}
    {X_arr : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {e_arr : ℕ → ℕ → Ω → ℝ}
    {β_seq : ℕ → EuclideanSpace ℝ (Fin k)}
    {β₀ d : EuclideanSpace ℝ (Fin k)}
    {Q Ω_mat : Matrix (Fin k) (Fin k) ℝ}
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)}
    {θ₀ h : EuclideanSpace ℝ (Fin q)}
    (ha : LocalAlternativeArray P Y_arr X_arr e_arr β_seq β₀ d Q Ω_mat r θ₀ h) :
    let V_β := Q⁻¹ * Ω_mat * Q⁻¹
    V_β.PosSemidef ∧
      TendstoInMeasure P (fun n ω => (Ch07.sampleGram (X_arr n) n ω)⁻¹)
        atTop (fun _ => Q⁻¹) ∧
      (∀ n, Measurable (Ch07.olsEstimator (Y_arr n) (X_arr n) n)) ∧
      Tendsto β_seq atTop (𝓝 β₀) ∧
      TendstoInMeasure P (fun n ω => Ch07.olsEstimator (Y_arr n) (X_arr n) n ω - β_seq n)
        atTop (fun _ => 0) ∧
      TendstoInMeasure P (fun n ω => Ch07.olsEstimator (Y_arr n) (X_arr n) n ω)
        atTop (fun _ => β₀) ∧
      TendstoInDistribution
        (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (Ch07.olsEstimator (Y_arr n) (X_arr n) n ω - β_seq n))
        atTop (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
        (fun _ => P) (multivariateGaussian 0 V_β) := by
  dsimp only
  set V_β := Q⁻¹ * Ω_mat * Q⁻¹
  let M4 : ℕ → Ω → ℝ := fun n ω => ‖X_arr n 0 ω‖ ^ 4 + (e_arr n 0 ω) ^ 4
  have hM4_nn : ∀ n ω, 0 ≤ M4 n ω := fun _ _ => add_nonneg (by positivity) (by positivity)
  have hDom1 : UniformIntegrable (fun n ω => (2 : ℝ) * (1 + M4 n ω)) 1 P :=
    uniformIntegrable_const_add_mul ha.uniformIntegrable_fourth hM4_nn 2 (by norm_num)
  -- Helper to extract row iIndepFun and IdentDistrib of any measurable φ(e, X)
  have hrow_iid : ∀ {α : Type} [MeasurableSpace α]
      (φ : ℝ × EuclideanSpace ℝ (Fin k) → α) (hφ : Measurable φ),
      (∀ n : ℕ, iIndepFun (fun i : Fin n => fun ω => φ (e_arr n i.1 ω, X_arr n i.1 ω)) P) ∧
      (∀ (n i : ℕ), i < n →
        IdentDistrib (fun ω => φ (e_arr n i ω, X_arr n i ω))
          (fun ω => φ (e_arr n 0 ω, X_arr n 0 ω)) P P) :=
    fun φ hφ => ⟨fun n => (ha.indep_row n).comp (fun _ => φ) (fun _ => hφ),
      fun n i hi => (ha.ident_row n i hi).comp hφ⟩
  -- Step 1: sampleGram (X_arr n) n →p Q and (sampleGram)⁻¹ →p Q⁻¹
  have hQhat_inm : TendstoInMeasure P (fun n ω => Ch07.sampleGram (X_arr n) n ω)
      atTop (fun _ => Q) := by
    rw [Ch07.tendstoInMeasure_matrix_iff_entry]
    intro a b
    let φ : ℝ × EuclideanSpace ℝ (Fin k) → ℝ := fun z => z.2 a * z.2 b
    have hφ : Measurable φ :=
      ((PiLp.continuous_apply 2 _ a).comp continuous_snd).measurable.mul
        ((PiLp.continuous_apply 2 _ b).comp continuous_snd).measurable
    obtain ⟨hind, hid⟩ := hrow_iid φ hφ
    have hUI_ab : UniformIntegrable (fun n ω => X_arr n 0 ω a * X_arr n 0 ω b) 1 P := by
      refine uniformIntegrable_of_dominated hDom1
        (fun n => (hφ.comp ((ha.measurable_e n 0).prodMk (ha.measurable_X n 0))).aestronglyMeasurable)
        fun n ω => ?_
      rw [show |(2 : ℝ) * (1 + M4 n ω)| = 2 * (1 + M4 n ω) from
        abs_of_nonneg (by linarith [hM4_nn n ω])]
      have ha_le : |X_arr n 0 ω a| ≤ ‖X_arr n 0 ω‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (X_arr n 0 ω) a
      have hb_le : |X_arr n 0 ω b| ≤ ‖X_arr n 0 ω‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (X_arr n 0 ω) b
      have hprod : |X_arr n 0 ω a * X_arr n 0 ω b| ≤ ‖X_arr n 0 ω‖ ^ 2 := by
        rw [abs_mul, sq]; exact mul_le_mul ha_le hb_le (abs_nonneg _) (norm_nonneg _)
      have hsq4 : ‖X_arr n 0 ω‖ ^ 2 ≤ 1 + ‖X_arr n 0 ω‖ ^ 4 := by
        nlinarith [sq_nonneg (‖X_arr n 0 ω‖ ^ 2 - 1)]
      dsimp [M4]; nlinarith [sq_nonneg (e_arr n 0 ω ^ 2)]
    have hm_ab : Tendsto (fun n => ∫ ω, X_arr n 0 ω a * X_arr n 0 ω b ∂P) atTop (𝓝 (Q a b)) := by
      have hcont : Continuous (fun M : Matrix (Fin k) (Fin k) ℝ => M a b) :=
        (continuous_apply b).comp (continuous_apply a)
      exact (hcont.tendsto Q).comp ha.tendsto_Q
    have hw := tendstoInMeasure_rowMean_of_uniformIntegrable
      (fun n i => hφ.comp ((ha.measurable_e n i).prodMk (ha.measurable_X n i)))
      hind hid hUI_ab hm_ab
    exact hw.congr (fun n => Eventually.of_forall fun ω => by simp [Ch07.sampleGram, Matrix.sum_apply, φ])
      (Eventually.of_forall fun _ => rfl)
  have hQinv_inm : TendstoInMeasure P (fun n ω => (Ch07.sampleGram (X_arr n) n ω)⁻¹)
      atTop (fun _ => Q⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
      (Ch07.continuousAt_inv_of_posDef ha.posDef_Q) hQhat_inm
  -- Step 2: Score CLT n^{-1/2} ∑ e_{n,i} • X_{n,i} →d N(0, Ω_mat)
  let G_sc : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin k) := fun n i ω => e_arr n i ω • X_arr n i ω
  have hG_meas : ∀ n i, Measurable (G_sc n i) :=
    fun n i => (ha.measurable_e n i).smul (ha.measurable_X n i)
  obtain ⟨hG_indep, hG_ident⟩ := hrow_iid (fun z : ℝ × EuclideanSpace ℝ (Fin k) => z.1 • z.2)
    (measurable_fst.smul measurable_snd)
  have hG_ui_sq : UniformIntegrable (fun n ω => ‖G_sc n 0 ω‖ ^ 2) 1 P := by
    refine uniformIntegrable_of_dominated hDom1
      (fun n => ((hG_meas n 0).norm.pow_const 2).aestronglyMeasurable) fun n ω => ?_
    rw [abs_of_nonneg (sq_nonneg _),
      show |(2 : ℝ) * (1 + M4 n ω)| = 2 * (1 + M4 n ω) from abs_of_nonneg (by linarith [hM4_nn n ω])]
    dsimp [G_sc, M4]
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    nlinarith [sq_nonneg (‖X_arr n 0 ω‖ ^ 2 - (e_arr n 0 ω) ^ 2)]
  have hG_mean : ∀ n a, ∫ ω, G_sc n 0 ω a ∂P = 0 := by
    intro n a
    have heq : (fun ω => G_sc n 0 ω a) = fun ω => X_arr n 0 ω a * e_arr n 0 ω := by
      ext ω; simp [G_sc, mul_comm]
    rw [heq]; exact ha.orthog n a
  have hG_cov : Tendsto (fun n => Matrix.of fun a b => ∫ ω, G_sc n 0 ω a * G_sc n 0 ω b ∂P)
      atTop (𝓝 Ω_mat) := by
    refine ha.tendsto_Ω.congr fun n => ?_
    ext a b; simp only [Matrix.of_apply, G_sc, PiLp.smul_apply, smul_eq_mul]
    exact integral_congr_ae (ae_of_all P fun _ => by ring)
  obtain ⟨hΩ_psd, hscore_clt⟩ := tendstoInDistribution_rowSum_of_uniformSquareIntegrable
    hG_meas hG_indep hG_ident hG_mean hG_ui_sq hG_cov
  have hQinv_symm : (Q⁻¹)ᵀ = Q⁻¹ := ha.posDef_Q.inv.isHermitian.isSymm.eq
  have hVβ_psd : V_β.PosSemidef := by
    have h1 := hΩ_psd.mul_mul_conjTranspose_same Q⁻¹
    rwa [conjTranspose_eq_transpose_of_trivial, hQinv_symm] at h1
  -- Step 3: √n (β̂_n - β_n) →d N(0, V_β) and β̂_n →p β₀
  let C_qinv : ℕ → Ω → EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    fun n ω => ProbabilityTheory.matrixToEuclideanCLMRect (Ch07.sampleGram (X_arr n) n ω)⁻¹
  let C_Q0 : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    ProbabilityTheory.matrixToEuclideanCLMRect Q⁻¹
  have hCq_inm : TendstoInMeasure P C_qinv atTop (fun _ => C_Q0) := by
    let vecToCLM : EuclideanSpace ℝ (Fin k × Fin k) →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) :=
      { toFun := fun v => ProbabilityTheory.matrixToEuclideanCLMRect (Matrix.of fun a b => v (a, b))
        map_add' := fun u v => by
          ext x a; simp [ProbabilityTheory.ofLp_matrixToEuclideanCLMRect, Matrix.mulVec,
            dotProduct, add_mul, Finset.sum_add_distrib]
        map_smul' := fun r_s v => by
          ext x a; simp [ProbabilityTheory.ofLp_matrixToEuclideanCLMRect, Matrix.mulVec,
            dotProduct, mul_assoc, Finset.mul_sum] }
    have hv_inm : TendstoInMeasure P
        (fun n ω => WithLp.toLp 2 fun p : Fin k × Fin k => (Ch07.sampleGram (X_arr n) n ω)⁻¹ p.1 p.2)
        atTop (fun _ => WithLp.toLp 2 fun p => Q⁻¹ p.1 p.2) := by
      rw [tendstoInMeasure_euclideanSpace_iff_coord]
      exact fun p => (Ch07.tendstoInMeasure_matrix_iff_entry.mp hQinv_inm) p.1 p.2
    have hm := tendstoInMeasure_comp_continuousAt_const (h := fun v => vecToCLM v)
      vecToCLM.continuous_of_finiteDimensional.continuousAt hv_inm
    exact hm.congr (fun _ => Eventually.of_forall fun _ => by ext x a; rfl)
      (Eventually.of_forall fun _ => by ext x a; rfl)
  have hQhat_aem : ∀ n, AEMeasurable (Ch07.sampleGram (X_arr n) n) P := fun n => by
    refine AEMeasurable.of_eval fun a => AEMeasurable.of_eval fun b => ?_
    simp only [Ch07.sampleGram, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
    exact (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ =>
      ((PiLp.continuous_apply 2 _ a).measurable.comp (ha.measurable_X n i)).aemeasurable.mul
        ((PiLp.continuous_apply 2 _ b).measurable.comp (ha.measurable_X n i)).aemeasurable).const_mul _
  have hCq_aem : ∀ n, AEMeasurable (C_qinv n) P := fun n => by
    have hinv := aemeasurable_matrix_inv_ch09 (hQhat_aem n)
    let vecToCLM : EuclideanSpace ℝ (Fin k × Fin k) →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) :=
      { toFun := fun v => ProbabilityTheory.matrixToEuclideanCLMRect (Matrix.of fun a b => v (a, b))
        map_add' := fun u v => by
          ext x a; simp [ProbabilityTheory.ofLp_matrixToEuclideanCLMRect, Matrix.mulVec,
            dotProduct, add_mul, Finset.sum_add_distrib]
        map_smul' := fun r_s v => by
          ext x a; simp [ProbabilityTheory.ofLp_matrixToEuclideanCLMRect, Matrix.mulVec,
            dotProduct, mul_assoc, Finset.mul_sum] }
    have hv : AEMeasurable
        (fun ω => WithLp.toLp 2 fun p : Fin k × Fin k => (Ch07.sampleGram (X_arr n) n ω)⁻¹ p.1 p.2) P :=
      (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
        (AEMeasurable.of_eval fun p => aemeasurable_matrix_entry_ch09 hinv p.1 p.2)
    have h1 := vecToCLM.continuous_of_finiteDimensional.measurable.comp_aemeasurable hv
    exact h1.congr (ae_of_all P fun _ => by ext x a; rfl)
  let z_beta : ℕ → Ω → EuclideanSpace ℝ (Fin k) :=
    fun n ω => Real.sqrt (n : ℝ) • (Ch07.olsEstimator (Y_arr n) (X_arr n) n ω - β_seq n)
  let z_score_prod : ℕ → Ω → EuclideanSpace ℝ (Fin k) :=
    fun n ω => C_qinv n ω ((Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, G_sc n i ω)
  have hmain_ols : TendstoInDistribution z_score_prod atTop C_Q0
      (fun _ => P) (multivariateGaussian 0 Ω_mat) :=
    (hscore_clt.continuous_comp_prodMk_of_tendstoInMeasure_const
      (g := fun p : EuclideanSpace ℝ (Fin k) ×
        (EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) => p.2 p.1)
      (continuous_snd.clm_apply continuous_fst) hCq_inm hCq_aem).congr
      (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
  have hols_arr_meas : ∀ n, Measurable (Ch07.olsEstimator (Y_arr n) (X_arr n) n) := by
    intro n
    have hY_m : ∀ i, Measurable (Y_arr n i) := fun i => by
      have heq : Y_arr n i = fun ω => ⟪X_arr n i ω, β_seq n⟫ + e_arr n i ω :=
        funext (ha.linear_eq n i)
      rw [heq]
      exact ((continuous_id.inner continuous_const).measurable.comp (ha.measurable_X n i)).add
        (ha.measurable_e n i)
    have hXY_m : Measurable (Ch07.sampleCross (X_arr n) (Y_arr n) n) :=
      (Finset.measurable_sum (Finset.range n) fun i _ =>
        (hY_m i).smul (ha.measurable_X n i)).const_smul (n : ℝ)⁻¹
    let vecToMat : EuclideanSpace ℝ (Fin k × Fin k) → Matrix (Fin k) (Fin k) ℝ :=
      fun v => Matrix.of fun a b => v (a, b)
    have hvm_c : Continuous vecToMat :=
      continuous_pi fun a => continuous_pi fun b => PiLp.continuous_apply 2 _ (a, b)
    let G_v : Ω → EuclideanSpace ℝ (Fin k × Fin k) :=
      fun ω => WithLp.toLp 2 fun p => Ch07.sampleGram (X_arr n) n ω p.1 p.2
    have hGv_m : Measurable G_v :=
      (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun p => by
        simp only [Ch07.sampleGram, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
        exact (Finset.measurable_sum (Finset.range n) fun i _ =>
          ((PiLp.continuous_apply 2 _ p.1).measurable.comp (ha.measurable_X n i)).mul
            ((PiLp.continuous_apply 2 _ p.2).measurable.comp (ha.measurable_X n i))).const_mul _)
    refine (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun a => ?_)
    dsimp [Ch07.olsEstimator]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.measurable_sum Finset.univ fun b _ => ?_
    have hinv_ab : Measurable (fun ω => (Ch07.sampleGram (X_arr n) n ω)⁻¹ a b) := by
      have heq : (fun ω => (Ch07.sampleGram (X_arr n) n ω)⁻¹ a b) =
          (fun v => ((vecToMat v).det)⁻¹ * (vecToMat v).adjugate a b) ∘ G_v := by
        ext ω; dsimp [Function.comp_apply]
        have h1 : vecToMat (G_v ω) = Ch07.sampleGram (X_arr n) n ω := by ext r s; rfl
        rw [h1]; simp [Matrix.inv_def, Ring.inverse_eq_inv]
      rw [heq]
      exact (hvm_c.matrix_det.measurable.inv.mul
        (((continuous_apply b).comp ((continuous_apply a).comp hvm_c.matrix_adjugate)).measurable)).comp
        hGv_m
    exact hinv_ab.mul ((PiLp.continuous_apply 2 _ b).measurable.comp hXY_m)
  have hQdet_inm : TendstoInMeasure P (fun n ω => (Ch07.sampleGram (X_arr n) n ω).det)
      atTop (fun _ => Q.det) :=
    tendstoInMeasure_comp_continuousAt_const (h := Matrix.det)
      continuous_id.matrix_det.continuousAt hQhat_inm
  have hz_rem_inm : TendstoInMeasure P (fun n ω => z_beta n ω - z_score_prod n ω)
      atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hb := (tendstoInMeasure_iff_norm.mp hQdet_inm) (Q.det / 2) (half_pos ha.posDef_Q.det_pos)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    refine measure_mono fun ω hω => ?_
    by_contra hlt
    simp only [Set.mem_ofPred, not_le, Real.norm_eq_abs] at hlt hω
    have hdet_pos : 0 < (Ch07.sampleGram (X_arr n) n ω).det := by
      linarith [(abs_lt.mp hlt).1, ha.posDef_Q.det_pos]
    have hdu : IsUnit (Ch07.sampleGram (X_arr n) n ω).det := Ne.isUnit hdet_pos.ne'
    have hcross_eq : (Ch07.sampleCross (X_arr n) (Y_arr n) n ω).ofLp =
        Ch07.sampleGram (X_arr n) n ω *ᵥ (β_seq n).ofLp +
          (n : ℝ)⁻¹ • (∑ i ∈ Finset.range n, G_sc n i ω).ofLp := by
      ext a
      have hsum : ∀ f : ℕ → EuclideanSpace ℝ (Fin k),
          (∑ i ∈ Finset.range n, f i).ofLp a = ∑ i ∈ Finset.range n, (f i).ofLp a := by
        intro f; induction n with
        | zero => rfl
        | succ m _ => simp [Finset.sum_range_succ]
      simp only [Ch07.sampleCross, Ch07.sampleGram, ha.linear_eq, G_sc, PiLp.smul_apply, hsum,
        Pi.add_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply,
        Matrix.sum_apply, Matrix.of_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : ∑ x : Fin k, (n : ℝ)⁻¹ * (X_arr n i ω a * X_arr n i ω x) * (β_seq n) x =
          (n : ℝ)⁻¹ * ((∑ x : Fin k, (β_seq n) x * X_arr n i ω x) * X_arr n i ω a) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [h1]; ring
    have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hsn_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_rpos).ne'
    have hsq_n : Real.sqrt (n : ℝ) * (n : ℝ)⁻¹ = (Real.sqrt (n : ℝ))⁻¹ := by
      have h1 : (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
        (Real.mul_self_sqrt hn_rpos.le).symm
      field_simp [hsn_ne, hn_rpos.ne']
      linarith
    have hz0 : z_beta n ω - z_score_prod n ω = 0 := by
      ext a
      dsimp [z_beta, z_score_prod, C_qinv, Ch07.olsEstimator]
      rw [hcross_eq, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdu,
        Matrix.one_mulVec, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, add_sub_cancel_left, ← mul_assoc, hsq_n]
      simp [Pi.smul_apply, smul_eq_mul]
    simp [hz0, hε.not_ge] at hω
  have hz_rem_aem : ∀ n, AEMeasurable (fun ω => z_beta n ω - z_score_prod n ω) P := fun n =>
    (((hols_arr_meas n).aemeasurable.sub_const (β_seq n)).const_smul (Real.sqrt (n : ℝ))).sub
      (hmain_ols.forall_aemeasurable n)
  have hz_beta_raw : TendstoInDistribution z_beta atTop C_Q0
      (fun _ => P) (multivariateGaussian 0 Ω_mat) :=
    (hmain_ols.add_of_tendstoInMeasure_const hz_rem_inm hz_rem_aem).congr
      (fun _ => Eventually.of_forall fun _ => add_sub_cancel _ _)
      (Eventually.of_forall fun _ => add_zero _)
  have hz_beta_clt : TendstoInDistribution z_beta atTop
      (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
      (fun _ => P) (multivariateGaussian 0 V_β) := by
    have hmap_V : (multivariateGaussian 0 Ω_mat).map C_Q0 =
        multivariateGaussian 0 V_β := by
      rw [multivariateGaussian_map_clm C_Q0 0 hΩ_psd, map_zero,
        clmToMatrix_matrixToEuclideanCLMRect, hQinv_symm]
    have : IsProbabilityMeasure ((multivariateGaussian 0 Ω_mat).map C_Q0) :=
      isProbabilityMeasure_map_of_aemeasurable hz_beta_raw.aemeasurable_limit
    refine ⟨hz_beta_raw.forall_aemeasurable, aemeasurable_id, ?_⟩
    have hpt : (⟨(multivariateGaussian 0 Ω_mat).map C_Q0,
        inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin k))) =
        ⟨(multivariateGaussian 0 V_β).map id, inferInstance⟩ :=
      Subtype.ext (hmap_V.trans Measure.map_id.symm)
    rw [← hpt]
    exact hz_beta_raw.tendsto
  -- Deduce β̂_n - β_n →p 0 and β_n → β₀, hence β̂_n →p β₀
  have hz_tight : BoundedInProbability (fun _ : ℕ => P) z_beta atTop 1 :=
    Hansen_PSE.Ch08.result_8_14_distributional_convergence_implies hz_beta_clt
  have hβ_diff_inm : TendstoInMeasure P
      (fun n ω => Ch07.olsEstimator (Y_arr n) (X_arr n) n ω - β_seq n) atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    refine ENNReal.tendsto_atTop_zero.mpr fun η hη => ?_
    rcases eq_or_ne η ⊤ with rfl | hη_top
    · exact ⟨0, fun _ _ => le_top⟩
    have hη_pos : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hη_top
    have hη2_pos : 0 < η.toReal / 2 := half_pos hη_pos
    obtain ⟨M₁, hM₁_nn, hls⟩ := hz_tight (η.toReal / 2) hη2_pos
    simp only [Pi.one_apply, abs_one, mul_one] at hls
    have hlt : ENNReal.ofReal (η.toReal / 2) < ENNReal.ofReal η.toReal :=
      (ENNReal.ofReal_lt_ofReal_iff hη_pos).mpr (by linarith)
    have ht_ev : ∀ᶠ n : ℕ in atTop, P {ω | M₁ < ‖z_beta n ω‖} ≤ ENNReal.ofReal η.toReal :=
      (eventually_lt_of_limsup_lt (hls.trans_lt hlt)).mono fun _ h => h.le
    obtain ⟨N_s, hN_s⟩ := exists_nat_gt ((M₁ / ε) ^ 2)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((eventually_ge_atTop (max N_s 1)).and ht_ev)
    refine ⟨N₁, fun n hn => ?_⟩
    obtain ⟨hns, ht_n⟩ := hN₁ n hn
    have hn1 : 1 ≤ n := (le_max_right N_s 1).trans hns
    have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hn_gt : (M₁ / ε) ^ 2 < (n : ℝ) :=
      lt_of_lt_of_le hN_s (Nat.cast_le.mpr ((le_max_left N_s 1).trans hns))
    have hsub : {ω | ε ≤ ‖Ch07.olsEstimator (Y_arr n) (X_arr n) n ω - β_seq n - 0‖} ⊆
        {ω | M₁ < ‖z_beta n ω‖} := by
      intro ω hω
      rw [Set.mem_ofPred_eq, sub_zero] at hω
      rw [Set.mem_ofPred_eq]
      dsimp [z_beta]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr hn_rpos)]
      have hsn_gt : M₁ / ε < Real.sqrt (n : ℝ) := by
        have h1 := Real.sqrt_lt_sqrt (sq_nonneg _) hn_gt
        rwa [Real.sqrt_sq_eq_abs, abs_of_nonneg (div_nonneg hM₁_nn hε.le)] at h1
      have hmul : M₁ < Real.sqrt (n : ℝ) * ε := (div_lt_iff₀ hε).mp hsn_gt
      exact hmul.trans_le (mul_le_mul_of_nonneg_left hω (Real.sqrt_nonneg _))
    exact (measure_mono hsub).trans (ht_n.trans ENNReal.ofReal_toReal_le)
  have hβ_seq_lim : Tendsto β_seq atTop (𝓝 β₀) := by
    have hinv_sqrt : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hsm := hinv_sqrt.smul ha.tendsto_local_beta
    rw [zero_smul] at hsm
    have hadd := hsm.add (tendsto_const_nhds (x := β₀))
    rw [zero_add] at hadd
    refine hadd.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)).ne'
    simp [smul_smul, inv_mul_cancel₀ hsn]
  have hβ_seq_inm : TendstoInMeasure P (fun n (_ : Ω) => β_seq n) atTop (fun _ => β₀) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hev : ∀ᶠ n : ℕ in atTop, ‖β_seq n - β₀‖ < ε := by
      simpa [dist_eq_norm] using hβ_seq_lim.eventually (Metric.ball_mem_nhds β₀ hε)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with n hn
    have hempty : {ω : Ω | ε ≤ ‖β_seq n - β₀‖} = ∅ := by ext ω; simp [not_le.mpr hn]
    rw [hempty, measure_empty]
  have hols_cons : TendstoInMeasure P (fun n ω => Ch07.olsEstimator (Y_arr n) (X_arr n) n ω)
      atTop (fun _ => β₀) := by
    have hadd := tendstoInMeasure_comp_continuousAt_const
      (h := fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) => p.1 + p.2)
      (continuous_fst.add continuous_snd).continuousAt
      (tendstoInMeasure_prodMk_const hβ_diff_inm hβ_seq_inm)
    exact hadd.congr (fun _ => Eventually.of_forall fun _ => by simp)
      (Eventually.of_forall fun _ => by simp)
  exact ⟨hVβ_psd, hQinv_inm, hols_arr_meas, hβ_seq_lim, hβ_diff_inm, hols_cons, hz_beta_clt⟩

private lemma local_array_hc_consistency
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k q : ℕ}
    {Y_arr : ℕ → ℕ → Ω → ℝ}
    {X_arr : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {e_arr : ℕ → ℕ → Ω → ℝ}
    {β_seq : ℕ → EuclideanSpace ℝ (Fin k)}
    {β₀ d : EuclideanSpace ℝ (Fin k)}
    {Q Ω_mat : Matrix (Fin k) (Fin k) ℝ}
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)}
    {θ₀ h : EuclideanSpace ℝ (Fin q)}
    (ha : LocalAlternativeArray P Y_arr X_arr e_arr β_seq β₀ d Q Ω_mat r θ₀ h)
    (hQinv_inm : TendstoInMeasure P (fun n ω => (Ch07.sampleGram (X_arr n) n ω)⁻¹)
      atTop (fun _ => Q⁻¹))
    (hβ_diff_inm : TendstoInMeasure P
      (fun n ω => Ch07.olsEstimator (Y_arr n) (X_arr n) n ω - β_seq n) atTop (fun _ => 0))
    (hc : Ch07.HCEstimator) :
    TendstoInMeasure P (fun n ω => Ch07.varHatHC hc (Y_arr n) (X_arr n) n ω)
      atTop (fun _ => Q⁻¹ * Ω_mat * Q⁻¹) := by
  set V_β := Q⁻¹ * Ω_mat * Q⁻¹
  let M4 : ℕ → Ω → ℝ := fun n ω => ‖X_arr n 0 ω‖ ^ 4 + (e_arr n 0 ω) ^ 4
  have hM4_nn : ∀ n ω, 0 ≤ M4 n ω := fun _ _ => add_nonneg (by positivity) (by positivity)
  have hDom1 : UniformIntegrable (fun n ω => (2 : ℝ) * (1 + M4 n ω)) 1 P :=
    uniformIntegrable_const_add_mul ha.uniformIntegrable_fourth hM4_nn 2 (by norm_num)
  have hrow_iid : ∀ {α : Type} [MeasurableSpace α]
      (φ : ℝ × EuclideanSpace ℝ (Fin k) → α) (hφ : Measurable φ),
      (∀ n : ℕ, iIndepFun (fun i : Fin n => fun ω => φ (e_arr n i.1 ω, X_arr n i.1 ω)) P) ∧
      (∀ (n i : ℕ), i < n →
        IdentDistrib (fun ω => φ (e_arr n i ω, X_arr n i ω))
          (fun ω => φ (e_arr n 0 ω, X_arr n 0 ω)) P P) :=
    fun φ hφ => ⟨fun n => (ha.indep_row n).comp (fun _ => φ) (fun _ => hφ),
      fun n i hi => (ha.ident_row n i hi).comp hφ⟩
  -- First show omegaInfeas_n := n⁻¹ ∑ e_{n,i}² X_{n,i} X_{n,i}' →p Ω_mat
  let omegaInf : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ := fun n ω =>
    (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
      (e_arr n i ω) ^ 2 • Matrix.of fun a b => X_arr n i ω a * X_arr n i ω b
  have homegaInf_inm : TendstoInMeasure P omegaInf atTop (fun _ => Ω_mat) := by
    rw [Ch07.tendstoInMeasure_matrix_iff_entry]
    intro a b
    let φ : ℝ × EuclideanSpace ℝ (Fin k) → ℝ := fun z => z.2 a * z.2 b * z.1 ^ 2
    have hφ : Measurable φ :=
      (((PiLp.continuous_apply 2 _ a).comp continuous_snd).measurable.mul
        ((PiLp.continuous_apply 2 _ b).comp continuous_snd).measurable).mul
        (measurable_fst.pow_const 2)
    obtain ⟨hind, hid⟩ := hrow_iid φ hφ
    have hUI_e2 : UniformIntegrable (fun n ω => X_arr n 0 ω a * X_arr n 0 ω b * (e_arr n 0 ω) ^ 2) 1 P := by
      refine uniformIntegrable_of_dominated hDom1
        (fun n => (hφ.comp ((ha.measurable_e n 0).prodMk (ha.measurable_X n 0))).aestronglyMeasurable)
        fun n ω => ?_
      rw [show |(2 : ℝ) * (1 + M4 n ω)| = 2 * (1 + M4 n ω) from
        abs_of_nonneg (by linarith [hM4_nn n ω]), abs_mul, abs_mul,
        show |(e_arr n 0 ω) ^ 2| = (e_arr n 0 ω) ^ 2 from abs_of_nonneg (sq_nonneg _)]
      have ha_le : |X_arr n 0 ω a| ≤ ‖X_arr n 0 ω‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (X_arr n 0 ω) a
      have hb_le : |X_arr n 0 ω b| ≤ ‖X_arr n 0 ω‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (X_arr n 0 ω) b
      have hprod : |X_arr n 0 ω a| * |X_arr n 0 ω b| ≤ ‖X_arr n 0 ω‖ ^ 2 := by
        rw [sq]; exact mul_le_mul ha_le hb_le (abs_nonneg _) (norm_nonneg _)
      have h1 : |X_arr n 0 ω a| * |X_arr n 0 ω b| * (e_arr n 0 ω) ^ 2 ≤
          ‖X_arr n 0 ω‖ ^ 2 * (e_arr n 0 ω) ^ 2 :=
        mul_le_mul_of_nonneg_right hprod (sq_nonneg _)
      dsimp [M4]
      nlinarith [sq_nonneg (‖X_arr n 0 ω‖ ^ 2 - (e_arr n 0 ω) ^ 2)]
    have hm_ab : Tendsto (fun n => ∫ ω, X_arr n 0 ω a * X_arr n 0 ω b * (e_arr n 0 ω) ^ 2 ∂P)
        atTop (𝓝 (Ω_mat a b)) := by
      have hcont : Continuous (fun M : Matrix (Fin k) (Fin k) ℝ => M a b) :=
        (continuous_apply b).comp (continuous_apply a)
      exact (hcont.tendsto Ω_mat).comp ha.tendsto_Ω
    have hw := tendstoInMeasure_rowMean_of_uniformIntegrable
      (fun n i => hφ.comp ((ha.measurable_e n i).prodMk (ha.measurable_X n i)))
      hind hid hUI_e2 hm_ab
    exact hw.congr (fun n => Eventually.of_forall fun ω => by
      simp only [omegaInf, φ, Function.comp_apply, Matrix.smul_apply, Matrix.sum_apply,
        Matrix.of_apply, smul_eq_mul]
      congr 1; exact Finset.sum_congr rfl fun _ _ => by ring)
      (Eventually.of_forall fun _ => rfl)
  -- Uniform L¹ bound on M4 gives O_p(1) bound on n⁻¹ ∑ (‖X_{n,i}‖⁴ + e_{n,i}⁴)
  obtain ⟨C4_nn, hC4_spec⟩ := ha.uniformIntegrable_fourth.2
  set C4 : ℝ := (C4_nn : ℝ) + 1
  have hC4_pos : 0 < C4 := by dsimp [C4]; positivity
  have hM4_int : ∀ n, Integrable (M4 n) P :=
    fun n => memLp_one_iff_integrable.mp (ha.uniformIntegrable_fourth.memLp n)
  have hM4_exp_le : ∀ n, (∫ ω, M4 n ω ∂P) ≤ C4 := by
    intro n
    have h1 := hC4_spec n
    rw [eLpNorm_one_eq_lintegral_enorm (hM4_int n).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm (hM4_int n)] at h1
    calc (∫ ω, M4 n ω ∂P) = ∫ ω, ‖M4 n ω‖ ∂P :=
          integral_congr_ae (ae_of_all P fun ω => (Real.norm_of_nonneg (hM4_nn n ω)).symm)
      _ ≤ (C4_nn : ℝ) := (ENNReal.ofReal_le_coe).mp h1
      _ ≤ C4 := by dsimp [C4]; linarith
  -- omegaHat - omegaInf →p 0
  have homegaHat_diff : TendstoInMeasure P
      (fun n ω => Ch07.omegaHat (Y_arr n) (X_arr n) n ω - omegaInf n ω) atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    refine ENNReal.tendsto_atTop_zero.mpr fun η hη => ?_
    rcases eq_or_ne η ⊤ with rfl | hη_top
    · exact ⟨0, fun _ _ => le_top⟩
    have hη_pos : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hη_top
    have hη2_pos : 0 < η.toReal / 2 := half_pos hη_pos
    set B_avg : ℝ := 2 * C4 / (η.toReal / 2)
    have hB_pos : 0 < B_avg := by dsimp [B_avg]; positivity
    set δ_Δ : ℝ := min 1 (ε / (4 * B_avg))
    have hδΔ_pos : 0 < δ_Δ := lt_min zero_lt_one (by positivity)
    have hΔ_ev := ((tendstoInMeasure_iff_norm.mp hβ_diff_inm) δ_Δ hδΔ_pos).eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη2_pos))
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and hΔ_ev)
    refine ⟨N₁, fun n hn => ?_⟩
    obtain ⟨hn1, hΔ_n⟩ := hN₁ n hn
    let avgM4 : Ω → ℝ := fun ω =>
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (‖X_arr n i ω‖ ^ 4 + (e_arr n i ω) ^ 4)
    have havg_meas : Measurable avgM4 := by
      have hs : Measurable (fun ω => ∑ i ∈ Finset.range n, (‖X_arr n i ω‖ ^ 4 + (e_arr n i ω) ^ 4)) :=
        Finset.measurable_sum (Finset.range n) fun i _ =>
          ((ha.measurable_X n i).norm.pow_const 4).add ((ha.measurable_e n i).pow_const 4)
      exact hs.const_smul (n : ℝ)⁻¹
    have havg_int : Integrable avgM4 P := by
      refine (integrable_finsetSum (Finset.range n) fun i hi => ?_).const_mul _
      have hid_m4 : IdentDistrib (fun ω => ‖X_arr n i ω‖ ^ 4 + (e_arr n i ω) ^ 4) (M4 n) P P :=
        (ha.ident_row n i (Finset.mem_range.mp hi)).comp
          ((continuous_snd.norm.pow 4).measurable.add (measurable_fst.pow_const 4))
      exact hid_m4.symm.integrable_iff.mp (hM4_int n)
    have havg_exp : (∫ ω, avgM4 ω ∂P) ≤ C4 := by
      have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      dsimp [avgM4]
      rw [integral_const_mul, integral_finsetSum (Finset.range n) fun i hi => by
        have hid_m4 : IdentDistrib (fun ω => ‖X_arr n i ω‖ ^ 4 + (e_arr n i ω) ^ 4) (M4 n) P P :=
          (ha.ident_row n i (Finset.mem_range.mp hi)).comp
            ((continuous_snd.norm.pow 4).measurable.add (measurable_fst.pow_const 4))
        exact hid_m4.symm.integrable_iff.mp (hM4_int n)]
      have hi_eq : ∀ i ∈ Finset.range n,
          (∫ ω, (‖X_arr n i ω‖ ^ 4 + (e_arr n i ω) ^ 4) ∂P) = ∫ ω, M4 n ω ∂P := by
        intro i hi
        have hid_m4 : IdentDistrib (fun ω => ‖X_arr n i ω‖ ^ 4 + (e_arr n i ω) ^ 4) (M4 n) P P :=
          (ha.ident_row n i (Finset.mem_range.mp hi)).comp
            ((continuous_snd.norm.pow 4).measurable.add (measurable_fst.pow_const 4))
        exact hid_m4.integral_eq
      rw [Finset.sum_congr rfl hi_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ hn_rpos.ne', one_mul]
      exact hM4_exp_le n
    have hmarkov_avg : P {ω | B_avg ≤ avgM4 ω} ≤ ENNReal.ofReal (η.toReal / 2) := by
      have hm := mul_meas_ge_le_lintegral₀ (μ := P) havg_meas.aestronglyMeasurable.enorm
        (ENNReal.ofReal B_avg)
      have hs : {ω | ENNReal.ofReal B_avg ≤ ‖avgM4 ω‖ₑ} = {ω | B_avg ≤ avgM4 ω} := by
        ext ω
        have hnn : 0 ≤ avgM4 ω := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
          (Finset.sum_nonneg fun _ _ => add_nonneg (by positivity) (by positivity))
        simp [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hnn]
      have hl : (∫⁻ ω, ‖avgM4 ω‖ₑ ∂P) = ENNReal.ofReal (∫ ω, avgM4 ω ∂P) := by
        rw [← ofReal_integral_norm_eq_lintegral_enorm havg_int]
        congr 1; refine integral_congr_ae (ae_of_all P fun ω => Real.norm_of_nonneg ?_)
        exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
          (Finset.sum_nonneg fun _ _ => add_nonneg (by positivity) (by positivity))
      rw [hs, hl] at hm
      have hd : P {ω | B_avg ≤ avgM4 ω} ≤
          ENNReal.ofReal (∫ ω, avgM4 ω ∂P) / ENNReal.ofReal B_avg :=
        (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hB_pos).ne')
          (Or.inl ENNReal.ofReal_ne_top)).mpr (by rwa [mul_comm])
      rw [← ENNReal.ofReal_div_of_pos hB_pos] at hd
      refine hd.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [div_le_iff₀ hB_pos]
      have h1 : (η.toReal / 2) * B_avg = 2 * C4 := by
        dsimp [B_avg]; field_simp [hη2_pos.ne']
      linarith
    have hsub : {ω | ε ≤ ‖Ch07.omegaHat (Y_arr n) (X_arr n) n ω - omegaInf n ω - 0‖} ⊆
        {ω | B_avg ≤ avgM4 ω} ∪
          {ω | δ_Δ ≤ ‖Ch07.olsEstimator (Y_arr n) (X_arr n) n ω - β_seq n - 0‖} := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred, not_or, not_le, sub_zero] at hnot hω
      obtain ⟨havg_lt, hΔ_lt⟩ := hnot
      set Δ := Ch07.olsEstimator (Y_arr n) (X_arr n) n ω - β_seq n
      have hsub_eq : Ch07.omegaHat (Y_arr n) (X_arr n) n ω - omegaInf n ω =
          (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
            ((Ch07.olsResidual (Y_arr n) (X_arr n) n i ω) ^ 2 - (e_arr n i ω) ^ 2) •
              Matrix.of fun a b => X_arr n i ω a * X_arr n i ω b := by
        ext a b
        simp only [Ch07.omegaHat, omegaInf, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
          Matrix.of_apply, smul_eq_mul]
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
      have hres_id : ∀ i, Ch07.olsResidual (Y_arr n) (X_arr n) n i ω =
          e_arr n i ω - ⟪X_arr n i ω, Δ⟫ := by
        intro i
        dsimp [Ch07.olsResidual, Δ]
        rw [ha.linear_eq n i ω, inner_sub_right]
        ring
      have hΔ_le1 : ‖Δ‖ ≤ 1 := hΔ_lt.le.trans (min_le_left _ _)
      have hbound : ‖Ch07.omegaHat (Y_arr n) (X_arr n) n ω - omegaInf n ω‖ ≤
          3 * avgM4 ω * ‖Δ‖ := by
        rw [hsub_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
        calc (n : ℝ)⁻¹ * ‖∑ i ∈ Finset.range n,
                ((Ch07.olsResidual (Y_arr n) (X_arr n) n i ω) ^ 2 - (e_arr n i ω) ^ 2) •
                  Matrix.of fun a b => X_arr n i ω a * X_arr n i ω b‖
            ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
                |(Ch07.olsResidual (Y_arr n) (X_arr n) n i ω) ^ 2 - (e_arr n i ω) ^ 2| *
                  ‖X_arr n i ω‖ ^ 2 := by
              refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_))
                (inv_nonneg.mpr (Nat.cast_nonneg n))
              rw [norm_smul, Real.norm_eq_abs, Ch07.frobenius_norm_outer_self]
          _ ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
                3 * (‖X_arr n i ω‖ ^ 4 + (e_arr n i ω) ^ 4) * ‖Δ‖ := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_)
                (inv_nonneg.mpr (Nat.cast_nonneg n))
              have hid_i : (Ch07.olsResidual (Y_arr n) (X_arr n) n i ω) ^ 2 - (e_arr n i ω) ^ 2 =
                  -2 * (e_arr n i ω * ⟪X_arr n i ω, Δ⟫) + ⟪X_arr n i ω, Δ⟫ ^ 2 := by
                rw [hres_id i]; ring
              have hcs : |⟪X_arr n i ω, Δ⟫| ≤ ‖X_arr n i ω‖ * ‖Δ‖ := abs_real_inner_le_norm _ _
              have hcs2 : ⟪X_arr n i ω, Δ⟫ ^ 2 ≤ ‖X_arr n i ω‖ ^ 2 * ‖Δ‖ ^ 2 := by
                rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
              have habs_i : |(Ch07.olsResidual (Y_arr n) (X_arr n) n i ω) ^ 2 - (e_arr n i ω) ^ 2| ≤
                  2 * |e_arr n i ω| * ‖X_arr n i ω‖ * ‖Δ‖ + ‖X_arr n i ω‖ ^ 2 * ‖Δ‖ ^ 2 := by
                rw [hid_i]
                refine (abs_add_le _ _).trans ?_
                have h1 : |-2 * (e_arr n i ω * ⟪X_arr n i ω, Δ⟫)| =
                    2 * |e_arr n i ω| * |⟪X_arr n i ω, Δ⟫| := by
                  rw [abs_mul, abs_mul, abs_neg, show |(2 : ℝ)| = 2 from abs_of_pos two_pos]; ring
                rw [h1, show |⟪X_arr n i ω, Δ⟫ ^ 2| = ⟪X_arr n i ω, Δ⟫ ^ 2 from
                  abs_of_nonneg (sq_nonneg _)]
                nlinarith [mul_le_mul_of_nonneg_left hcs (mul_nonneg two_pos.le (abs_nonneg (e_arr n i ω)))]
              -- Note a³ b ≤ a⁴ + b⁴ for a, b ≥ 0 since 4(a⁴ + b⁴ - a³ b) = (a - b)²(2a² + (a + b)²) + a⁴ + 3b⁴ ≥ 0
              set a_x := ‖X_arr n i ω‖
              set b_e := |e_arr n i ω|
              have ha3b : a_x ^ 3 * b_e ≤ a_x ^ 4 + b_e ^ 4 := by
                have hid4 : 4 * (a_x ^ 4 + b_e ^ 4 - a_x ^ 3 * b_e) =
                    (a_x - b_e) ^ 2 * (2 * a_x ^ 2 + (a_x + b_e) ^ 2) + a_x ^ 4 + 3 * b_e ^ 4 := by
                  ring
                have hnn : 0 ≤ (a_x - b_e) ^ 2 * (2 * a_x ^ 2 + (a_x + b_e) ^ 2) +
                    a_x ^ 4 + 3 * b_e ^ 4 := by positivity
                linarith
              have hb4 : b_e ^ 4 = (e_arr n i ω) ^ 4 := by
                have h1 : b_e ^ 2 = (e_arr n i ω) ^ 2 := sq_abs _
                calc b_e ^ 4 = (b_e ^ 2) ^ 2 := by ring
                  _ = ((e_arr n i ω) ^ 2) ^ 2 := by rw [h1]
                  _ = (e_arr n i ω) ^ 4 := by ring
              have hΔ_sq : ‖Δ‖ ^ 2 ≤ ‖Δ‖ := by nlinarith [norm_nonneg Δ]
              have he4 : 0 ≤ (e_arr n i ω) ^ 4 := by positivity
              calc |(Ch07.olsResidual (Y_arr n) (X_arr n) n i ω) ^ 2 - (e_arr n i ω) ^ 2| * a_x ^ 2
                  ≤ (2 * b_e * a_x * ‖Δ‖ + a_x ^ 2 * ‖Δ‖ ^ 2) * a_x ^ 2 :=
                    mul_le_mul_of_nonneg_right habs_i (sq_nonneg a_x)
                _ = 2 * (a_x ^ 3 * b_e) * ‖Δ‖ + a_x ^ 4 * ‖Δ‖ ^ 2 := by ring
                _ ≤ 2 * (a_x ^ 4 + (e_arr n i ω) ^ 4) * ‖Δ‖ + a_x ^ 4 * ‖Δ‖ := by
                    rw [← hb4]
                    nlinarith [norm_nonneg Δ, pow_nonneg (norm_nonneg (X_arr n i ω)) 4]
                _ ≤ 3 * (a_x ^ 4 + (e_arr n i ω) ^ 4) * ‖Δ‖ := by
                    nlinarith [norm_nonneg Δ, he4]
          _ = 3 * avgM4 ω * ‖Δ‖ := by
              dsimp [avgM4]
              rw [← Finset.sum_mul, ← Finset.mul_sum]
              ring
      have hlt_ε : 3 * avgM4 ω * ‖Δ‖ < ε := by
        have hδ_le : ‖Δ‖ < ε / (4 * B_avg) := hΔ_lt.trans_le (min_le_right _ _)
        have havg_nn : 0 ≤ avgM4 ω := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
          (Finset.sum_nonneg fun _ _ => add_nonneg (by positivity) (by positivity))
        calc 3 * avgM4 ω * ‖Δ‖
            ≤ 3 * B_avg * (ε / (4 * B_avg)) :=
              mul_le_mul (by linarith) hδ_le.le (norm_nonneg Δ) (by positivity)
          _ = (3 / 4 : ℝ) * ε := by field_simp [hB_pos.ne']
          _ < ε := by linarith
      linarith
    calc P {ω | ε ≤ ‖Ch07.omegaHat (Y_arr n) (X_arr n) n ω - omegaInf n ω - 0‖}
        ≤ P {ω | B_avg ≤ avgM4 ω} +
            P {ω | δ_Δ ≤ ‖Ch07.olsEstimator (Y_arr n) (X_arr n) n ω - β_seq n - 0‖} :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal (η.toReal / 2) + ENNReal.ofReal (η.toReal / 2) :=
          add_le_add hmarkov_avg hΔ_n.le
      _ = ENNReal.ofReal η.toReal := by rw [← ENNReal.ofReal_add hη2_pos.le hη2_pos.le, add_halves]
      _ ≤ η := ENNReal.ofReal_toReal_le
  have homegaHat_inm : TendstoInMeasure P (fun n ω => Ch07.omegaHat (Y_arr n) (X_arr n) n ω)
      atTop (fun _ => Ω_mat) := by
    have hadd := tendstoInMeasure_comp_continuousAt_const
      (h := fun p : Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ => p.1 + p.2)
      (continuous_fst.add continuous_snd).continuousAt
      (tendstoInMeasure_prodMk_const homegaInf_inm homegaHat_diff)
    exact hadd.congr (fun _ => Eventually.of_forall fun _ => by simp)
      (Eventually.of_forall fun _ => by simp)
  -- maxLeverage (X_arr n) n →p 0 via 4th-moment union bound O(n⁻¹)!
  have hmaxX2_inm : TendstoInMeasure P
      (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ((Finset.sup (Finset.range n) fun i => ‖X_arr n i ω‖₊ : ℝ≥0) : ℝ) ^ 2)
      atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hlim_n : Tendsto (fun n : ℕ => ENNReal.ofReal (C4 / ((n : ℝ) * ε ^ 2))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (C4 / ε ^ 2) * (n : ℝ)⁻¹) atTop (𝓝 ((C4 / ε ^ 2) * 0)) :=
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul _
      rw [mul_zero] at h1
      have hof : Tendsto (fun n : ℕ => ENNReal.ofReal ((C4 / ε ^ 2) * (n : ℝ)⁻¹))
          atTop (𝓝 0) := by simpa using ENNReal.tendsto_ofReal h1
      exact hof.congr fun n => by congr 1; ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_n
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    -- {n⁻¹ max ‖X_i‖² ≥ ε} ⊆ ⋃_{i < n} {‖X_i‖⁴ ≥ n² ε²}
    have hsub : {ω : Ω | ε ≤ ‖(n : ℝ)⁻¹ *
        ((Finset.sup (Finset.range n) fun i => ‖X_arr n i ω‖₊ : ℝ≥0) : ℝ) ^ 2 - 0‖} ⊆
        ⋃ i ∈ Finset.range n, {ω : Ω | (n : ℝ) ^ 2 * ε ^ 2 ≤ ‖X_arr n i ω‖ ^ 4} := by
      intro ω hω
      rw [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hω
      have hgt : 0 < ((Finset.sup (Finset.range n) fun i => ‖X_arr n i ω‖₊ : ℝ≥0) : ℝ) ^ 2 := by
        have h1 : (n : ℝ) * ε ≤ ((Finset.sup (Finset.range n) fun i => ‖X_arr n i ω‖₊ : ℝ≥0) : ℝ) ^ 2 := by
          have hm := mul_le_mul_of_nonneg_left hω hn_rpos.le
          rwa [← mul_assoc, mul_inv_cancel₀ hn_rpos.ne', one_mul] at hm
        exact lt_of_lt_of_le (mul_pos hn_rpos hε) h1
      -- Attained at some i ∈ Finset.range n since range n is nonempty
      obtain ⟨i₀, hi₀_mem, hi₀_eq⟩ := Finset.exists_mem_eq_sup (Finset.range n)
        ⟨0, Finset.mem_range.mpr hn1⟩ (fun i => ‖X_arr n i ω‖₊)
      refine Set.mem_biUnion hi₀_mem ?_
      rw [Set.mem_ofPred_eq]
      have hsup_eq : ((Finset.sup (Finset.range n) fun i => ‖X_arr n i ω‖₊ : ℝ≥0) : ℝ) =
          ‖X_arr n i₀ ω‖ := by rw [hi₀_eq]; exact coe_nnnorm _
      have hne_ge : (n : ℝ) * ε ≤ ‖X_arr n i₀ ω‖ ^ 2 := by
        rw [← hsup_eq]
        have hm := mul_le_mul_of_nonneg_left hω hn_rpos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hn_rpos.ne', one_mul] at hm
      have hsq_both := pow_le_pow_left₀ (by positivity) hne_ge 2
      linarith [show (‖X_arr n i₀ ω‖ ^ 2) ^ 2 = ‖X_arr n i₀ ω‖ ^ 4 from by ring,
        show ((n : ℝ) * ε) ^ 2 = (n : ℝ) ^ 2 * ε ^ 2 from by ring]
    have htail_i : ∀ i ∈ Finset.range n,
        P {ω : Ω | (n : ℝ) ^ 2 * ε ^ 2 ≤ ‖X_arr n i ω‖ ^ 4} ≤
          ENNReal.ofReal (C4 / ((n : ℝ) ^ 2 * ε ^ 2)) := by
      intro i hi
      have hid_4 : IdentDistrib (fun ω => ‖X_arr n i ω‖ ^ 4) (fun ω => ‖X_arr n 0 ω‖ ^ 4) P P :=
        (ha.ident_row n i (Finset.mem_range.mp hi)).comp (continuous_snd.norm.pow 4).measurable
      have hmeas_eq : P {ω | (n : ℝ) ^ 2 * ε ^ 2 ≤ ‖X_arr n i ω‖ ^ 4} =
          P {ω | (n : ℝ) ^ 2 * ε ^ 2 ≤ ‖X_arr n 0 ω‖ ^ 4} :=
        hid_4.measure_mem_eq measurableSet_Ici
      rw [hmeas_eq]
      have hsub_m4 : {ω | (n : ℝ) ^ 2 * ε ^ 2 ≤ ‖X_arr n 0 ω‖ ^ 4} ⊆
          {ω | (n : ℝ) ^ 2 * ε ^ 2 ≤ M4 n ω} :=
        fun ω hω => le_trans hω (le_add_of_nonneg_right (show 0 ≤ (e_arr n 0 ω) ^ 4 by positivity))
      have hm := mul_meas_ge_le_lintegral₀ (μ := P)
        (hM4_int n).aestronglyMeasurable.enorm
        (ENNReal.ofReal ((n : ℝ) ^ 2 * ε ^ 2))
      have hs : {ω | ENNReal.ofReal ((n : ℝ) ^ 2 * ε ^ 2) ≤ ‖M4 n ω‖ₑ} =
          {ω | (n : ℝ) ^ 2 * ε ^ 2 ≤ M4 n ω} := by
        ext ω
        simp only [Set.mem_ofPred_eq, ← ofReal_norm, Real.norm_eq_abs,
          abs_of_nonneg (hM4_nn n ω), ENNReal.ofReal_le_ofReal_iff (hM4_nn n ω)]
      have hl : (∫⁻ ω, ‖M4 n ω‖ₑ ∂P) = ENNReal.ofReal (∫ ω, M4 n ω ∂P) := by
        rw [← ofReal_integral_norm_eq_lintegral_enorm (hM4_int n)]
        congr 1; exact integral_congr_ae (ae_of_all P fun ω => Real.norm_of_nonneg (hM4_nn n ω))
      rw [hs, hl] at hm
      have hpos_ne : 0 < (n : ℝ) ^ 2 * ε ^ 2 := by positivity
      have hd : P {ω | (n : ℝ) ^ 2 * ε ^ 2 ≤ M4 n ω} ≤
          ENNReal.ofReal (∫ ω, M4 n ω ∂P) / ENNReal.ofReal ((n : ℝ) ^ 2 * ε ^ 2) :=
        (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hpos_ne).ne')
          (Or.inl ENNReal.ofReal_ne_top)).mpr (by rwa [mul_comm])
      rw [← ENNReal.ofReal_div_of_pos hpos_ne] at hd
      exact (measure_mono hsub_m4).trans
        (hd.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hM4_exp_le n) hpos_ne.le)))
    calc P {ω | ε ≤ ‖(n : ℝ)⁻¹ *
            ((Finset.sup (Finset.range n) fun i => ‖X_arr n i ω‖₊ : ℝ≥0) : ℝ) ^ 2 - 0‖}
        ≤ ∑ i ∈ Finset.range n, P {ω | (n : ℝ) ^ 2 * ε ^ 2 ≤ ‖X_arr n i ω‖ ^ 4} :=
          (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
      _ ≤ ∑ _i ∈ Finset.range n, ENNReal.ofReal (C4 / ((n : ℝ) ^ 2 * ε ^ 2)) :=
          Finset.sum_le_sum htail_i
      _ = ENNReal.ofReal (C4 / ((n : ℝ) * ε ^ 2)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
          congr 1
          field_simp [hn_rpos.ne', hε.ne']
  have hlev_inm : TendstoInMeasure P (fun n ω => Ch07.maxLeverage (X_arr n) n ω)
      atTop (fun _ => 0) := by
    have hnormQinv : TendstoInMeasure P (fun n ω => ‖(Ch07.sampleGram (X_arr n) n ω)⁻¹‖)
        atTop (fun _ => ‖Q⁻¹‖) :=
      tendstoInMeasure_comp_continuousAt_const
        (h := fun M : Matrix (Fin k) (Fin k) ℝ => ‖M‖)
        continuous_norm.continuousAt hQinv_inm
    have hprod : TendstoInMeasure P
        (fun n ω => ‖(Ch07.sampleGram (X_arr n) n ω)⁻¹‖ *
          ((n : ℝ)⁻¹ * ((Finset.sup (Finset.range n) fun i => ‖X_arr n i ω‖₊ : ℝ≥0) : ℝ) ^ 2))
        atTop (fun _ => 0) := by
      have hm := tendstoInMeasure_comp_continuousAt_const
        (h := fun p : ℝ × ℝ => p.1 * p.2) (continuous_fst.mul continuous_snd).continuousAt
        (tendstoInMeasure_prodMk_const hnormQinv hmaxX2_inm)
      simpa using hm
    rw [tendstoInMeasure_iff_norm] at hprod ⊢
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hprod ε hε)
      (fun _ => zero_le) fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hempty : {ω : Ω | ε ≤ ‖Ch07.maxLeverage (X_arr 0) 0 ω - 0‖} = ∅ := by
        ext ω; simp [Ch07.maxLeverage, hε.not_ge]
      rw [hempty, measure_empty]; exact zero_le
    · refine measure_mono fun ω hω => ?_
      simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at hω ⊢
      have hn1 : 1 ≤ n := hn_pos
      have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      set MX : ℝ := ((Finset.sup (Finset.range n) fun i => ‖X_arr n i ω‖₊ : ℝ≥0) : ℝ)
      have hlev_le : Ch07.maxLeverage (X_arr n) n ω ≤
          ‖(Ch07.sampleGram (X_arr n) n ω)⁻¹‖ * ((n : ℝ)⁻¹ * MX ^ 2) := by
        have hsup_nn : Finset.sup (Finset.range n) (fun i => ‖Ch07.leverage (X_arr n) n i ω‖₊) ≤
            Real.toNNReal (‖(Ch07.sampleGram (X_arr n) n ω)⁻¹‖ * ((n : ℝ)⁻¹ * MX ^ 2)) := by
          refine Finset.sup_le fun i hi => ?_
          rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs,
            Real.coe_toNNReal _ (by positivity), Ch07.leverage_eq_inv_mul_sampleGram (X_arr n) hn1 i ω,
            abs_mul, abs_of_pos (inv_pos.mpr hn_rpos)]
          have hq := quadForm_abs_le_frobenius_ch09 (Ch07.sampleGram (X_arr n) n ω)⁻¹ (X_arr n i ω)
          have hi_MX : ‖X_arr n i ω‖ ≤ MX := by
            exact_mod_cast Finset.le_sup (f := fun j => ‖X_arr n j ω‖₊) hi
          have hi_sq : ‖X_arr n i ω‖ ^ 2 ≤ MX ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hi_MX 2
          calc (n : ℝ)⁻¹ * |(X_arr n i ω).ofLp ⬝ᵥ
                  ((Ch07.sampleGram (X_arr n) n ω)⁻¹ *ᵥ (X_arr n i ω).ofLp)|
              ≤ (n : ℝ)⁻¹ * (‖(Ch07.sampleGram (X_arr n) n ω)⁻¹‖ * MX ^ 2) :=
                mul_le_mul_of_nonneg_left
                  (hq.trans (mul_le_mul_of_nonneg_left hi_sq (norm_nonneg _)))
                  (inv_nonneg.mpr hn_rpos.le)
            _ = ‖(Ch07.sampleGram (X_arr n) n ω)⁻¹‖ * ((n : ℝ)⁻¹ * MX ^ 2) := by ring
        exact (NNReal.coe_le_coe.mpr hsup_nn).trans_eq (Real.coe_toNNReal _ (by positivity))
      have hmax_nn : 0 ≤ Ch07.maxLeverage (X_arr n) n ω := NNReal.coe_nonneg _
      rw [abs_of_nonneg hmax_nn] at hω
      exact (hω.trans hlev_le).trans (le_abs_self _)
  -- Deduce omegaBar →p Ω_mat and omegaTilde →p Ω_mat identically to Ch07.theorem_7_7!
  have htr_inm : TendstoInMeasure P
      (fun n ω => (Ch07.omegaHat (Y_arr n) (X_arr n) n ω).trace) atTop (fun _ => Ω_mat.trace) :=
    tendstoInMeasure_comp_continuousAt_const (h := Matrix.trace)
      (continuous_finsetSum Finset.univ fun a _ =>
        (continuous_apply a).comp (continuous_apply a)).continuousAt homegaHat_inm
  have htr_eq : ∀ n ω, (Ch07.omegaHat (Y_arr n) (X_arr n) n ω).trace =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        (Ch07.olsResidual (Y_arr n) (X_arr n) n i ω) ^ 2 * ‖X_arr n i ω‖ ^ 2 := by
    intro n ω
    simp only [Matrix.trace, Matrix.diag, Ch07.omegaHat, Matrix.smul_apply, Matrix.sum_apply,
      Matrix.of_apply, smul_eq_mul, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, ← Finset.mul_sum]
    congr 1; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hprod_tr_lev : TendstoInMeasure P
      (fun n ω => (Ch07.omegaHat (Y_arr n) (X_arr n) n ω).trace *
        Ch07.maxLeverage (X_arr n) n ω) atTop (fun _ => 0) := by
    have hm := tendstoInMeasure_comp_continuousAt_const
      (h := fun p : ℝ × ℝ => p.1 * p.2) (continuous_fst.mul continuous_snd).continuousAt
      (tendstoInMeasure_prodMk_const htr_inm hlev_inm)
    simpa using hm
  have hVhat_hc_inm : TendstoInMeasure P
      (fun n ω => Ch07.varHatHC hc (Y_arr n) (X_arr n) n ω) atTop (fun _ => V_β) := by
    let sandMap : Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ → Matrix (Fin k) (Fin k) ℝ :=
      fun p => p.1 * p.2 * p.1
    have hsand_cont : Continuous sandMap := (continuous_fst.mul continuous_snd).mul continuous_fst
    have hHC0 : TendstoInMeasure P (fun n ω => Ch07.varHatHC0 (Y_arr n) (X_arr n) n ω)
        atTop (fun _ => V_β) :=
      (tendstoInMeasure_comp_continuousAt_const (h := sandMap) hsand_cont.continuousAt
        (tendstoInMeasure_prodMk_const hQinv_inm homegaHat_inm)).congr
        (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
    cases hc with
    | hc0 => exact hHC0
    | hc1 =>
      have hrat : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) - (k : ℝ))) atTop (𝓝 1) := by
        have h1 : Tendsto (fun n : ℕ => (1 - (k : ℝ) / (n : ℝ))⁻¹) atTop (𝓝 ((1 - 0)⁻¹)) :=
          Tendsto.inv₀ (tendsto_const_nhds.sub
            (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)) (by norm_num)
        rw [sub_zero, inv_one] at h1
        refine h1.congr' ?_
        filter_upwards [eventually_gt_atTop k] with n hn
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hnk : (n : ℝ) - (k : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hn.ne')
        field_simp [hn0, hnk]
      have hrat_inm : TendstoInMeasure P (fun (n : ℕ) (_ : Ω) => (n : ℝ) / ((n : ℝ) - (k : ℝ)))
          atTop (fun _ => 1) := by
        rw [tendstoInMeasure_iff_norm]
        intro ε hε
        have hev : ∀ᶠ n : ℕ in atTop, |(n : ℝ) / ((n : ℝ) - (k : ℝ)) - 1| < ε := by
          simpa [Real.dist_eq] using hrat.eventually (Metric.ball_mem_nhds 1 hε)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev] with n hn
        have hempty : {ω : Ω | ε ≤ ‖(n : ℝ) / ((n : ℝ) - (k : ℝ)) - 1‖} = ∅ := by
          ext ω; simp [Real.norm_eq_abs, not_le.mpr hn]
        rw [hempty, measure_empty]
      exact (tendstoInMeasure_comp_continuousAt_const
        (h := fun p : ℝ × Matrix (Fin k) (Fin k) ℝ => p.1 • p.2)
        (continuous_fst.smul continuous_snd).continuousAt
        (tendstoInMeasure_prodMk_const hrat_inm hHC0)).congr
        (fun _ => Eventually.of_forall fun _ => rfl)
        (Eventually.of_forall fun _ => one_smul _ _)
    | hc2 =>
      have hbar_diff : TendstoInMeasure P
          (fun n ω => Ch07.omegaBar (Y_arr n) (X_arr n) n ω -
            Ch07.omegaHat (Y_arr n) (X_arr n) n ω) atTop (fun _ => 0) := by
        rw [tendstoInMeasure_iff_norm]
        intro ε hε
        have hb1 := (tendstoInMeasure_iff_norm.mp hlev_inm) (1 / 2) (by norm_num)
        have hb2 := (tendstoInMeasure_iff_norm.mp hprod_tr_lev) (ε / 2) (half_pos hε)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa using hb1.add hb2) (fun _ => zero_le) fun n => ?_
        refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
        by_contra hnot
        simp only [Set.mem_union, Set.mem_ofPred, not_or, not_le, sub_zero] at hnot hω
        obtain ⟨h1, h2⟩ := hnot
        have hmax_nn : 0 ≤ Ch07.maxLeverage (X_arr n) n ω := NNReal.coe_nonneg _
        have hlev_half : Ch07.maxLeverage (X_arr n) n ω < 1 / 2 := by
          simpa [Real.norm_eq_abs, abs_of_nonneg hmax_nn] using h1
        have htr_nn : 0 ≤ (Ch07.omegaHat (Y_arr n) (X_arr n) n ω).trace := by
          rw [htr_eq]; exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
            (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
        have hprod_lt : (Ch07.omegaHat (Y_arr n) (X_arr n) n ω).trace *
            Ch07.maxLeverage (X_arr n) n ω < ε / 2 := by
          rwa [abs_of_nonneg htr_nn, abs_of_nonneg hmax_nn] at h2
        have hdiff_eq : Ch07.omegaBar (Y_arr n) (X_arr n) n ω -
            Ch07.omegaHat (Y_arr n) (X_arr n) n ω =
            (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
              (((1 - Ch07.leverage (X_arr n) n i ω)⁻¹ - 1) *
                (Ch07.olsResidual (Y_arr n) (X_arr n) n i ω) ^ 2) •
                  Matrix.of fun a b => X_arr n i ω a * X_arr n i ω b := by
          ext a b
          simp only [Ch07.omegaBar, Ch07.omegaHat, Matrix.sub_apply, Matrix.smul_apply,
            Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
          rw [← mul_sub, ← Finset.sum_sub_distrib]
          congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
        have hnorm_le : ‖Ch07.omegaBar (Y_arr n) (X_arr n) n ω -
            Ch07.omegaHat (Y_arr n) (X_arr n) n ω‖ ≤
            2 * ((Ch07.omegaHat (Y_arr n) (X_arr n) n ω).trace *
              Ch07.maxLeverage (X_arr n) n ω) := by
          rw [hdiff_eq, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
          calc (n : ℝ)⁻¹ * ‖∑ i ∈ Finset.range n,
                  (((1 - Ch07.leverage (X_arr n) n i ω)⁻¹ - 1) *
                    (Ch07.olsResidual (Y_arr n) (X_arr n) n i ω) ^ 2) •
                      Matrix.of fun a b => X_arr n i ω a * X_arr n i ω b‖
              ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
                  (2 * Ch07.maxLeverage (X_arr n) n ω *
                    (Ch07.olsResidual (Y_arr n) (X_arr n) n i ω) ^ 2) * ‖X_arr n i ω‖ ^ 2 := by
                refine mul_le_mul_of_nonneg_left
                  ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_))
                  (inv_nonneg.mpr (Nat.cast_nonneg n))
                rw [norm_smul, Real.norm_eq_abs, Ch07.frobenius_norm_outer_self, abs_mul,
                  show |(Ch07.olsResidual (Y_arr n) (X_arr n) n i ω) ^ 2| =
                    (Ch07.olsResidual (Y_arr n) (X_arr n) n i ω) ^ 2 from
                    abs_of_nonneg (sq_nonneg _)]
                refine mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (sq_nonneg _)
                set hi_val := Ch07.leverage (X_arr n) n i ω
                have hi_abs_le : |hi_val| ≤ Ch07.maxLeverage (X_arr n) n ω := by
                  have hle_nn := Finset.le_sup (f := fun j => ‖Ch07.leverage (X_arr n) n j ω‖₊) hi
                  have hc_le := NNReal.coe_le_coe.mpr hle_nn
                  rwa [coe_nnnorm, Real.norm_eq_abs] at hc_le
                have h1h : 1 / 2 < 1 - hi_val := by linarith [(abs_le.mp hi_abs_le).2]
                have hid_h : (1 - hi_val)⁻¹ - 1 = hi_val / (1 - hi_val) := by
                  field_simp [(by linarith : 1 - hi_val ≠ 0)]; ring
                rw [hid_h, abs_div, abs_of_pos (by linarith : 0 < 1 - hi_val),
                  div_le_iff₀ (by linarith : 0 < 1 - hi_val)]
                nlinarith
            _ = 2 * ((Ch07.omegaHat (Y_arr n) (X_arr n) n ω).trace *
                  Ch07.maxLeverage (X_arr n) n ω) := by
                rw [htr_eq]
                have hs : (∑ i ∈ Finset.range n,
                    (2 * Ch07.maxLeverage (X_arr n) n ω *
                      (Ch07.olsResidual (Y_arr n) (X_arr n) n i ω) ^ 2) * ‖X_arr n i ω‖ ^ 2) =
                    2 * Ch07.maxLeverage (X_arr n) n ω * ∑ i ∈ Finset.range n,
                      (Ch07.olsResidual (Y_arr n) (X_arr n) n i ω) ^ 2 * ‖X_arr n i ω‖ ^ 2 := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
                rw [hs]; ring
        linarith
      have homegaBar : TendstoInMeasure P (fun n ω => Ch07.omegaBar (Y_arr n) (X_arr n) n ω)
          atTop (fun _ => Ω_mat) :=
        (tendstoInMeasure_comp_continuousAt_const
          (h := fun p : Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ => p.1 + p.2)
          (continuous_fst.add continuous_snd).continuousAt
          (tendstoInMeasure_prodMk_const homegaHat_inm hbar_diff)).congr
          (fun _ => Eventually.of_forall fun _ => by simp)
          (Eventually.of_forall fun _ => by simp)
      exact (tendstoInMeasure_comp_continuousAt_const (h := sandMap) hsand_cont.continuousAt
        (tendstoInMeasure_prodMk_const hQinv_inm homegaBar)).congr
        (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
    | hc3 =>
      have htilde_diff : TendstoInMeasure P
          (fun n ω => Ch07.omegaTilde (Y_arr n) (X_arr n) n ω -
            Ch07.omegaHat (Y_arr n) (X_arr n) n ω) atTop (fun _ => 0) := by
        rw [tendstoInMeasure_iff_norm]
        intro ε hε
        have hb1 := (tendstoInMeasure_iff_norm.mp hlev_inm) (1 / 2) (by norm_num)
        have hb2 := (tendstoInMeasure_iff_norm.mp hprod_tr_lev) (ε / 10) (by positivity)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa using hb1.add hb2) (fun _ => zero_le) fun n => ?_
        refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
        by_contra hnot
        simp only [Set.mem_union, Set.mem_ofPred, not_or, not_le, sub_zero] at hnot hω
        obtain ⟨h1, h2⟩ := hnot
        have hmax_nn : 0 ≤ Ch07.maxLeverage (X_arr n) n ω := NNReal.coe_nonneg _
        have hlev_half : Ch07.maxLeverage (X_arr n) n ω < 1 / 2 := by
          simpa [Real.norm_eq_abs, abs_of_nonneg hmax_nn] using h1
        have htr_nn : 0 ≤ (Ch07.omegaHat (Y_arr n) (X_arr n) n ω).trace := by
          rw [htr_eq]; exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
            (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
        have hprod_lt : (Ch07.omegaHat (Y_arr n) (X_arr n) n ω).trace *
            Ch07.maxLeverage (X_arr n) n ω < ε / 10 := by
          rwa [abs_of_nonneg htr_nn, abs_of_nonneg hmax_nn] at h2
        have hdiff_eq : Ch07.omegaTilde (Y_arr n) (X_arr n) n ω -
            Ch07.omegaHat (Y_arr n) (X_arr n) n ω =
            (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
              ((((1 - Ch07.leverage (X_arr n) n i ω) ^ 2)⁻¹ - 1) *
                (Ch07.olsResidual (Y_arr n) (X_arr n) n i ω) ^ 2) •
                  Matrix.of fun a b => X_arr n i ω a * X_arr n i ω b := by
          ext a b
          simp only [Ch07.omegaTilde, Ch07.omegaHat, Matrix.sub_apply, Matrix.smul_apply,
            Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
          rw [← mul_sub, ← Finset.sum_sub_distrib]
          congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
        have hnorm_le : ‖Ch07.omegaTilde (Y_arr n) (X_arr n) n ω -
            Ch07.omegaHat (Y_arr n) (X_arr n) n ω‖ ≤
            10 * ((Ch07.omegaHat (Y_arr n) (X_arr n) n ω).trace *
              Ch07.maxLeverage (X_arr n) n ω) := by
          rw [hdiff_eq, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
          calc (n : ℝ)⁻¹ * ‖∑ i ∈ Finset.range n,
                  ((((1 - Ch07.leverage (X_arr n) n i ω) ^ 2)⁻¹ - 1) *
                    (Ch07.olsResidual (Y_arr n) (X_arr n) n i ω) ^ 2) •
                      Matrix.of fun a b => X_arr n i ω a * X_arr n i ω b‖
              ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
                  (10 * Ch07.maxLeverage (X_arr n) n ω *
                    (Ch07.olsResidual (Y_arr n) (X_arr n) n i ω) ^ 2) * ‖X_arr n i ω‖ ^ 2 := by
                refine mul_le_mul_of_nonneg_left
                  ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_))
                  (inv_nonneg.mpr (Nat.cast_nonneg n))
                rw [norm_smul, Real.norm_eq_abs, Ch07.frobenius_norm_outer_self, abs_mul,
                  show |(Ch07.olsResidual (Y_arr n) (X_arr n) n i ω) ^ 2| =
                    (Ch07.olsResidual (Y_arr n) (X_arr n) n i ω) ^ 2 from
                    abs_of_nonneg (sq_nonneg _)]
                refine mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (sq_nonneg _)
                set hi_val := Ch07.leverage (X_arr n) n i ω
                have hi_abs_le : |hi_val| ≤ Ch07.maxLeverage (X_arr n) n ω := by
                  have hle_nn := Finset.le_sup (f := fun j => ‖Ch07.leverage (X_arr n) n j ω‖₊) hi
                  have hc_le := NNReal.coe_le_coe.mpr hle_nn
                  rwa [coe_nnnorm, Real.norm_eq_abs] at hc_le
                have h1h : 1 / 2 < 1 - hi_val := by linarith [(abs_le.mp hi_abs_le).2]
                have h2h : |2 - hi_val| ≤ 5 / 2 := by
                  rw [abs_le]; constructor <;> linarith [(abs_le.mp hi_abs_le).1, (abs_le.mp hi_abs_le).2]
                have hid_h : ((1 - hi_val) ^ 2)⁻¹ - 1 =
                    hi_val * (2 - hi_val) / (1 - hi_val) ^ 2 := by
                  field_simp [(by positivity : (1 - hi_val) ^ 2 ≠ 0)]; ring
                rw [hid_h, abs_div, abs_mul, abs_of_pos (by positivity : 0 < (1 - hi_val) ^ 2),
                  div_le_iff₀ (by positivity : 0 < (1 - hi_val) ^ 2)]
                have h1h_sq : 1 / 4 < (1 - hi_val) ^ 2 := by nlinarith
                have hnum_le : |hi_val| * |2 - hi_val| ≤ (5 / 2 : ℝ) * Ch07.maxLeverage (X_arr n) n ω := by
                  calc |hi_val| * |2 - hi_val|
                      ≤ Ch07.maxLeverage (X_arr n) n ω * (5 / 2) :=
                        mul_le_mul hi_abs_le h2h (abs_nonneg _) hmax_nn
                    _ = (5 / 2 : ℝ) * Ch07.maxLeverage (X_arr n) n ω := by ring
                have hden_ge := mul_le_mul_of_nonneg_left h1h_sq.le hmax_nn
                linarith
            _ = 10 * ((Ch07.omegaHat (Y_arr n) (X_arr n) n ω).trace *
                  Ch07.maxLeverage (X_arr n) n ω) := by
                rw [htr_eq]
                have hs : (∑ i ∈ Finset.range n,
                    (10 * Ch07.maxLeverage (X_arr n) n ω *
                      (Ch07.olsResidual (Y_arr n) (X_arr n) n i ω) ^ 2) * ‖X_arr n i ω‖ ^ 2) =
                    10 * Ch07.maxLeverage (X_arr n) n ω * ∑ i ∈ Finset.range n,
                      (Ch07.olsResidual (Y_arr n) (X_arr n) n i ω) ^ 2 * ‖X_arr n i ω‖ ^ 2 := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
                rw [hs]; ring
        linarith
      have homegaTilde : TendstoInMeasure P (fun n ω => Ch07.omegaTilde (Y_arr n) (X_arr n) n ω)
          atTop (fun _ => Ω_mat) :=
        (tendstoInMeasure_comp_continuousAt_const
          (h := fun p : Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ => p.1 + p.2)
          (continuous_fst.add continuous_snd).continuousAt
          (tendstoInMeasure_prodMk_const homegaHat_inm htilde_diff)).congr
          (fun _ => Eventually.of_forall fun _ => by simp)
          (Eventually.of_forall fun _ => by simp)
      exact (tendstoInMeasure_comp_continuousAt_const (h := sandMap) hsand_cont.continuousAt
        (tendstoInMeasure_prodMk_const hQinv_inm homegaTilde)).congr
        (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
  exact hVhat_hc_inm

private lemma local_array_core_asymptotics
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k q : ℕ}
    {Y_arr : ℕ → ℕ → Ω → ℝ}
    {X_arr : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {e_arr : ℕ → ℕ → Ω → ℝ}
    {β_seq : ℕ → EuclideanSpace ℝ (Fin k)}
    {β₀ d : EuclideanSpace ℝ (Fin k)}
    {Q Ω_mat : Matrix (Fin k) (Fin k) ℝ}
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)}
    {θ₀ h : EuclideanSpace ℝ (Fin q)}
    (ha : LocalAlternativeArray P Y_arr X_arr e_arr β_seq β₀ d Q Ω_mat r θ₀ h)
    (hc : Ch07.HCEstimator) :
    let V_β := Q⁻¹ * Ω_mat * Q⁻¹
    let R := Ch07.gradTransposed r β₀
    let V_θ := Rᵀ * V_β * R
    V_β.PosSemidef ∧
      V_θ.PosSemidef ∧
      TendstoInMeasure P (fun n ω => Ch07.olsEstimator (Y_arr n) (X_arr n) n ω)
        atTop (fun _ => β₀) ∧
      TendstoInMeasure P (fun n ω => Ch07.varHatTheta hc (Y_arr n) (X_arr n) r n ω)
        atTop (fun _ => V_θ) ∧
      TendstoInDistribution
        (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (r (Ch07.olsEstimator (Y_arr n) (X_arr n) n ω) - θ₀))
        atTop (id : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q))
        (fun _ => P) (multivariateGaussian h V_θ) := by
  dsimp only
  set V_β := Q⁻¹ * Ω_mat * Q⁻¹
  set R := Ch07.gradTransposed r β₀
  set V_θ := Rᵀ * V_β * R
  obtain ⟨hVβ_psd, hQinv_inm, hols_arr_meas, hβ_seq_lim, hβ_diff_inm, hols_cons, hz_beta_clt⟩ :=
    local_array_ols_asymptotics ha
  have hVhat_hc_inm := local_array_hc_consistency ha hQinv_inm hβ_diff_inm hc
  have hVθ_psd : V_θ.PosSemidef := by
    have h1 := hVβ_psd.conjTranspose_mul_mul_same R
    rwa [conjTranspose_eq_transpose_of_trivial] at h1
  let z_beta : ℕ → Ω → EuclideanSpace ℝ (Fin k) :=
    fun n ω => Real.sqrt (n : ℝ) • (Ch07.olsEstimator (Y_arr n) (X_arr n) n ω - β_seq n)
  have hz_tight : BoundedInProbability (fun _ : ℕ => P) z_beta atTop 1 :=
    Hansen_PSE.Ch08.result_8_14_distributional_convergence_implies hz_beta_clt
  -- Plug-in covariance consistency varHatTheta →p V_θ
  have hcont_fderiv : ContinuousAt (fderiv ℝ r) β₀ := ha.contDiffAt_r.continuousAt_fderiv (by norm_num)
  have hR_inm : TendstoInMeasure P
      (fun n ω => Ch07.gradTransposed r (Ch07.olsEstimator (Y_arr n) (X_arr n) n ω))
      atTop (fun _ => R) := by
    rw [Ch07.tendstoInMeasure_matrix_iff_entry]
    intro a j
    have hcont_aj : ContinuousAt (fun b => clmToMatrix (fderiv ℝ r b) j a) β₀ :=
      (continuous_clmToMatrix_apply j a).continuousAt.comp hcont_fderiv
    exact tendstoInMeasure_comp_continuousAt_const
      (h := fun b => clmToMatrix (fderiv ℝ r b) j a) hcont_aj hols_cons
  have hVθ_hat_inm : TendstoInMeasure P
      (fun n ω => Ch07.varHatTheta hc (Y_arr n) (X_arr n) r n ω) atTop (fun _ => V_θ) := by
    let PCong := Matrix (Fin k) (Fin q) ℝ × Matrix (Fin k) (Fin k) ℝ
    let congMap : PCong → Matrix (Fin q) (Fin q) ℝ :=
      fun p => p.1ᵀ * p.2 * p.1
    have hc_cont : Continuous congMap := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      simp only [congMap, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      refine continuous_finsetSum Finset.univ fun a _ =>
        continuous_finsetSum Finset.univ fun b _ => ?_
      have h1 : Continuous (fun p : PCong => p.1 b i) :=
        (continuous_apply i).comp ((continuous_apply b).comp continuous_fst)
      have h2 : Continuous (fun p : PCong => p.2 b a) :=
        (continuous_apply a).comp ((continuous_apply b).comp continuous_snd)
      have h3 : Continuous (fun p : PCong => p.1 a j) :=
        (continuous_apply j).comp ((continuous_apply a).comp continuous_fst)
      exact (h1.mul h2).mul h3
    exact (tendstoInMeasure_comp_continuousAt_const (h := congMap) hc_cont.continuousAt
      (tendstoInMeasure_prodMk_const hR_inm hVhat_hc_inm)).congr
      (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
  -- Step 5: Moving-center MVT for √n(r(β̂_n) - r(β_n)) via Convex.norm_image_sub_le_of_norm_fderiv_le
  set Dr := fderiv ℝ r β₀
  let g_rem : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q) :=
    fun x => r x - Dr (x - β₀)
  have hev_diff_r : ∀ᶠ x in 𝓝 β₀, DifferentiableAt ℝ r x :=
    (ha.contDiffAt_r.eventually (by simp)).mono fun x hx => hx.differentiableAt (by norm_num)
  obtain ⟨δ_d, hδd_pos, hδd_ball⟩ := Metric.mem_nhds_iff.mp hev_diff_r
  have hmvt_inm : TendstoInMeasure P
      (fun (n : ℕ) ω => Real.sqrt (n : ℝ) •
        (r (Ch07.olsEstimator (Y_arr n) (X_arr n) n ω) - r (β_seq n)) - Dr (z_beta n ω))
      atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    refine ENNReal.tendsto_atTop_zero.mpr fun η hη => ?_
    rcases eq_or_ne η ⊤ with rfl | hη_top
    · exact ⟨0, fun _ _ => le_top⟩
    have hη_pos : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hη_top
    have hη2_pos : 0 < η.toReal / 2 := half_pos hη_pos
    have hη4_pos : 0 < η.toReal / 4 := by positivity
    obtain ⟨M₁, _, hls⟩ := hz_tight (η.toReal / 4) hη4_pos
    simp only [Pi.one_apply, abs_one, mul_one] at hls
    have hlt_42 : ENNReal.ofReal (η.toReal / 4) < ENNReal.ofReal (η.toReal / 2) :=
      (ENNReal.ofReal_lt_ofReal_iff hη2_pos).mpr (by linarith)
    have ht_ev : ∀ᶠ n : ℕ in atTop, P {ω | M₁ < ‖z_beta n ω‖} ≤ ENNReal.ofReal (η.toReal / 2) :=
      (eventually_lt_of_limsup_lt (hls.trans_lt hlt_42)).mono fun _ h => h.le
    set M₂ : ℝ := max M₁ 0 + 1
    have hM₂_pos : 0 < M₂ := by dsimp [M₂]; positivity
    have hc_tol : 0 < ε / M₂ := div_pos hε hM₂_pos
    -- Choose ball β₀ δ_m ⊆ ball β₀ δ_d where ‖fderiv ℝ r x - Dr‖ ≤ ε / M₂
    obtain ⟨δ_c, hδc_pos, hδc_ball⟩ := Metric.mem_nhds_iff.mp
      (hcont_fderiv.eventually (Metric.ball_mem_nhds Dr hc_tol))
    set δ_m : ℝ := min δ_d δ_c
    have hδm_pos : 0 < δ_m := lt_min hδd_pos hδc_pos
    have hβn_ev : ∀ᶠ n : ℕ in atTop, β_seq n ∈ Metric.ball β₀ δ_m :=
      hβ_seq_lim.eventually (Metric.ball_mem_nhds β₀ hδm_pos)
    have hols_ev := ((tendstoInMeasure_iff_norm.mp hols_cons) δ_m hδm_pos).eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη2_pos))
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hβn_ev.and (ht_ev.and hols_ev))
    refine ⟨N₁, fun n hn => ?_⟩
    obtain ⟨hβn_in, ht_n, hols_n⟩ := hN₁ n hn
    have hsub : {ω | ε ≤ ‖(Real.sqrt (n : ℝ) •
        (r (Ch07.olsEstimator (Y_arr n) (X_arr n) n ω) - r (β_seq n)) - Dr (z_beta n ω)) - 0‖} ⊆
        {ω | M₁ < ‖z_beta n ω‖} ∪
          {ω | δ_m ≤ ‖Ch07.olsEstimator (Y_arr n) (X_arr n) n ω - β₀‖} := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred, not_or, not_lt, not_le, sub_zero] at hnot hω
      obtain ⟨hz_ω, hols_ω⟩ := hnot
      have hols_in : Ch07.olsEstimator (Y_arr n) (X_arr n) n ω ∈ Metric.ball β₀ δ_m := by
        simpa [Metric.mem_ball, dist_eq_norm] using hols_ω
      -- Apply Convex.norm_image_sub_le_of_norm_fderiv_le to g_rem on convex ball β₀ δ_m
      have hg_diff : ∀ x ∈ Metric.ball β₀ δ_m, DifferentiableAt ℝ g_rem x := by
        intro x hx
        have hx_d : DifferentiableAt ℝ r x := hδd_ball (Metric.ball_subset_ball (min_le_left _ _) hx)
        exact hx_d.sub (Dr.differentiableAt.comp x (differentiableAt_id.sub_const β₀))
      have hg_bound : ∀ x ∈ Metric.ball β₀ δ_m, ‖fderiv ℝ g_rem x‖ ≤ ε / M₂ := by
        intro x hx
        have hx_d : DifferentiableAt ℝ r x := hδd_ball (Metric.ball_subset_ball (min_le_left _ _) hx)
        have hfd_sub : HasFDerivAt (fun y => Dr (y - β₀)) Dr x := by
          have h1 := Dr.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const β₀)
          rwa [ContinuousLinearMap.comp_id] at h1
        have hfd_g : HasFDerivAt g_rem (fderiv ℝ r x - Dr) x :=
          hx_d.hasFDerivAt.sub hfd_sub
        rw [hfd_g.fderiv]
        have hx_c : dist (fderiv ℝ r x) Dr < ε / M₂ :=
          hδc_ball (Metric.ball_subset_ball (min_le_right _ _) hx)
        rw [dist_eq_norm] at hx_c
        exact hx_c.le
      have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        hg_diff hg_bound (convex_ball β₀ δ_m) hβn_in hols_in
      have hg_diff_eq : g_rem (Ch07.olsEstimator (Y_arr n) (X_arr n) n ω) - g_rem (β_seq n) =
          (r (Ch07.olsEstimator (Y_arr n) (X_arr n) n ω) - r (β_seq n)) -
            Dr (Ch07.olsEstimator (Y_arr n) (X_arr n) n ω - β_seq n) := by
        dsimp [g_rem]
        have hlin : Dr (Ch07.olsEstimator (Y_arr n) (X_arr n) n ω - β₀) - Dr (β_seq n - β₀) =
            Dr (Ch07.olsEstimator (Y_arr n) (X_arr n) n ω - β_seq n) := by
          rw [← map_sub]; congr 1; abel
        rw [← hlin]; abel
      rw [hg_diff_eq] at hmvt
      have hsn_nn : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
      have hsc_id : Real.sqrt (n : ℝ) •
          (r (Ch07.olsEstimator (Y_arr n) (X_arr n) n ω) - r (β_seq n)) - Dr (z_beta n ω) =
          Real.sqrt (n : ℝ) •
            ((r (Ch07.olsEstimator (Y_arr n) (X_arr n) n ω) - r (β_seq n)) -
              Dr (Ch07.olsEstimator (Y_arr n) (X_arr n) n ω - β_seq n)) := by
        dsimp [z_beta]; rw [map_smul, ← smul_sub]
      have hlt_ε : ‖Real.sqrt (n : ℝ) •
          (r (Ch07.olsEstimator (Y_arr n) (X_arr n) n ω) - r (β_seq n)) - Dr (z_beta n ω)‖ < ε := by
        rw [hsc_id, norm_smul, Real.norm_eq_abs, abs_of_nonneg hsn_nn]
        calc Real.sqrt (n : ℝ) * ‖(r (Ch07.olsEstimator (Y_arr n) (X_arr n) n ω) - r (β_seq n)) -
                Dr (Ch07.olsEstimator (Y_arr n) (X_arr n) n ω - β_seq n)‖
            ≤ Real.sqrt (n : ℝ) * ((ε / M₂) * ‖Ch07.olsEstimator (Y_arr n) (X_arr n) n ω - β_seq n‖) :=
              mul_le_mul_of_nonneg_left hmvt hsn_nn
          _ = (ε / M₂) * ‖z_beta n ω‖ := by
              dsimp [z_beta]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hsn_nn]; ring
          _ ≤ (ε / M₂) * max M₁ 0 :=
              mul_le_mul_of_nonneg_left (hz_ω.trans (le_max_left _ _)) hc_tol.le
          _ < ε := by rw [div_mul_eq_mul_div, div_lt_iff₀ hM₂_pos]; dsimp [M₂]; linarith
      linarith
    calc P {ω | ε ≤ ‖(Real.sqrt (n : ℝ) •
            (r (Ch07.olsEstimator (Y_arr n) (X_arr n) n ω) - r (β_seq n)) - Dr (z_beta n ω)) - 0‖}
        ≤ P {ω | M₁ < ‖z_beta n ω‖} +
            P {ω | δ_m ≤ ‖Ch07.olsEstimator (Y_arr n) (X_arr n) n ω - β₀‖} :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal (η.toReal / 2) + ENNReal.ofReal (η.toReal / 2) := add_le_add ht_n hols_n.le
      _ = ENNReal.ofReal η.toReal := by rw [← ENNReal.ofReal_add hη2_pos.le hη2_pos.le, add_halves]
      _ ≤ η := ENNReal.ofReal_toReal_le
  -- Combine Dr(z_beta n) + h + mvt_rem to get √n(r(β̂_n) - θ₀) →d N(h, V_θ)
  have hDr_shift_clt : TendstoInDistribution
      (fun n ω => Dr (z_beta n ω) + h) atTop
      (fun z => Dr z + h) (fun _ => P) (multivariateGaussian 0 V_β) :=
    hz_beta_clt.continuous_comp (g := fun z => Dr z + h) (Dr.continuous.add continuous_const)
  let r_centered : ℕ → Ω → EuclideanSpace ℝ (Fin q) :=
    fun n ω => Real.sqrt (n : ℝ) • (r (Ch07.olsEstimator (Y_arr n) (X_arr n) n ω) - θ₀)
  have hr_cent_aem : ∀ n, AEMeasurable (r_centered n) P := fun n => by
    have hm : Measurable (fun ω => r (Ch07.olsEstimator (Y_arr n) (X_arr n) n ω) - θ₀) :=
      (ha.measurable_r.comp (hols_arr_meas n)).sub_const θ₀
    exact (hm.const_smul (Real.sqrt (n : ℝ))).aemeasurable
  have hr_shift_rem_inm : TendstoInMeasure P
      (fun n ω => r_centered n ω - (Dr (z_beta n ω) + h)) atTop (fun _ => 0) := by
    refine hmvt_inm.congr' ?_ (Eventually.of_forall fun _ => rfl)
    filter_upwards [eventually_ge_atTop 1, ha.local_r] with n hn1 hloc
    refine Eventually.of_forall fun ω => ?_
    have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)).ne'
    dsimp [r_centered]
    have hsplit : r (Ch07.olsEstimator (Y_arr n) (X_arr n) n ω) - θ₀ =
        (r (Ch07.olsEstimator (Y_arr n) (X_arr n) n ω) - r (β_seq n)) +
          (Real.sqrt (n : ℝ))⁻¹ • h := by
      rw [hloc]; abel
    rw [hsplit, smul_add, smul_smul, mul_inv_cancel₀ hsn, one_smul]
    abel
  have hr_shift_rem_aem : ∀ n, AEMeasurable
      (fun ω => r_centered n ω - (Dr (z_beta n ω) + h)) P :=
    fun n => (hr_cent_aem n).sub (hDr_shift_clt.forall_aemeasurable n)
  have hr_raw : TendstoInDistribution r_centered atTop
      (fun z => Dr z + h) (fun _ => P) (multivariateGaussian 0 V_β) :=
    (hDr_shift_clt.add_of_tendstoInMeasure_const hr_shift_rem_inm hr_shift_rem_aem).congr
      (fun _ => Eventually.of_forall fun _ => add_sub_cancel _ _)
      (Eventually.of_forall fun _ => add_zero _)
  have hmap_aff : (multivariateGaussian 0 V_β).map (fun z => Dr z + h) =
      multivariateGaussian h V_θ := by
    have hξ : HasLaw (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
        (multivariateGaussian 0 V_β) (multivariateGaussian 0 V_β) :=
      ⟨aemeasurable_id, Measure.map_id⟩
    have haff := Hansen_PSE.Ch05.theorem_5_15_hasLaw h Rᵀ hVβ_psd hξ
    have hfn : (fun z : EuclideanSpace ℝ (Fin k) => Dr z + h) =
        fun z => h + ProbabilityTheory.matrixToEuclideanCLMRect Rᵀ (id z) := by
      ext z : 1
      have hRT : Rᵀ = clmToMatrix Dr := by simp [R, Ch07.gradTransposed]; rfl
      rw [hRT, matrixToEuclideanCLMRect_clmToMatrix, id, add_comm]
    have hcov_eq : Rᵀ * V_β * (Rᵀ)ᵀ = V_θ := by simp [V_θ]
    have hmu_eq : h + (ProbabilityTheory.matrixToEuclideanCLMRect Rᵀ) 0 = h := by
      rw [map_zero, add_zero]
    rw [hfn, haff.map_eq, hmu_eq, hcov_eq]
  have : IsProbabilityMeasure
      ((multivariateGaussian 0 V_β).map (fun z => Dr z + h)) :=
    isProbabilityMeasure_map_of_aemeasurable hr_raw.aemeasurable_limit
  refine ⟨hVβ_psd, hVθ_psd, hols_cons, hVθ_hat_inm, hr_cent_aem, aemeasurable_id, ?_⟩
  have hpt : (⟨(multivariateGaussian 0 V_β).map (fun z => Dr z + h), inferInstance⟩ :
      ProbabilityMeasure (EuclideanSpace ℝ (Fin q))) =
      ⟨(multivariateGaussian h V_θ).map id, inferInstance⟩ :=
    Subtype.ext (hmap_aff.trans Measure.map_id.symm)
  rw [← hpt]
  exact hr_raw.tendsto

/-! ### Result (9.22 standardized local departure) -/

/-- ECON Result (9.22 standardized local departure).
Under the scalar (`q = 1`) local-alternative array hypotheses of `Theorem 9.10` with
`0 < V_θ 0 0` (`V_θ = Rᵀ (Q⁻¹ Ω Q⁻¹) R`), for any `hc ∈ {hc0, hc1, hc2, hc3}`:
1. Eventually in `n`, `(r(β_n) 0 - θ₀) / stdError hc (Y_arr n) (X_arr n) r n ω =
   h / √(varHatTheta hc (Y_arr n) (X_arr n) r n ω 0 0)`, and
2. `(r(β_n) 0 - θ₀) / stdError hc (Y_arr n) (X_arr n) r n ω →p h / √(V_θ 0 0) = δ`. -/
theorem result_9_22_standardized_local_departure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ}
    {Y_arr : ℕ → ℕ → Ω → ℝ}
    {X_arr : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {e_arr : ℕ → ℕ → Ω → ℝ}
    {β_seq : ℕ → EuclideanSpace ℝ (Fin k)}
    {β₀ d : EuclideanSpace ℝ (Fin k)}
    {Q Ω_mat : Matrix (Fin k) (Fin k) ℝ}
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin 1)}
    {θ₀ h : ℝ}
    (ha : LocalAlternativeArray P Y_arr X_arr e_arr β_seq β₀ d Q Ω_mat r
      (WithLp.toLp 2 fun _ => θ₀) (WithLp.toLp 2 fun _ => h))
    (hVθ_pos : 0 < ((Ch07.gradTransposed r β₀)ᵀ * (Q⁻¹ * Ω_mat * Q⁻¹) *
      Ch07.gradTransposed r β₀) 0 0)
    (hc : Ch07.HCEstimator) :
    let Vθ : ℝ := ((Ch07.gradTransposed r β₀)ᵀ * (Q⁻¹ * Ω_mat * Q⁻¹) *
      Ch07.gradTransposed r β₀) 0 0
    let δ : ℝ := h / Real.sqrt Vθ
    (∀ᶠ n : ℕ in atTop, ∀ ω : Ω,
      (r (β_seq n) 0 - θ₀) / Ch07.stdError hc (Y_arr n) (X_arr n) r n ω =
        h / Real.sqrt (Ch07.varHatTheta hc (Y_arr n) (X_arr n) r n ω 0 0)) ∧
    TendstoInMeasure P
      (fun n ω => (r (β_seq n) 0 - θ₀) / Ch07.stdError hc (Y_arr n) (X_arr n) r n ω)
      atTop (fun _ => δ) := by
  dsimp only
  set Vθ : ℝ := ((Ch07.gradTransposed r β₀)ᵀ * (Q⁻¹ * Ω_mat * Q⁻¹) *
    Ch07.gradTransposed r β₀) 0 0
  have hev_id : ∀ᶠ n : ℕ in atTop, ∀ ω : Ω,
      (r (β_seq n) 0 - θ₀) / Ch07.stdError hc (Y_arr n) (X_arr n) r n ω =
        h / Real.sqrt (Ch07.varHatTheta hc (Y_arr n) (X_arr n) r n ω 0 0) := by
    filter_upwards [eventually_ge_atTop 1, ha.local_r] with n hn1 hloc ω
    have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hsn_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_rpos).ne'
    have hr0 : r (β_seq n) 0 - θ₀ = (Real.sqrt (n : ℝ))⁻¹ * h := by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) hloc
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0
      linarith
    rw [hr0]
    dsimp [Ch07.stdError]
    rw [Real.sqrt_mul (inv_nonneg.mpr hn_rpos.le), Real.sqrt_inv]
    by_cases hs0 : Real.sqrt (Ch07.varHatTheta hc (Y_arr n) (X_arr n) r n ω 0 0) = 0
    · simp [hs0]
    · field_simp [hsn_ne, hs0]
  have hcore := local_array_core_asymptotics ha hc
  have hVhat00_inm : TendstoInMeasure P
      (fun n ω => Ch07.varHatTheta hc (Y_arr n) (X_arr n) r n ω 0 0) atTop (fun _ => Vθ) :=
    (Ch07.tendstoInMeasure_matrix_iff_entry.mp hcore.2.2.2.1) 0 0
  have hquot_cont : ContinuousAt (fun v : ℝ => h / Real.sqrt v) Vθ :=
    continuousAt_const.div Real.continuous_sqrt.continuousAt (Real.sqrt_pos.mpr hVθ_pos).ne'
  have hrhs_inm := tendstoInMeasure_comp_continuousAt_const
    (h := fun v : ℝ => h / Real.sqrt v) hquot_cont hVhat00_inm
  refine ⟨hev_id, hrhs_inm.congr' ?_ (Eventually.of_forall fun _ => rfl)⟩
  exact hev_id.mono fun n hn => Eventually.of_forall fun ω => (hn ω).symm

/-! ### Theorem 9.10 -/

/-- ECON Theorem 9.10.
Asymptotic Shifted-Normal Distribution and Pitman Local Power of One- and Two-Sided t-Tests:
under a scalar (`q = 1`) `LocalAlternativeArray` with `0 < V_θ 0 0`, setting
`δ = h / √(V_θ 0 0)`, for any `hc ∈ {hc0, hc1, hc2, hc3}`:
1. `Ch07.tStatistic hc (Y_arr n) (X_arr n) r θ₀ n →d Z_δ` (`Z_δ ~ gaussianReal δ 1`),
2. for `c₁` with `cdf (gaussianReal 0 1) c₁ = 1 - α`,
   `P.real {ω | c₁ < tStatistic ... n ω} → cdf (gaussianReal 0 1) (δ - c₁)`, and
3. for `α ∈ (0, 1)` and `c₂` with `cdf (gaussianReal 0 1) c₂ = 1 - α / 2`,
   `P.real {ω | c₂ < |tStatistic ... n ω|} → cdf (gaussianReal 0 1) (δ - c₂) + cdf (gaussianReal 0 1) (-δ - c₂)`. -/
theorem theorem_9_10
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {k : ℕ}
    {Y_arr : ℕ → ℕ → Ω → ℝ}
    {X_arr : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {e_arr : ℕ → ℕ → Ω → ℝ}
    {β_seq : ℕ → EuclideanSpace ℝ (Fin k)}
    {β₀ d : EuclideanSpace ℝ (Fin k)}
    {Q Ω_mat : Matrix (Fin k) (Fin k) ℝ}
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin 1)}
    {θ₀ h : ℝ}
    (ha : LocalAlternativeArray P Y_arr X_arr e_arr β_seq β₀ d Q Ω_mat r
      (WithLp.toLp 2 fun _ => θ₀) (WithLp.toLp 2 fun _ => h))
    (hVθ_pos : 0 < ((Ch07.gradTransposed r β₀)ᵀ * (Q⁻¹ * Ω_mat * Q⁻¹) *
      Ch07.gradTransposed r β₀) 0 0)
    (hc : Ch07.HCEstimator)
    {α c₁ c₂ : ℝ} (_hα0 : 0 < α) (hα1 : α < 1)
    (_hc₁ : ProbabilityTheory.cdf (gaussianReal 0 1) c₁ = 1 - α)
    (hc₂ : ProbabilityTheory.cdf (gaussianReal 0 1) c₂ = 1 - α / 2)
    {Z_δ : Ω' → ℝ}
    (hZ_δ : HasLaw Z_δ
      (gaussianReal
        (h / Real.sqrt (((Ch07.gradTransposed r β₀)ᵀ * (Q⁻¹ * Ω_mat * Q⁻¹) *
          Ch07.gradTransposed r β₀) 0 0)) 1) P') :
    let Vθ : ℝ := ((Ch07.gradTransposed r β₀)ᵀ * (Q⁻¹ * Ω_mat * Q⁻¹) *
      Ch07.gradTransposed r β₀) 0 0
    let δ : ℝ := h / Real.sqrt Vθ
    let Φ := ProbabilityTheory.cdf (gaussianReal 0 1)
    TendstoInDistribution (fun n ω => Ch07.tStatistic hc (Y_arr n) (X_arr n) r θ₀ n ω)
        atTop Z_δ (fun _ => P) P' ∧
      Tendsto (fun n => P.real {ω | c₁ < Ch07.tStatistic hc (Y_arr n) (X_arr n) r θ₀ n ω})
        atTop (𝓝 (Φ (δ - c₁))) ∧
      Tendsto (fun n => P.real {ω | c₂ < |Ch07.tStatistic hc (Y_arr n) (X_arr n) r θ₀ n ω|})
        atTop (𝓝 (Φ (δ - c₂) + Φ (-δ - c₂))) := by
  dsimp only
  set Vθ_mat := (Ch07.gradTransposed r β₀)ᵀ * (Q⁻¹ * Ω_mat * Q⁻¹) * Ch07.gradTransposed r β₀
  set Vθ : ℝ := Vθ_mat 0 0
  set δ : ℝ := h / Real.sqrt Vθ
  have hsVθ_pos : 0 < Real.sqrt Vθ := Real.sqrt_pos.mpr hVθ_pos
  have hVθ_mat_pd : Vθ_mat.PosDef := (posDef_fin_one_iff_ch09 Vθ_mat).mpr hVθ_pos
  have hcore := local_array_core_asymptotics ha hc
  -- Step 1: Numerator √n(r(β̂_n) 0 - θ₀) →d N(h, Vθ)
  let P_mv : Measure (EuclideanSpace ℝ (Fin 1)) :=
    multivariateGaussian (WithLp.toLp 2 fun _ => h) Vθ_mat
  have hnum_clt : TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt (n : ℝ) * (r (Ch07.olsEstimator (Y_arr n) (X_arr n) n ω) 0 - θ₀))
      atTop (fun y : EuclideanSpace ℝ (Fin 1) => y 0) (fun _ => P) P_mv := by
    have hc0 := hcore.2.2.2.2.continuous_comp (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0)
    exact hc0.congr (fun n => Eventually.of_forall fun ω => by simp)
      (Eventually.of_forall fun _ => rfl)
  have hy0_law : HasLaw (fun y : EuclideanSpace ℝ (Fin 1) => y 0)
      (gaussianReal h Vθ.toNNReal) P_mv := by
    have hmp := measurePreserving_eval_multivariateGaussian
      (μ := (WithLp.toLp 2 fun _ : Fin 1 => h)) hVθ_mat_pd.posSemidef (i := (0 : Fin 1))
    exact ⟨hmp.measurable.aemeasurable, by simpa using hmp.map_eq⟩
  -- Denominator √(varHatTheta 0 0) →p √Vθ
  have hsqrt_inm : TendstoInMeasure P
      (fun n ω => Real.sqrt (Ch07.varHatTheta hc (Y_arr n) (X_arr n) r n ω 0 0))
      atTop (fun _ => Real.sqrt Vθ) :=
    tendstoInMeasure_comp_continuousAt_const (h := Real.sqrt) Real.continuous_sqrt.continuousAt
      ((Ch07.tendstoInMeasure_matrix_iff_entry.mp hcore.2.2.2.1) 0 0)
  -- Measurability of varHatTheta entry for each row n
  have hVθ_hat_aem : ∀ (n : ℕ) (i j : Fin 1),
      AEMeasurable (fun ω => Ch07.varHatTheta hc (Y_arr n) (X_arr n) r n ω i j) P := by
    intro n i j
    -- Build Measurable of olsEstimator, leverage, residuals, varHatHC on row n
    have hY_m : ∀ m, Measurable (Y_arr n m) := fun m => by
      have heq : Y_arr n m = fun ω => ⟪X_arr n m ω, β_seq n⟫ + e_arr n m ω :=
        funext (ha.linear_eq n m)
      rw [heq]
      exact ((continuous_id.inner continuous_const).measurable.comp (ha.measurable_X n m)).add
        (ha.measurable_e n m)
    have hGsum_aem : AEMeasurable
        (fun ω => ∑ l ∈ Finset.range n, Matrix.of fun u v => X_arr n l ω u * X_arr n l ω v) P := by
      refine AEMeasurable.of_eval fun u => AEMeasurable.of_eval fun v => ?_
      simp only [Matrix.sum_apply, Matrix.of_apply]
      exact Finset.aemeasurable_fun_sum (Finset.range n) fun l _ =>
        ((PiLp.continuous_apply 2 _ u).measurable.comp (ha.measurable_X n l)).aemeasurable.mul
          ((PiLp.continuous_apply 2 _ v).measurable.comp (ha.measurable_X n l)).aemeasurable
    have hQhat_aem : AEMeasurable (Ch07.sampleGram (X_arr n) n) P := by
      refine AEMeasurable.of_eval fun u => AEMeasurable.of_eval fun v => ?_
      exact (aemeasurable_matrix_entry_ch09 hGsum_aem u v).const_mul (n : ℝ)⁻¹
    have hQinv := aemeasurable_matrix_inv_ch09 hQhat_aem
    have hGinv := aemeasurable_matrix_inv_ch09 hGsum_aem
    have hols_aem : AEMeasurable (Ch07.olsEstimator (Y_arr n) (X_arr n) n) P := by
      have hXY : AEMeasurable (Ch07.sampleCross (X_arr n) (Y_arr n) n) P := by
        change AEMeasurable (fun ω => (n : ℝ)⁻¹ • ∑ l ∈ Finset.range n, Y_arr n l ω • X_arr n l ω) P
        have hs : AEMeasurable (fun ω => ∑ l ∈ Finset.range n, Y_arr n l ω • X_arr n l ω) P :=
          Finset.aemeasurable_fun_sum (Finset.range n) fun l _ =>
            (hY_m l).aemeasurable.smul (ha.measurable_X n l).aemeasurable
        exact hs.const_smul (n : ℝ)⁻¹
      refine (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (AEMeasurable.of_eval fun a => ?_)
      dsimp [Ch07.olsEstimator]; simp only [Matrix.mulVec, dotProduct]
      exact Finset.aemeasurable_fun_sum Finset.univ fun b _ =>
        (aemeasurable_matrix_entry_ch09 hQinv a b).mul
          ((PiLp.continuous_apply 2 _ b).measurable.comp_aemeasurable hXY)
    have hres_aem : ∀ l, AEMeasurable (Ch07.olsResidual (Y_arr n) (X_arr n) n l) P := fun l =>
      (hY_m l).aemeasurable.sub <| Finset.aemeasurable_fun_sum Finset.univ fun a _ =>
        ((PiLp.continuous_apply 2 _ a).measurable.comp_aemeasurable hols_aem).mul
          ((PiLp.continuous_apply 2 _ a).measurable.comp (ha.measurable_X n l)).aemeasurable
    have hlev_aem : ∀ l, AEMeasurable (Ch07.leverage (X_arr n) n l) P := fun l =>
      Finset.aemeasurable_fun_sum Finset.univ fun a _ =>
        ((PiLp.continuous_apply 2 _ a).measurable.comp (ha.measurable_X n l)).aemeasurable.mul
          (Finset.aemeasurable_fun_sum Finset.univ fun b _ =>
            (aemeasurable_matrix_entry_ch09 hGinv a b).mul
              ((PiLp.continuous_apply 2 _ b).measurable.comp (ha.measurable_X n l)).aemeasurable)
    have hVhc_aem : ∀ a b : Fin k,
        AEMeasurable (fun ω => Ch07.varHatHC hc (Y_arr n) (X_arr n) n ω a b) P := by
      intro a b
      have hsand : ∀ M : Ω → Matrix (Fin k) (Fin k) ℝ,
          (∀ u v, AEMeasurable (fun ω => M ω u v) P) →
          AEMeasurable (fun ω =>
            ((Ch07.sampleGram (X_arr n) n ω)⁻¹ * M ω *
              (Ch07.sampleGram (X_arr n) n ω)⁻¹) a b) P := fun M hM => by
        simp only [Matrix.mul_apply]
        exact Finset.aemeasurable_fun_sum Finset.univ fun v _ =>
          (Finset.aemeasurable_fun_sum Finset.univ fun u _ =>
            (aemeasurable_matrix_entry_ch09 hQinv a u).mul (hM u v)).mul
            (aemeasurable_matrix_entry_ch09 hQinv v b)
      have homega0 : ∀ u v, AEMeasurable (fun ω => Ch07.omegaHat (Y_arr n) (X_arr n) n ω u v) P :=
        fun u v => by
          simp only [Ch07.omegaHat, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
          exact (Finset.aemeasurable_fun_sum (Finset.range n) fun l _ =>
            ((hres_aem l).pow_const 2).mul
              (((PiLp.continuous_apply 2 _ u).measurable.comp (ha.measurable_X n l)).aemeasurable.mul
                ((PiLp.continuous_apply 2 _ v).measurable.comp
                  (ha.measurable_X n l)).aemeasurable)).const_mul _
      have homegaB : ∀ u v, AEMeasurable (fun ω => Ch07.omegaBar (Y_arr n) (X_arr n) n ω u v) P :=
        fun u v => by
          simp only [Ch07.omegaBar, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
          exact (Finset.aemeasurable_fun_sum (Finset.range n) fun l _ =>
            (((aemeasurable_const.sub (hlev_aem l)).inv).mul ((hres_aem l).pow_const 2)).mul
              (((PiLp.continuous_apply 2 _ u).measurable.comp (ha.measurable_X n l)).aemeasurable.mul
                ((PiLp.continuous_apply 2 _ v).measurable.comp
                  (ha.measurable_X n l)).aemeasurable)).const_mul _
      have homegaT : ∀ u v, AEMeasurable (fun ω => Ch07.omegaTilde (Y_arr n) (X_arr n) n ω u v) P :=
        fun u v => by
          simp only [Ch07.omegaTilde, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
          exact (Finset.aemeasurable_fun_sum (Finset.range n) fun l _ =>
            ((((aemeasurable_const.sub (hlev_aem l)).pow_const 2).inv).mul
              ((hres_aem l).pow_const 2)).mul
              (((PiLp.continuous_apply 2 _ u).measurable.comp (ha.measurable_X n l)).aemeasurable.mul
                ((PiLp.continuous_apply 2 _ v).measurable.comp
                  (ha.measurable_X n l)).aemeasurable)).const_mul _
      cases hc with
      | hc0 => exact hsand _ homega0
      | hc1 => exact (hsand _ homega0).const_mul _
      | hc2 => exact hsand _ homegaB
      | hc3 => exact hsand _ homegaT
    have hR_aem : ∀ (a : Fin k) (c : Fin 1),
        AEMeasurable
          (fun ω => Ch07.gradTransposed r (Ch07.olsEstimator (Y_arr n) (X_arr n) n ω) a c) P :=
      fun a c => (measurable_clmToMatrix_fderiv_apply r c a).comp_aemeasurable hols_aem
    simp only [Ch07.varHatTheta, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.aemeasurable_fun_sum Finset.univ fun b _ =>
      (Finset.aemeasurable_fun_sum Finset.univ fun a _ =>
        (hR_aem a i).mul (hVhc_aem a b)).mul (hR_aem b j)
  have hsqrt_aem : ∀ n, AEMeasurable
      (fun ω => Real.sqrt (Ch07.varHatTheta hc (Y_arr n) (X_arr n) r n ω 0 0)) P :=
    fun n => (hVθ_hat_aem n 0 0).sqrt
  have hquot := Hansen_PSE.Ch08.theorem_8_7_part3 hnum_clt hsqrt_inm hsqrt_aem hsVθ_pos.ne'
  have hT_eq : ∀ᶠ n : ℕ in atTop,
      (fun ω => Ch07.tStatistic hc (Y_arr n) (X_arr n) r θ₀ n ω) =
        fun ω => (Real.sqrt (n : ℝ) *
            (r (Ch07.olsEstimator (Y_arr n) (X_arr n) n ω) 0 - θ₀)) /
          Real.sqrt (Ch07.varHatTheta hc (Y_arr n) (X_arr n) r n ω 0 0) := by
    filter_upwards [eventually_ge_atTop 1] with n hn1
    ext ω
    have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hsn_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_rpos).ne'
    dsimp [Ch07.tStatistic, Ch07.stdError]
    rw [Real.sqrt_mul (inv_nonneg.mpr hn_rpos.le), Real.sqrt_inv]
    by_cases h0 : Real.sqrt (Ch07.varHatTheta hc (Y_arr n) (X_arr n) r n ω 0 0) = 0
    · simp [h0]
    · field_simp [hsn_ne, h0]
  have hT_aem : ∀ n, AEMeasurable
      (fun ω => Ch07.tStatistic hc (Y_arr n) (X_arr n) r θ₀ n ω) P := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have h0 : (fun ω => Ch07.tStatistic hc (Y_arr 0) (X_arr 0) r θ₀ 0 ω) = fun _ => 0 := by
        ext ω; simp [Ch07.tStatistic, Ch07.stdError]
      rw [h0]; exact aemeasurable_const
    · have hsn_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)).ne'
      have hnum_aem := (hnum_clt.forall_aemeasurable n).const_mul (Real.sqrt (n : ℝ))⁻¹
      have heq_num : (fun ω => (Real.sqrt (n : ℝ))⁻¹ *
          (Real.sqrt (n : ℝ) * (r (Ch07.olsEstimator (Y_arr n) (X_arr n) n ω) 0 - θ₀))) =
          fun ω => r (Ch07.olsEstimator (Y_arr n) (X_arr n) n ω) 0 - θ₀ := by
        ext ω; rw [← mul_assoc, inv_mul_cancel₀ hsn_ne, one_mul]
      rw [heq_num] at hnum_aem
      exact hnum_aem.div (((hVθ_hat_aem n 0 0).const_mul _).sqrt)
  have hshift_law : P_mv.map (fun y : EuclideanSpace ℝ (Fin 1) => y 0 / Real.sqrt Vθ) =
      P'.map Z_δ := by
    have hg_div := gaussianReal_div_const hy0_law (Real.sqrt Vθ)
    have hv1 : Vθ.toNNReal / NNReal.mk (Real.sqrt Vθ ^ 2) (sq_nonneg _) = 1 := by
      apply NNReal.eq
      simp [Real.coe_toNNReal _ hVθ_pos.le, Real.sq_sqrt hVθ_pos.le, div_self hVθ_pos.ne']
    rw [hv1] at hg_div
    exact hg_div.map_eq.trans hZ_δ.map_eq.symm
  have : IsProbabilityMeasure
      (P_mv.map (fun y : EuclideanSpace ℝ (Fin 1) => y 0 / Real.sqrt Vθ)) :=
    isProbabilityMeasure_map_of_aemeasurable hquot.aemeasurable_limit
  have : IsProbabilityMeasure (P'.map Z_δ) :=
    isProbabilityMeasure_map_of_aemeasurable hZ_δ.aemeasurable
  have ht_clt : TendstoInDistribution
      (fun n ω => Ch07.tStatistic hc (Y_arr n) (X_arr n) r θ₀ n ω)
      atTop Z_δ (fun _ => P) P' := by
    refine ⟨hT_aem, hZ_δ.aemeasurable, ?_⟩
    have hpt : (⟨P_mv.map (fun y : EuclideanSpace ℝ (Fin 1) => y 0 / Real.sqrt Vθ),
        inferInstance⟩ : ProbabilityMeasure ℝ) = ⟨P'.map Z_δ, inferInstance⟩ :=
      Subtype.ext hshift_law
    rw [← hpt]
    exact hquot.tendsto.congr' (hT_eq.mono fun n hn => by ext B; simp [hn])
  -- Step 2: Shifted Gaussian tail formulas and Portmanteau limits
  set γ : Measure ℝ := gaussianReal 0 1
  set γ_δ : Measure ℝ := gaussianReal δ 1
  have : NullSingletonClass γ := ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
  have : NullSingletonClass γ_δ := ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
  have hγ_add : γ.map (fun z : ℝ => z + δ) = γ_δ := by
    simpa [γ, γ_δ] using ProbabilityTheory.gaussianReal_map_add_const (μ := 0) (v := 1) δ
  have hγ_sym : γ.map (fun x : ℝ => -x) = γ := by
    simpa [γ] using ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := 1)
  have hγ_Iio_eq_cdf : ∀ u : ℝ, γ.real (Iio u) = ProbabilityTheory.cdf γ u := by
    intro u
    have hunion : Iio u ∪ {u} = Iic u := Iio_union_right
    have hdisj : Disjoint (Iio u) {u} := disjoint_singleton_right.mpr (lt_irrefl u)
    have hadd : γ.real (Iio u) + γ.real {u} = γ.real (Iic u) := by
      rw [← measureReal_union hdisj (measurableSet_singleton u), hunion]
    have h0 : γ.real {u} = 0 := by simp [measureReal_def]
    rw [h0, add_zero, ← ProbabilityTheory.cdf_eq_real] at hadd
    exact hadd
  have hγδ_Ioi : ∀ c : ℝ, γ_δ.real (Ioi c) = ProbabilityTheory.cdf γ (δ - c) := by
    intro c
    have h1 : γ_δ (Ioi c) = γ (Ioi (c - δ)) := by
      rw [← hγ_add, Measure.map_apply (by fun_prop) measurableSet_Ioi]
      congr 1; ext z; simp [sub_lt_iff_lt_add]
    have h2 : γ (Ioi (c - δ)) = γ (Iio (δ - c)) := by
      conv_rhs => rw [← hγ_sym]
      rw [Measure.map_apply measurable_neg measurableSet_Iio]
      congr 1; ext z; simp
    rw [measureReal_def, h1, h2, ← measureReal_def, hγ_Iio_eq_cdf]
  -- One-sided power limit at c₁
  have hnull_c1 : (P'.map Z_δ) {c₁} = 0 := by rw [hZ_δ.map_eq]; exact measure_singleton c₁
  have hp_one := tendsto_probReal_Ioi_of_tendstoInDistribution ht_clt hnull_c1
  rw [hZ_δ.map_eq, hγδ_Ioi c₁] at hp_one
  -- Two-sided power limit at c₂ (0 ≤ c₂ from α < 1 and Φ(c₂) = 1 - α / 2)
  have hc₂_nn : 0 ≤ c₂ := by
    by_contra hlt
    have hmono := ProbabilityTheory.monotone_cdf γ (not_le.mp hlt).le
    rw [cdf_stdGaussian_zero] at hmono
    linarith [hα1, hc₂]
  have habs_clt : TendstoInDistribution
      (fun n ω => |Ch07.tStatistic hc (Y_arr n) (X_arr n) r θ₀ n ω|)
      atTop (fun ω' => |Z_δ ω'|) (fun _ => P) P' :=
    ht_clt.continuous_comp continuous_abs
  have hmap_abs : P'.map (fun ω' => |Z_δ ω'|) = γ_δ.map (fun x : ℝ => |x|) := by
    change P'.map ((fun x : ℝ => |x|) ∘ Z_δ) = _
    rw [← map_map_aemeasurable_ch09 continuous_abs.measurable hZ_δ.aemeasurable, hZ_δ.map_eq]
  have hnull_c2 : (P'.map (fun ω' => |Z_δ ω'|)) {c₂} = 0 := by
    rw [hmap_abs, Measure.map_apply continuous_abs.measurable (measurableSet_singleton c₂)]
    refine measure_mono_null (t := {c₂} ∪ {-c₂}) (fun x hx => ?_)
      (measure_union_null (measure_singleton (μ := γ_δ) c₂) (measure_singleton (μ := γ_δ) (-c₂)))
    rcases eq_or_eq_neg_of_abs_eq hx with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hp_two := tendsto_probReal_Ioi_of_tendstoInDistribution habs_clt hnull_c2
  have htail_two : (P'.map (fun ω' => |Z_δ ω'|)).real (Set.Ioi c₂) =
      ProbabilityTheory.cdf γ (δ - c₂) + ProbabilityTheory.cdf γ (-δ - c₂) := by
    rw [hmap_abs, measureReal_def, Measure.map_apply continuous_abs.measurable measurableSet_Ioi,
      ← measureReal_def]
    have hpre_eq : ((fun x : ℝ => |x|) ⁻¹' Set.Ioi c₂) = Set.Ioi c₂ ∪ Set.Iio (-c₂) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_union, Set.mem_Iio, lt_abs]
      exact ⟨fun h => h.imp id (fun h2 => by linarith), fun h => h.imp id (fun h2 => by linarith)⟩
    have hdisj : Disjoint (Set.Ioi c₂) (Set.Iio (-c₂)) :=
      disjoint_left.mpr fun x hx1 hx2 => by
        rw [Set.mem_Ioi] at hx1; rw [Set.mem_Iio] at hx2; linarith [hc₂_nn]
    have hγδ_Iio : γ_δ.real (Iio (-c₂)) = ProbabilityTheory.cdf γ (-δ - c₂) := by
      have h1 : γ_δ (Iio (-c₂)) = γ (Iio (-δ - c₂)) := by
        rw [← hγ_add, Measure.map_apply (by fun_prop) measurableSet_Iio]
        congr 1; ext z; simp; constructor <;> intro h_ineq <;> linarith
      rw [measureReal_def, h1, ← measureReal_def, hγ_Iio_eq_cdf]
    rw [hpre_eq, measureReal_union hdisj measurableSet_Iio, hγδ_Ioi c₂, hγδ_Iio]
  rw [htail_two] at hp_two
  exact ⟨ht_clt, hp_one, hp_two⟩

/-- ECON Theorem 9.10.
The two-sided asymptotic local power `π₂(δ) = Φ(δ - c) + Φ(-δ - c)` is strictly increasing in
`|δ|` for every critical value `c > 0`: if `|δ₁| < |δ₂|` then `π₂(δ₁) < π₂(δ₂)`. -/
theorem theorem_9_10_two_sided_power_strictMono {c : ℝ} (hc : 0 < c) {δ₁ δ₂ : ℝ}
    (hδ : |δ₁| < |δ₂|) :
    ProbabilityTheory.cdf (gaussianReal 0 1) (δ₁ - c) +
        ProbabilityTheory.cdf (gaussianReal 0 1) (-δ₁ - c) <
      ProbabilityTheory.cdf (gaussianReal 0 1) (δ₂ - c) +
        ProbabilityTheory.cdf (gaussianReal 0 1) (-δ₂ - c) := by
  set Φ := ProbabilityTheory.cdf (gaussianReal 0 1) with hΦ_def
  set φ : ℝ → ℝ := gaussianPDFReal 0 1 with hφ_def
  have hφint : Integrable φ := integrable_gaussianPDFReal 0 1
  have hcdf : ∀ x, Φ x = ∫ t in Iic x, φ t := by
    intro x
    rw [hΦ_def, ProbabilityTheory.cdf_eq_real, measureReal_def,
      gaussianReal_apply_eq_integral 0 one_ne_zero, ENNReal.toReal_ofReal]
    exact setIntegral_nonneg measurableSet_Iic fun t _ => gaussianPDFReal_nonneg 0 1 t
  have hdiff : ∀ x y, Φ y - Φ x = ∫ t in x..y, φ t := by
    intro x y
    rw [hcdf, hcdf]
    exact intervalIntegral.integral_Iic_sub_Iic hφint.integrableOn hφint.integrableOn
  have hφ_even : ∀ x, φ (-x) = φ x := by
    intro x
    simp only [hφ_def, gaussianPDFReal]
    ring_nf
  have hφ_lt : ∀ s, -c < s → φ (s + 2 * c) < φ s := by
    intro s hs
    simp only [hφ_def, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    have hsq : 0 < Real.sqrt (2 * π) := Real.sqrt_pos.mpr (by positivity)
    refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr hsq)
    apply Real.exp_lt_exp.mpr
    have hsc : 0 < c * (s + c) := mul_pos hc (by linarith)
    have : s ^ 2 < (s + 2 * c) ^ 2 := by nlinarith [hsc]
    linarith
  have key : ∀ a b, 0 ≤ a → a < b → Φ (a - c) + Φ (-a - c) < Φ (b - c) + Φ (-b - c) := by
    intro a b ha hab
    have h1 : Φ (b - c) - Φ (a - c) = ∫ t in (a - c)..(b - c), φ t := hdiff _ _
    have h2 : Φ (-a - c) - Φ (-b - c) = ∫ t in (a - c)..(b - c), φ (t + 2 * c) := by
      rw [hdiff, intervalIntegral.integral_comp_add_right φ (2 * c)]
      have e1 : a - c + 2 * c = -(-a - c) := by ring
      have e2 : b - c + 2 * c = -(-b - c) := by ring
      rw [e1, e2, ← intervalIntegral.integral_comp_neg φ]
      simp only [hφ_even]
    have hint1 : IntervalIntegrable φ volume (a - c) (b - c) := hφint.intervalIntegrable
    have hint2 : IntervalIntegrable (fun t => φ (t + 2 * c)) volume (a - c) (b - c) :=
      (hφint.comp_add_right (2 * c)).intervalIntegrable
    have hpos : 0 < ∫ t in (a - c)..(b - c), (φ t - φ (t + 2 * c)) := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on (hint1.sub hint2) ?_ (by linarith)
      intro t ht
      have := hφ_lt t (by linarith [ht.1])
      linarith
    rw [intervalIntegral.integral_sub hint1 hint2, ← h1, ← h2] at hpos
    linarith
  have heven : ∀ δ, Φ (δ - c) + Φ (-δ - c) = Φ (|δ| - c) + Φ (-|δ| - c) := by
    intro δ
    rcases le_or_gt 0 δ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, neg_neg]
      ring
  rw [heven δ₁, heven δ₂]
  exact key _ _ (abs_nonneg _) hδ

/-! ### Theorem 9.11 -/

private lemma noncentralChiSquared_singleton_zero {q : ℕ} (hq : 0 < q) (lam : ℝ≥0) (c : ℝ) :
    (StatLean.HypothesisTesting.noncentralChiSquared q lam) {c} = 0 := by
  rw [Hansen_PSE.Common.noncentralChiSquared_eq_poisson_bind_chiSquared hq lam,
    Measure.bind_apply (measurableSet_singleton c) Measurable.of_discrete.aemeasurable]
  have h0 : ∀ i : ℕ, (StatLean.MultipleTesting.chiSquared (q + 2 * i)) {c} = 0 :=
    fun i => chiSquared_singleton_zero (by omega) c
  simp [h0]

/-- ECON Theorem 9.11.
Asymptotic Noncentral Chi-Square Distribution and Pitman Local Power of the Wald Test:
under a vector (`0 < q`) `LocalAlternativeArray` with `V_θ.PosDef` (`V_θ = Rᵀ (Q⁻¹ Ω Q⁻¹) R`),
setting `lam = (hᵀ V_θ⁻¹ h).toNNReal`, for any `hc ∈ {hc0, hc1, hc2, hc3}`:
1. `Ch07.waldStatistic hc (Y_arr n) (X_arr n) r θ₀ n →d Q_lim`
   (`Q_lim ~ StatLean.HypothesisTesting.noncentralChiSquared q lam`), and
2. for any critical value `c` (e.g. `(chiSquared q).real (Ioi c) = α`),
   `P.real {ω | c < waldStatistic ... n ω} → (noncentralChiSquared q lam).real (Ioi c)`. -/
theorem theorem_9_11
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {k q : ℕ} (hq : 0 < q)
    {Y_arr : ℕ → ℕ → Ω → ℝ}
    {X_arr : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {e_arr : ℕ → ℕ → Ω → ℝ}
    {β_seq : ℕ → EuclideanSpace ℝ (Fin k)}
    {β₀ d : EuclideanSpace ℝ (Fin k)}
    {Q Ω_mat : Matrix (Fin k) (Fin k) ℝ}
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)}
    {θ₀ h : EuclideanSpace ℝ (Fin q)}
    (ha : LocalAlternativeArray P Y_arr X_arr e_arr β_seq β₀ d Q Ω_mat r θ₀ h)
    (hVθ_pd : ((Ch07.gradTransposed r β₀)ᵀ * (Q⁻¹ * Ω_mat * Q⁻¹) *
      Ch07.gradTransposed r β₀).PosDef)
    (hc : Ch07.HCEstimator)
    {c : ℝ}
    {Q_lim : Ω' → ℝ}
    (hQ_lim : HasLaw Q_lim
      (StatLean.HypothesisTesting.noncentralChiSquared q
        (h.ofLp ⬝ᵥ (((Ch07.gradTransposed r β₀)ᵀ * (Q⁻¹ * Ω_mat * Q⁻¹) *
          Ch07.gradTransposed r β₀)⁻¹ *ᵥ h.ofLp)).toNNReal) P') :
    let V_θ := (Ch07.gradTransposed r β₀)ᵀ * (Q⁻¹ * Ω_mat * Q⁻¹) * Ch07.gradTransposed r β₀
    let lam : ℝ≥0 := (h.ofLp ⬝ᵥ (V_θ⁻¹ *ᵥ h.ofLp)).toNNReal
    TendstoInDistribution (fun n ω => Ch07.waldStatistic hc (Y_arr n) (X_arr n) r θ₀ n ω)
        atTop Q_lim (fun _ => P) P' ∧
      Tendsto (fun n => P.real {ω | c < Ch07.waldStatistic hc (Y_arr n) (X_arr n) r θ₀ n ω})
        atTop (𝓝 ((StatLean.HypothesisTesting.noncentralChiSquared q lam).real (Ioi c))) := by
  dsimp only
  set V_θ := (Ch07.gradTransposed r β₀)ᵀ * (Q⁻¹ * Ω_mat * Q⁻¹) * Ch07.gradTransposed r β₀
  set lam : ℝ≥0 := (h.ofLp ⬝ᵥ (V_θ⁻¹ *ᵥ h.ofLp)).toNNReal
  have hcore := local_array_core_asymptotics ha hc
  have hVθ_inv_inm : TendstoInMeasure P
      (fun n ω => (Ch07.varHatTheta hc (Y_arr n) (X_arr n) r n ω)⁻¹) atTop (fun _ => V_θ⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
      (Ch07.continuousAt_inv_of_posDef hVθ_pd) hcore.2.2.2.1
  let matToVec : Matrix (Fin q) (Fin q) ℝ → EuclideanSpace ℝ (Fin q × Fin q) :=
    fun M => WithLp.toLp 2 fun p => M p.1 p.2
  let vecToMat : EuclideanSpace ℝ (Fin q × Fin q) → Matrix (Fin q) (Fin q) ℝ :=
    fun v => Matrix.of fun i j => v (i, j)
  have hB_inm : TendstoInMeasure P
      (fun n ω => matToVec (Ch07.varHatTheta hc (Y_arr n) (X_arr n) r n ω)⁻¹)
      atTop (fun _ => matToVec V_θ⁻¹) := by
    rw [tendstoInMeasure_euclideanSpace_iff_coord]
    exact fun p => (Ch07.tendstoInMeasure_matrix_iff_entry.mp hVθ_inv_inm) p.1 p.2
  -- Measurability of matToVec (varHatTheta ...)⁻¹
  have hB_aem : ∀ n, AEMeasurable
      (fun ω => matToVec (Ch07.varHatTheta hc (Y_arr n) (X_arr n) r n ω)⁻¹) P := by
    intro n
    have hY_m : ∀ m, Measurable (Y_arr n m) := fun m => by
      have heq : Y_arr n m = fun ω => ⟪X_arr n m ω, β_seq n⟫ + e_arr n m ω :=
        funext (ha.linear_eq n m)
      rw [heq]
      exact ((continuous_id.inner continuous_const).measurable.comp (ha.measurable_X n m)).add
        (ha.measurable_e n m)
    have hGsum_aem : AEMeasurable
        (fun ω => ∑ l ∈ Finset.range n, Matrix.of fun u v => X_arr n l ω u * X_arr n l ω v) P := by
      refine AEMeasurable.of_eval fun u => AEMeasurable.of_eval fun v => ?_
      simp only [Matrix.sum_apply, Matrix.of_apply]
      exact Finset.aemeasurable_fun_sum (Finset.range n) fun l _ =>
        ((PiLp.continuous_apply 2 _ u).measurable.comp (ha.measurable_X n l)).aemeasurable.mul
          ((PiLp.continuous_apply 2 _ v).measurable.comp (ha.measurable_X n l)).aemeasurable
    have hQhat_aem : AEMeasurable (Ch07.sampleGram (X_arr n) n) P :=
      AEMeasurable.of_eval fun u => AEMeasurable.of_eval fun v =>
        (aemeasurable_matrix_entry_ch09 hGsum_aem u v).const_mul (n : ℝ)⁻¹
    have hQinv := aemeasurable_matrix_inv_ch09 hQhat_aem
    have hGinv := aemeasurable_matrix_inv_ch09 hGsum_aem
    have hols_aem : AEMeasurable (Ch07.olsEstimator (Y_arr n) (X_arr n) n) P := by
      have hXY : AEMeasurable (Ch07.sampleCross (X_arr n) (Y_arr n) n) P := by
        change AEMeasurable (fun ω => (n : ℝ)⁻¹ • ∑ l ∈ Finset.range n, Y_arr n l ω • X_arr n l ω) P
        have hs : AEMeasurable (fun ω => ∑ l ∈ Finset.range n, Y_arr n l ω • X_arr n l ω) P :=
          Finset.aemeasurable_fun_sum (Finset.range n) fun l _ =>
            (hY_m l).aemeasurable.smul (ha.measurable_X n l).aemeasurable
        exact hs.const_smul (n : ℝ)⁻¹
      refine (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (AEMeasurable.of_eval fun a => ?_)
      dsimp [Ch07.olsEstimator]; simp only [Matrix.mulVec, dotProduct]
      exact Finset.aemeasurable_fun_sum Finset.univ fun b _ =>
        (aemeasurable_matrix_entry_ch09 hQinv a b).mul
          ((PiLp.continuous_apply 2 _ b).measurable.comp_aemeasurable hXY)
    have hres_aem : ∀ l, AEMeasurable (Ch07.olsResidual (Y_arr n) (X_arr n) n l) P := fun l =>
      (hY_m l).aemeasurable.sub <| Finset.aemeasurable_fun_sum Finset.univ fun a _ =>
        ((PiLp.continuous_apply 2 _ a).measurable.comp_aemeasurable hols_aem).mul
          ((PiLp.continuous_apply 2 _ a).measurable.comp (ha.measurable_X n l)).aemeasurable
    have hlev_aem : ∀ l, AEMeasurable (Ch07.leverage (X_arr n) n l) P := fun l =>
      Finset.aemeasurable_fun_sum Finset.univ fun a _ =>
        ((PiLp.continuous_apply 2 _ a).measurable.comp (ha.measurable_X n l)).aemeasurable.mul
          (Finset.aemeasurable_fun_sum Finset.univ fun b _ =>
            (aemeasurable_matrix_entry_ch09 hGinv a b).mul
              ((PiLp.continuous_apply 2 _ b).measurable.comp (ha.measurable_X n l)).aemeasurable)
    have hVhc_aem : ∀ a b : Fin k,
        AEMeasurable (fun ω => Ch07.varHatHC hc (Y_arr n) (X_arr n) n ω a b) P := by
      intro a b
      have hsand : ∀ M : Ω → Matrix (Fin k) (Fin k) ℝ,
          (∀ u v, AEMeasurable (fun ω => M ω u v) P) →
          AEMeasurable (fun ω =>
            ((Ch07.sampleGram (X_arr n) n ω)⁻¹ * M ω *
              (Ch07.sampleGram (X_arr n) n ω)⁻¹) a b) P := fun M hM => by
        simp only [Matrix.mul_apply]
        exact Finset.aemeasurable_fun_sum Finset.univ fun v _ =>
          (Finset.aemeasurable_fun_sum Finset.univ fun u _ =>
            (aemeasurable_matrix_entry_ch09 hQinv a u).mul (hM u v)).mul
            (aemeasurable_matrix_entry_ch09 hQinv v b)
      have homega0 : ∀ u v, AEMeasurable (fun ω => Ch07.omegaHat (Y_arr n) (X_arr n) n ω u v) P :=
        fun u v => by
          simp only [Ch07.omegaHat, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
          exact (Finset.aemeasurable_fun_sum (Finset.range n) fun l _ =>
            ((hres_aem l).pow_const 2).mul
              (((PiLp.continuous_apply 2 _ u).measurable.comp (ha.measurable_X n l)).aemeasurable.mul
                ((PiLp.continuous_apply 2 _ v).measurable.comp
                  (ha.measurable_X n l)).aemeasurable)).const_mul _
      have homegaB : ∀ u v, AEMeasurable (fun ω => Ch07.omegaBar (Y_arr n) (X_arr n) n ω u v) P :=
        fun u v => by
          simp only [Ch07.omegaBar, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
          exact (Finset.aemeasurable_fun_sum (Finset.range n) fun l _ =>
            (((aemeasurable_const.sub (hlev_aem l)).inv).mul ((hres_aem l).pow_const 2)).mul
              (((PiLp.continuous_apply 2 _ u).measurable.comp (ha.measurable_X n l)).aemeasurable.mul
                ((PiLp.continuous_apply 2 _ v).measurable.comp
                  (ha.measurable_X n l)).aemeasurable)).const_mul _
      have homegaT : ∀ u v, AEMeasurable (fun ω => Ch07.omegaTilde (Y_arr n) (X_arr n) n ω u v) P :=
        fun u v => by
          simp only [Ch07.omegaTilde, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
          exact (Finset.aemeasurable_fun_sum (Finset.range n) fun l _ =>
            ((((aemeasurable_const.sub (hlev_aem l)).pow_const 2).inv).mul
              ((hres_aem l).pow_const 2)).mul
              (((PiLp.continuous_apply 2 _ u).measurable.comp (ha.measurable_X n l)).aemeasurable.mul
                ((PiLp.continuous_apply 2 _ v).measurable.comp
                  (ha.measurable_X n l)).aemeasurable)).const_mul _
      cases hc with
      | hc0 => exact hsand _ homega0
      | hc1 => exact (hsand _ homega0).const_mul _
      | hc2 => exact hsand _ homegaB
      | hc3 => exact hsand _ homegaT
    have hVθ_aem : AEMeasurable (Ch07.varHatTheta hc (Y_arr n) (X_arr n) r n) P := by
      refine AEMeasurable.of_eval fun i => AEMeasurable.of_eval fun j => ?_
      simp only [Ch07.varHatTheta, Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.aemeasurable_fun_sum Finset.univ fun b _ =>
        (Finset.aemeasurable_fun_sum Finset.univ fun a _ =>
          ((measurable_clmToMatrix_fderiv_apply r i a).comp_aemeasurable hols_aem).mul
            (hVhc_aem a b)).mul
          ((measurable_clmToMatrix_fderiv_apply r j b).comp_aemeasurable hols_aem)
    have hinv := aemeasurable_matrix_inv_ch09 hVθ_aem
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
  have hqf_clt := hcore.2.2.2.2.continuous_comp_prodMk_of_tendstoInMeasure_const hqf_cont hB_inm hB_aem
  have hW_eq : (fun (n : ℕ) ω => qform (Real.sqrt (n : ℝ) •
        (r (Ch07.olsEstimator (Y_arr n) (X_arr n) n ω) - θ₀),
      matToVec (Ch07.varHatTheta hc (Y_arr n) (X_arr n) r n ω)⁻¹)) =
      fun (n : ℕ) ω => Ch07.waldStatistic hc (Y_arr n) (X_arr n) r θ₀ n ω := by
    ext n ω
    simp only [qform, matToVec, vecToMat, Ch07.waldStatistic, dotProduct, Matrix.mulVec,
      Matrix.of_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg n)
    calc (Real.sqrt (n : ℝ) * (r (Ch07.olsEstimator (Y_arr n) (X_arr n) n ω) - θ₀) i) *
            ((Ch07.varHatTheta hc (Y_arr n) (X_arr n) r n ω)⁻¹ i j *
              (Real.sqrt (n : ℝ) * (r (Ch07.olsEstimator (Y_arr n) (X_arr n) n ω) - θ₀) j))
        = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) *
            ((r (Ch07.olsEstimator (Y_arr n) (X_arr n) n ω) - θ₀) i *
              ((Ch07.varHatTheta hc (Y_arr n) (X_arr n) r n ω)⁻¹ i j *
                (r (Ch07.olsEstimator (Y_arr n) (X_arr n) n ω) - θ₀) j)) := by ring
      _ = (n : ℝ) * ((r (Ch07.olsEstimator (Y_arr n) (X_arr n) n ω) - θ₀) i *
            ((Ch07.varHatTheta hc (Y_arr n) (X_arr n) r n ω)⁻¹ i j *
              (r (Ch07.olsEstimator (Y_arr n) (X_arr n) n ω) - θ₀) j)) := by rw [hsq]
  rw [hW_eq] at hqf_clt
  dsimp only [id] at hqf_clt
  have hnc_map := StatLean.HypothesisTesting.multivariateGaussian_map_inner_inv_eq_noncentralChiSquared
    hVθ_pd h
  have hlam_eq : (⟪h, Matrix.toEuclideanCLM (𝕜 := ℝ) V_θ⁻¹ h⟫).toNNReal = lam := by
    rw [Matrix.inner_toEuclideanCLM]
  have hlim_fn : (fun z : EuclideanSpace ℝ (Fin q) => qform (z, matToVec V_θ⁻¹)) =
      fun z => ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) V_θ⁻¹ z⟫ := by
    ext z; rw [Matrix.inner_toEuclideanCLM]; rfl
  have hmap_eq : (multivariateGaussian h V_θ).map (fun z => qform (z, matToVec V_θ⁻¹)) =
      P'.map Q_lim := by
    rw [hlim_fn, hnc_map, hlam_eq, hQ_lim.map_eq]
  have : IsProbabilityMeasure
      ((multivariateGaussian h V_θ).map (fun z => qform (z, matToVec V_θ⁻¹))) :=
    isProbabilityMeasure_map_of_aemeasurable hqf_clt.aemeasurable_limit
  have : IsProbabilityMeasure (P'.map Q_lim) :=
    isProbabilityMeasure_map_of_aemeasurable hQ_lim.aemeasurable
  have hW_clt : TendstoInDistribution
      (fun n ω => Ch07.waldStatistic hc (Y_arr n) (X_arr n) r θ₀ n ω)
      atTop Q_lim (fun _ => P) P' := by
    refine ⟨hqf_clt.forall_aemeasurable, hQ_lim.aemeasurable, ?_⟩
    have hpt : (⟨(multivariateGaussian h V_θ).map (fun z => qform (z, matToVec V_θ⁻¹)),
        inferInstance⟩ : ProbabilityMeasure ℝ) = ⟨P'.map Q_lim, inferInstance⟩ :=
      Subtype.ext hmap_eq
    rw [← hpt]
    exact hqf_clt.tendsto
  -- Portmanteau using NoAtoms of noncentralChiSquared q lam
  have hnull_c : (P'.map Q_lim) {c} = 0 := by
    rw [hQ_lim.map_eq]
    exact noncentralChiSquared_singleton_zero hq lam c
  -- Reuse tendsto_probReal_Ioi from Portmanteau
  have h1 : ∀ n, IsProbabilityMeasure
      (P.map (fun ω => Ch07.waldStatistic hc (Y_arr n) (X_arr n) r θ₀ n ω)) :=
    fun n => isProbabilityMeasure_map_of_aemeasurable (hW_clt.forall_aemeasurable n)
  have hfr : (((⟨P'.map Q_lim, inferInstance⟩ : ProbabilityMeasure ℝ) : Measure ℝ))
      (frontier (Ioi c)) = 0 := by
    change (P'.map Q_lim) (frontier (Ioi c)) = 0
    rwa [frontier_Ioi]
  have hport := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hW_clt.tendsto hfr
  have hfin : (((⟨P'.map Q_lim, inferInstance⟩ : ProbabilityMeasure ℝ) : Measure ℝ)) (Ioi c) ≠ ⊤ :=
    measure_ne_top _ _
  have hreal : Tendsto
      (fun n => ((((⟨P.map (fun ω => Ch07.waldStatistic hc (Y_arr n) (X_arr n) r θ₀ n ω),
        h1 n⟩ : ProbabilityMeasure ℝ) : Measure ℝ)) (Ioi c)).toReal)
      atTop (𝓝 ((P'.map Q_lim).real (Ioi c))) := by
    simpa [Measure.real, Function.comp_def] using (ENNReal.tendsto_toReal hfin).comp hport
  rw [hQ_lim.map_eq] at hreal
  refine ⟨hW_clt, hreal.congr fun n => ?_⟩
  change ((P.map (fun ω => Ch07.waldStatistic hc (Y_arr n) (X_arr n) r θ₀ n ω)) (Ioi c)).toReal = _
  rw [Measure.map_apply_of_aemeasurable (hW_clt.forall_aemeasurable n) measurableSet_Ioi,
    ← measureReal_def]
  rfl

/-- ECON Theorem 9.11.
The asymptotic local power function `π(λ) = P[χ²_q(λ) > c]` of the Wald test is monotone
(nondecreasing) in the noncentrality `λ = hᵀ V_θ⁻¹ h`. -/
theorem theorem_9_11_local_power_mono (q : ℕ) (c : ℝ) :
    Monotone fun lam : ℝ≥0 =>
      (StatLean.HypothesisTesting.noncentralChiSquared q lam).real (Ioi c) := by
  intro l₁ l₂ hl
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    (StatLean.HypothesisTesting.noncentralChiSquared_tail_mono q c hl)

end Hansen_METRICS.Ch09
