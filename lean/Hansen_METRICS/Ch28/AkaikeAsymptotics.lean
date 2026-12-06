import Hansen_METRICS.Ch28.Schwarz
import Hansen_PSE.Ch15.DefsAndFixedWeight
import Hansen_PSE.Common.StochasticOrder
import Hansen_PSE.Common.TendstoInMeasure
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Probability.Independence.Integration

/-! # ECON Chapter 28: Asymptotic Akaike Risk -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open Hansen_PSE.Ch15 Hansen_PSE.Common
open scoped ENNReal Topology Matrix MatrixOrder InnerProductSpace ProbabilityTheory

noncomputable section

namespace Hansen_METRICS.Ch28

private def clippedTest {E : Type*} [TopologicalSpace E] (f : C(E, ℝ)) (A : ℝ)
    (hA : 0 ≤ A) : BoundedContinuousFunction E ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => min A (max (-A) (f x)), continuous_const.min (continuous_const.max f.continuous)⟩
    (2 * A) (fun x y => by
      simp only [ContinuousMap.coe_mk, Real.dist_eq, abs_le]
      have hx₁ : min A (max (-A) (f x)) ≤ A := min_le_left _ _
      have hy₁ : min A (max (-A) (f y)) ≤ A := min_le_left _ _
      have hx₂ : -A ≤ min A (max (-A) (f x)) := le_min (by linarith) (le_max_left _ _)
      have hy₂ : -A ≤ min A (max (-A) (f y)) := le_min (by linarith) (le_max_left _ _)
      exact ⟨by linarith, by linarith⟩)

private lemma clipping_error_cubic {E : Type*} [NormedAddCommGroup E]
    (f : C(E, ℝ)) (hF : ∀ x, |f x| ≤ 1 + ‖x‖ ^ 2)
    {M : ℝ} (hM : 1 ≤ M) (x : E) :
    ‖f x - clippedTest f (1 + M ^ 2) (by positivity) x‖ ≤ (2 / M) * ‖x‖ ^ 3 := by
  have hMPos : 0 < M := zero_lt_one.trans_le hM
  let A := 1 + M ^ 2
  change |f x - min A (max (-A) (f x))| ≤ _
  have hClamp : |f x - min A (max (-A) (f x))| ≤ |f x| := by
    classical
    have hA : 0 ≤ A := by positivity
    by_cases h₁ : f x < -A
    · rw [max_eq_left h₁.le, min_eq_right (by linarith), abs_of_nonpos (sub_nonpos.mpr h₁.le),
        abs_of_nonpos (by linarith : f x ≤ 0)]
      linarith
    · rw [max_eq_right (le_of_not_gt h₁)]
      by_cases h₂ : f x ≤ A
      · simp [min_eq_right h₂, abs_nonneg]
      · have hp : A < f x := lt_of_not_ge h₂
        rw [min_eq_left hp.le, abs_of_nonneg (sub_nonneg.mpr hp.le),
          abs_of_nonneg (hA.trans hp.le)]
        linarith
  by_cases hx : ‖x‖ ≤ M
  · have habs : |f x| ≤ A :=
      (hF x).trans (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) hx 2))
    obtain ⟨hl, hu⟩ := abs_le.mp habs
    rw [max_eq_right hl, min_eq_right hu, sub_self, abs_zero]
    positivity
  · have hX : M < ‖x‖ := lt_of_not_ge hx
    have hX₂ : 1 ≤ ‖x‖ ^ 2 := by
      simpa using pow_le_pow_left₀ zero_le_one (hM.trans hX.le) 2
    apply hClamp.trans ((hF x).trans ?_)
    have hQ : M * ‖x‖ ^ 2 ≤ ‖x‖ ^ 3 := by
      calc
        _ ≤ ‖x‖ * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right (le_of_not_ge hx) (sq_nonneg _)
        _ = _ := by ring
    field_simp [hMPos.ne']
    nlinarith only [hQ, mul_le_mul_of_nonneg_right hX₂ hMPos.le]

private lemma weak_expectation_of_cubic_bound
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure E} [IsProbabilityMeasure ν] {U : ℕ → Ω → E}
    (hU : TendstoInDistribution U atTop id (fun _ : ℕ => μ) ν)
    (hCub : ∀ n, Integrable (fun ω => ‖U n ω‖ ^ 3) μ)
    (hCub0 : Integrable (fun x : E => ‖x‖ ^ 3) ν) {B : ℝ} (hB : 0 ≤ B)
    (hBound : ∀ n, (∫ ω, ‖U n ω‖ ^ 3 ∂μ) ≤ B)
    (hBound0 : (∫ x : E, ‖x‖ ^ 3 ∂ν) ≤ B)
    (f : C(E, ℝ)) (hF : ∀ x, |f x| ≤ 1 + ‖x‖ ^ 2)
    (hf : ∀ n, Integrable (fun ω => f (U n ω)) μ)
    (hf0 : Integrable (fun x : E => f x) ν) :
    Tendsto (fun n => ∫ ω, f (U n ω) ∂μ) atTop (𝓝 (∫ x, f x ∂ν)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let M := 1 + 6 * B / ε
  have hM : 1 ≤ M := by
    unfold M
    linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) hB) hε.le]
  have hMPos : 0 < M := zero_lt_one.trans_le hM
  have hSmall : (2 / M) * B < ε / 3 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hMPos]
    have hEq : (ε / 3) * M = ε / 3 + 2 * B := by
      unfold M
      field_simp [hε.ne']
      ring
    rw [hEq]
    linarith
  let g := clippedTest f (1 + M ^ 2) (by positivity)
  have hWeak := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    hU.forall_aemeasurable hU.aemeasurable_limit).mp hU g
  have hNear := (Metric.tendsto_nhds.mp hWeak) (ε / 3) (by linarith)
  have hTest (n : ℕ) : Integrable (fun ω => g (U n ω)) μ := by
    let _ : IsProbabilityMeasure (μ.map (U n)) :=
      isProbabilityMeasure_map_of_aemeasurable (hU.forall_aemeasurable n)
    exact (g.integrable (μ.map (U n))).comp_aemeasurable (hU.forall_aemeasurable n)
  have hDiff (n : ℕ) : |(∫ ω, f (U n ω) ∂μ) - ∫ ω, g (U n ω) ∂μ| < ε / 3 := by
    rw [← integral_sub (hf n) (hTest n), ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans_lt ?_
    refine (integral_mono ((hf n).sub (hTest n)).norm ((hCub n).const_mul (2 / M))
      (fun ω => clipping_error_cubic f hF hM (U n ω))).trans_lt ?_
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hBound n) (by positivity)).trans_lt hSmall
  have hDiff0 : |(∫ x, g x ∂ν) - ∫ x, f x ∂ν| < ε / 3 := by
    rw [abs_sub_comm, ← integral_sub hf0 (g.integrable ν), ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans_lt ?_
    refine (integral_mono (hf0.sub (g.integrable ν)).norm (hCub0.const_mul (2 / M))
      (fun x => clipping_error_cubic f hF hM x)).trans_lt ?_
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hBound0 (by positivity)).trans_lt hSmall
  filter_upwards [hNear] with n hn
  have hNear' : dist (∫ ω, g (U n ω) ∂μ) (∫ x, g x ∂ν) < ε / 3 := hn
  rw [Real.dist_eq] at hNear' ⊢
  let a := ∫ ω, f (U n ω) ∂μ
  let b := ∫ ω, g (U n ω) ∂μ
  let c := ∫ x, g x ∂ν
  let d := ∫ x, f x ∂ν
  change |a - d| < ε
  have hTri : |a - d| ≤ |a - b| + |b - c| + |c - d| := by
    rw [← Real.dist_eq, ← Real.dist_eq, ← Real.dist_eq, ← Real.dist_eq]
    exact (dist_triangle a c d).trans (add_le_add (dist_triangle a b c) le_rfl)
  linarith only [hTri, hDiff n, hNear', hDiff0]

section NormalApproximation

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {K : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin K)

private lemma expected_gaussian_separation_limit {U V : ℕ → Ω → E}
    (hLaw : TendstoInDistribution U atTop id (fun _ : ℕ => μ)
      (multivariateGaussian 0 1))
    (hSame : ∀ n, IdentDistrib (U n) (V n) μ μ)
    (hIndependent : ∀ n, U n ⟂ᵢ[μ] V n) (hLp : ∀ n, MemLp (U n) 3 μ)
    (B : ℝ) (hB : ∀ n, (∫ ω, ‖U n ω‖ ^ 3 ∂μ) ≤ B) :
    (∀ n, Integrable (fun ω => ‖V n ω - U n ω‖ ^ 2) μ) ∧
    Tendsto (fun n => ∫ ω, ‖V n ω - U n ω‖ ^ 2 ∂μ) atTop (𝓝 (2 * (K : ℝ))) := by
  let N := multivariateGaussian (0 : E) 1
  let a (n : ℕ) := ∫ ω, ‖U n ω‖ ^ 2 ∂μ
  let b (n : ℕ) := ∫ ω, U n ω ∂μ
  have hNorm (n : ℕ) : MemLp (U n) 2 μ := (hLp n).mono_exponent (by norm_num)
  have hNormV (n : ℕ) : MemLp (V n) 2 μ := (hSame n).memLp_snd (hNorm n)
  have hCub (n : ℕ) : Integrable (fun ω => ‖U n ω‖ ^ 3) μ := (hLp n).integrable_norm_pow'
  have hCub0 : Integrable (fun z : E => ‖z‖ ^ 3) N :=
    (IsGaussian.memLp_id N 3 (by norm_num)).integrable_norm_pow'
  let M := max B (∫ z : E, ‖z‖ ^ 3 ∂N)
  have hM : 0 ≤ M := (integral_nonneg fun _ => by positivity).trans (le_max_right _ _)
  have hBound (n : ℕ) : (∫ ω, ‖U n ω‖ ^ 3 ∂μ) ≤ M := (hB n).trans (le_max_left _ _)
  have hBound₀ : (∫ z : E, ‖z‖ ^ 3 ∂N) ≤ M := le_max_right _ _
  let sq : C(E, ℝ) := ⟨fun z => ‖z‖ ^ 2, continuous_norm.pow 2⟩
  have hSqInt (n : ℕ) : Integrable (fun ω => sq (U n ω)) μ :=
    (hNorm n).integrable_norm_pow'
  have hSqInt₀ : Integrable (fun z => sq z) N := IsGaussian.memLp_two_id.integrable_norm_pow'
  have hA := weak_expectation_of_cubic_bound hLaw hCub hCub0 hM hBound hBound₀ sq
    (fun z => by change |‖z‖ ^ 2| ≤ _; rw [abs_of_nonneg (sq_nonneg _)]; linarith) hSqInt hSqInt₀
  have hInitial : Assumption15_1 N (0 : E) 1 id :=
    Assumption15_1.of_hasLaw_multivariateGaussian Matrix.PosDef.one
      ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have hA₀ : (∫ z : E, sq z ∂N) = (K : ℝ) := by
    simpa [sq, mse, wloss, quadForm] using theorem_15_1 hInitial
  have hAt : Tendsto a atTop (𝓝 (K : ℝ)) := hA₀ ▸ hA
  have hBcoord (i : Fin K) : Tendsto (fun n => b n i) atTop (𝓝 0) := by
    let C := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin K => ℝ) i
    let f : C(E, ℝ) := ⟨C, C.continuous⟩
    have hf (x : E) : |f x| ≤ 1 + ‖x‖ ^ 2 := by
      have h := PiLp.norm_apply_le x i
      change |x i| ≤ _
      rw [Real.norm_eq_abs] at h
      refine h.trans ?_
      nlinarith [sq_nonneg (‖x‖ - 1 / 2)]
    have hInt (n : ℕ) : Integrable (fun ω => f (U n ω)) μ :=
      C.integrable_comp ((hNorm n).integrable (by norm_num))
    have hInt₀ : Integrable (fun z => f z) N := C.integrable_comp IsGaussian.integrable_id
    have ht := weak_expectation_of_cubic_bound hLaw hCub hCub0 hM hBound hBound₀ f hf hInt hInt₀
    have hMean (n : ℕ) : (∫ ω, f (U n ω) ∂μ) = b n i :=
      C.integral_comp_comm ((hNorm n).integrable (by norm_num))
    have hZero : (∫ z, f z ∂N) = 0 := by
      change (∫ z, C z ∂N) = 0
      rw [C.integral_comp_id_comm IsGaussian.integrable_id, integral_id_multivariateGaussian, map_zero]
    change Tendsto (fun n => ∫ ω, f (U n ω) ∂μ) atTop (𝓝 (∫ z, f z ∂N)) at ht
    simpa only [hMean, hZero] using ht
  have hBt : Tendsto (fun n => ‖b n‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [EuclideanSpace.real_norm_sq_eq]
    simpa using tendsto_finsetSum (Finset.univ : Finset (Fin K))
      (fun i _ => (hBcoord i).pow 2)
  refine ⟨fun n => ((hNormV n).sub (hNorm n)).integrable_norm_pow', ?_⟩
  have hT := (hAt.add hAt).sub (hBt.const_mul 2)
  have hLimit : (K : ℝ) + (K : ℝ) - 2 * (0 : ℝ) = 2 * (K : ℝ) := by ring
  rw [hLimit] at hT
  apply hT.congr'
  refine Eventually.of_forall fun n => ?_
  have hV : (∫ ω, ‖V n ω‖ ^ 2 ∂μ) = a n :=
    ((hSame n).comp (continuous_norm.pow 2).measurable).integral_eq.symm
  have hVB : (∫ ω, V n ω ∂μ) = b n := (hSame n).integral_eq.symm
  have hCross : (∫ ω, ⟪V n ω, U n ω⟫_ℝ ∂μ) = ‖b n‖ ^ 2 := by
    have h := (hIndependent n).symm.integral_bilin ((hNormV n).integrable (by norm_num))
      ((hNorm n).integrable (by norm_num)) (innerSL ℝ)
    change (∫ ω, ⟪V n ω, U n ω⟫_ℝ ∂μ) =
      ⟪(∫ ω, V n ω ∂μ), b n⟫_ℝ at h
    rw [h, hVB, real_inner_self_eq_norm_sq]
  have hCrossI : Integrable (fun ω => 2 * ⟪V n ω, U n ω⟫_ℝ) μ := by
    apply Integrable.const_mul
    exact ((hNormV n).norm.integrable_mul (hNorm n).norm).mono'
      ((hNormV n).aestronglyMeasurable.inner (hNorm n).aestronglyMeasurable)
      (Eventually.of_forall fun _ => abs_real_inner_le_norm _ _)
  have hVI : Integrable (fun ω => ‖V n ω‖ ^ 2) μ := (hNormV n).integrable_norm_pow'
  have hUI : Integrable (fun ω => ‖U n ω‖ ^ 2) μ := (hNorm n).integrable_norm_pow'
  have hSum := integral_add (hVI.sub hCrossI) hUI
  simp only [Pi.sub_apply] at hSum
  simp_rw [norm_sub_sq_real]
  rw [hSum, integral_sub hVI hCrossI, integral_const_mul, hV, hCross]
  change a n + a n - 2 * ‖b n‖ ^ 2 = a n - 2 * ‖b n‖ ^ 2 + a n
  ring

/-- ECON Theorem 28.4.
Under the Gaussian MLE limit, local Hessian control and uniform integrability
of the Taylor remainder, the expectation of AIC approaches the independent
replicate prediction deviance. The replicate deviance uses the equivalent
swapped-sample expectation in equation (28.33). -/
theorem theorem_28_4 {S : Type*} [MeasurableSpace S]
    (L : SchwarzLikelihood Ω S K) (θ₀ : E)
    (_hInterior : θ₀ ∈ interior L.parameter)
    (_hIID : iIndepFun L.observe μ)
    (_hIdent : ∀ i, IdentDistrib (L.observe i) (L.observe 0) μ μ)
    (H : Matrix (Fin K) (Fin K) ℝ) (_hH : H.PosDef)
    (testFit : ℕ → Ω → E)
    (hSame : ∀ n, IdentDistrib (L.scoreRoot n) (testFit n) μ μ)
    (hIndependent : ∀ n, L.scoreRoot n ⟂ᵢ[μ] testFit n)
    (D : ℕ → Ω → ℝ) (hD : TendstoInMeasure μ D atTop 0)
    (bad : ℕ → Set Ω) (hBad : Tendsto (fun n => μ (bad n)) atTop (𝓝 0)) :
    let scale := fun (n : ℕ) (θ : E) =>
      Real.sqrt n • (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt H) (θ - θ₀))
    let U := fun n ω => scale n (L.scoreRoot n ω)
    let V := fun n ω => scale n (testFit n ω)
    let Q := fun n ω => ‖V n ω - U n ω‖ ^ 2
    let train := fun n ω => L.logLikelihood n ω (L.scoreRoot n ω)
    let test := fun n ω => L.logLikelihood n ω (testFit n ω)
    let rem := fun n ω => test n ω - train n ω + Q n ω / 2
    TendstoInDistribution U atTop id (fun _ : ℕ => μ) (multivariateGaussian 0 1) →
    (∀ n, MemLp (U n) 3 μ) → (∃ B : ℝ, ∀ n, (∫ ω, ‖U n ω‖ ^ 3 ∂μ) ≤ B) →
    (∀ n, Integrable (train n) μ) → (∀ n, Integrable (test n) μ) →
    UnifIntegrable rem 1 μ →
    (∀ n ω, ω ∉ bad n →
      let f := fun t : ℝ => L.logLikelihood n ω
        (L.scoreRoot n ω + t • (testFit n ω - L.scoreRoot n ω))
      ∃ g h : ℝ → ℝ,
        (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (g t) t) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (h t) t) ∧ g 0 = 0 ∧
        ∀ t ∈ Icc (0 : ℝ) 1, |h t + Q n ω| ≤ |D n ω| * Q n ω) →
    Tendsto (fun n => (∫ ω, -2 * train n ω + 2 * (K : ℝ) ∂μ) -
      (-2 * ∫ ω, test n ω ∂μ)) atTop (𝓝 0) := by
  intro scale U V Q train test rem hLaw hLp hCub hTrain hTest hUI hTaylor
  obtain ⟨B, hB⟩ := hCub
  have hScale (n : ℕ) : Measurable (scale n) := by
    unfold scale
    fun_prop
  have hIdent_UV (n : ℕ) : IdentDistrib (U n) (V n) μ μ := (hSame n).comp (hScale n)
  have hIndependentUV (n : ℕ) : U n ⟂ᵢ[μ] V n :=
    (hIndependent n).comp (hScale n) (hScale n)
  obtain ⟨hQInt, hQLimit⟩ :=
    expected_gaussian_separation_limit hLaw hIdent_UV hIndependentUV hLp B hB
  have hPoint (n : ℕ) (ω : Ω) (hGood : ω ∉ bad n) :
      |rem n ω| ≤ |D n ω| * Q n ω / 2 := by
    obtain ⟨g, h, hF, hG, hZero, hBounds⟩ := hTaylor n ω hGood
    have hUp := quadratic_upper_of_derivatives hF hG hZero
      (b := -Q n ω + |D n ω| * Q n ω) (fun t ht => by linarith [(abs_le.mp (hBounds t ht)).2])
    have hLo := quadratic_lower_of_derivatives hF hG hZero
      (a := -Q n ω - |D n ω| * Q n ω) (fun t ht => by linarith [(abs_le.mp (hBounds t ht)).1])
    simp only [zero_smul, add_zero, one_smul, add_sub_cancel] at hUp hLo
    unfold rem train test
    exact abs_le.mpr ⟨by linarith only [hLo], by linarith only [hUp]⟩
  have hR : TendstoInMeasure μ rem atTop 0 := by
    rw [tendstoInMeasure_iff_norm] at hD ⊢
    intro ε hε
    apply ennreal_tendsto_zero_of_forall_limsup_le_ofReal
    intro η hη
    let c := max 1 ((2 * (K : ℝ) + 1) / η)
    have hc : 0 < c := zero_lt_one.trans_le (le_max_left _ _)
    let d := ε / c
    have hd : 0 < d := div_pos hε hc
    let E₁ (n : ℕ) := {ω | d ≤ ‖D n ω - 0‖}
    let E₂ (n : ℕ) := {ω | c ≤ Q n ω}
    have hFirst : Tendsto (fun n => μ (E₁ n)) atTop (𝓝 0) := hD d hd
    have hCover (n : ℕ) : {ω | ε ≤ ‖rem n ω - (0 : Ω → ℝ) ω‖} ⊆
        (bad n ∪ E₁ n) ∪ E₂ n := by
      intro ω hω
      by_contra hOut
      have hOutB : ω ∉ bad n := fun h => hOut (Or.inl (Or.inl h))
      have hOutD : |D n ω| ≤ d := by
        refine le_of_lt (lt_of_not_ge fun h => hOut (Or.inl (Or.inr ?_)))
        simpa only [E₁, mem_ofPred_eq, sub_zero, Real.norm_eq_abs] using h
      have hOutQ : Q n ω ≤ c := le_of_lt (lt_of_not_ge fun h => hOut (Or.inr h))
      have h := (hPoint n ω hOutB).trans
        (div_le_div_of_nonneg_right (mul_le_mul hOutD hOutQ (sq_nonneg _) hd.le) (by norm_num))
      have hdc : d * c = ε := div_mul_cancel₀ ε hc.ne'
      rw [hdc] at h
      simp only [mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs] at hω
      linarith
    have hTail : ∀ᶠ n in atTop, μ (E₂ n) ≤ ENNReal.ofReal η := by
      filter_upwards [hQLimit.eventually (gt_mem_nhds
        (show 2 * (K : ℝ) < 2 * (K : ℝ) + 1 by linarith))] with n hn
      let F := fun ω => ENNReal.ofReal (Q n ω)
      have hF : AEMeasurable F μ := (hQInt n).aemeasurable.ennreal_ofReal
      have hMLE := meas_ge_le_lintegral_div hF
        (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top
      have hsub : E₂ n ⊆ {ω | ENNReal.ofReal c ≤ F ω} :=
        fun _ h => ENNReal.ofReal_le_ofReal h
      refine (measure_mono hsub).trans (hMLE.trans ?_)
      change (∫⁻ ω, ENNReal.ofReal (Q n ω) ∂μ) / ENNReal.ofReal c ≤ _
      rw [← ofReal_integral_eq_lintegral_ofReal (hQInt n)
          (Eventually.of_forall fun _ => sq_nonneg _), ← ENNReal.ofReal_div_of_pos hc]
      apply ENNReal.ofReal_le_ofReal
      apply (div_le_iff₀ hc).mpr
      refine hn.le.trans ?_
      rw [mul_comm η]
      exact (div_le_iff₀ hη).mp (le_max_right 1 ((2 * (K : ℝ) + 1) / η))
    let cap := fun n => (μ (bad n) + μ (E₁ n)) + ENNReal.ofReal η
    have hCap : Tendsto cap atTop (𝓝 (ENNReal.ofReal η)) := by
      simpa [cap] using (hBad.add hFirst).add tendsto_const_nhds
    refine le_trans (b := limsup cap atTop) (limsup_le_limsup ?_) ?_
    · filter_upwards [hTail] with n hn
      exact (measure_mono (hCover n)).trans ((measure_union_le _ _).trans
        (add_le_add (measure_union_le _ _) hn))
    · rw [hCap.limsup_eq]
  have hRemInt (n : ℕ) : Integrable (rem n) μ := by
    change Integrable (test n - train n + fun ω => Q n ω / 2) μ
    exact ((hTest n).sub (hTrain n)).add ((hQInt n).div_const 2)
  have hVital : Tendsto (fun n => eLpNorm (rem n) 1 μ) atTop (𝓝 0) := by
    simpa using tendsto_Lp_finite_of_tendstoInMeasure le_rfl ENNReal.one_ne_top
      (fun n => (hRemInt n).aestronglyMeasurable) MemLp.zero hUI hR
  have hNormInt (n : ℕ) : (∫ ω, ‖rem n ω‖ ∂μ) = (eLpNorm (rem n) 1 μ).toReal := by
    rw [eLpNorm_one_eq_lintegral_enorm (hRemInt n).aestronglyMeasurable,
      ← integral_norm_eq_lintegral_enorm (hRemInt n).aestronglyMeasurable]
  have hRemMom : Tendsto (fun n => ∫ ω, rem n ω ∂μ) atTop (𝓝 0) := by
    have hh := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hVital
    simp only [ENNReal.toReal_zero, Function.comp_def, ← hNormInt] at hh
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hhε := hh.eventually (gt_mem_nhds hε)
    filter_upwards [hhε] with n hn
    rw [dist_zero_right]
    exact (norm_integral_le_integral_norm _).trans_lt hn
  have hLimit := ((hRemMom.const_mul 2).sub hQLimit).add
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => 2 * (K : ℝ)) atTop (𝓝 (2 * (K : ℝ))))
  rw [mul_zero, zero_sub, neg_add_cancel] at hLimit
  apply hLimit.congr'
  refine Eventually.of_forall fun n => ?_
  change 2 * (∫ ω, rem n ω ∂μ) - (∫ ω, Q n ω ∂μ) + 2 * (K : ℝ) =
    (∫ ω, -2 * train n ω + 2 * (K : ℝ) ∂μ) - (-2 * ∫ ω, test n ω ∂μ)
  have hEq : (∫ ω, rem n ω ∂μ) =
      (∫ ω, test n ω ∂μ) - (∫ ω, train n ω ∂μ) + (∫ ω, Q n ω ∂μ) / 2 := by
    unfold rem
    have hAdd := integral_add ((hTest n).sub (hTrain n)) ((hQInt n).div_const 2)
    simp only [Pi.sub_apply] at hAdd
    rw [hAdd, integral_sub (hTest n) (hTrain n)]
    simp only [div_eq_mul_inv, integral_mul_const, Q]
  rw [hEq, integral_add ((hTrain n).const_mul (-2)) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul]
  ring

end NormalApproximation

end Hansen_METRICS.Ch28
