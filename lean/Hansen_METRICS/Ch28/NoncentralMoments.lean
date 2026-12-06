import Hansen_METRICS.Ch28.ShrinkageRisk
import Hansen_PSE.Ch05.MultivariateNormal
import StatLean.PointEstimation.ForMathlib.MGFUniqueness
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # ECON Chapter 28: Noncentral Chi-Square Moments -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open Hansen_PSE.Ch15 StatLean.HypothesisTesting
open scoped ENNReal NNReal Topology Matrix InnerProductSpace MatrixOrder

noncomputable section

namespace Hansen_METRICS.Ch28

private lemma ncDensity_measurable (K : ℕ) (lam : ℝ) :
    Measurable (ncChiSqDensity K lam) := by
  unfold ncChiSqDensity
  exact Measurable.tsum fun i => measurable_const.mul (measurable_gammaPDFReal _ _)

private lemma ncDensity_nonneg (K : ℕ) (hK : 1 ≤ K) (lam : ℝ) (hlam : 0 ≤ lam) (x : ℝ) :
    0 ≤ ncChiSqDensity K lam x := by
  unfold ncChiSqDensity
  apply tsum_nonneg
  intro j
  have hShape : 0 < ((K : ℝ) + 2 * (j : ℝ)) / 2 := by
    have hk : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
    positivity
  exact mul_nonneg (poissonWeight_nonneg hlam j)
    (gammaPDFReal_nonneg hShape (by norm_num : (0 : ℝ) < 1 / 2) x)

private lemma ncDensity_of_neg (K : ℕ) (lam x : ℝ) (hx : x < 0) :
    ncChiSqDensity K lam x = 0 := by
  simp [ncChiSqDensity, gammaPDFReal, hx.not_ge]

private lemma chiSquared_withDensity (K : ℕ) (hK : 1 ≤ K) (lam : ℝ≥0) :
    noncentralChiSquared K lam =
      volume.withDensity (fun x => ENNReal.ofReal (ncChiSqDensity K lam x)) := by
  simpa only [Real.toNNReal_coe] using
    noncentralChiSquared_eq_withDensity_ncChiSqDensity hK lam.coe_nonneg

private lemma integrable_ncDensity_mul (K : ℕ) (hK : 1 ≤ K) (lam : ℝ≥0)
    {h : ℝ → ℝ} (hInt : Integrable h (noncentralChiSquared K lam)) :
    Integrable (fun x => ncChiSqDensity K lam x * h x) volume := by
  rw [chiSquared_withDensity K hK lam] at hInt
  have hF := (integrable_withDensity_iff_integrable_smul'
    (ncDensity_measurable K lam).ennreal_ofReal (Eventually.of_forall fun _ =>
      ENNReal.ofReal_lt_top)).1 hInt
  refine hF.congr (Eventually.of_forall fun x => ?_)
  simp [ENNReal.toReal_ofReal (ncDensity_nonneg K hK lam lam.coe_nonneg x), smul_eq_mul]

private lemma integral_ncDensity_mul (K : ℕ) (hK : 1 ≤ K) (lam : ℝ≥0) (h : ℝ → ℝ) :
    (∫ x, h x ∂noncentralChiSquared K lam) = ∫ x, ncChiSqDensity K lam x * h x := by
  rw [chiSquared_withDensity K hK lam,
    integral_withDensity_eq_integral_toReal_smul (ncDensity_measurable K lam).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    simp [ENNReal.toReal_ofReal (ncDensity_nonneg K hK lam lam.coe_nonneg x), smul_eq_mul]

private lemma radial_chiSquared_moment (K : ℕ) (hK : 1 ≤ K) (lam : ℝ≥0)
    (h : ℝ → ℝ) (h₂ : Integrable h (noncentralChiSquared (K + 2) lam))
    (h₄ : Integrable h (noncentralChiSquared (K + 4) lam)) :
    (∫ x, x * h x ∂noncentralChiSquared K lam) =
      (K : ℝ) * (∫ x, h x ∂noncentralChiSquared (K + 2) lam) +
        (lam : ℝ) * (∫ x, h x ∂noncentralChiSquared (K + 4) lam) := by
  have hK₂ : 1 ≤ K + 2 := by omega
  have hK₄ : 1 ≤ K + 4 := by omega
  simp only [integral_ncDensity_mul K hK, integral_ncDensity_mul (K + 2) hK₂,
    integral_ncDensity_mul (K + 4) hK₄]
  have hL := (integrable_ncDensity_mul (K + 2) hK₂ lam h₂).const_mul (K : ℝ)
  have hR := (integrable_ncDensity_mul (K + 4) hK₄ lam h₄).const_mul (lam : ℝ)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add hL hR]
  apply integral_congr_ae
  have hZero : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hZero] with x hx
  rcases lt_or_gt_of_ne hx with hn | hp
  · simp [ncDensity_of_neg _ _ _ hn]
  · have hEq := theorem_28_16 hK lam.coe_nonneg hp
    calc
      _ = (x * ncChiSqDensity K lam x) * h x := by ring
      _ = _ := by rw [hEq]; ring

private def identityGaussianDensity {K : ℕ} (θ : EuclideanSpace ℝ (Fin K))
    (x : EuclideanSpace ℝ (Fin K)) : ℝ :=
  (2 * Real.pi) ^ (-(K : ℝ) / 2) * Real.exp (-‖x - θ‖ ^ 2 / 2)

private lemma identityGaussianDensity_nonneg {K : ℕ} (θ x : EuclideanSpace ℝ (Fin K)) :
    0 ≤ identityGaussianDensity θ x := by unfold identityGaussianDensity; positivity

private lemma identityGaussian_withDensity {K : ℕ} (θ : EuclideanSpace ℝ (Fin K)) :
    multivariateGaussian θ 1 =
      volume.withDensity (fun x => ENNReal.ofReal (identityGaussianDensity θ x)) := by
  have hMeas : Measurable (identityGaussianDensity θ) := by
    unfold identityGaussianDensity
    fun_prop
  simp only [multivariateGaussian, CFC.sqrt_one, map_one, one_apply_eq_self]
  rw [Hansen_PSE.Ch05.stdGaussian_eq_withDensity_euclidean K]
  ext s hs
  rw [Measure.map_apply (measurable_const_add θ) hs,
    withDensity_apply _ ((measurable_const_add θ) hs), withDensity_apply _ hs]
  conv_rhs => rw [← map_add_left_eq_self volume θ]
  rw [← lintegral_indicator hs,
    lintegral_map ((hMeas.ennreal_ofReal).indicator hs) (measurable_const_add θ),
    ← lintegral_indicator ((measurable_const_add θ) hs)]
  apply lintegral_congr
  intro x
  by_cases hx : θ + x ∈ s
  · have hx' : x ∈ (fun y => θ + y) ⁻¹' s := hx
    simp [hx, hx', identityGaussianDensity]
  · have hx' : x ∉ (fun y => θ + y) ⁻¹' s := hx
    simp [hx, hx']

private lemma integral_identityGaussian {K : ℕ} (θ : EuclideanSpace ℝ (Fin K))
    (f : EuclideanSpace ℝ (Fin K) → ℝ) :
    (∫ x, f x ∂multivariateGaussian θ 1) = ∫ x, identityGaussianDensity θ x * f x := by
  have hMeas : Measurable (identityGaussianDensity θ) := by
    unfold identityGaussianDensity
    fun_prop
  rw [identityGaussian_withDensity θ, integral_withDensity_eq_integral_toReal_smul
    hMeas.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    simp [ENNReal.toReal_ofReal (identityGaussianDensity_nonneg θ x), smul_eq_mul]

private lemma gaussian_quadratic_tilt {K : ℕ} (θ : EuclideanSpace ℝ (Fin K))
    {t : ℝ} (ht : t < 0) (f : EuclideanSpace ℝ (Fin K) → ℝ) :
    let a := Real.sqrt (1 - 2 * t)
    (∫ x, f x * Real.exp (t * ‖x‖ ^ 2) ∂multivariateGaussian θ 1) =
      (Real.exp (t * ‖θ‖ ^ 2 / (1 - 2 * t)) / a ^ K) *
        ∫ x, f (a⁻¹ • x) ∂multivariateGaussian (a⁻¹ • θ) 1 := by
  intro a
  let c := Real.exp (t * ‖θ‖ ^ 2 / (1 - 2 * t))
  have ht' : 0 < 1 - 2 * t := by linarith
  have ha : 0 < a := Real.sqrt_pos.mpr ht'
  have haSq : a ^ 2 = 1 - 2 * t := Real.sq_sqrt ht'.le
  have hPoint (x : EuclideanSpace ℝ (Fin K)) :
      identityGaussianDensity θ x * (f x * Real.exp (t * ‖x‖ ^ 2)) =
        c * (identityGaussianDensity (a⁻¹ • θ) (a • x) * f (a⁻¹ • (a • x))) := by
    rw [inv_smul_smul₀ ha.ne']
    have hNorm : ‖a • x - a⁻¹ • θ‖ ^ 2 =
        a ^ 2 * ‖x‖ ^ 2 - 2 * ⟪x, θ⟫_ℝ + (a ^ 2)⁻¹ * ‖θ‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos ha, abs_of_pos (inv_pos.mpr ha), mul_pow, mul_pow, inv_pow,
        real_inner_smul_left, real_inner_smul_right]
      field_simp [ha.ne']
    have hExp :
        -‖x - θ‖ ^ 2 / 2 + t * ‖x‖ ^ 2 =
          t * ‖θ‖ ^ 2 / (1 - 2 * t) - ‖a • x - a⁻¹ • θ‖ ^ 2 / 2 := by
      rw [norm_sub_sq_real, hNorm, haSq]
      field_simp [ht'.ne']
      ring
    unfold identityGaussianDensity c
    have hId := congrArg Real.exp (show
      -‖x - θ‖ ^ 2 / 2 + t * ‖x‖ ^ 2 =
        t * ‖θ‖ ^ 2 / (1 - 2 * t) + (-‖a • x - a⁻¹ • θ‖ ^ 2 / 2) by linarith only [hExp])
    simp only [Real.exp_add] at hId
    calc
      _ = (2 * Real.pi) ^ (-(K : ℝ) / 2) * f x *
          (Real.exp (-‖x - θ‖ ^ 2 / 2) * Real.exp (t * ‖x‖ ^ 2)) := by ring
      _ = _ := by rw [hId]; ring
  rw [integral_identityGaussian θ, integral_identityGaussian (a⁻¹ • θ)]
  simp_rw [hPoint, integral_const_mul]
  rw [Measure.integral_comp_smul_of_nonneg volume
    (fun x => identityGaussianDensity (a⁻¹ • θ) x * f (a⁻¹ • x)) a (hR := ha.le),
    finrank_euclideanSpace_fin, smul_eq_mul]
  unfold c
  ring

section WeightedPushforward

open StatLean.PointEstimation

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private def weightedPush (μ : Measure Ω) (S w : Ω → ℝ) : Measure ℝ :=
  (μ.withDensity (fun ω => ENNReal.ofReal (w ω))).map S

private lemma finite_weightedPush {S w : Ω → ℝ} (hw : Integrable w μ) :
    IsFiniteMeasure (weightedPush μ S w) := by
  have hFinite : IsFiniteMeasure (μ.withDensity (fun ω => ENNReal.ofReal (w ω))) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    apply lt_of_le_of_lt (lintegral_mono ?_) hw.hasFiniteIntegral
    intro ω
    change ENNReal.ofReal (w ω) ≤ ‖w ω‖ₑ
    rw [← ofReal_norm, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)⟩
  unfold weightedPush
  infer_instance

private lemma weightedPush_sub_integrals {S w : Ω → ℝ} (hS : Measurable S) (hw : Measurable w)
    {f : ℝ → ℝ} (hf : Measurable f)
    (hint : Integrable (fun ω => w ω * f (S ω)) μ) :
    Integrable f (weightedPush μ S w) ∧ Integrable f (weightedPush μ S (-w)) ∧
    (∫ x, f x ∂weightedPush μ S w) - (∫ x, f x ∂weightedPush μ S (-w)) =
      ∫ ω, w ω * f (S ω) ∂μ := by
  let D := fun ω => ENNReal.ofReal (w ω)
  let N := fun ω => ENNReal.ofReal (-w ω)
  let F := fun ω => f (S ω)
  have hDm : Measurable D := hw.ennreal_ofReal
  have hNm : Measurable N := hw.neg.ennreal_ofReal
  have hDt : ∀ᵐ ω ∂μ, D ω < ∞ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hNt : ∀ᵐ ω ∂μ, N ω < ∞ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hDP : Integrable (fun ω => (D ω).toReal • F ω) μ := by
    apply hint.abs.mono' ((hDm.ennreal_toReal.smul (hf.comp hS)).aestronglyMeasurable)
    refine Eventually.of_forall fun ω => ?_
    change ‖(D ω).toReal • F ω‖ ≤ |w ω * f (S ω)|
    unfold D F
    by_cases h : 0 ≤ w ω
    · rw [ENNReal.toReal_ofReal h, smul_eq_mul, Real.norm_eq_abs]
    · rw [ENNReal.ofReal_eq_zero.mpr (le_of_not_ge h), ENNReal.toReal_zero, zero_smul, norm_zero]
      exact abs_nonneg _
  have hNP : Integrable (fun ω => (N ω).toReal • F ω) μ := by
    apply hint.abs.mono' ((hNm.ennreal_toReal.smul (hf.comp hS)).aestronglyMeasurable)
    refine Eventually.of_forall fun ω => ?_
    change ‖(N ω).toReal • F ω‖ ≤ |w ω * f (S ω)|
    unfold N F
    by_cases h : 0 ≤ -w ω
    · rw [ENNReal.toReal_ofReal h, smul_eq_mul, neg_mul, norm_neg, Real.norm_eq_abs]
    · rw [ENNReal.ofReal_eq_zero.mpr (le_of_not_ge h), ENNReal.toReal_zero, zero_smul, norm_zero]
      exact abs_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · apply (integrable_map_measure hf.aestronglyMeasurable hS.aemeasurable).mpr
    exact (integrable_withDensity_iff_integrable_smul' hDm hDt).mpr hDP
  · apply (integrable_map_measure hf.aestronglyMeasurable hS.aemeasurable).mpr
    exact (integrable_withDensity_iff_integrable_smul' hNm hNt).mpr hNP
  · unfold weightedPush
    change (∫ x, f x ∂(μ.withDensity D).map S) - (∫ x, f x ∂(μ.withDensity N).map S) = _
    rw [integral_map hS.aemeasurable hf.aestronglyMeasurable,
      integral_map hS.aemeasurable hf.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hDm hDt,
      integral_withDensity_eq_integral_toReal_smul hNm hNt, ← integral_sub hDP hNP]
    apply integral_congr_ae
    refine Eventually.of_forall fun ω => ?_
    change (D ω).toReal * F ω - (N ω).toReal * F ω = w ω * F ω
    unfold D N
    rw [← sub_mul]
    congr 1
    rcases le_total 0 (w ω) with hwPos | hwNeg
    · rw [ENNReal.toReal_ofReal hwPos, ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr hwPos),
        ENNReal.toReal_zero, sub_zero]
    · rw [ENNReal.ofReal_eq_zero.mpr hwNeg, ENNReal.toReal_zero,
        ENNReal.toReal_ofReal (neg_nonneg.mpr hwNeg), zero_sub, neg_neg]

private lemma weighted_laplace_identifies_moments
    {S w : Ω → ℝ} (hS : Measurable S) (hw : Measurable w) (hwI : Integrable w μ)
    {ν : Measure ℝ} [IsFiniteMeasure ν] (a : ℝ)
    (hLInt : ∀ t < 0, Integrable (fun ω => w ω * Real.exp (t * S ω)) μ)
    (hRInt : ∀ t < 0, Integrable (fun x => Real.exp (t * x)) ν)
    (hEq : ∀ t < 0, (∫ ω, w ω * Real.exp (t * S ω) ∂μ) =
      a * ∫ x, Real.exp (t * x) ∂ν)
    {f : ℝ → ℝ} (hf : Measurable f)
    (hfL : Integrable (fun ω => w ω * f (S ω)) μ) (hfR : Integrable f ν) :
    (∫ ω, w ω * f (S ω) ∂μ) = a * ∫ x, f x ∂ν := by
  let p := weightedPush μ S w
  let n := weightedPush μ S (-w)
  let p' := weightedPush ν id (fun _ => a)
  let n' := weightedPush ν id (fun _ => -a)
  let _ : IsFiniteMeasure p := finite_weightedPush hwI
  let _ : IsFiniteMeasure n := finite_weightedPush hwI.neg
  let _ : IsFiniteMeasure p' := finite_weightedPush (integrable_const a)
  let _ : IsFiniteMeasure n' := finite_weightedPush (integrable_const (-a))
  have hL {g : ℝ → ℝ} (hg : Measurable g)
      (hi : Integrable (fun ω => w ω * g (S ω)) μ) :
      Integrable g p ∧ Integrable g n ∧
      (∫ x, g x ∂p) - (∫ x, g x ∂n) = ∫ ω, w ω * g (S ω) ∂μ :=
    weightedPush_sub_integrals hS hw hg hi
  have hR {g : ℝ → ℝ} (hg : Measurable g) (hi : Integrable g ν) :
      Integrable g p' ∧ Integrable g n' ∧
      (∫ x, g x ∂p') - (∫ x, g x ∂n') = a * ∫ x, g x ∂ν := by
    have h := weightedPush_sub_integrals measurable_id
      (measurable_const (a := a)) hg (hi.const_mul a)
    have hFinal := h.2.2.trans (integral_const_mul a g)
    exact ⟨h.1, h.2.1, hFinal⟩
  have hMeasure : p + n' = n + p' := by
    have hSet : (interior (Iio (0 : ℝ))).Nonempty := by simp
    apply ext_of_integral_exp_eqOn hSet
    · intro t ht
      have hg : Measurable (fun x => Real.exp (t * x)) := by fun_prop
      exact (hL hg (hLInt t ht)).1.add_measure (hR hg (hRInt t ht)).2.1
    · intro t ht
      have hg : Measurable (fun x => Real.exp (t * x)) := by fun_prop
      exact (hL hg (hLInt t ht)).2.1.add_measure (hR hg (hRInt t ht)).1
    · intro t ht
      have hg : Measurable (fun x => Real.exp (t * x)) := by fun_prop
      obtain ⟨hP, hN, hPN⟩ := hL hg (hLInt t ht)
      obtain ⟨hP', hN', hPN'⟩ := hR hg (hRInt t ht)
      rw [integral_add_measure hP hN', integral_add_measure hN hP']
      linarith only [hPN, hPN', hEq t ht]
  obtain ⟨hP, hN, hPN⟩ := hL hf hfL
  obtain ⟨hP', hN', hPN'⟩ := hR hf hfR
  have h := congrArg (fun m : Measure ℝ => ∫ x, f x ∂m) hMeasure
  change (∫ x, f x ∂(p + n')) = ∫ x, f x ∂(n + p') at h
  rw [integral_add_measure hP hN', integral_add_measure hN hP'] at h
  linarith only [h, hPN, hPN']

end WeightedPushforward

private def gaussianCoordinate {K : ℕ} (i : Fin K) : EuclideanSpace ℝ (Fin K) →L[ℝ] ℝ :=
  innerSL ℝ (EuclideanSpace.basisFun (Fin K) ℝ i)

@[simp] private lemma gaussianCoordinate_apply {K : ℕ} (i : Fin K)
    (x : EuclideanSpace ℝ (Fin K)) : gaussianCoordinate i x = x i := by
  simp [gaussianCoordinate, PiLp.inner_apply]

private lemma gaussian_coordinate_laplace {K : ℕ} (θ : EuclideanSpace ℝ (Fin K)) (i : Fin K)
    {t : ℝ} (ht : t < 0) :
    (∫ x, x i * Real.exp (t * ‖x‖ ^ 2) ∂multivariateGaussian θ 1) =
      θ i * ∫ x, Real.exp (t * x) ∂noncentralChiSquared (K + 2) (‖θ‖ ^ 2).toNNReal := by
  let a := Real.sqrt (1 - 2 * t)
  let θ₂ : EuclideanSpace ℝ (Fin (K + 2)) := WithLp.toLp 2 (Fin.append θ.ofLp (0 : Fin 2 → ℝ))
  have ha : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hExt : ‖θ₂‖ ^ 2 = ‖θ‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add]
    simp [θ₂, Fin.append_left, Fin.append_right]
  have hNorm : ‖θ₂‖ = Real.sqrt (((‖θ‖ ^ 2).toNNReal : ℝ≥0) : ℝ) := by
    rw [Real.coe_toNNReal _ (sq_nonneg _), ← hExt, Real.sqrt_sq (norm_nonneg _)]
  have hLaw := map_normSq_multivariateGaussian_of_norm_eq (K + 2) (‖θ‖ ^ 2).toNNReal hNorm
  have hLaplace : (∫ x, Real.exp (t * x) ∂noncentralChiSquared (K + 2) (‖θ‖ ^ 2).toNNReal) =
      Real.exp (t * ‖θ‖ ^ 2 / (1 - 2 * t)) / a ^ (K + 2) := by
    rw [← hLaw, integral_map (f := fun x => Real.exp (t * x)) (by fun_prop) (by fun_prop)]
    have h := gaussian_quadratic_tilt θ₂ ht (fun _ => 1)
    simpa [hExt, a, probReal_univ] using h
  have hMoment : (∫ x, (a⁻¹ • x : EuclideanSpace ℝ (Fin K)) i
      ∂multivariateGaussian (a⁻¹ • θ) 1) = a⁻¹ * (a⁻¹ * θ i) := by
    change (∫ x, a⁻¹ * x i ∂multivariateGaussian (a⁻¹ • θ) 1) = _
    rw [integral_const_mul]
    congr 1
    have h := (gaussianCoordinate i).integral_comp_id_comm
      (μ := multivariateGaussian (a⁻¹ • θ) 1) IsGaussian.integrable_id
    simpa using h
  rw [hLaplace, gaussian_quadratic_tilt θ ht (fun x => x i)]
  change Real.exp (t * ‖θ‖ ^ 2 / (1 - 2 * t)) / a ^ K *
    (∫ x, (a⁻¹ • x : EuclideanSpace ℝ (Fin K)) i ∂multivariateGaussian (a⁻¹ • θ) 1) = _
  rw [hMoment, pow_add]
  field_simp [ha.ne']

private lemma integrable_exp_of_nonnegative {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {S : Ω → ℝ} (hS : Measurable S) (hNonneg : ∀ᵐ x ∂μ, 0 ≤ S x)
    {t : ℝ} (ht : t < 0) : Integrable (fun x => Real.exp (t * S x)) μ := by
  apply (integrable_const (1 : ℝ)).mono'
    (Real.measurable_exp.comp (measurable_const.mul hS)).aestronglyMeasurable
  filter_upwards [hNonneg] with x hx
  change ‖Real.exp (t * S x)‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_zero]
  exact Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg ht.le hx)

/-- ECON Theorem 28.17.
For a normal mean with identity covariance, both the vector radial moment and
the squared-radius radial moment reduce to noncentral chi-square expectations
with shifted degrees of freedom. -/
theorem theorem_28_17 {K : ℕ} (hK : 1 ≤ K) (θ : EuclideanSpace ℝ (Fin K))
    {h : ℝ → ℝ} (hh : Measurable h)
    (hVec : Integrable (fun x : EuclideanSpace ℝ (Fin K) => h (‖x‖ ^ 2) • x)
      (multivariateGaussian θ 1))
    (h₂ : Integrable h (noncentralChiSquared (K + 2) (‖θ‖ ^ 2).toNNReal))
    (h₄ : Integrable h (noncentralChiSquared (K + 4) (‖θ‖ ^ 2).toNNReal)) :
    let N := multivariateGaussian θ 1
    let Q₂ := noncentralChiSquared (K + 2) (‖θ‖ ^ 2).toNNReal
    let Q₄ := noncentralChiSquared (K + 4) (‖θ‖ ^ 2).toNNReal
    (∫ x, h (‖x‖ ^ 2) • x ∂N) = (∫ x, h x ∂Q₂) • θ ∧
    (∫ x, ‖x‖ ^ 2 * h (‖x‖ ^ 2) ∂N) =
      (K : ℝ) * (∫ x, h x ∂Q₂) + ‖θ‖ ^ 2 * (∫ x, h x ∂Q₄) := by
  intro N Q₂ Q₄
  let S := fun x : EuclideanSpace ℝ (Fin K) => ‖x‖ ^ 2
  have hS : Measurable S := by unfold S; fun_prop
  let lam := (‖θ‖ ^ 2).toNNReal
  have hMap : N.map S = noncentralChiSquared K lam :=
    map_normSq_multivariateGaussian_of_norm_eq K lam (by
      rw [show (lam : ℝ) = ‖θ‖ ^ 2 from Real.coe_toNNReal _ (sq_nonneg _),
        Real.sqrt_sq (norm_nonneg _)])
  constructor
  · ext i
    let C := gaussianCoordinate i
    have hC : Measurable (fun x : EuclideanSpace ℝ (Fin K) => x i) :=
      (PiLp.continuous_apply 2 _ i).measurable
    have hInt : Integrable (fun x : EuclideanSpace ℝ (Fin K) => x i) N :=
      (IsGaussian.memLp_two_id.eval_piLp i).integrable (by norm_num)
    have hW : Integrable (fun x : EuclideanSpace ℝ (Fin K) => x i * h (S x)) N := by
      have hi := C.integrable_comp hVec
      simpa only [Function.comp_apply, map_smul, smul_eq_mul, C, gaussianCoordinate_apply,
        mul_comm, S] using hi
    have hQL : ∀ t < 0, Integrable (fun x : ℝ => Real.exp (t * x)) Q₂ := by
      intro t ht
      apply integrable_exp_of_nonnegative measurable_id ?_ ht
      change ∀ᵐ x ∂(multivariateGaussian (noncentralMean (K + 2) lam) 1).map
        (fun z => ‖z‖ ^ 2), 0 ≤ x
      exact (ae_map_iff (by fun_prop : Measurable (fun z : EuclideanSpace ℝ (Fin (K + 2)) =>
        ‖z‖ ^ 2)).aemeasurable measurableSet_Ici).mpr (Eventually.of_forall fun _ => sq_nonneg _)
    have hGL (t : ℝ) (ht : t < 0) :
        Integrable (fun x : EuclideanSpace ℝ (Fin K) => x i * Real.exp (t * S x)) N := by
      apply hInt.abs.mono'
        (hC.mul (Real.measurable_exp.comp (measurable_const.mul hS))).aestronglyMeasurable
      refine Eventually.of_forall fun x => ?_
      change ‖x i * Real.exp (t * S x)‖ ≤ |x i|
      have hle : Real.exp (t * S x) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg ht.le (sq_nonneg _))
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (abs_nonneg _) hle
    have hId := weighted_laplace_identifies_moments hS hC hInt (θ i) hGL hQL
      (fun t ht => gaussian_coordinate_laplace θ i ht) hh hW h₂
    simp only [← gaussianCoordinate_apply i]
    have hComm := C.integral_comp_comm hVec
    rw [← hComm, map_smul, smul_eq_mul]
    simpa only [C, gaussianCoordinate_apply, map_smul, smul_eq_mul, mul_comm, S] using hId
  · rw [← integral_map (f := fun x : ℝ => x * h x) hS.aemeasurable
      (measurable_id.mul hh).aestronglyMeasurable, hMap]
    have h := radial_chiSquared_moment K hK lam h h₂ h₄
    rw [show (lam : ℝ) = ‖θ‖ ^ 2 from Real.coe_toNNReal _ (sq_nonneg _)] at h
    exact h

/-- ECON Theorem 28.17.
Identity (28.39) alone: it needs only the two shifted chi-square integrability
conditions, not the vector integrability used for (28.38). -/
theorem theorem_28_17_radial {K : ℕ} (hK : 1 ≤ K) (θ : EuclideanSpace ℝ (Fin K))
    {h : ℝ → ℝ} (hh : Measurable h)
    (h₂ : Integrable h (noncentralChiSquared (K + 2) (‖θ‖ ^ 2).toNNReal))
    (h₄ : Integrable h (noncentralChiSquared (K + 4) (‖θ‖ ^ 2).toNNReal)) :
    (∫ x, ‖x‖ ^ 2 * h (‖x‖ ^ 2) ∂multivariateGaussian θ 1) =
      (K : ℝ) * (∫ x, h x ∂noncentralChiSquared (K + 2) (‖θ‖ ^ 2).toNNReal) +
        ‖θ‖ ^ 2 * (∫ x, h x ∂noncentralChiSquared (K + 4) (‖θ‖ ^ 2).toNNReal) := by
  have hS : Measurable (fun x : EuclideanSpace ℝ (Fin K) => ‖x‖ ^ 2) := by fun_prop
  let lam := (‖θ‖ ^ 2).toNNReal
  have hlamR : (lam : ℝ) = ‖θ‖ ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
  have hMap : (multivariateGaussian θ 1).map (fun x => ‖x‖ ^ 2) = noncentralChiSquared K lam :=
    map_normSq_multivariateGaussian_of_norm_eq K lam (by
      rw [hlamR, Real.sqrt_sq (norm_nonneg _)])
  rw [← integral_map (f := fun x : ℝ => x * h x) hS.aemeasurable
    (measurable_id.mul hh).aestronglyMeasurable, hMap]
  have hR := radial_chiSquared_moment K hK lam h h₂ h₄
  rw [hlamR] at hR
  exact hR

/-- ECON Theorem 28.10.
The Gaussian preliminary-test estimator's squared-error risk has the exact
noncentral chi-square formula at the two shifted degrees of freedom. -/
theorem theorem_28_10 {K : ℕ} (hK : 1 ≤ K) (θ : EuclideanSpace ℝ (Fin K)) (c : ℝ) :
    let N := multivariateGaussian θ 1
    let lam := (‖θ‖ ^ 2).toNNReal
    let F := fun d => (noncentralChiSquared d lam).real (Iic c)
    let pms := fun (x : EuclideanSpace ℝ (Fin K)) => if c < ‖x‖ ^ 2 then x else 0
    (∫ x, ‖pms x - θ‖ ^ 2 ∂N) =
      (K : ℝ) + (2 * ‖θ‖ ^ 2 - (K : ℝ)) * F (K + 2) - ‖θ‖ ^ 2 * F (K + 4) := by
  intro N lam F pms
  let h := (Iic c).indicator (fun _ => (1 : ℝ))
  let A := {x : EuclideanSpace ℝ (Fin K) | ‖x‖ ^ 2 ≤ c}
  have hA : MeasurableSet A := measurableSet_le (by fun_prop) measurable_const
  have hh : Measurable h := measurable_const.indicator measurableSet_Iic
  have hEq (x : EuclideanSpace ℝ (Fin K)) : h (‖x‖ ^ 2) • x = A.indicator id x := by
    by_cases hx : ‖x‖ ^ 2 ≤ c
    · have hx' : x ∈ A := hx
      simp [h, hx, indicator_of_mem hx']
    · have hx' : x ∉ A := hx
      simp [h, hx, indicator_of_notMem hx']
  have hVec : Integrable (fun x : EuclideanSpace ℝ (Fin K) => h (‖x‖ ^ 2) • x) N := by
    simp_rw [hEq]
    exact IsGaussian.integrable_id.indicator hA
  have hInt (d : ℕ) : Integrable h (noncentralChiSquared d lam) :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  have hF (d : ℕ) : (∫ x, h x ∂noncentralChiSquared d lam) = F d := by
    unfold h F
    rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one]
  obtain ⟨hBock, hRadial⟩ := theorem_28_17 hK θ hh hVec (hInt (K + 2)) (hInt (K + 4))
  rw [hF] at hBock
  rw [hF, hF] at hRadial
  let C := innerSL ℝ θ
  have hCrossInt : Integrable (fun x : EuclideanSpace ℝ (Fin K) => C (h (‖x‖ ^ 2) • x)) N :=
    C.integrable_comp hVec
  have hCross : (∫ x, C (h (‖x‖ ^ 2) • x) ∂N) = F (K + 2) * ‖θ‖ ^ 2 := by
    rw [C.integral_comp_comm hVec, hBock, map_smul, smul_eq_mul]
    simp only [C, innerSL_apply_apply, real_inner_self_eq_norm_sq]
  have hRadInt : Integrable (fun x : EuclideanSpace ℝ (Fin K) => ‖x‖ ^ 2 * h (‖x‖ ^ 2)) N := by
    apply (IsGaussian.memLp_two_id.integrable_norm_pow' (p := 2)).mono'
      ((continuous_norm.pow 2).measurable.mul (hh.comp (continuous_norm.pow 2).measurable)).aestronglyMeasurable
    refine Eventually.of_forall fun x => ?_
    by_cases hX : ‖x‖ ^ 2 ≤ c
    · simp [h, hX]
    · simp [h, hX]
  have hLS (x : EuclideanSpace ℝ (Fin K)) : wloss 1 θ x = ‖x - θ‖ ^ 2 := by
    simp [wloss, quadForm]
  have hInit : Assumption15_1 N θ 1 id :=
    Assumption15_1.of_hasLaw_multivariateGaussian Matrix.PosDef.one
      ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have hBaseInt : Integrable (fun x => ‖x - θ‖ ^ 2) N := by
    simp_rw [← hLS]
    exact (result_15_2_weighted_bias_variance Matrix.PosDef.one θ hInit.memLp).1
  have hBase : (∫ x, ‖x - θ‖ ^ 2 ∂N) = (K : ℝ) := by
    simpa only [mse, id_eq, hLS] using theorem_15_1 hInit
  have hPoint (x : EuclideanSpace ℝ (Fin K)) :
      ‖pms x - θ‖ ^ 2 = ‖x - θ‖ ^ 2 - ‖x‖ ^ 2 * h (‖x‖ ^ 2) +
        2 * C (h (‖x‖ ^ 2) • x) := by
    by_cases hx : ‖x‖ ^ 2 ≤ c
    · simp only [pms, ite_eq_right (not_lt.mpr hx), h, mem_Iic.mpr hx, indicator_of_mem, one_smul,
        zero_sub, norm_neg, mul_one, C, innerSL_apply_apply, norm_sub_sq_real]
      rw [real_inner_comm θ x]
      ring
    · simp [pms, lt_of_not_ge hx, h, hx]
  have hAdd := integral_add (hBaseInt.sub hRadInt) (hCrossInt.const_mul 2)
  simp only [Pi.sub_apply] at hAdd
  simp_rw [hPoint]
  rw [hAdd, integral_sub hBaseInt hRadInt, integral_const_mul, hBase, hRadial, hCross]
  ring

end Hansen_METRICS.Ch28
