import StatLean.AsymptoticStatistics.EmpiricalProcess.HalfLineBridgeTransport
import StatLean.AsymptoticStatistics.EmpiricalProcess.ChangingClassOuterCLT
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

noncomputable section

open MeasureTheory ProbabilityTheory Filter BoundedContinuousFunction
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped ENNReal NNReal Topology

namespace Hansen_PSE.Ch18

/-! ## Measurable Pullback Helpers for Outer Weak Convergence -/

private lemma covariance_congr_ae' {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X₁ X₂ Y₁ Y₂ : Ω → ℝ} (hX : X₁ =ᵐ[μ] X₂) (hY : Y₁ =ᵐ[μ] Y₂) :
    cov[X₁, Y₁; μ] = cov[X₂, Y₂; μ] := by
  unfold ProbabilityTheory.covariance
  rw [integral_congr_ae hX, integral_congr_ae hY]
  refine integral_congr_ae ?_
  filter_upwards [hX, hY] with ω hx hy
  rw [hx, hy]

private lemma outerExpectation_comp_le_map {Ω Ω₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    (μ : Measure Ω) {Φ : Ω → Ω₀} (hΦ : Measurable Φ) (g : Ω₀ → ℝ≥0∞) :
    outerExpectation μ (fun ω => g (Φ ω)) ≤ outerExpectation (μ.map Φ) g := by
  refine le_iInf fun U => ?_
  calc
    outerExpectation μ (fun ω => g (Φ ω))
        ≤ ∫⁻ ω, U.1 (Φ ω) ∂μ :=
          iInf_le (fun W : {W : Ω → ℝ≥0∞ // Measurable W ∧ (fun ω => g (Φ ω)) ≤ W} =>
            ∫⁻ ω, W.1 ω ∂μ) ⟨fun ω => U.1 (Φ ω), U.2.1.comp hΦ, fun ω => U.2.2 (Φ ω)⟩
    _ = ∫⁻ x, U.1 x ∂(μ.map Φ) := (lintegral_map U.2.1 hΦ).symm

private lemma outerReadout_neg_add_nonneg {Ω D : Type*} [MeasurableSpace Ω] [PseudoMetricSpace D]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : Ω → D) (f : D →ᵇ ℝ) :
    0 ≤ ((outerExpectation μ (fun ω => ENNReal.ofReal (f (Z ω) + ‖f‖))).toReal
          - ‖f‖ * (μ Set.univ).toReal) +
        ((outerExpectation μ (fun ω => ENNReal.ofReal ((-f) (Z ω) + ‖-f‖))).toReal
          - ‖-f‖ * (μ Set.univ).toReal) := by
  have h1_le : outerExpectation μ (fun ω => ENNReal.ofReal (f (Z ω) + ‖f‖)) ≤
      ENNReal.ofReal (2 * ‖f‖) := by
    calc
      outerExpectation μ (fun ω => ENNReal.ofReal (f (Z ω) + ‖f‖))
          ≤ outerExpectation μ (fun _ => ENNReal.ofReal (2 * ‖f‖)) := by
            refine outerExpectation_mono fun ω => ENNReal.ofReal_le_ofReal ?_
            linarith [(abs_le.mp (f.norm_coe_le_norm (Z ω))).2]
      _ = ENNReal.ofReal (2 * ‖f‖) := by rw [outerExpectation_const]; simp
  have h2_le : outerExpectation μ (fun ω => ENNReal.ofReal ((-f) (Z ω) + ‖-f‖)) ≤
      ENNReal.ofReal (2 * ‖f‖) := by
    calc
      outerExpectation μ (fun ω => ENNReal.ofReal ((-f) (Z ω) + ‖-f‖))
          ≤ outerExpectation μ (fun _ => ENNReal.ofReal (2 * ‖f‖)) := by
            refine outerExpectation_mono fun ω => ENNReal.ofReal_le_ofReal ?_
            rw [norm_neg, coe_neg, Pi.neg_apply]
            linarith [(abs_le.mp (f.norm_coe_le_norm (Z ω))).1]
      _ = ENNReal.ofReal (2 * ‖f‖) := by rw [outerExpectation_const]; simp
  have hsum : ENNReal.ofReal (2 * ‖f‖) ≤
      outerExpectation μ (fun ω => ENNReal.ofReal (f (Z ω) + ‖f‖)) +
      outerExpectation μ (fun ω => ENNReal.ofReal ((-f) (Z ω) + ‖-f‖)) := by
    calc
      ENNReal.ofReal (2 * ‖f‖)
          = outerExpectation μ (fun _ => ENNReal.ofReal (2 * ‖f‖)) := by
            rw [outerExpectation_const]; simp
      _ = outerExpectation μ (fun ω =>
            ENNReal.ofReal (f (Z ω) + ‖f‖) + ENNReal.ofReal ((-f) (Z ω) + ‖-f‖)) := by
            congr 1; funext ω
            have h1 : 0 ≤ f (Z ω) + ‖f‖ := by
              linarith [(abs_le.mp (f.norm_coe_le_norm (Z ω))).1]
            have h2 : 0 ≤ (-f) (Z ω) + ‖-f‖ := by
              rw [norm_neg, coe_neg, Pi.neg_apply]
              linarith [(abs_le.mp (f.norm_coe_le_norm (Z ω))).2]
            rw [← ENNReal.ofReal_add h1 h2, norm_neg, coe_neg, Pi.neg_apply]
            ring_nf
      _ ≤ _ := outerExpectation_add_le _ _
  have h1_top : outerExpectation μ (fun ω => ENNReal.ofReal (f (Z ω) + ‖f‖)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1_le
  have h2_top : outerExpectation μ (fun ω => ENNReal.ofReal ((-f) (Z ω) + ‖-f‖)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2_le
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1_top, h2_top⟩) hsum
  rw [ENNReal.toReal_add h1_top h2_top,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * ‖f‖)] at hreal
  have hmu : (μ Set.univ).toReal = 1 := by simp
  have hf1 : ‖f‖ * (μ Set.univ).toReal = ‖f‖ := by rw [hmu, mul_one]
  have hnf1 : ‖-f‖ * (μ Set.univ).toReal = ‖f‖ := by rw [norm_neg, hmu, mul_one]
  rw [hf1, hnf1]
  linarith

private lemma weakConvergesOuter_comp_measurable {Ω Ω₀ D : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω₀] [MeasurableSpace D] [PseudoMetricSpace D]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Φ : Ω → Ω₀} (hΦ : Measurable Φ)
    {Z : ℕ → Ω₀ → D} {ν : Measure D}
    (hZ : WeakConvergesOuter (fun _ => μ.map Φ) Z ν) :
    WeakConvergesOuter (fun _ => μ) (fun n ω => Z n (Φ ω)) ν := by
  have : IsProbabilityMeasure (μ.map Φ) :=
    (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).mpr inferInstance
  intro f
  let a : (D →ᵇ ℝ) → ℕ → ℝ := fun g n =>
    (outerExpectation μ (fun ω => ENNReal.ofReal (g (Z n (Φ ω)) + ‖g‖))).toReal
      - ‖g‖ * (μ Set.univ).toReal
  let b : (D →ᵇ ℝ) → ℕ → ℝ := fun g n =>
    (outerExpectation (μ.map Φ) (fun x => ENNReal.ofReal (g (Z n x) + ‖g‖))).toReal
      - ‖g‖ * ((μ.map Φ) Set.univ).toReal
  have hab : ∀ (g : D →ᵇ ℝ) (n : ℕ), a g n ≤ b g n := by
    intro g n
    have hb_le : outerExpectation (μ.map Φ) (fun x => ENNReal.ofReal (g (Z n x) + ‖g‖)) ≤
        ENNReal.ofReal (2 * ‖g‖) := by
      calc
        outerExpectation (μ.map Φ) (fun x => ENNReal.ofReal (g (Z n x) + ‖g‖))
            ≤ outerExpectation (μ.map Φ) (fun _ => ENNReal.ofReal (2 * ‖g‖)) := by
              refine outerExpectation_mono fun x => ENNReal.ofReal_le_ofReal ?_
              linarith [(abs_le.mp (g.norm_coe_le_norm (Z n x))).2]
        _ = ENNReal.ofReal (2 * ‖g‖) := by rw [outerExpectation_const]; simp
    have hb_top : outerExpectation (μ.map Φ) (fun x => ENNReal.ofReal (g (Z n x) + ‖g‖)) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb_le
    have hle := ENNReal.toReal_mono hb_top
      (outerExpectation_comp_le_map μ hΦ (fun x => ENNReal.ofReal (g (Z n x) + ‖g‖)))
    have hmu1 : (μ Set.univ).toReal = 1 := by simp
    have hmu2 : ((μ.map Φ) Set.univ).toReal = 1 := by simp
    dsimp only [a, b]
    rw [hmu1, hmu2]
    linarith
  have hlow : ∀ n, -b (-f) n ≤ a f n := by
    intro n
    have h1 := outerReadout_neg_add_nonneg μ (fun ω => Z n (Φ ω)) f
    have h2 := hab (-f) n
    dsimp only [a] at h1 h2 ⊢
    linarith
  have hupp : ∀ n, a f n ≤ b f n := hab f
  have hlim_pos : Tendsto (b f) atTop (𝓝 (∫ y, f y ∂ν)) := hZ f
  have hlim_neg : Tendsto (fun n => -b (-f) n) atTop (𝓝 (∫ y, f y ∂ν)) := by
    have h := (hZ (-f)).neg
    have hint : -(∫ y, (-f) y ∂ν) = ∫ y, f y ∂ν := by
      simp only [coe_neg, Pi.neg_apply, integral_neg, neg_neg]
    rwa [hint] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim_neg hlim_pos hlow hupp

private def seqMap {Ξ : Type*} (X : ℕ → Ξ → ℝ) (ξ : Ξ) (i : ℕ) : ℝ := X i ξ

private def seqCoord (i : ℕ) (ω : ℕ → ℝ) : ℝ := ω i

private lemma seqPushforward_iid
    {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (P : Measure ℝ)
    (X : ℕ → Ξ → ℝ)
    (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X μ)
    (hX_ident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hX_law : μ.map (X 0) = P) :
    Measurable (seqMap X) ∧
    IsProbabilityMeasure (μ.map (seqMap X)) ∧
    (∀ i, Measurable (seqCoord i)) ∧
    iIndepFun seqCoord (μ.map (seqMap X)) ∧
    (∀ i, IdentDistrib (seqCoord i) (seqCoord 0) (μ.map (seqMap X)) (μ.map (seqMap X))) ∧
    (μ.map (seqMap X)).map (seqCoord 0) = P := by
  have hΦ : Measurable (seqMap X) := measurable_pi_iff.mpr hX_meas
  have hprob : IsProbabilityMeasure (μ.map (seqMap X)) :=
    (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).mpr inferInstance
  have hY_meas : ∀ i, Measurable (seqCoord i) := fun i => measurable_pi_apply i
  have hY_indep : iIndepFun seqCoord (μ.map (seqMap X)) := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    rw [Measure.map_apply hΦ (Finset.measurableSet_biInter S
      fun i hi => hY_meas i (hsets i hi))]
    have hpre : (seqMap X) ⁻¹' (⋂ i ∈ S, (seqCoord i) ⁻¹' sets i) =
        ⋂ i ∈ S, X i ⁻¹' sets i := by
      ext ξ; simp [seqMap, seqCoord]
    rw [hpre, iIndepFun_iff_measure_inter_preimage_eq_mul.mp hX_indep S hsets]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Measure.map_apply hΦ (hY_meas i (hsets i hi))]; rfl
  have hY_ident : ∀ i,
      IdentDistrib (seqCoord i) (seqCoord 0) (μ.map (seqMap X)) (μ.map (seqMap X)) := by
    intro i
    refine ⟨(hY_meas i).aemeasurable, (hY_meas 0).aemeasurable, ?_⟩
    rw [Measure.map_map (hY_meas i) hΦ, Measure.map_map (hY_meas 0) hΦ]
    exact (hX_ident i).map_eq
  have hY_law : (μ.map (seqMap X)).map (seqCoord 0) = P := by
    rw [Measure.map_map (hY_meas 0) hΦ]; exact hX_law
  exact ⟨hΦ, hprob, hY_meas, hY_indep, hY_ident, hY_law⟩

/-! ## Theorem 18.8: Classical Donsker Theorem for the Empirical CDF -/

private noncomputable def lpInftyEvalCLM {T : Type*} (t : T) :
    lp (fun _ : T => ℝ) ∞ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun y => y t
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 fun y => by
      rw [one_mul]
      exact lp.norm_apply_le_norm ENNReal.top_ne_zero y t

@[simp]
private lemma lpInftyEvalCLM_apply {T : Type*} (t : T) (y : lp (fun _ : T => ℝ) ∞) :
    lpInftyEvalCLM t y = y t := rfl

/-- PSE Theorem 18.8.
Normalized empirical distribution process `t ↦ √n (F_n(t) - F(t))` as a bounded path in
`ℓ^∞(ℝ) = HalfLineLinf`. -/
noncomputable def empiricalCDFProcessPath (P : Measure ℝ) [IsProbabilityMeasure P]
    (n : ℕ) (X : Fin n → ℝ) : HalfLineLinf :=
  halfLineLinfEquiv (empiricalHalfLinePath P n X)

/-- PSE Theorem 18.8.
Pointwise evaluation of `empiricalCDFProcessPath` at threshold `t ∈ ℝ` equals
`√n (F_n(t) - F(t))`. -/
@[simp]
theorem empiricalCDFProcessPath_apply (P : Measure ℝ) [IsProbabilityMeasure P]
    (n : ℕ) (X : Fin n → ℝ) (t : ℝ) :
    empiricalCDFProcessPath P n X t = Real.sqrt n * (empiricalCDF n X t - cdf P t) := by
  change (empiricalHalfLinePath P n X) (halfLineIndex t) = _
  unfold empiricalHalfLinePath empiricalProcessLinf
  exact empiricalProcess_halfLine_eq P n X t

/-- PSE Theorem 18.8.
Predicate specifying that a Borel measure `ν` on `ℓ^∞(ℝ)` (`HalfLineLinf`) is a tight,
centred Gaussian `P`-Brownian bridge law with covariance `F(s ⊓ t) - F(s) F(t)`. -/
structure IsRealCDFBrownianBridge (P : Measure ℝ) (ν : Measure HalfLineLinf) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure ν
  tight : IsTightMeasureSet ({ν} : Set (Measure HalfLineLinf))
  mean : ∀ t : ℝ, ∫ y : HalfLineLinf, y t ∂ν = 0
  cov : ∀ s t : ℝ, ∫ y : HalfLineLinf, y s * y t ∂ν = cdf P (s ⊓ t) - cdf P s * cdf P t
  isGaussian_fdd : ∀ (m : ℕ) (θ : Fin m → ℝ),
    HasGaussianLaw (fun y : HalfLineLinf => fun k => y (θ k)) ν
  marginal_law : ∀ t : ℝ,
    ν.map (fun y : HalfLineLinf => y t) =
      gaussianReal 0 (⟨cdf P t * (1 - cdf P t),
        mul_nonneg (cdf_nonneg P t) (sub_nonneg.mpr (cdf_le_one P t))⟩ : ℝ≥0)

/-- PSE Theorem 18.8.
Classical Donsker Theorem: if `X : ℕ → Ξ → ℝ` are i.i.d. real random variables with common
law `P` and distribution function `F = cdf P`, then there exists a tight, centred, Gaussian
Borel law `ν` on `ℓ^∞(ℝ)` (`HalfLineLinf`) with marginal laws `N(0, F(t)(1 - F(t)))` and
covariance `F(s ⊓ t) - F(s) F(t)` such that the empirical CDF process
`t ↦ √n (F_n(t) - F(t))` converges weakly in outer expectation to `ν`. -/
theorem theorem_18_8
    {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (P : Measure ℝ) [IsProbabilityMeasure P]
    (X : ℕ → Ξ → ℝ)
    (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X μ)
    (hX_ident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hX_law : μ.map (X 0) = P) :
    ∃ ν : Measure HalfLineLinf,
      IsRealCDFBrownianBridge P ν ∧
      WeakConvergesOuter (fun _ => μ)
        (fun n ξ => empiricalCDFProcessPath P n (fun i : Fin n => X i.val ξ)) ν := by
  obtain ⟨ν₀, hν₀, hall⟩ := halfLine_isPDonskerWithBridge P
  have : IsProbabilityMeasure ν₀ := hν₀.isProbabilityMeasure
  let e := halfLineLinfEquiv
  have he_cont : Continuous e := e.continuous
  have he_meas : Measurable e := he_cont.measurable
  let ν : Measure HalfLineLinf := ν₀.map e
  refine ⟨ν, ?_, ?_⟩
  · have hprob : IsProbabilityMeasure ν :=
      (Measure.isProbabilityMeasure_map_iff he_meas.aemeasurable).mpr inferInstance
    have htight : IsTightMeasureSet ({ν} : Set (Measure HalfLineLinf)) := by
      simpa only [ν, Set.image_singleton] using hν₀.tight.map he_cont
    have hmean : ∀ t : ℝ, ∫ y : HalfLineLinf, y t ∂ν = 0 := by
      intro t
      have hc : Continuous (fun y : HalfLineLinf => y t) := (lpInftyEvalCLM t).continuous
      rw [integral_map he_meas.aemeasurable hc.aestronglyMeasurable]
      exact hν₀.mean (halfLineIndex t)
    have hcov : ∀ s t : ℝ, ∫ y : HalfLineLinf, y s * y t ∂ν =
        cdf P (s ⊓ t) - cdf P s * cdf P t := by
      intro s t
      have hmul_cont : Continuous (fun y : HalfLineLinf => y s * y t) :=
        Continuous.mul (lpInftyEvalCLM s).continuous (lpInftyEvalCLM t).continuous
      rw [integral_map he_meas.aemeasurable hmul_cont.aestronglyMeasurable]
      exact halfLine_bridge_covariance P hν₀ s t
    have hfdd : ∀ (m : ℕ) (θ : Fin m → ℝ),
        HasGaussianLaw (fun y : HalfLineLinf => fun k => y (θ k)) ν := by
      intro m θ
      have hproj_meas : Measurable (fun y : HalfLineLinf => fun k => y (θ k)) :=
        measurable_pi_iff.mpr fun k => (lpInftyEvalCLM (θ k)).continuous.measurable
      refine ⟨hproj_meas.aemeasurable, ?_⟩
      rw [Measure.map_map hproj_meas he_meas]
      exact (hν₀.isGaussian_fdd m (fun k => halfLineIndex (θ k))).isGaussian_map
    have hmarg : ∀ t : ℝ,
        ν.map (fun y : HalfLineLinf => y t) =
          gaussianReal 0 (⟨cdf P t * (1 - cdf P t),
            mul_nonneg (cdf_nonneg P t) (sub_nonneg.mpr (cdf_le_one P t))⟩ : ℝ≥0) := by
      intro t
      let ev : HalfLineLinf → ℝ := fun y => y t
      have heval_meas : Measurable ev := (lpInftyEvalCLM t).continuous.measurable
      have h1 : HasGaussianLaw (fun y : HalfLineLinf => fun _ : Fin 1 => ev y) ν :=
        hfdd 1 (fun _ => t)
      let proj0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
      have h1' : HasGaussianLaw ev ν := h1.map proj0
      have : IsProbabilityMeasure ν := hprob
      have : IsGaussian (ν.map ev) := h1'.isGaussian_map
      change ν.map ev = _
      have hmean_id : ∫ x : ℝ, id x ∂(ν.map ev) = 0 := by
        rw [integral_map heval_meas.aemeasurable aestronglyMeasurable_id]
        exact hmean t
      have hmem2 : MemLp ev 2 ν := h1'.memLp_two
      have hvar_id : Var[id; ν.map ev] = cdf P t * (1 - cdf P t) := by
        rw [variance_map aemeasurable_id heval_meas.aemeasurable]
        change Var[ev; ν] = _
        rw [variance_eq_sub hmem2, hmean t]
        have hsq : ∫ y : HalfLineLinf, (ev y) ^ 2 ∂ν = cdf P (t ⊓ t) - cdf P t * cdf P t := by
          simpa only [pow_two] using hcov t t
        simp only [Pi.pow_apply]
        rw [hsq, inf_idem]
        ring
      have hv_eq : (Var[id; ν.map ev]).toNNReal =
          (⟨cdf P t * (1 - cdf P t),
            mul_nonneg (cdf_nonneg P t) (sub_nonneg.mpr (cdf_le_one P t))⟩ : ℝ≥0) := by
        ext
        simp only [Real.coe_toNNReal', hvar_id,
          max_eq_left (mul_nonneg (cdf_nonneg P t) (sub_nonneg.mpr (cdf_le_one P t)))]
        rfl
      rw [@IsGaussian.eq_gaussianReal (ν.map ev) h1'.isGaussian_map, hmean_id, hv_eq]
    exact ⟨hprob, htight, hmean, hcov, hfdd, hmarg⟩
  · obtain ⟨hΦ, hμ₀_prob, hY_meas, hY_indep, hY_ident, hY_law⟩ :=
      seqPushforward_iid μ P X hX_meas hX_indep hX_ident hX_law
    have : IsProbabilityMeasure (μ.map (seqMap X)) := hμ₀_prob
    obtain ⟨hmem, hweak₀⟩ := hall (μ.map (seqMap X)) seqCoord hY_meas hY_indep hY_ident hY_law
    have hm := hweak₀.continuous_comp he_cont
    have heq : (fun n => e ∘ fun ω =>
          empiricalProcessLinf (fun i : Fin n => seqCoord i.val ω) (hmem n ω)) =
        fun n ω => empiricalCDFProcessPath P n (fun i : Fin n => seqCoord i.val ω) := by
      funext n ω
      exact congrArg e (lp.ext (funext fun _ => rfl))
    rw [heq] at hm
    have hm_pull := weakConvergesOuter_comp_measurable μ hΦ hm
    have hfinal : (fun n ξ =>
          empiricalCDFProcessPath P n (fun i : Fin n => seqCoord i.val (seqMap X ξ))) =
        fun n ξ => empiricalCDFProcessPath P n (fun i : Fin n => X i.val ξ) := by
      funext n ξ
      exact congrArg (empiricalCDFProcessPath P n) rfl
    rwa [hfinal] at hm_pull

/-- PSE Theorem 18.8.
Outer weak convergence is insensitive to replacing each map `Y n` by a `μ`-a.e. equal map
(outer expectations agree for a.e. equal integrands). -/
theorem theorem_18_8_weakConvergesOuter_congr_ae
    {Ξ D : Type*} [MeasurableSpace Ξ] [MeasurableSpace D] [PseudoMetricSpace D]
    (μ : Measure Ξ) {Y Y' : ℕ → Ξ → D} (hYY : ∀ n, Y n =ᵐ[μ] Y' n) {ν : Measure D}
    (h : WeakConvergesOuter (fun _ => μ) Y' ν) :
    WeakConvergesOuter (fun _ => μ) Y ν := by
  intro f
  have hcongr : ∀ n, outerExpectation μ (fun ω => ENNReal.ofReal (f (Y n ω) + ‖f‖)) =
      outerExpectation μ (fun ω => ENNReal.ofReal (f (Y' n ω) + ‖f‖)) := fun n =>
    outerExpectation_congr_ae ((hYY n).fun_comp fun y => ENNReal.ofReal (f y + ‖f‖))
  simpa only [hcongr] using h f

/-- PSE Theorem 18.8.
Classical Donsker theorem under the i.i.d. assumptions only (`iIndepFun`,
`IdentDistrib`, law `P`), without assuming each `X i` is `Measurable`: the conclusion of
`theorem_18_8` holds verbatim. -/
theorem theorem_18_8_of_aemeasurable
    {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (P : Measure ℝ) [IsProbabilityMeasure P]
    (X : ℕ → Ξ → ℝ)
    (hX_indep : iIndepFun X μ)
    (hX_ident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hX_law : μ.map (X 0) = P) :
    ∃ ν : Measure HalfLineLinf,
      IsRealCDFBrownianBridge P ν ∧
      WeakConvergesOuter (fun _ => μ)
        (fun n ξ => empiricalCDFProcessPath P n (fun i : Fin n => X i.val ξ)) ν := by
  have hX_aem : ∀ i, AEMeasurable (X i) μ := fun i => (hX_ident i).aemeasurable_fst
  let X' : ℕ → Ξ → ℝ := fun i => (hX_aem i).mk (X i)
  have hX'_meas : ∀ i, Measurable (X' i) := fun i => (hX_aem i).measurable_mk
  have hX'_ae : ∀ i, X i =ᵐ[μ] X' i := fun i => (hX_aem i).ae_eq_mk
  have hae_all : ∀ᵐ ξ ∂μ, ∀ i : ℕ, X i ξ = X' i ξ := ae_all_iff.mpr hX'_ae
  have hindep' : iIndepFun X' μ := (iIndepFun_congr hX'_ae).mp hX_indep
  have hident' : ∀ i, IdentDistrib (X' i) (X' 0) μ μ := fun i =>
    ((IdentDistrib.of_ae_eq (hX'_meas i).aemeasurable (hX'_ae i).symm).trans (hX_ident i)).trans
      (IdentDistrib.of_ae_eq (hX_aem 0) (hX'_ae 0))
  have hlaw' : μ.map (X' 0) = P := by
    rw [← Measure.map_congr (hX'_ae 0), hX_law]
  obtain ⟨ν, hν, hwc⟩ := theorem_18_8 μ P X' hX'_meas hindep' hident' hlaw'
  refine ⟨ν, hν, theorem_18_8_weakConvergesOuter_congr_ae μ (fun n => ?_) hwc⟩
  filter_upwards [hae_all] with ξ hξ
  have hfun : (fun i : Fin n => X i.val ξ) = fun i : Fin n => X' i.val ξ :=
    funext fun i => hξ i.val
  simp only [hfun]

/-! ## Theorem 18.9: Uniform `[0, 1]` Empirical Process & Kolmogorov-Smirnov Limit via `IsBrownianReal` -/

/-- PSE Theorem 18.9.
Bounded real functions on `[0, 1]` equipped with the uniform (`ℓ^∞`) norm and Borel σ-algebra. -/
abbrev UnitIntervalLinf : Type := LinfT (Set.Icc (0 : ℝ) 1)

/-- PSE Theorem 18.9.
Normalized empirical distribution process restricted to `[0, 1]`:
`t ↦ √n (F_n(t) - t)` for `t ∈ [0, 1]`. -/
noncomputable def uniformEmpiricalProcess01 (n : ℕ) (X : Fin n → ℝ) : UnitIntervalLinf :=
  ⟨fun t => Real.sqrt n * (empiricalCDF n X t.1 - t.1),
    memℓp_infty ⟨Real.sqrt n * 2, by
      rintro _ ⟨t, rfl⟩
      dsimp only
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg n)]
      gcongr
      have hFn0 : 0 ≤ empiricalCDF n X t.1 := by
        rw [empiricalCDF_eq_count]; positivity
      have hFn1 : empiricalCDF n X t.1 ≤ 1 := by
        rw [empiricalCDF_eq_count]
        by_cases hn : n = 0
        · subst hn; simp
        · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
          rw [inv_mul_le_iff₀ hn_pos, mul_one]
          exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp)
      calc
        |empiricalCDF n X t.1 - t.1| ≤ |empiricalCDF n X t.1| + |t.1| := abs_sub _ _
        _ = empiricalCDF n X t.1 + t.1 := by
          rw [abs_of_nonneg hFn0, abs_of_nonneg t.2.1]
        _ ≤ 1 + 1 := add_le_add hFn1 t.2.2
        _ = 2 := by norm_num⟩⟩

/-- PSE Theorem 18.9.
Pointwise evaluation of `uniformEmpiricalProcess01` at `t ∈ [0, 1]`. -/
@[simp]
theorem uniformEmpiricalProcess01_apply (n : ℕ) (X : Fin n → ℝ) (t : Set.Icc (0 : ℝ) 1) :
    uniformEmpiricalProcess01 n X t = Real.sqrt n * (empiricalCDF n X t.1 - t.1) := rfl

/-- PSE Theorem 18.9.
Standard Brownian bridge `B(t, ω) = W(t, ω) - t W(1, ω)` on `[0, 1]` constructed from a
standard Brownian motion `W : ℝ≥0 → Ω_W → ℝ`. -/
noncomputable def brownianBridgeFromBM {Ω_W : Type*} (W : ℝ≥0 → Ω_W → ℝ)
    (t : Set.Icc (0 : ℝ) 1) (ω : Ω_W) : ℝ :=
  W (⟨t.1, t.2.1⟩ : ℝ≥0) ω - t.1 * W 1 ω

private noncomputable def continuousToUnitLinfCLM :
    C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ] UnitIntervalLinf :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun t => f t, memℓp_infty ⟨‖f‖, by
        rintro _ ⟨t, rfl⟩
        exact ContinuousMap.norm_coe_le_norm f t⟩⟩
      map_add' := fun _ _ => by ext; rfl
      map_smul' := fun _ _ => by ext; rfl }
    1 fun f => by
      rw [one_mul]
      exact lp.norm_le_of_forall_le (norm_nonneg f) fun t =>
        ContinuousMap.norm_coe_le_norm f t

@[simp]
private lemma continuousToUnitLinfCLM_apply (f : C(Set.Icc (0 : ℝ) 1, ℝ))
    (t : Set.Icc (0 : ℝ) 1) :
    continuousToUnitLinfCLM f t = f t := rfl

private noncomputable def restrictHalfLineTo01CLM :
    LinfF halfLineIndicatorClass →L[ℝ] UnitIntervalLinf :=
  LinearMap.mkContinuous
    { toFun := fun z => ⟨fun t => z (halfLineIndex t.1), memℓp_infty ⟨‖z‖, by
        rintro _ ⟨t, rfl⟩
        exact lp.norm_apply_le_norm ENNReal.top_ne_zero z (halfLineIndex t.1)⟩⟩
      map_add' := fun _ _ => by ext; rfl
      map_smul' := fun _ _ => by ext; rfl }
    1 fun z => by
      rw [one_mul]
      exact lp.norm_le_of_forall_le (norm_nonneg z) fun t =>
        lp.norm_apply_le_norm ENNReal.top_ne_zero z (halfLineIndex t.1)

private noncomputable def brownianBridgeContinuousMap01 {Ω_W : Type*} (W : ℝ≥0 → Ω_W → ℝ)
    (ω : Ω_W) : C(Set.Icc (0 : ℝ) 1, ℝ) := by
  classical
  exact if h : Continuous (fun s : ℝ≥0 => W s ω) then
    ⟨fun t : Set.Icc (0 : ℝ) 1 => brownianBridgeFromBM W t ω, by
      have hemb : Continuous (fun t : Set.Icc (0 : ℝ) 1 => (⟨t.1, t.2.1⟩ : ℝ≥0)) :=
        Continuous.subtype_mk continuous_subtype_val (fun t => t.2.1)
      exact (h.comp hemb).sub (continuous_subtype_val.mul continuous_const)⟩
  else 0

private lemma brownianBridgeContinuousMap01_apply_of_cont {Ω_W : Type*}
    (W : ℝ≥0 → Ω_W → ℝ) {ω : Ω_W} (hcont : Continuous (fun s : ℝ≥0 => W s ω))
    (t : Set.Icc (0 : ℝ) 1) :
    brownianBridgeContinuousMap01 W ω t = brownianBridgeFromBM W t ω := by
  simp only [brownianBridgeContinuousMap01, hcont, ↓reduceDIte]
  rfl

/-- PSE Theorem 18.9.
Path-valued realization `Ω_W → UnitIntervalLinf` of `t ↦ W(t) - t W(1)` (equal to `0` off the
`P_W`-almost-sure event where `W` has continuous paths). -/
noncomputable def brownianBridgePath01 {Ω_W : Type*} (W : ℝ≥0 → Ω_W → ℝ)
    (ω : Ω_W) : UnitIntervalLinf :=
  continuousToUnitLinfCLM (brownianBridgeContinuousMap01 W ω)

private lemma brownianBridgePath01_apply_of_cont {Ω_W : Type*}
    (W : ℝ≥0 → Ω_W → ℝ) {ω : Ω_W} (hcont : Continuous (fun s : ℝ≥0 => W s ω))
    (t : Set.Icc (0 : ℝ) 1) :
    brownianBridgePath01 W ω t = brownianBridgeFromBM W t ω := by
  rw [brownianBridgePath01, continuousToUnitLinfCLM_apply,
    brownianBridgeContinuousMap01_apply_of_cont W hcont t]

private lemma cdf_uniform01_mem {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    cdf uniform01 u = u := by
  rw [cdf_eq_real, measureReal_def, uniform01, Measure.restrict_apply measurableSet_Iic]
  have hset : Set.Iic u ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 u := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans hu1⟩⟩
  rw [hset, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hu0]

private lemma distL2_halfLine_sq' (P : Measure ℝ) [IsProbabilityMeasure P] (s t : ℝ) :
    (distL2 P (halfLineIndicator s) (halfLineIndicator t)) ^ 2 = |cdf P s - cdf P t| := by
  have hsub : ∀ {a b : ℝ}, a ≤ b →
      halfLineIndicator a - halfLineIndicator b =
        (Set.Ioc a b).indicator (fun _ => (-1 : ℝ)) := by
    intro a b hab; funext x
    by_cases hxa : x ≤ a
    · simp [halfLineIndicator, hxa, hxa.trans hab]
    · by_cases hxb : x ≤ b <;> simp [halfLineIndicator, hxa, hxb, not_le.mp hxa]
  have hle : ∀ {a b : ℝ}, a ≤ b →
      (distL2 P (halfLineIndicator a) (halfLineIndicator b)) ^ 2 = |cdf P a - cdf P b| := by
    intro a b hab
    have hFab : cdf P a ≤ cdf P b := monotone_cdf P hab
    have hPIoc : P (Set.Ioc a b) = ENNReal.ofReal (cdf P b - cdf P a) := by
      calc
        P (Set.Ioc a b) = (cdf P).measure (Set.Ioc a b) := by rw [measure_cdf P]
        _ = ENNReal.ofReal (cdf P b - cdf P a) :=
          StieltjesFunction.measure_Ioc (cdf P) a b
    rw [distL2_eq_eLpNorm ((measurable_halfLineIndicator _).sub
        (measurable_halfLineIndicator _)).aestronglyMeasurable,
      hsub hab, eLpNorm_indicator_const measurableSet_Ioc.nullMeasurableSet
        (by norm_num) (by norm_num), hPIoc]
    have hx : 0 ≤ cdf P b - cdf P a := sub_nonneg.mpr hFab
    rw [show ‖(-1 : ℝ)‖ₑ = 1 by simp, one_mul, ← ENNReal.toReal_rpow]
    norm_num [ENNReal.toReal_ofReal hx, abs_of_nonpos (sub_nonpos.mpr hFab), Real.sq_sqrt hx]
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hx]
  rcases le_total s t with hst | hts
  · exact hle hst
  · rw [distL2_comm (halfLineIndicator s), abs_sub_comm]
    exact hle hts

private lemma aemeasurable_brownianBridgeContinuousMap01 {Ω_W : Type*} [MeasurableSpace Ω_W]
    {P_W : Measure Ω_W} {W : ℝ≥0 → Ω_W → ℝ} (hW : IsBrownianReal W P_W) :
    AEMeasurable (brownianBridgeContinuousMap01 W) P_W := by
  classical
  obtain ⟨Q₀, hQ₀_count, hQ₀_dense⟩ := TopologicalSpace.exists_countable_dense (Set.Icc (0 : ℝ) 1)
  have hBq : ∀ q : Set.Icc (0 : ℝ) 1, AEMeasurable (brownianBridgeFromBM W q) P_W := by
    intro q
    exact (hW.aemeasurable (⟨q.1, q.2.1⟩ : ℝ≥0)).sub ((hW.aemeasurable 1).const_mul q.1)
  let Bmk : Set.Icc (0 : ℝ) 1 → Ω_W → ℝ := fun q => (hBq q).mk (brownianBridgeFromBM W q)
  have hBmk_meas : ∀ q, Measurable (Bmk q) := fun q => (hBq q).measurable_mk
  have hae_Q₀ : ∀ᵐ ω ∂P_W, ∀ q ∈ Q₀, brownianBridgeFromBM W q ω = Bmk q ω :=
    (ae_ball_iff hQ₀_count).mpr fun q _ => (hBq q).ae_eq_mk
  have hgood_ae : ∀ᵐ ω ∂P_W, Continuous (fun s : ℝ≥0 => W s ω) ∧
      ∀ q ∈ Q₀, brownianBridgeFromBM W q ω = Bmk q ω := hW.cont.and hae_Q₀
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null hgood_ae
  let Φm : Ω_W → C(Set.Icc (0 : ℝ) 1, ℝ) := fun ω =>
    if hω : ω ∉ N then
      have hcont : Continuous (fun s : ℝ≥0 => W s ω) := by
        by_contra hc; exact hω (hN_sub fun hg => hc hg.1)
      ⟨fun t : Set.Icc (0 : ℝ) 1 => brownianBridgeFromBM W t ω, by
        have hemb : Continuous (fun t : Set.Icc (0 : ℝ) 1 => (⟨t.1, t.2.1⟩ : ℝ≥0)) :=
          Continuous.subtype_mk continuous_subtype_val (fun t => t.2.1)
        exact (hcont.comp hemb).sub (continuous_subtype_val.mul continuous_const)⟩
    else 0
  have hΦm_meas : Measurable Φm := by
    rw [ContinuousMap.measurable_iff_eval]
    intro t
    obtain ⟨qseq, hqseq_mem, hqseq_lim⟩ := mem_closure_iff_seq_limit.mp (hQ₀_dense t)
    refine measurable_of_tendsto_metrizable
      (f := fun k ω => Nᶜ.indicator (Bmk (qseq k)) ω)
      (fun k => (hBmk_meas (qseq k)).indicator hN_meas.compl)
      (tendsto_pi_nhds.mpr fun ω => ?_)
    by_cases hω : ω ∉ N
    · have hgood : Continuous (fun s : ℝ≥0 => W s ω) ∧
          ∀ q ∈ Q₀, brownianBridgeFromBM W q ω = Bmk q ω := by
        by_contra hg; exact hω (hN_sub hg)
      have heval_eq : ∀ k, Nᶜ.indicator (Bmk (qseq k)) ω = Φm ω (qseq k) := by
        intro k
        rw [Set.indicator_of_mem hω, ← hgood.2 (qseq k) (hqseq_mem k)]
        simp only [Φm, hω]
        rfl
      simp_rw [heval_eq]
      exact (Φm ω).continuous.tendsto t |>.comp hqseq_lim
    · push Not at hω
      have heval_zero : ∀ k, Nᶜ.indicator (Bmk (qseq k)) ω = 0 := fun k =>
        Set.indicator_of_notMem (by simp [hω]) _
      simp_rw [heval_zero]
      have hΦ0 : Φm ω t = 0 := by simp [Φm, hω]
      rw [hΦ0]
      exact tendsto_const_nhds
  refine ⟨Φm, hΦm_meas, ?_⟩
  filter_upwards [compl_mem_ae_iff.mpr hN_null] with ω hωN
  have hω : ω ∉ N := hωN
  have hcont : Continuous (fun s : ℝ≥0 => W s ω) := by
    by_contra hc; exact hω (hN_sub fun hg => hc hg.1)
  simp [brownianBridgeContinuousMap01, Φm, hω, hcont]

private lemma isGaussianProcess_brownianBridgeFromBM {Ω_W : Type*} [MeasurableSpace Ω_W]
    {P_W : Measure Ω_W} {W : ℝ≥0 → Ω_W → ℝ} (hW : IsBrownianReal W P_W) :
    IsGaussianProcess (brownianBridgeFromBM W) P_W := by
  classical
  refine hW.isGaussianProcess.of_isGaussianProcess fun t => ?_
  let s : ℝ≥0 := ⟨t.1, t.2.1⟩
  refine ⟨{s, 1},
    { toFun := fun x => x ⟨s, by simp⟩ - t.1 * x ⟨1, by simp⟩
      map_add' := fun x y => by simp; ring
      map_smul' := fun c x => by simp; ring },
    fun ω => by simp [brownianBridgeFromBM, s, Finset.restrict_def]⟩

private lemma uniform01_bridge_map_eq_bmBridgeLaw {Ω_W : Type*} [MeasurableSpace Ω_W]
    {P_W : Measure Ω_W} {W : ℝ≥0 → Ω_W → ℝ} (hW : IsBrownianReal W P_W)
    {νU : Measure (LinfF halfLineIndicatorClass)}
    (hνU : IsPBrownianBridge halfLineIndicatorClass uniform01 νU) :
    νU.map restrictHalfLineTo01CLM = P_W.map (brownianBridgePath01 W) := by
  have : IsProbabilityMeasure P_W := hW.isGaussianProcess.isProbabilityMeasure
  have : IsProbabilityMeasure νU := hνU.isProbabilityMeasure
  have hΦC_aem : AEMeasurable (brownianBridgeContinuousMap01 W) P_W :=
    aemeasurable_brownianBridgeContinuousMap01 hW
  have hpath_aem : AEMeasurable (brownianBridgePath01 W) P_W :=
    continuousToUnitLinfCLM.continuous.measurable.comp_aemeasurable hΦC_aem
  let ν₁ : Measure UnitIntervalLinf := νU.map restrictHalfLineTo01CLM
  let ν₂ : Measure UnitIntervalLinf := P_W.map (brownianBridgePath01 W)
  have hν₁_prob : IsProbabilityMeasure ν₁ :=
    (Measure.isProbabilityMeasure_map_iff
      restrictHalfLineTo01CLM.continuous.measurable.aemeasurable).mpr inferInstance
  have hν₂_prob : IsProbabilityMeasure ν₂ :=
    (Measure.isProbabilityMeasure_map_iff hpath_aem).mpr inferInstance
  have hν₁_tight : IsTightMeasureSet ({ν₁} : Set (Measure UnitIntervalLinf)) := by
    simpa only [ν₁, Set.image_singleton] using hνU.tight.map restrictHalfLineTo01CLM.continuous
  have hν₂_tight : IsTightMeasureSet ({ν₂} : Set (Measure UnitIntervalLinf)) := by
    let μC : Measure C(Set.Icc (0 : ℝ) 1, ℝ) := P_W.map (brownianBridgeContinuousMap01 W)
    have : IsProbabilityMeasure μC :=
      (Measure.isProbabilityMeasure_map_iff hΦC_aem).mpr inferInstance
    have hμC_tight : IsTightMeasureSet ({μC} : Set (Measure C(Set.Icc (0 : ℝ) 1, ℝ))) :=
      isTightMeasureSet_singleton
    have hmapC : μC.map continuousToUnitLinfCLM = ν₂ :=
      AEMeasurable.map_map_of_aemeasurable
        continuousToUnitLinfCLM.continuous.measurable.aemeasurable hΦC_aem
    simpa only [hmapC, Set.image_singleton] using hμC_tight.map continuousToUnitLinfCLM.continuous
  have hGP : IsGaussianProcess (brownianBridgeFromBM W) P_W :=
    isGaussianProcess_brownianBridgeFromBM hW
  have hB_mean : ∀ t : Set.Icc (0 : ℝ) 1, ∫ ω, brownianBridgeFromBM W t ω ∂P_W = 0 := by
    intro t
    let tNN : ℝ≥0 := ⟨t.1, t.2.1⟩
    change ∫ ω, W tNN ω - t.1 * W 1 ω ∂P_W = 0
    rw [integral_sub (hW.integrable_eval tNN) ((hW.integrable_eval 1).const_mul t.1),
      integral_const_mul, hW.integral_eval, hW.integral_eval]
    ring
  have hB_cov : ∀ s t : Set.Icc (0 : ℝ) 1,
      cov[brownianBridgeFromBM W s, brownianBridgeFromBM W t; P_W] = min s.1 t.1 - s.1 * t.1 := by
    intro s t
    let sNN : ℝ≥0 := ⟨s.1, s.2.1⟩
    let tNN : ℝ≥0 := ⟨t.1, t.2.1⟩
    have hs1 : sNN ≤ 1 := Subtype.mk_le_mk.mpr s.2.2
    have ht1 : tNN ≤ 1 := Subtype.mk_le_mk.mpr t.2.2
    have hm_s : MemLp (W sNN) 2 P_W := (hW.isGaussianProcess.hasGaussianLaw_eval sNN).memLp_two
    have hm_t : MemLp (W tNN) 2 P_W := (hW.isGaussianProcess.hasGaussianLaw_eval tNN).memLp_two
    have hm_1 : MemLp (W 1) 2 P_W := (hW.isGaussianProcess.hasGaussianLaw_eval 1).memLp_two
    change cov[W sNN - s.1 • W 1, W tNN - t.1 • W 1; P_W] = _
    rw [covariance_sub_left hm_s (hm_1.const_smul s.1) (hm_t.sub (hm_1.const_smul t.1)),
      covariance_sub_right hm_s hm_t (hm_1.const_smul t.1),
      covariance_sub_right (hm_1.const_smul s.1) hm_t (hm_1.const_smul t.1),
      covariance_smul_right, covariance_smul_left, covariance_smul_left, covariance_smul_right,
      hW.covariance_eval, hW.covariance_eval, hW.covariance_eval, hW.covariance_eval,
      min_eq_left hs1, min_eq_right ht1, min_self]
    change (↑(min sNN tNN) : ℝ) - t.1 * s.1 - (s.1 * t.1 - s.1 * (t.1 * (1 : ℝ))) =
      min s.1 t.1 - s.1 * t.1
    rw [NNReal.coe_min]
    change min s.1 t.1 - t.1 * s.1 - (s.1 * t.1 - s.1 * (t.1 * (1 : ℝ))) =
      min s.1 t.1 - s.1 * t.1
    ring
  refine tightMeasure_eq_of_finiteCoordinate_laws lpInftyEvalCLM
    (fun x y hxy => lp.ext (funext hxy)) hν₁_prob hν₂_prob hν₁_tight hν₂_tight ?_
  intro m a
  let F := finiteCoordinateCLM lpInftyEvalCLM a
  have hF_meas : Measurable F := F.continuous.measurable
  let toEuc : (Fin m → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm.toContinuousLinearMap
  -- Gaussianity of `ν₁.map F`
  have hν₁F_gauss : IsGaussian (ν₁.map F) := by
    have heq1 : ν₁.map F =
        νU.map (toEuc ∘ fun z : LinfF halfLineIndicatorClass =>
          fun i => z (halfLineIndex (a i).1)) := by
      rw [Measure.map_map hF_meas restrictHalfLineTo01CLM.continuous.measurable]
      rfl
    rw [heq1]
    exact ((hνU.isGaussian_fdd m (fun i => halfLineIndex (a i).1)).map toEuc).isGaussian_map
  -- Gaussianity of `ν₂.map F`
  have hB_vec : HasGaussianLaw (fun ω : Ω_W => fun i => brownianBridgeFromBM W (a i) ω) P_W := by
    classical
    let S : Finset (Set.Icc (0 : ℝ) 1) := Finset.univ.image a
    let projA : (S → ℝ) →L[ℝ] (Fin m → ℝ) :=
      { toFun := fun x i => x ⟨a i, Finset.mem_image_of_mem a (Finset.mem_univ i)⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact (hGP.hasGaussianLaw S).map projA
  have hν₂F_eq : ν₂.map F =
      P_W.map (toEuc ∘ fun ω => fun i => brownianBridgeFromBM W (a i) ω) := by
    rw [AEMeasurable.map_map_of_aemeasurable hF_meas.aemeasurable hpath_aem]
    apply Measure.map_congr
    filter_upwards [hW.cont] with ω hcont
    apply PiLp.ext; intro i
    change brownianBridgePath01 W ω (a i) = brownianBridgeFromBM W (a i) ω
    exact brownianBridgePath01_apply_of_cont W hcont (a i)
  have hν₂F_gauss : IsGaussian (ν₂.map F) := by
    rw [hν₂F_eq]
    exact (hB_vec.map toEuc).isGaussian_map
  have : IsProbabilityMeasure ν₁ := hν₁_prob
  have : IsProbabilityMeasure ν₂ := hν₂_prob
  have : IsGaussian (ν₁.map F) := hν₁F_gauss
  have : IsGaussian (ν₂.map F) := hν₂F_gauss
  apply IsGaussian.ext
  · have hint1 : Integrable F ν₁ :=
      (integrable_map_measure aestronglyMeasurable_id hF_meas.aemeasurable).mp
        IsGaussian.integrable_id
    have hint2 : Integrable F ν₂ :=
      (integrable_map_measure aestronglyMeasurable_id hF_meas.aemeasurable).mp
        IsGaussian.integrable_id
    rw [integral_map hF_meas.aemeasurable aestronglyMeasurable_id,
      integral_map hF_meas.aemeasurable aestronglyMeasurable_id]
    simp only [id_eq]
    apply PiLp.ext; intro i
    have hp1 : (∫ y, F y ∂ν₁).ofLp i = ∫ y, (F y).ofLp i ∂ν₁ := by
      simpa only [EuclideanSpace.coe_proj] using
        (ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj i) hint1).symm
    have hp2 : (∫ y, F y ∂ν₂).ofLp i = ∫ y, (F y).ofLp i ∂ν₂ := by
      simpa only [EuclideanSpace.coe_proj] using
        (ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj i) hint2).symm
    rw [hp1, hp2]
    have hc1 : ∫ y : UnitIntervalLinf, (F y).ofLp i ∂ν₁ = 0 := by
      change ∫ y : UnitIntervalLinf, (lpInftyEvalCLM (a i)) y ∂(νU.map restrictHalfLineTo01CLM) = 0
      rw [integral_map restrictHalfLineTo01CLM.continuous.measurable.aemeasurable
        (lpInftyEvalCLM (a i)).continuous.aestronglyMeasurable]
      exact hνU.mean (halfLineIndex (a i).1)
    have hc2 : ∫ y : UnitIntervalLinf, (F y).ofLp i ∂ν₂ = 0 := by
      change ∫ y : UnitIntervalLinf, (lpInftyEvalCLM (a i)) y ∂(P_W.map (brownianBridgePath01 W)) = 0
      rw [integral_map hpath_aem (lpInftyEvalCLM (a i)).continuous.aestronglyMeasurable]
      have hae_i : (fun ω => (lpInftyEvalCLM (a i)) (brownianBridgePath01 W ω)) =ᵐ[P_W]
          brownianBridgeFromBM W (a i) := by
        filter_upwards [hW.cont] with ω hcont
        exact brownianBridgePath01_apply_of_cont W hcont (a i)
      rw [integral_congr_ae hae_i, hB_mean (a i)]
    rw [hc1, hc2]
  · have hmem1 : MemLp id 2 (ν₁.map F) := IsGaussian.memLp_two_id
    have hmem2 : MemLp id 2 (ν₂.map F) := IsGaussian.memLp_two_id
    have hbasis : ∀ i : Fin m,
        (fun u : EuclideanSpace ℝ (Fin m) =>
          (inner ℝ ((EuclideanSpace.basisFun _ ℝ).toBasis i) u : ℝ)) =
          fun u => u.ofLp i := by
      intro i; funext u
      rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, PiLp.inner_apply]
      simp_rw [show ∀ j : Fin m,
          (inner ℝ ((EuclideanSpace.single i (1 : ℝ)).ofLp j) (u.ofLp j) : ℝ) =
            u.ofLp j * (if j = i then 1 else 0) by
        intro j; rw [PiLp.single_apply]; rfl]
      simp [Finset.sum_ite_eq']
    rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_basis
      (EuclideanSpace.basisFun _ ℝ).toBasis fun i j => ?_
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      covarianceBilin_apply_eq_cov hmem1, covarianceBilin_apply_eq_cov hmem2,
      hbasis i, hbasis j]
    have hcm1 : ∀ k, AEStronglyMeasurable
        (fun u : EuclideanSpace ℝ (Fin m) => u.ofLp k) (ν₁.map F) := fun k => by
      simpa only [EuclideanSpace.coe_proj] using
        (EuclideanSpace.proj k).continuous.measurable.aestronglyMeasurable
    have hcm2 : ∀ k, AEStronglyMeasurable
        (fun u : EuclideanSpace ℝ (Fin m) => u.ofLp k) (ν₂.map F) := fun k => by
      simpa only [EuclideanSpace.coe_proj] using
        (EuclideanSpace.proj k).continuous.measurable.aestronglyMeasurable
    rw [covariance_map (hcm1 i) (hcm1 j) hF_meas.aemeasurable,
      covariance_map (hcm2 i) (hcm2 j) hF_meas.aemeasurable]
    dsimp only [Function.comp_def]
    have hcov1 : cov[fun y : UnitIntervalLinf => (F y).ofLp i,
        fun y : UnitIntervalLinf => (F y).ofLp j; ν₁] =
        min (a i).1 (a j).1 - (a i).1 * (a j).1 := by
      have hm_i : MemLp (fun z : LinfF halfLineIndicatorClass => z (halfLineIndex (a i).1)) 2 νU :=
        ((hνU.isGaussian_fdd 1 (fun _ => halfLineIndex (a i).1)).map
          (ContinuousLinearMap.proj 0)).memLp_two
      have hm_j : MemLp (fun z : LinfF halfLineIndicatorClass => z (halfLineIndex (a j).1)) 2 νU :=
        ((hνU.isGaussian_fdd 1 (fun _ => halfLineIndex (a j).1)).map
          (ContinuousLinearMap.proj 0)).memLp_two
      change cov[fun y : UnitIntervalLinf => (lpInftyEvalCLM (a i)) y,
        fun y : UnitIntervalLinf => (lpInftyEvalCLM (a j)) y; νU.map restrictHalfLineTo01CLM] = _
      rw [covariance_map (lpInftyEvalCLM (a i)).continuous.aestronglyMeasurable
        (lpInftyEvalCLM (a j)).continuous.aestronglyMeasurable
        restrictHalfLineTo01CLM.continuous.measurable.aemeasurable]
      change cov[fun z : LinfF halfLineIndicatorClass => z (halfLineIndex (a i).1),
        fun z : LinfF halfLineIndicatorClass => z (halfLineIndex (a j).1); νU] = _
      rw [covariance_eq_sub hm_i hm_j,
        hνU.mean (halfLineIndex (a i).1), hνU.mean (halfLineIndex (a j).1)]
      simp only [Pi.mul_apply, zero_mul, sub_zero]
      rw [halfLine_bridge_covariance uniform01 hνU (a i).1 (a j).1,
        cdf_uniform01_mem (le_min (a i).2.1 (a j).2.1)
          ((min_le_left _ _).trans (a i).2.2),
        cdf_uniform01_mem (a i).2.1 (a i).2.2,
        cdf_uniform01_mem (a j).2.1 (a j).2.2]
    have hcov2 : cov[fun y : UnitIntervalLinf => (F y).ofLp i,
        fun y : UnitIntervalLinf => (F y).ofLp j; ν₂] =
        min (a i).1 (a j).1 - (a i).1 * (a j).1 := by
      change cov[fun y : UnitIntervalLinf => (lpInftyEvalCLM (a i)) y,
        fun y : UnitIntervalLinf => (lpInftyEvalCLM (a j)) y; P_W.map (brownianBridgePath01 W)] = _
      rw [covariance_map (lpInftyEvalCLM (a i)).continuous.aestronglyMeasurable
        (lpInftyEvalCLM (a j)).continuous.aestronglyMeasurable hpath_aem]
      dsimp only [Function.comp_def]
      have hae_i : (fun ω => (lpInftyEvalCLM (a i)) (brownianBridgePath01 W ω)) =ᵐ[P_W]
          brownianBridgeFromBM W (a i) := by
        filter_upwards [hW.cont] with ω hcont
        exact brownianBridgePath01_apply_of_cont W hcont (a i)
      have hae_j : (fun ω => (lpInftyEvalCLM (a j)) (brownianBridgePath01 W ω)) =ᵐ[P_W]
          brownianBridgeFromBM W (a j) := by
        filter_upwards [hW.cont] with ω hcont
        exact brownianBridgePath01_apply_of_cont W hcont (a j)
      rw [covariance_congr_ae' hae_i hae_j]
      exact hB_cov (a i) (a j)
    rw [hcov1, hcov2]

private lemma norm_eq_norm_restrict01_ae
    {νU : Measure (LinfF halfLineIndicatorClass)}
    (hνU : IsPBrownianBridge halfLineIndicatorClass uniform01 νU) :
    ∀ᵐ z ∂νU, ‖z‖ = ‖restrictHalfLineTo01CLM z‖ := by
  filter_upwards [hνU.ucPaths] with z hz
  have : Nonempty ↑halfLineIndicatorClass := ⟨halfLineIndex 0⟩
  have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  apply le_antisymm
  · rw [lp.norm_eq_ciSup]
    refine ciSup_le fun i => ?_
    let t := halfLineIndexEquiv.symm i
    have hi : halfLineIndex t = i := halfLineIndexEquiv.apply_symm_apply i
    rw [← hi]
    let u : Set.Icc (0 : ℝ) 1 :=
      ⟨cdf uniform01 t, cdf_nonneg uniform01 t, cdf_le_one uniform01 t⟩
    have hsq : (distL2 uniform01 (halfLineIndicator t) (halfLineIndicator u.1)) ^ 2 = 0 := by
      rw [distL2_halfLine_sq', cdf_uniform01_mem u.2.1 u.2.2, sub_self, abs_zero]
    have hdist0 : distL2 uniform01 (halfLineIndicator t) (halfLineIndicator u.1) = 0 := by
      nlinarith [ENNReal.toReal_nonneg (a := eLpNorm' (halfLineIndicator t - halfLineIndicator u.1) 2 uniform01)]
    have hzu : z (halfLineIndex t) = z (halfLineIndex u.1) := by
      by_contra hne
      have habs : 0 < |z (halfLineIndex t) - z (halfLineIndex u.1)| :=
        abs_pos.mpr (sub_ne_zero.mpr hne)
      obtain ⟨δ, hδ, hzδ⟩ := hz _ habs
      have hlt := hzδ (halfLineIndex t) (halfLineIndex u.1) (by
        change distL2 uniform01 (halfLineIndicator t) (halfLineIndicator u.1) < δ
        rw [hdist0]; exact hδ)
      exact lt_irrefl _ hlt
    rw [hzu]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero (restrictHalfLineTo01CLM z) u
  · refine lp.norm_le_of_forall_le (norm_nonneg z) fun t => ?_
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero z (halfLineIndex t.1)

private lemma uniformBridge_ksFunctional_law_eq {Ω_W : Type*} [MeasurableSpace Ω_W]
    {P_W : Measure Ω_W} {W : ℝ≥0 → Ω_W → ℝ} (hW : IsBrownianReal W P_W)
    {νU : Measure (LinfF halfLineIndicatorClass)}
    (hνU : IsPBrownianBridge halfLineIndicatorClass uniform01 νU) :
    νU.map ksFunctional =
      P_W.map (fun ω => ⨆ t : Set.Icc (0 : ℝ) 1, |brownianBridgeFromBM W t ω|) := by
  have hbridge_eq : νU.map restrictHalfLineTo01CLM = P_W.map (brownianBridgePath01 W) :=
    uniform01_bridge_map_eq_bmBridgeLaw hW hνU
  have hpath_aem : AEMeasurable (brownianBridgePath01 W) P_W :=
    continuousToUnitLinfCLM.continuous.measurable.comp_aemeasurable
      (aemeasurable_brownianBridgeContinuousMap01 hW)
  have hnorm_law : (P_W.map (brownianBridgePath01 W)).map (fun y : UnitIntervalLinf => ‖y‖) =
      P_W.map (fun ω => ⨆ t : Set.Icc (0 : ℝ) 1, |brownianBridgeFromBM W t ω|) := by
    rw [AEMeasurable.map_map_of_aemeasurable continuous_norm.measurable.aemeasurable hpath_aem]
    apply Measure.map_congr
    have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
    filter_upwards [hW.cont] with ω hcont
    change ‖brownianBridgePath01 W ω‖ = ⨆ t : Set.Icc (0 : ℝ) 1, |brownianBridgeFromBM W t ω|
    rw [lp.norm_eq_ciSup]
    refine congrArg sSup (congrArg Set.range (funext fun t => ?_))
    rw [Real.norm_eq_abs, brownianBridgePath01_apply_of_cont W hcont t]
  change νU.map (fun z : LinfF halfLineIndicatorClass => ‖z‖) = _
  rw [Measure.map_congr (norm_eq_norm_restrict01_ae hνU)]
  change Measure.map ((fun y : UnitIntervalLinf => ‖y‖) ∘ restrictHalfLineTo01CLM) νU = _
  rw [← Measure.map_map continuous_norm.measurable restrictHalfLineTo01CLM.continuous.measurable,
    hbridge_eq, hnorm_law]

/-- PSE Theorem 18.9.
Uniform `[0, 1]` Empirical Process and Kolmogorov-Smirnov Asymptotic Distribution:
if `X : ℕ → Ξ → ℝ` are i.i.d. `U[0, 1]` (`uniform01`) random variables and
`W : ℝ≥0 → Ω_W → ℝ` is any standard Brownian motion (`IsBrownianReal W P_W`) with associated
Brownian bridge `B(t) = W(t) - t W(1)` on `[0, 1]`, then:
1. The `[0, 1]` empirical process `t ↦ √n (F_n(t) - t)` converges weakly in outer expectation
   in `ℓ^∞([0, 1])` (`UnitIntervalLinf`) to the law of `B`, and
2. The Kolmogorov-Smirnov statistic `KS_n = sup_{t ∈ ℝ} |√n (F_n(t) - F(t))|` (and likewise
   `sup_{t ∈ [0, 1]} |√n (F_n(t) - t)|`) converges weakly in outer expectation to the law of
   `sup_{t ∈ [0, 1]} |B(t)|` under `P_W`. -/
theorem theorem_18_9
    {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (X : ℕ → Ξ → ℝ)
    (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X μ)
    (hX_ident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hX_law : μ.map (X 0) = uniform01)
    {Ω_W : Type*} [MeasurableSpace Ω_W] {P_W : Measure Ω_W} {W : ℝ≥0 → Ω_W → ℝ}
    (hW : IsBrownianReal W P_W) :
    WeakConvergesOuter (fun _ => μ)
      (fun n ξ => uniformEmpiricalProcess01 n (fun i : Fin n => X i.val ξ))
      (P_W.map (brownianBridgePath01 W)) ∧
    WeakConvergesOuter (fun _ => μ)
      (fun n ξ => kolmogorovSmirnovStatistic uniform01 n (fun i : Fin n => X i.val ξ))
      (P_W.map (fun ω => ⨆ t : Set.Icc (0 : ℝ) 1, |brownianBridgeFromBM W t ω|)) ∧
    WeakConvergesOuter (fun _ => μ)
      (fun n ξ => ⨆ t : Set.Icc (0 : ℝ) 1,
        |uniformEmpiricalProcess01 n (fun i : Fin n => X i.val ξ) t|)
      (P_W.map (fun ω => ⨆ t : Set.Icc (0 : ℝ) 1, |brownianBridgeFromBM W t ω|)) := by
  have : IsProbabilityMeasure P_W := hW.isGaussianProcess.isProbabilityMeasure
  obtain ⟨hΦ, hμ₀_prob, hY_meas, hY_indep, hY_ident, hY_law⟩ :=
    seqPushforward_iid μ uniform01 X hX_meas hX_indep hX_ident hX_law
  have : IsProbabilityMeasure (μ.map (seqMap X)) := hμ₀_prob
  obtain ⟨νU, hνU, hall⟩ := halfLine_isPDonskerWithBridge uniform01
  have : IsProbabilityMeasure νU := hνU.isProbabilityMeasure
  obtain ⟨hmem, hweak₀⟩ := hall (μ.map (seqMap X)) seqCoord hY_meas hY_indep hY_ident hY_law
  have hbridge_eq : νU.map restrictHalfLineTo01CLM = P_W.map (brownianBridgePath01 W) :=
    uniform01_bridge_map_eq_bmBridgeLaw hW hνU
  have hpath_aem : AEMeasurable (brownianBridgePath01 W) P_W :=
    continuousToUnitLinfCLM.continuous.measurable.comp_aemeasurable
      (aemeasurable_brownianBridgeContinuousMap01 hW)
  have hm01 : WeakConvergesOuter (fun _ => μ.map (seqMap X))
      (fun n ω => uniformEmpiricalProcess01 n (fun i : Fin n => seqCoord i.val ω))
      (P_W.map (brownianBridgePath01 W)) := by
    have hm := hweak₀.continuous_comp restrictHalfLineTo01CLM.continuous
    rw [hbridge_eq] at hm
    have hpath_eq : (fun n => restrictHalfLineTo01CLM ∘ fun ω =>
        empiricalProcessLinf (fun i : Fin n => seqCoord i.val ω) (hmem n ω)) =
        fun n ω => uniformEmpiricalProcess01 n (fun i : Fin n => seqCoord i.val ω) := by
      funext n ω; apply lp.ext; funext t
      change empiricalProcess uniform01 n (fun i : Fin n => seqCoord i.val ω) (halfLineIndicator t.1) = _
      rw [empiricalProcess_halfLine_eq uniform01 n _ t.1,
        cdf_uniform01_mem t.2.1 t.2.2]
      rfl
    rwa [hpath_eq] at hm
  refine ⟨?_, ?_, ?_⟩
  · have hp := weakConvergesOuter_comp_measurable μ hΦ hm01
    have heq : (fun n ξ =>
          uniformEmpiricalProcess01 n (fun i : Fin n => seqCoord i.val (seqMap X ξ))) =
        fun n ξ => uniformEmpiricalProcess01 n (fun i : Fin n => X i.val ξ) := by
      funext n ξ
      exact congrArg (uniformEmpiricalProcess01 n) rfl
    rwa [heq] at hp
  · -- `kolmogorovSmirnovStatistic = sup_{t ∈ ℝ} |ν_n(t)|`
    obtain ⟨νK, hνK, hks₀⟩ :=
      kolmogorovSmirnov_weakConvergesOuter (μ.map (seqMap X)) uniform01 seqCoord
        hY_meas hY_indep hY_ident hY_law
    have hcdf_cont : Continuous (cdf uniform01) := by
      have hcdf_eq : (cdf uniform01 : ℝ → ℝ) = fun t : ℝ => max 0 (min t 1) := by
        funext t
        by_cases ht0 : t < 0
        · have hmono := monotone_cdf uniform01 ht0.le
          rw [cdf_uniform01_mem le_rfl zero_le_one] at hmono
          rw [le_antisymm hmono (cdf_nonneg uniform01 t)]
          simp [ht0.le]
        · have h0t : 0 ≤ t := le_of_not_gt ht0
          by_cases ht1 : t ≤ 1
          · rw [cdf_uniform01_mem h0t ht1]; simp [h0t, ht1]
          · have h1t : 1 ≤ t := (lt_of_not_ge ht1).le
            have hmono := monotone_cdf uniform01 h1t
            rw [cdf_uniform01_mem zero_le_one le_rfl] at hmono
            rw [le_antisymm (cdf_le_one uniform01 t) hmono]
            simp [h1t]
      rw [hcdf_eq]
      exact continuous_const.max (continuous_id.min continuous_const)
    have hlaw_eq : νK.map ksFunctional =
        P_W.map (fun ω => ⨆ t : Set.Icc (0 : ℝ) 1, |brownianBridgeFromBM W t ω|) := by
      rw [continuousCDF_ks_limit_law_eq_uniform uniform01 hcdf_cont hνK hνU,
        uniformBridge_ksFunctional_law_eq hW hνU]
    rw [hlaw_eq] at hks₀
    have hp := weakConvergesOuter_comp_measurable μ hΦ hks₀
    have heq : (fun n ξ =>
          kolmogorovSmirnovStatistic uniform01 n (fun i : Fin n => seqCoord i.val (seqMap X ξ))) =
        fun n ξ => kolmogorovSmirnovStatistic uniform01 n (fun i : Fin n => X i.val ξ) := by
      funext n ξ
      exact congrArg (kolmogorovSmirnovStatistic uniform01 n) rfl
    rwa [heq] at hp
  · -- `sup_{t ∈ [0, 1]} |ν_n(t)|`
    have : IsProbabilityMeasure (P_W.map (brownianBridgePath01 W)) :=
      (Measure.isProbabilityMeasure_map_iff hpath_aem).mpr inferInstance
    have hks01 := hm01.continuous_comp continuous_norm
    have hnorm_law : (P_W.map (brownianBridgePath01 W)).map (fun y : UnitIntervalLinf => ‖y‖) =
        P_W.map (fun ω => ⨆ t : Set.Icc (0 : ℝ) 1, |brownianBridgeFromBM W t ω|) := by
      rw [AEMeasurable.map_map_of_aemeasurable continuous_norm.measurable.aemeasurable hpath_aem]
      apply Measure.map_congr
      have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
      filter_upwards [hW.cont] with ω hcont
      change ‖brownianBridgePath01 W ω‖ = ⨆ t : Set.Icc (0 : ℝ) 1, |brownianBridgeFromBM W t ω|
      rw [lp.norm_eq_ciSup]
      refine congrArg sSup (congrArg Set.range (funext fun t => ?_))
      rw [Real.norm_eq_abs, brownianBridgePath01_apply_of_cont W hcont t]
    rw [hnorm_law] at hks01
    have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
    have hp := weakConvergesOuter_comp_measurable μ hΦ hks01
    have hsup_eq : (fun n ξ =>
          ((fun y : UnitIntervalLinf => ‖y‖) ∘ fun ω =>
            uniformEmpiricalProcess01 n (fun i : Fin n => seqCoord i.val ω)) (seqMap X ξ)) =
        fun n ξ => ⨆ t : Set.Icc (0 : ℝ) 1,
          |uniformEmpiricalProcess01 n (fun i : Fin n => X i.val ξ) t| := by
      funext n ξ
      have hu : uniformEmpiricalProcess01 n (fun i : Fin n => seqCoord i.val (seqMap X ξ)) =
          uniformEmpiricalProcess01 n (fun i : Fin n => X i.val ξ) :=
        congrArg (uniformEmpiricalProcess01 n) rfl
      dsimp only [Function.comp_apply]
      rw [hu, lp.norm_eq_ciSup]
      exact congrArg sSup (congrArg Set.range (funext fun _ => Real.norm_eq_abs _))
    rwa [hsup_eq] at hp

/-- PSE Theorem 18.9.
Distribution-free Kolmogorov-Smirnov asymptotic distribution for any real probability law `P`
with continuous distribution function `F = cdf P`: `KS_n = sup_t |√n (F_n(t) - F(t))|` converges
weakly in outer expectation to `sup_{t ∈ [0, 1]} |W(t) - t W(1)|`. -/
theorem theorem_18_9_continuous_ks
    {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (P : Measure ℝ) [IsProbabilityMeasure P] (hF : Continuous (cdf P))
    (X : ℕ → Ξ → ℝ)
    (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X μ)
    (hX_ident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hX_law : μ.map (X 0) = P)
    {Ω_W : Type*} [MeasurableSpace Ω_W] {P_W : Measure Ω_W} {W : ℝ≥0 → Ω_W → ℝ}
    (hW : IsBrownianReal W P_W) :
    WeakConvergesOuter (fun _ => μ)
      (fun n ξ => kolmogorovSmirnovStatistic P n (fun i : Fin n => X i.val ξ))
      (P_W.map (fun ω => ⨆ t : Set.Icc (0 : ℝ) 1, |brownianBridgeFromBM W t ω|)) := by
  obtain ⟨hΦ, hμ₀_prob, hY_meas, hY_indep, hY_ident, hY_law⟩ :=
    seqPushforward_iid μ P X hX_meas hX_indep hX_ident hX_law
  have : IsProbabilityMeasure (μ.map (seqMap X)) := hμ₀_prob
  obtain ⟨νP, hνP, hks₀⟩ :=
    kolmogorovSmirnov_weakConvergesOuter (μ.map (seqMap X)) P seqCoord
      hY_meas hY_indep hY_ident hY_law
  obtain ⟨νU, hνU, -⟩ := halfLine_isPDonskerWithBridge uniform01
  have hlaw_eq : νP.map ksFunctional =
      P_W.map (fun ω => ⨆ t : Set.Icc (0 : ℝ) 1, |brownianBridgeFromBM W t ω|) := by
    rw [continuousCDF_ks_limit_law_eq_uniform P hF hνP hνU,
      uniformBridge_ksFunctional_law_eq hW hνU]
  rw [hlaw_eq] at hks₀
  have hp := weakConvergesOuter_comp_measurable μ hΦ hks₀
  have heq : (fun n ξ =>
        kolmogorovSmirnovStatistic P n (fun i : Fin n => seqCoord i.val (seqMap X ξ))) =
      fun n ξ => kolmogorovSmirnovStatistic P n (fun i : Fin n => X i.val ξ) := by
    funext n ξ
    exact congrArg (kolmogorovSmirnovStatistic P n) rfl
  rwa [heq] at hp

/-- PSE Theorem 18.9.
`theorem_18_9` under the i.i.d. assumptions only (no `Measurable (X i)` assumption):
the `[0, 1]` empirical process converges to the law of `W(t) - t W(1)` and both forms of the
Kolmogorov-Smirnov statistic converge to the law of `sup_{t ∈ [0, 1]} |W(t) - t W(1)|`. -/
theorem theorem_18_9_of_aemeasurable
    {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (X : ℕ → Ξ → ℝ)
    (hX_indep : iIndepFun X μ)
    (hX_ident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hX_law : μ.map (X 0) = uniform01)
    {Ω_W : Type*} [MeasurableSpace Ω_W] {P_W : Measure Ω_W} {W : ℝ≥0 → Ω_W → ℝ}
    (hW : IsBrownianReal W P_W) :
    WeakConvergesOuter (fun _ => μ)
      (fun n ξ => uniformEmpiricalProcess01 n (fun i : Fin n => X i.val ξ))
      (P_W.map (brownianBridgePath01 W)) ∧
    WeakConvergesOuter (fun _ => μ)
      (fun n ξ => kolmogorovSmirnovStatistic uniform01 n (fun i : Fin n => X i.val ξ))
      (P_W.map (fun ω => ⨆ t : Set.Icc (0 : ℝ) 1, |brownianBridgeFromBM W t ω|)) ∧
    WeakConvergesOuter (fun _ => μ)
      (fun n ξ => ⨆ t : Set.Icc (0 : ℝ) 1,
        |uniformEmpiricalProcess01 n (fun i : Fin n => X i.val ξ) t|)
      (P_W.map (fun ω => ⨆ t : Set.Icc (0 : ℝ) 1, |brownianBridgeFromBM W t ω|)) := by
  have hX_aem : ∀ i, AEMeasurable (X i) μ := fun i => (hX_ident i).aemeasurable_fst
  let X' : ℕ → Ξ → ℝ := fun i => (hX_aem i).mk (X i)
  have hX'_meas : ∀ i, Measurable (X' i) := fun i => (hX_aem i).measurable_mk
  have hX'_ae : ∀ i, X i =ᵐ[μ] X' i := fun i => (hX_aem i).ae_eq_mk
  have hae_all : ∀ᵐ ξ ∂μ, ∀ i : ℕ, X i ξ = X' i ξ := ae_all_iff.mpr hX'_ae
  have hindep' : iIndepFun X' μ := (iIndepFun_congr hX'_ae).mp hX_indep
  have hident' : ∀ i, IdentDistrib (X' i) (X' 0) μ μ := fun i =>
    ((IdentDistrib.of_ae_eq (hX'_meas i).aemeasurable (hX'_ae i).symm).trans (hX_ident i)).trans
      (IdentDistrib.of_ae_eq (hX_aem 0) (hX'_ae 0))
  have hlaw' : μ.map (X' 0) = uniform01 := by
    rw [← Measure.map_congr (hX'_ae 0), hX_law]
  have hfun : ∀ n : ℕ, ∀ᵐ ξ ∂μ, (fun i : Fin n => X i.val ξ) = fun i : Fin n => X' i.val ξ :=
    fun n => by
      filter_upwards [hae_all] with ξ hξ
      exact funext fun i => hξ i.val
  obtain ⟨h1, h2, h3⟩ := theorem_18_9 μ X' hX'_meas hindep' hident' hlaw' hW
  refine ⟨theorem_18_8_weakConvergesOuter_congr_ae μ (fun n => ?_) h1,
    theorem_18_8_weakConvergesOuter_congr_ae μ (fun n => ?_) h2,
    theorem_18_8_weakConvergesOuter_congr_ae μ (fun n => ?_) h3⟩ <;>
  · filter_upwards [hfun n] with ξ hξ
    simp only [hξ]

/-- PSE Theorem 18.9.
`theorem_18_9_continuous_ks` under the i.i.d. assumptions only (no
`Measurable (X i)` assumption): for continuous `F = cdf P`, `KS_n` converges to the law of
`sup_{t ∈ [0, 1]} |W(t) - t W(1)|`. -/
theorem theorem_18_9_continuous_ks_of_aemeasurable
    {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (P : Measure ℝ) [IsProbabilityMeasure P] (hF : Continuous (cdf P))
    (X : ℕ → Ξ → ℝ)
    (hX_indep : iIndepFun X μ)
    (hX_ident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hX_law : μ.map (X 0) = P)
    {Ω_W : Type*} [MeasurableSpace Ω_W] {P_W : Measure Ω_W} {W : ℝ≥0 → Ω_W → ℝ}
    (hW : IsBrownianReal W P_W) :
    WeakConvergesOuter (fun _ => μ)
      (fun n ξ => kolmogorovSmirnovStatistic P n (fun i : Fin n => X i.val ξ))
      (P_W.map (fun ω => ⨆ t : Set.Icc (0 : ℝ) 1, |brownianBridgeFromBM W t ω|)) := by
  have hX_aem : ∀ i, AEMeasurable (X i) μ := fun i => (hX_ident i).aemeasurable_fst
  let X' : ℕ → Ξ → ℝ := fun i => (hX_aem i).mk (X i)
  have hX'_meas : ∀ i, Measurable (X' i) := fun i => (hX_aem i).measurable_mk
  have hX'_ae : ∀ i, X i =ᵐ[μ] X' i := fun i => (hX_aem i).ae_eq_mk
  have hae_all : ∀ᵐ ξ ∂μ, ∀ i : ℕ, X i ξ = X' i ξ := ae_all_iff.mpr hX'_ae
  have hindep' : iIndepFun X' μ := (iIndepFun_congr hX'_ae).mp hX_indep
  have hident' : ∀ i, IdentDistrib (X' i) (X' 0) μ μ := fun i =>
    ((IdentDistrib.of_ae_eq (hX'_meas i).aemeasurable (hX'_ae i).symm).trans (hX_ident i)).trans
      (IdentDistrib.of_ae_eq (hX_aem 0) (hX'_ae 0))
  have hlaw' : μ.map (X' 0) = P := by
    rw [← Measure.map_congr (hX'_ae 0), hX_law]
  refine theorem_18_8_weakConvergesOuter_congr_ae μ (fun n => ?_)
    (theorem_18_9_continuous_ks μ P hF X' hX'_meas hindep' hident' hlaw' hW)
  filter_upwards [hae_all] with ξ hξ
  have hfun : (fun i : Fin n => X i.val ξ) = fun i : Fin n => X' i.val ξ :=
    funext fun i => hξ i.val
  simp only [hfun]

end Hansen_PSE.Ch18
