import Hansen_PSE.Common.StudentT
import Hansen_PSE.Ch13.SizePowerAndExactT
import Hansen_PSE.Ch13.LikelihoodRatioTests
import StatLean.HypothesisTesting.LikelihoodMethods.TrinityChiSquared
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
PSE Chapter 14: Likelihood-Ratio Affine Specialization and Implicit Null Chart.

Defines `sampleLogLik`, `profileLRStat`, `restrictedScoreTransform`, and
`IsRestrictedAsymptoticallyLinear`, proves the affine likelihood-ratio specialization
`result_14_8_likelihood_ratio_confidence_affine` via
`StatLean.HypothesisTesting.logLR_tendsto_chiSquared_affine`, and establishes the implicit-function
null chart `exists_implicit_null_chart` and tangent Fisher-information projection identity
`restrictedScoreTransform_eq_B_JB_inv` for Result 14.8 of Hansen (2022), *Probability and
Statistics for Economists*, Chapter 14.
-/

set_option autoImplicit false

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Real
open AsymptoticStatistics AsymptoticStatistics.AsymptoticRepresentation
open StatLean.HypothesisTesting
open scoped ENNReal NNReal Topology RealInnerProductSpace Matrix

namespace Hansen_PSE.Ch14

/-- PSE Result (14.8 likelihood-ratio confidence interval).
Sample log-likelihood `ℓ_n(β) = ∑_{i < n} log f(ω_i | β)` of an i.i.d. sample `ω : Fin n → 𝓧`
in a parametric family `M`. -/
def sampleLogLik {𝓧 : Type*} [MeasurableSpace 𝓧] {k : ℕ}
    (M : ParametricFamily 𝓧 (EuclideanSpace ℝ (Fin k)))
    (n : ℕ) (ω : Fin n → 𝓧) (β : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ∑ i : Fin n, Real.log (M.density β (ω i))

/-- PSE Result (14.8 likelihood-ratio confidence interval).
Profile likelihood-ratio statistic
`LR_n(θ) = 2 * (sup_{β ∈ B_set} ℓ_n(β) - sup_{β ∈ B_set, h(β) = θ} ℓ_n(β))`
for testing or inverting a scalar parameter `θ = h(β)`. -/
def profileLRStat {𝓧 : Type*} [MeasurableSpace 𝓧] {k : ℕ}
    (M : ParametricFamily 𝓧 (EuclideanSpace ℝ (Fin k)))
    (B_set : Set (EuclideanSpace ℝ (Fin k)))
    (h : EuclideanSpace ℝ (Fin k) → ℝ)
    (n : ℕ) (θ : ℝ) (ω : Fin n → 𝓧) : ℝ :=
  2 * (sSup (sampleLogLik M n ω '' B_set) -
    sSup (sampleLogLik M n ω '' {β ∈ B_set | h β = θ}))

/-- PSE Result (14.8 likelihood-ratio confidence interval).
Constrained efficient score-to-parameter map under scalar local linearization `h'`:
`z ↦ J⁻¹ z - (⟪g₀, J⁻¹ z⟫ / ⟪g₀, J⁻¹ g₀⟫) • J⁻¹ g₀`, where `g₀` is the Riesz gradient of `h'`
(`∀ u, ⟪g₀, u⟫ = h' u`). -/
def restrictedScoreTransform {k : ℕ}
    (J : Matrix (Fin k) (Fin k) ℝ)
    (h' : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ)
    (z : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k) :=
  let g₀ : EuclideanSpace ℝ (Fin k) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin k))).symm h'
  mulVecE J⁻¹ z - (⟪g₀, mulVecE J⁻¹ z⟫ / ⟪g₀, mulVecE J⁻¹ g₀⟫) • mulVecE J⁻¹ g₀

/-- PSE Result (14.8 likelihood-ratio confidence interval).
Asymptotic linearity (constrained efficiency) of a restricted estimator sequence `est₀` for the
null manifold `{β | h(β) = h(β₀)}` with local derivative `h'` at `β₀`:
`√n (est₀_n - β₀) = restrictedScoreTransform J h' (scoreSum ℓ n) + o_{P_{β₀}^n}(1)`. -/
def IsRestrictedAsymptoticallyLinear {𝓧 : Type*} [MeasurableSpace 𝓧] {k : ℕ}
    (M : ParametricFamily 𝓧 (EuclideanSpace ℝ (Fin k)))
    (μ : Measure 𝓧) (β₀ : EuclideanSpace ℝ (Fin k))
    (ℓ : 𝓧 → EuclideanSpace ℝ (Fin k))
    (J : Matrix (Fin k) (Fin k) ℝ)
    (h' : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ)
    (est₀ : ∀ n, (Fin n → 𝓧) → EuclideanSpace ℝ (Fin k)) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n : ℕ => (productMeasure M μ β₀ n).real
      {ω : Fin n → 𝓧 |
        ε ≤ ‖Real.sqrt n • (est₀ n ω - β₀) -
          restrictedScoreTransform J h' (scoreSum ℓ n ω)‖})
      atTop (𝓝 0)

private lemma chiSquared_one_cdf_quantile {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let q := StatLean.HypothesisTesting.quantile
      (⇑(ProbabilityTheory.cdf (Hansen_PSE.Common.chiSquared 1))) (1 - α)
    (Hansen_PSE.Common.chiSquared 1).real (Iic q) = 1 - α := by
  dsimp only
  set ν : Measure ℝ := Hansen_PSE.Common.chiSquared 1
  set F : ℝ → ℝ := ⇑(ProbabilityTheory.cdf ν)
  set q : ℝ := StatLean.HypothesisTesting.quantile F (1 - α)
  have hcont : Continuous (ProbabilityTheory.cdf ν) :=
    Hansen_PSE.Common.continuous_cdf_chiSqReal (by norm_num : (0 : ℝ) < (1 : ℕ))
  have hFcdf : StatLean.HypothesisTesting.IsCDF F := by
    have heq : F = fun x => (ν (Iic x)).toReal := by
      funext x
      change ProbabilityTheory.cdf ν x = _
      rw [ProbabilityTheory.cdf_eq_real, measureReal_def]
    rw [heq]
    exact StatLean.HypothesisTesting.isCDF_toReal_measure_Iic ν
  have hFq := StatLean.HypothesisTesting.cdf_quantile_eq hFcdf hcont (p := 1 - α)
    (by linarith) (by linarith)
  change ν.real (Iic q) = 1 - α
  rw [← ProbabilityTheory.cdf_eq_real]
  exact hFq

/-- PSE Result (14.8 likelihood-ratio confidence interval).
Portmanteau upper-tail nonrejection probability convergence under `χ²_1` weak convergence:
if `T n` converges weakly to `chiSquared 1` under `P n`, then `(P n).real {ω | T n ω ≤ q_{1-α}}`
converges to `1 - α`. -/
lemma tendsto_probReal_Iic_chiSquared_one
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    {T : ∀ n, Ω n → ℝ} (hTm : ∀ n, Measurable (T n))
    (hwc : WeakConverges (fun n => (P n).map (T n)) (Hansen_PSE.Common.chiSquared 1))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let q := StatLean.HypothesisTesting.quantile
      (⇑(ProbabilityTheory.cdf (Hansen_PSE.Common.chiSquared 1))) (1 - α)
    Tendsto (fun n => (P n).real {ω | T n ω ≤ q}) atTop (𝓝 (1 - α)) := by
  dsimp only
  set ν : Measure ℝ := Hansen_PSE.Common.chiSquared 1
  set q : ℝ := StatLean.HypothesisTesting.quantile (⇑(ProbabilityTheory.cdf ν)) (1 - α)
  let μs : ℕ → ProbabilityMeasure ℝ := fun n =>
    ⟨(P n).map (T n),
      ⟨by rw [Measure.map_apply (hTm n) MeasurableSet.univ, preimage_univ, measure_univ]⟩⟩
  let μ_lim : ProbabilityMeasure ℝ := ⟨ν, inferInstance⟩
  have hpm_lim : Tendsto μs atTop (𝓝 μ_lim) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    exact hwc f
  have hbdry : ν (frontier (Iic q)) = 0 := by
    rw [frontier_Iic]
    exact measure_singleton q
  have hpm := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hpm_lim hbdry
  have hreal := (ENNReal.tendsto_toReal (measure_ne_top ν (Iic q))).comp hpm
  rw [← measureReal_def, chiSquared_one_cdf_quantile hα0 hα1] at hreal
  refine hreal.congr fun n => ?_
  change (((P n).map (T n)) (Iic q)).toReal = (P n).real {ω | T n ω ≤ q}
  rw [Measure.map_apply (hTm n) measurableSet_Iic, measureReal_def]
  rfl

/-- PSE Result (14.8 likelihood-ratio confidence interval).
Affine-constraint specialization directly wrapping
`StatLean.HypothesisTesting.logLR_tendsto_chiSquared_affine` (`p = 1`) and Portmanteau: under an
injective `(k - 1)`-dimensional affine chart `β = a + B γ` through `β₀ = a + B γ₀`, the likelihood
ratio statistic converges in law to `χ²_1` and its nonrejection probability at `q_{1-α}(χ²_1)`
converges to `1 - α`. -/
theorem result_14_8_likelihood_ratio_confidence_affine
    {𝓧 : Type*} [MeasurableSpace 𝓧] {k m : ℕ}
    (M : ParametricFamily 𝓧 (EuclideanSpace ℝ (Fin k))) (μ : Measure 𝓧) [SigmaFinite μ]
    (hPDF : IsPDFOf M μ)
    (hjoint : Measurable (Function.uncurry M.density))
    (hdim : m + 1 = k)
    (a : EuclideanSpace ℝ (Fin k))
    (B : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (hB : Function.Injective B)
    (γ₀ : EuclideanSpace ℝ (Fin m)) (β₀ : EuclideanSpace ℝ (Fin k)) (hβ₀ : β₀ = a + B γ₀)
    (hsupp : ∀ (β : EuclideanSpace ℝ (Fin k)) (x : 𝓧),
      M.density β₀ x ≠ 0 → M.density β x ≠ 0)
    (ℓ : 𝓧 → EuclideanSpace ℝ (Fin k)) (hℓ : Measurable ℓ)
    (hDQM : DifferentiableQuadraticMean M μ β₀ ℓ)
    (J : Matrix (Fin k) (Fin k) ℝ) (hJ_pd : J.PosDef)
    (hJ : ∀ u v : EuclideanSpace ℝ (Fin k),
      fisherInformation M μ β₀ ℓ u v = ⟪u, mulVecE J v⟫)
    (ℓB : 𝓧 → EuclideanSpace ℝ (Fin m))
    (hℓB : ℓB = fun x => ContinuousLinearMap.adjoint B (ℓ x))
    (JB : Matrix (Fin m) (Fin m) ℝ)
    (hJB : ∀ u v : EuclideanSpace ℝ (Fin m),
      fisherInformation (restrictFamily M a B) μ γ₀ ℓB u v = ⟪u, mulVecE JB v⟫)
    (est : ∀ n, (Fin n → 𝓧) → EuclideanSpace ℝ (Fin k)) (hest : ∀ n, Measurable (est n))
    (hlin : IsAsymptoticallyLinear M μ β₀ ℓ J est)
    (est₀ : ∀ n, (Fin n → 𝓧) → EuclideanSpace ℝ (Fin m)) (hest₀ : ∀ n, Measurable (est₀ n))
    (hlin₀ : IsAsymptoticallyLinear (restrictFamily M a B) μ γ₀ ℓB JB est₀)
    (Menv : 𝓧 → ℝ) (hMenv_meas : Measurable Menv)
    (hMenv_int : Integrable Menv (μ.withDensity fun x => ENNReal.ofReal (M.density β₀ x)))
    (δ : ℝ) (hδ : 0 < δ)
    (henv : ∀ β β' : EuclideanSpace ℝ (Fin k), ‖β - β₀‖ ≤ δ → ‖β' - β₀‖ ≤ δ → ∀ x : 𝓧,
      |Real.log (M.density β x / M.density β₀ x)
          - Real.log (M.density β' x / M.density β₀ x) - ⟪β - β', ℓ x⟫|
        ≤ Menv x * (‖β - β₀‖ + ‖β' - β₀‖) * ‖β - β'‖)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let LR := fun n => logLRStatistic M est (fun n ω => a + B (est₀ n ω)) n
    let q := StatLean.HypothesisTesting.quantile
      (⇑(ProbabilityTheory.cdf (Hansen_PSE.Common.chiSquared 1))) (1 - α)
    WeakConverges (fun n => (productMeasure M μ β₀ n).map (LR n))
        (Hansen_PSE.Common.chiSquared 1) ∧
      Tendsto (fun n => (productMeasure M μ β₀ n).real {ω | LR n ω ≤ q})
        atTop (𝓝 (1 - α)) := by
  dsimp only
  have : ∀ (β : EuclideanSpace ℝ (Fin k)) (n : ℕ),
      IsProbabilityMeasure (productMeasure M μ β n) :=
    fun β n => productMeasure_isProbabilityMeasure M μ hPDF β n
  have hPDF_B : IsPDFOf (restrictFamily M a B) μ :=
    ⟨fun _ => hPDF.density_integral_eq_one _, fun _ => hPDF.density_integrable _⟩
  have : ∀ (γ : EuclideanSpace ℝ (Fin m)) (n : ℕ),
      IsProbabilityMeasure (productMeasure (restrictFamily M a B) μ γ n) :=
    fun γ n => productMeasure_isProbabilityMeasure (restrictFamily M a B) μ hPDF_B γ n
  have hchi_eq : StatLean.MultipleTesting.chiSquared 1 = Hansen_PSE.Common.chiSquared 1 := rfl
  have hwc : WeakConverges
      (fun n => (productMeasure M μ β₀ n).map
        (logLRStatistic M est (fun n ω => a + B (est₀ n ω)) n))
      (Hansen_PSE.Common.chiSquared 1) := by
    rw [← hchi_eq]
    exact logLR_tendsto_chiSquared_affine M μ hPDF hjoint hdim zero_lt_one
      a B hB γ₀ β₀ hβ₀ hsupp ℓ hℓ hDQM J hJ_pd hJ ℓB hℓB JB hJB
      est hest hlin est₀ hest₀ hlin₀ Menv hMenv_meas hMenv_int δ hδ henv
  have hLR_meas : ∀ n, Measurable (logLRStatistic M est (fun n ω => a + B (est₀ n ω)) n) := by
    intro n
    unfold logLRStatistic
    refine Measurable.const_mul (Finset.univ.measurable_sum fun i _ => ?_) 2
    refine Measurable.log (Measurable.div ?_ ?_)
    · exact hjoint.comp ((hest n).prodMk (measurable_pi_apply i))
    · exact hjoint.comp (((B.continuous.measurable.comp (hest₀ n)).const_add a).prodMk
        (measurable_pi_apply i))
  exact ⟨hwc, tendsto_probReal_Iic_chiSquared_one
    (fun n => productMeasure M μ β₀ n) hLR_meas hwc hα0 hα1⟩

private lemma surjective_of_clm_to_real_ne_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h' : E →L[ℝ] ℝ} (hne : h' ≠ 0) :
    LinearMap.range (h' : E →ₗ[ℝ] ℝ) = ⊤ := by
  have hex : ∃ v : E, h' v ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (ContinuousLinearMap.ext hall)
  obtain ⟨v, hv⟩ := hex
  rw [LinearMap.range_eq_top]
  intro r
  refine ⟨(r / h' v) • v, ?_⟩
  simp [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]

/-- PSE Result (14.8 likelihood-ratio confidence interval).
A nonzero continuous linear functional on `EuclideanSpace ℝ (Fin k)` forces `0 < k`. -/
lemma pos_of_clm_euclidean_ne_zero {k : ℕ}
    {h' : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ} (hne : h' ≠ 0) :
    0 < k := by
  by_contra hk0
  have hk : k = 0 := Nat.eq_zero_of_not_pos hk0
  subst hk
  apply hne
  ext v
  have hv0 : v = 0 := Subsingleton.elim v 0
  simp [hv0]

private lemma finrank_ker_clm_to_real {k : ℕ}
    {h' : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ} (hne : h' ≠ 0) :
    Module.finrank ℝ (LinearMap.ker (h' : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] ℝ)) = k - 1 := by
  have hsurj : LinearMap.range (h' : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] ℝ) = ⊤ :=
    surjective_of_clm_to_real_ne_zero hne
  have hdim := LinearMap.finrank_range_add_finrank_ker (h' : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] ℝ)
  rw [hsurj, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at hdim
  omega

/-- PSE Result (14.8 likelihood-ratio confidence interval).
Implicit-function local chart (`HasStrictFDerivAt.implicitToOpenPartialHomeomorph`): if
`β₀ ∈ interior B_set` and `HasStrictFDerivAt h h' β₀` with `h' ≠ 0`, there exist an isometric
linear map `B : EuclideanSpace ℝ (Fin (k - 1)) →L[ℝ] EuclideanSpace ℝ (Fin k)` with range
`ker h'` and a local parameterization `φ : EuclideanSpace ℝ (Fin (k - 1)) → EuclideanSpace ℝ (Fin k)`
such that `φ 0 = β₀`, `HasStrictFDerivAt φ B 0`, `∀ᶠ γ in 𝓝 0, φ γ ∈ B_set ∧ h (φ γ) = h β₀`,
and `∀ᶠ β in 𝓝 β₀, h β = h β₀ → ∃ γ, φ γ = β`. -/
theorem exists_implicit_null_chart {k : ℕ}
    {B_set : Set (EuclideanSpace ℝ (Fin k))}
    {β₀ : EuclideanSpace ℝ (Fin k)} (hβ₀_int : β₀ ∈ interior B_set)
    {h : EuclideanSpace ℝ (Fin k) → ℝ}
    {h' : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ}
    (hh_deriv : HasStrictFDerivAt h h' β₀) (hh'_ne : h' ≠ 0) :
    ∃ (B : EuclideanSpace ℝ (Fin (k - 1)) →L[ℝ] EuclideanSpace ℝ (Fin k))
      (φ : EuclideanSpace ℝ (Fin (k - 1)) → EuclideanSpace ℝ (Fin k)),
      Isometry B ∧
      LinearMap.range (B : EuclideanSpace ℝ (Fin (k - 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin k)) =
        LinearMap.ker (h' : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] ℝ) ∧
      φ 0 = β₀ ∧
      HasStrictFDerivAt φ B 0 ∧
      (∀ᶠ γ in 𝓝 0, φ γ ∈ B_set ∧ h (φ γ) = h β₀) ∧
      (∀ᶠ β in 𝓝 β₀, h β = h β₀ → ∃ γ, φ γ = β) := by
  let K_sub : Submodule ℝ (EuclideanSpace ℝ (Fin k)) :=
    LinearMap.ker (h' : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] ℝ)
  have hh'_surj : LinearMap.range (h' : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] ℝ) = ⊤ :=
    surjective_of_clm_to_real_ne_zero hh'_ne
  have hfin_ker : Module.finrank ℝ K_sub = Fintype.card (Fin (k - 1)) := by
    rw [Fintype.card_fin]
    exact finrank_ker_clm_to_real hh'_ne
  let b_ker : OrthonormalBasis (Fin (k - 1)) ℝ K_sub :=
    stdOrthonormalBasis ℝ K_sub |>.reindex (Fintype.equivOfCardEq (by simp [hfin_ker]))
  let e_ker : EuclideanSpace ℝ (Fin (k - 1)) ≃ₗᵢ[ℝ] K_sub := b_ker.repr.symm
  let B : EuclideanSpace ℝ (Fin (k - 1)) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    K_sub.subtypeL.comp e_ker.toLinearIsometry.toContinuousLinearMap
  have hB_iso : Isometry B :=
    (Isometry.of_dist_eq fun x y => rfl).comp e_ker.isometry
  have hB_range :
      LinearMap.range (B : EuclideanSpace ℝ (Fin (k - 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin k)) =
        K_sub := by
    ext v
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, B,
      ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype]
    constructor
    · rintro ⟨γ, rfl⟩
      exact (e_ker γ).2
    · intro hv
      refine ⟨e_ker.symm ⟨v, hv⟩, ?_⟩
      simp
  let Ψ := hh_deriv.implicitToOpenPartialHomeomorph h h' hh'_surj
  let φ_ker : K_sub → EuclideanSpace ℝ (Fin k) :=
    hh_deriv.implicitFunction h h' hh'_surj (h β₀)
  let φ : EuclideanSpace ℝ (Fin (k - 1)) → EuclideanSpace ℝ (Fin k) :=
    fun γ => φ_ker (e_ker γ)
  have hφ0 : φ 0 = β₀ := by
    simp [φ, φ_ker, map_zero]
  have hφ_deriv : HasStrictFDerivAt φ B 0 := by
    have h1 : HasStrictFDerivAt φ_ker K_sub.subtypeL (e_ker 0) := by
      rw [map_zero]
      exact hh_deriv.to_implicitFunction hh'_surj
    have h2 : HasStrictFDerivAt e_ker e_ker.toLinearIsometry.toContinuousLinearMap 0 :=
      e_ker.toLinearIsometry.toContinuousLinearMap.hasStrictFDerivAt
    exact h1.comp 0 h2
  have hφ_ev : ∀ᶠ γ in 𝓝 (0 : EuclideanSpace ℝ (Fin (k - 1))), φ γ ∈ B_set ∧ h (φ γ) = h β₀ := by
    have hcont_φ : ContinuousAt φ 0 := hφ_deriv.continuousAt
    have hB_ev : ∀ᶠ γ in 𝓝 0, φ γ ∈ B_set := by
      have h1 : interior B_set ∈ 𝓝 β₀ := isOpen_interior.mem_nhds hβ₀_int
      rw [← hφ0] at h1
      exact (hcont_φ.eventually h1).mono fun _ hγ => interior_subset hγ
    have hh_ev_prod := hh_deriv.map_implicitFunction_eq hh'_surj
    have hprod_cont : ContinuousAt (fun γ : EuclideanSpace ℝ (Fin (k - 1)) => (h β₀, e_ker γ)) 0 :=
      continuousAt_const.prodMk e_ker.continuous.continuousAt
    have hh_ev : ∀ᶠ γ in 𝓝 0, h (φ γ) = h β₀ :=
      hprod_cont.eventually (by simpa using hh_ev_prod)
    exact hB_ev.and hh_ev
  have hsurj_ev : ∀ᶠ β in 𝓝 β₀, h β = h β₀ → ∃ γ, φ γ = β := by
    filter_upwards [hh_deriv.eq_implicitFunction hh'_surj] with β hβ h_eq
    refine ⟨e_ker.symm (Ψ β).snd, ?_⟩
    simp only [φ, φ_ker, LinearIsometryEquiv.apply_symm_apply]
    rw [← h_eq]
    exact hβ
  exact ⟨B, φ, hB_iso, hB_range, hφ0, hφ_deriv, hφ_ev, hsurj_ev⟩

private lemma mulVecE_mul_inv_cancel {k : ℕ} {J : Matrix (Fin k) (Fin k) ℝ} (hJ_pd : J.PosDef)
    (z : EuclideanSpace ℝ (Fin k)) :
    mulVecE J (mulVecE J⁻¹ z) = z := by
  have hdet : IsUnit J.det := (Matrix.isUnit_iff_isUnit_det J).mp hJ_pd.isUnit
  change (Matrix.toEuclideanCLM (𝕜 := ℝ) J * Matrix.toEuclideanCLM (𝕜 := ℝ) J⁻¹) z = z
  rw [← map_mul, Matrix.mul_nonsing_inv J hdet, map_one]
  rfl

private lemma inner_inv_pos_of_ne_zero {k : ℕ} {J : Matrix (Fin k) (Fin k) ℝ} (hJ_pd : J.PosDef)
    {g₀ : EuclideanSpace ℝ (Fin k)} (hg₀ : g₀ ≠ 0) :
    0 < ⟪g₀, mulVecE J⁻¹ g₀⟫ := by
  have hinv_pd : J⁻¹.PosDef := hJ_pd.inv
  have hne : g₀.ofLp ≠ 0 := by
    intro h0
    exact hg₀ (by ext i; exact congrFun h0 i)
  have h1 := hinv_pd.dotProduct_mulVec_pos hne
  change 0 < ⟪g₀, Matrix.toEuclideanCLM (𝕜 := ℝ) J⁻¹ g₀⟫
  rw [Matrix.inner_toEuclideanCLM]
  simpa using h1

/-- PSE Result (14.8 likelihood-ratio confidence interval).
Identifies `restrictedScoreTransform J h' z` with the tangent Fisher-information projection
`B (mulVecE JB⁻¹ (B* z))` whenever `B` is an isometry onto `ker h'` and `JB = B* J B`. -/
lemma restrictedScoreTransform_eq_B_JB_inv {k m : ℕ}
    {J : Matrix (Fin k) (Fin k) ℝ} (hJ_pd : J.PosDef)
    {h' : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ} (hh'_ne : h' ≠ 0)
    {B : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k)}
    (hB_iso : Isometry B)
    (hB_range :
      LinearMap.range (B : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin k)) =
        LinearMap.ker (h' : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] ℝ))
    {JB : Matrix (Fin m) (Fin m) ℝ}
    (hJB_rel : ∀ u v : EuclideanSpace ℝ (Fin m), ⟪u, mulVecE JB v⟫ = ⟪B u, mulVecE J (B v)⟫)
    (z : EuclideanSpace ℝ (Fin k)) :
    restrictedScoreTransform J h' z =
      B (mulVecE JB⁻¹ (ContinuousLinearMap.adjoint B z)) ∧
      ContinuousLinearMap.adjoint B (B (mulVecE JB⁻¹ (ContinuousLinearMap.adjoint B z))) =
        mulVecE JB⁻¹ (ContinuousLinearMap.adjoint B z) := by
  have hB_inner : ∀ u v : EuclideanSpace ℝ (Fin m), ⟪B u, B v⟫ = ⟪u, v⟫ := by
    intro u v
    let hli : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k) :=
      { toLinearMap := B.toLinearMap
        norm_map' := fun x => by simpa [dist_zero_right] using hB_iso.dist_eq x 0 }
    exact hli.inner_map_map u v
  have hB_adj_B : ∀ u : EuclideanSpace ℝ (Fin m), ContinuousLinearMap.adjoint B (B u) = u := by
    intro u
    apply ext_inner_left ℝ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_right, hB_inner]
  set g₀ : EuclideanSpace ℝ (Fin k) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin k))).symm h'
  have hg₀_apply : ∀ v : EuclideanSpace ℝ (Fin k), ⟪g₀, v⟫ = h' v :=
    fun v => InnerProductSpace.toDual_symm_apply
  have hg₀_ne : g₀ ≠ 0 := by
    intro h0
    apply hh'_ne
    ext v
    rw [← hg₀_apply v, h0, inner_zero_left, zero_apply]
  have hdenom_pos : 0 < ⟪g₀, mulVecE J⁻¹ g₀⟫ := inner_inv_pos_of_ne_zero hJ_pd hg₀_ne
  set w : EuclideanSpace ℝ (Fin k) := restrictedScoreTransform J h' z
  have hw_ker : w ∈ LinearMap.ker (h' : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] ℝ) := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ← hg₀_apply w]
    dsimp [w, restrictedScoreTransform, g₀]
    rw [inner_sub_right, real_inner_smul_right, div_mul_cancel₀ _ hdenom_pos.ne', sub_self]
  rw [← hB_range] at hw_ker
  obtain ⟨u₀, hu₀⟩ := hw_ker
  change B u₀ = w at hu₀
  have hJB_symm : ∀ u v : EuclideanSpace ℝ (Fin m), ⟪u, mulVecE JB v⟫ = ⟪v, mulVecE JB u⟫ := by
    intro u v
    have hJsym : ∀ x y : EuclideanSpace ℝ (Fin k), ⟪x, mulVecE J y⟫ = ⟪mulVecE J x, y⟫ := by
      intro x y
      change ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) J y⟫ = ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) J x, y⟫
      rw [Matrix.inner_toEuclideanCLM, PiLp.inner_apply]
      have htr : Jᵀ = J := hJ_pd.isHermitian
      have hd : dotProduct x.ofLp (J.mulVec y.ofLp) = dotProduct (J.mulVec x.ofLp) y.ofLp := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, htr]
      simpa [RCLike.inner_apply, mul_comm, dotProduct] using hd
    rw [hJB_rel u v, hJB_rel v u, hJsym (B v) (B u), real_inner_comm]
  have hJB_pd : JB.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · ext i j
      have h := hJB_symm (WithLp.toLp 2 (Pi.single j 1)) (WithLp.toLp 2 (Pi.single i 1))
      change ⟪WithLp.toLp 2 (Pi.single j 1),
          Matrix.toEuclideanCLM (𝕜 := ℝ) JB (WithLp.toLp 2 (Pi.single i 1))⟫ =
        ⟪WithLp.toLp 2 (Pi.single i 1),
          Matrix.toEuclideanCLM (𝕜 := ℝ) JB (WithLp.toLp 2 (Pi.single j 1))⟫ at h
      rw [Matrix.inner_toEuclideanCLM, Matrix.inner_toEuclideanCLM] at h
      simpa [Matrix.conjTranspose_apply, Matrix.mulVec_single, single_dotProduct] using h
    · set ux : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 x
      have hux_ne : ux ≠ 0 := fun h0 => hx (by ext i; exact congrFun (congrArg WithLp.ofLp h0) i)
      have hBux_ne : (B ux).ofLp ≠ 0 := by
        intro h0
        have hBu0 : B ux = 0 := by ext i; exact congrFun h0 i
        exact hux_ne (hB_iso.injective (by rw [hBu0, map_zero]))
      have hpos := hJ_pd.dotProduct_mulVec_pos hBux_ne
      have h1 := hJB_rel ux ux
      change ⟪ux, Matrix.toEuclideanCLM (𝕜 := ℝ) JB ux⟫ =
        ⟪B ux, Matrix.toEuclideanCLM (𝕜 := ℝ) J (B ux)⟫ at h1
      rw [Matrix.inner_toEuclideanCLM, Matrix.inner_toEuclideanCLM] at h1
      simpa [ux, star] using h1.symm ▸ hpos
  have hJBu₀ : mulVecE JB u₀ = ContinuousLinearMap.adjoint B z := by
    apply ext_inner_left ℝ
    intro v
    rw [hJB_rel v u₀, hu₀]
    dsimp [w, restrictedScoreTransform]
    have hsmul : mulVecE J (mulVecE J⁻¹ z -
        (⟪g₀, mulVecE J⁻¹ z⟫ / ⟪g₀, mulVecE J⁻¹ g₀⟫) • mulVecE J⁻¹ g₀) =
        z - (⟪g₀, mulVecE J⁻¹ z⟫ / ⟪g₀, mulVecE J⁻¹ g₀⟫) • g₀ := by
      set c_sc : ℝ := ⟪g₀, mulVecE J⁻¹ z⟫ / ⟪g₀, mulVecE J⁻¹ g₀⟫
      have hlin : mulVecE J (mulVecE J⁻¹ z - c_sc • mulVecE J⁻¹ g₀) =
          mulVecE J (mulVecE J⁻¹ z) - c_sc • mulVecE J (mulVecE J⁻¹ g₀) := by
        change Matrix.toEuclideanCLM (𝕜 := ℝ) J (mulVecE J⁻¹ z - c_sc • mulVecE J⁻¹ g₀) =
          Matrix.toEuclideanCLM (𝕜 := ℝ) J (mulVecE J⁻¹ z) -
            c_sc • Matrix.toEuclideanCLM (𝕜 := ℝ) J (mulVecE J⁻¹ g₀)
        rw [map_sub, map_smul]
      rw [hlin, mulVecE_mul_inv_cancel hJ_pd z, mulVecE_mul_inv_cancel hJ_pd g₀]
    rw [hsmul, inner_sub_right, real_inner_smul_right]
    have hBv_ker : B v ∈ LinearMap.ker (h' : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] ℝ) := by
      rw [← hB_range]
      exact ⟨v, rfl⟩
    have hBv_g₀ : ⟪B v, g₀⟫ = 0 := by
      rw [real_inner_comm, hg₀_apply]
      exact LinearMap.mem_ker.mp hBv_ker
    rw [hBv_g₀, mul_zero, sub_zero, ContinuousLinearMap.adjoint_inner_right]
  have hu₀_eq : u₀ = mulVecE JB⁻¹ (ContinuousLinearMap.adjoint B z) := by
    have hdet : IsUnit JB.det := (Matrix.isUnit_iff_isUnit_det JB).mp hJB_pd.isUnit
    have h1 := congrArg (mulVecE JB⁻¹) hJBu₀
    have hlhs : mulVecE JB⁻¹ (mulVecE JB u₀) = u₀ := by
      change (Matrix.toEuclideanCLM (𝕜 := ℝ) JB⁻¹ * Matrix.toEuclideanCLM (𝕜 := ℝ) JB) u₀ = u₀
      rw [← map_mul, Matrix.nonsing_inv_mul JB hdet, map_one]
      rfl
    rwa [hlhs] at h1
  rw [← hu₀, hu₀_eq]
  exact ⟨rfl, hB_adj_B _⟩

end Hansen_PSE.Ch14
