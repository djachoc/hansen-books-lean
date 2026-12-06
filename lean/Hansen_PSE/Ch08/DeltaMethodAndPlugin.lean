import Hansen_PSE.Ch08.CLTAndContinuousMapping
import Hansen_PSE.Ch07.ConvergenceAndWeakLaws
import StatLean.AsymptoticStatistics.ForMathlib.DeltaMethod

/-!
Chapter 8, Central Limit Theory: Delta Method, Plug-In Estimators, and Studentized t-Ratios.

Formalizes Sections 8.9-8.13 of Hansen (2022), *Probability and Statistics for Economists*:
* `theorem_8_8` (+ `theorem_8_8_part1`, `theorem_8_8_part2`, `delta_method_tendstoInDistribution`):
  Multivariate Delta Method under Fréchet differentiability `HasFDerivAt h H' θ`, both for general
  limit laws (`H' ∘ ξ`) and Gaussian limit laws (`multivariateGaussian 0 (H' V H'ᵀ)`, including
  rectangular `k × ℓ` Jacobians and singular `V`).
* `result_8_9_scalar_delta_method`: Scalar Delta Method (`√n (h(θ̂_n) - h(θ)) ⇝ N(0, h'(θ)² V)`).
* `pluginSampleMean`, `asympCov`, `theorem_8_9`: Plug-in asymptotic normality
  `√n (h(θ̂_n) - h(θ)) ⇝ N(0, H' V H'ᵀ)` for `θ̂_n = n⁻¹ ∑_{i<n} g(X_i)` without non-vanishing
  derivative assumptions.
* `pluginSampleCov`, `pluginTransposedJacobian`, `pluginAsympCov`, `theorem_8_10_sampleCov`,
  `theorem_8_10`: Consistency in probability (`TendstoInMeasure` entrywise) of the sample
  covariance `(n-1)⁻¹ ∑ (g(X_i) - θ̂)(g(X_i) - θ̂)ᵀ` and plug-in asymptotic covariance estimator
  `V̂_β = Ĥᵀ V̂ Ĥ`.
* `theorem_8_11`: Studentized t-ratio asymptotic normality
  `√n (β̂_n - β) / √V̂_β ⇝ N(0, 1)` under the corrected non-degeneracy hypothesis `0 < V_β`.
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Hansen_PSE.Ch08

open Hansen_PSE.Common

/-! ### Sections 8.9-8.10: Multivariate and Scalar Delta Methods -/

private lemma tendsto_sqrt_nat_atTop : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨Nat.ceil (max b 0 ^ 2), fun n hn => ?_⟩
  have hb_le : max b 0 ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  calc b ≤ max b 0 := le_max_left b 0
    _ = Real.sqrt (max b 0 ^ 2) := (Real.sqrt_sq (le_max_right b 0)).symm
    _ ≤ Real.sqrt n := Real.sqrt_le_sqrt hb_le

/-- PSE Theorem 8.8.
General Banach-space Delta Method in `TendstoInDistribution` form under `AEMeasurable (θ_hat n)`
and Fréchet differentiability `HasFDerivAt h H' θ`. -/
theorem delta_method_tendstoInDistribution
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {Ω' : Type*} [MeasurableSpace Ω']
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] [Nonempty F]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {θ_hat : ∀ n, Ω n → E} (hθ_aem : ∀ n, AEMeasurable (θ_hat n) (P n))
    {h : E → F} (hh_meas : Measurable h)
    {H' : E →L[ℝ] F} {θ : E} (hh_deriv : HasFDerivAt h H' θ)
    {ξ : Ω' → E}
    (hconv : TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (θ_hat n ω - θ))
      atTop ξ P P') :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (h (θ_hat n ω) - h θ))
      atTop (fun ω' => H' (ξ ω')) P P' := by
  let T : ∀ n, Ω n → E := fun n => (hθ_aem n).mk (θ_hat n)
  have hT_meas : ∀ n, Measurable (T n) := fun n => (hθ_aem n).measurable_mk
  have hT_ae : ∀ n, θ_hat n =ᵐ[P n] T n := fun n => (hθ_aem n).ae_eq_mk
  have hconv_T : TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (T n ω - θ)) atTop ξ P P' :=
    hconv.congr (fun n => (hT_ae n).mono fun ω hω => by rw [hω]) (EventuallyEq.refl _ _)
  have : IsProbabilityMeasure (P'.map ξ) :=
    isProbabilityMeasure_map_of_aemeasurable hconv.aemeasurable_limit
  have hwc_in : AsymptoticStatistics.WeakConverges
      (fun n => (P n).map (fun ω => Real.sqrt (n : ℝ) • (T n ω - θ))) (P'.map ξ) :=
    (tendstoInDistribution_iff_weakConverges hconv_T.forall_aemeasurable
      hconv.aemeasurable_limit).mp hconv_T
  have hdm := (AsymptoticStatistics.delta_method hT_meas hh_deriv
    (fun n => (hh_meas.comp (hT_meas n)).aemeasurable) tendsto_sqrt_nat_atTop hwc_in).1
  have hmap_limit : (P'.map ξ).map H' = P'.map (fun ω' => H' (ξ ω')) :=
    AEMeasurable.map_map_of_aemeasurable H'.continuous.aemeasurable hconv.aemeasurable_limit
  rw [hmap_limit] at hdm
  have hout_T : TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (h (T n ω) - h θ))
      atTop (fun ω' => H' (ξ ω')) P P' :=
    (tendstoInDistribution_iff_weakConverges
      (fun n => (((hh_meas.comp (hT_meas n)).sub measurable_const).const_smul
        (Real.sqrt (n : ℝ))).aemeasurable)
      (H'.continuous.measurable.comp_aemeasurable hconv.aemeasurable_limit)).mpr hdm
  exact hout_T.congr (fun n => (hT_ae n).symm.mono fun ω hω => by rw [hω]) (EventuallyEq.refl _ _)

/-- PSE Theorem 8.8.
Multivariate Delta Method (part 1, general limit law): if `√n • (θ̂_n - θ) ⇝ ξ` in `ℝ^ℓ` and
`HasFDerivAt h H' θ` for measurable `h : ℝ^ℓ → ℝ^k`, then `√n • (h(θ̂_n) - h(θ)) ⇝ H'(ξ)`. -/
theorem theorem_8_8_part1
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {Ω' : Type*} [MeasurableSpace Ω']
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ℓ k : ℕ} {θ_hat : ∀ n, Ω n → EuclideanSpace ℝ (Fin ℓ)}
    (hθ_aem : ∀ n, AEMeasurable (θ_hat n) (P n))
    {h : EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin k)} (hh_meas : Measurable h)
    {H' : EuclideanSpace ℝ (Fin ℓ) →L[ℝ] EuclideanSpace ℝ (Fin k)}
    {θ : EuclideanSpace ℝ (Fin ℓ)} (hh_deriv : HasFDerivAt h H' θ)
    {ξ : Ω' → EuclideanSpace ℝ (Fin ℓ)}
    (hconv : TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (θ_hat n ω - θ))
      atTop ξ P P') :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (h (θ_hat n ω) - h θ))
      atTop (fun ω' => H' (ξ ω')) P P' :=
  delta_method_tendstoInDistribution hθ_aem hh_meas hh_deriv hconv

/-- PSE Theorem 8.8.
Multivariate Delta Method (part 2, Gaussian limit law): if `√n • (θ̂_n - θ) ⇝ ξ` with
`ξ ~ N(0, V)` (`V` positive semidefinite, possibly singular) and `HasFDerivAt h H' θ`, then
`√n • (h(θ̂_n) - h(θ)) ⇝ Y` where `Y ~ N(0, H' V H'ᵀ)`. -/
theorem theorem_8_8_part2
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {Ω' Ω'' : Type*} [MeasurableSpace Ω'] [MeasurableSpace Ω'']
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {ℓ k : ℕ} {θ_hat : ∀ n, Ω n → EuclideanSpace ℝ (Fin ℓ)}
    (hθ_aem : ∀ n, AEMeasurable (θ_hat n) (P n))
    {h : EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin k)} (hh_meas : Measurable h)
    {H' : EuclideanSpace ℝ (Fin ℓ) →L[ℝ] EuclideanSpace ℝ (Fin k)}
    {θ : EuclideanSpace ℝ (Fin ℓ)} (hh_deriv : HasFDerivAt h H' θ)
    {V : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hV : V.PosSemidef)
    {ξ : Ω' → EuclideanSpace ℝ (Fin ℓ)} (hξ : HasLaw ξ (multivariateGaussian 0 V) P')
    {Y : Ω'' → EuclideanSpace ℝ (Fin k)}
    (hY : HasLaw Y (multivariateGaussian 0 (clmToMatrix H' * V * (clmToMatrix H')ᵀ)) P'')
    (hconv : TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (θ_hat n ω - θ))
      atTop ξ P P') :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (h (θ_hat n ω) - h θ))
      atTop Y P P'' := by
  have hp1 := theorem_8_8_part1 hθ_aem hh_meas hh_deriv hconv
  have hlaw_Hξ : P'.map (fun ω' => H' (ξ ω')) = P''.map Y := by
    change P'.map (H' ∘ ξ) = P''.map Y
    rw [← AEMeasurable.map_map_of_aemeasurable H'.continuous.aemeasurable hξ.aemeasurable,
      hξ.map_eq, multivariateGaussian_map_clm H' 0 hV, map_zero, hY.map_eq]
  have : IsProbabilityMeasure (P'.map (fun ω' => H' (ξ ω'))) :=
    isProbabilityMeasure_map_of_aemeasurable hp1.aemeasurable_limit
  have : IsProbabilityMeasure (P''.map Y) :=
    isProbabilityMeasure_map_of_aemeasurable hY.aemeasurable
  refine ⟨hp1.forall_aemeasurable, hY.aemeasurable, ?_⟩
  have hpt : (⟨P'.map (fun ω' => H' (ξ ω')), inferInstance⟩ :
      ProbabilityMeasure (EuclideanSpace ℝ (Fin k))) =
      ⟨P''.map Y, inferInstance⟩ := Subtype.ext hlaw_Hξ
  rw [← hpt]
  exact hp1.tendsto

/-- PSE Theorem 8.8.
Multivariate Delta Method combining the general distributional limit `H'(ξ)` and the normal
special case `H'(ξ) ~ multivariateGaussian 0 (H' V H'ᵀ)` when `ξ ~ multivariateGaussian 0 V`. -/
theorem theorem_8_8
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {Ω' : Type*} [MeasurableSpace Ω']
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ℓ k : ℕ} {θ_hat : ∀ n, Ω n → EuclideanSpace ℝ (Fin ℓ)}
    (hθ_aem : ∀ n, AEMeasurable (θ_hat n) (P n))
    {h : EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin k)} (hh_meas : Measurable h)
    {H' : EuclideanSpace ℝ (Fin ℓ) →L[ℝ] EuclideanSpace ℝ (Fin k)}
    {θ : EuclideanSpace ℝ (Fin ℓ)} (hh_deriv : HasFDerivAt h H' θ)
    {ξ : Ω' → EuclideanSpace ℝ (Fin ℓ)}
    (hconv : TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (θ_hat n ω - θ))
      atTop ξ P P') :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (h (θ_hat n ω) - h θ))
        atTop (fun ω' => H' (ξ ω')) P P' ∧
      (∀ {V : Matrix (Fin ℓ) (Fin ℓ) ℝ}, V.PosSemidef →
        HasLaw ξ (multivariateGaussian 0 V) P' →
        HasLaw (fun ω' => H' (ξ ω'))
          (multivariateGaussian 0 (clmToMatrix H' * V * (clmToMatrix H')ᵀ)) P') := by
  refine ⟨theorem_8_8_part1 hθ_aem hh_meas hh_deriv hconv, fun {V} hV hξ => ?_⟩
  refine ⟨H'.continuous.measurable.comp_aemeasurable hξ.aemeasurable, ?_⟩
  change P'.map (H' ∘ ξ) = _
  rw [← AEMeasurable.map_map_of_aemeasurable H'.continuous.aemeasurable hξ.aemeasurable,
    hξ.map_eq, multivariateGaussian_map_clm H' 0 hV, map_zero]

/-- PSE Result (8.9 scalar delta method).
Scalar Delta Method (`ℓ = k = 1`): if `√n (θ̂_n - θ) ⇝ ξ ~ gaussianReal 0 V` and
`HasDerivAt h h' θ` for measurable `h : ℝ → ℝ`, then
`√n (h(θ̂_n) - h(θ)) ⇝ Y ~ gaussianReal 0 (h'^2 * V)`. -/
theorem result_8_9_scalar_delta_method
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {Ω' Ω'' : Type*} [MeasurableSpace Ω'] [MeasurableSpace Ω'']
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {θ_hat : ∀ n, Ω n → ℝ} (hθ_aem : ∀ n, AEMeasurable (θ_hat n) (P n))
    {h : ℝ → ℝ} (hh_meas : Measurable h)
    {h' θ : ℝ} (hh_deriv : HasDerivAt h h' θ)
    {V : ℝ≥0} {ξ : Ω' → ℝ} (hξ : HasLaw ξ (gaussianReal 0 V) P')
    {Y : Ω'' → ℝ} (hY : HasLaw Y (gaussianReal 0 (⟨h' ^ 2, sq_nonneg h'⟩ * V)) P'')
    (hconv : TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt (n : ℝ) * (θ_hat n ω - θ))
      atTop ξ P P') :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt (n : ℝ) * (h (θ_hat n ω) - h θ))
      atTop Y P P'' := by
  have hconv_smul : TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (θ_hat n ω - θ)) atTop ξ P P' := hconv
  have hdm := delta_method_tendstoInDistribution hθ_aem hh_meas hh_deriv.hasFDerivAt hconv_smul
  have hH' : ∀ x : ℝ, (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) h') x = h' * x := by
    intro x; simp [mul_comm]
  have hlaw : P'.map (fun ω' => (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) h') (ξ ω')) =
      P''.map Y := by
    have hfn : (fun ω' => (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) h') (ξ ω')) =
        fun ω' => h' * ξ ω' := funext fun ω' => hH' (ξ ω')
    rw [hfn]
    have hg := gaussianReal_const_mul hξ h'
    rw [mul_zero] at hg
    exact hg.map_eq.trans hY.map_eq.symm
  have : IsProbabilityMeasure
      (P'.map (fun ω' => (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) h') (ξ ω'))) :=
    isProbabilityMeasure_map_of_aemeasurable hdm.aemeasurable_limit
  have : IsProbabilityMeasure (P''.map Y) :=
    isProbabilityMeasure_map_of_aemeasurable hY.aemeasurable
  refine ⟨hdm.forall_aemeasurable, hY.aemeasurable, ?_⟩
  have hpt : (⟨P'.map (fun ω' => (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) h') (ξ ω')),
      inferInstance⟩ : ProbabilityMeasure ℝ) = ⟨P''.map Y, inferInstance⟩ := Subtype.ext hlaw
  rw [← hpt]
  exact hdm.tendsto

/-! ### Sections 8.11-8.13: Plug-In Asymptotic Normality, Covariance Consistency, and t-Ratios -/

/-- PSE Theorem 8.9.
Sample mean `θ̂_n = n⁻¹ ∑_{i<n} g(X_i)` of transformed observations `g : ℝ^m → ℝ^ℓ`. -/
def pluginSampleMean {Ω : Type*} {m ℓ : ℕ}
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin ℓ))
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin ℓ) :=
  (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, g (X i ω)

/-- PSE Theorem 8.9.
Population asymptotic covariance matrix `V_β = H' V H'ᵀ` (`Hᵀ V H` in Hansen's transposed-gradient
convention `H = H'ᵀ`) for `β = h(E[g(X_0)])`. -/
def asympCov {Ω : Type*} [MeasurableSpace Ω] {m ℓ k : ℕ}
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin ℓ))
    (H' : EuclideanSpace ℝ (Fin ℓ) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (P : Measure Ω) : Matrix (Fin k) (Fin k) ℝ :=
  clmToMatrix H' * covMatrix (fun ω => g (X 0 ω)) P * (clmToMatrix H')ᵀ

/-- PSE Theorem 8.10.
Unbiased sample covariance matrix estimator
`V̂_n = (n - 1)⁻¹ ∑_{i<n} (g(X_i) - θ̂_n)(g(X_i) - θ̂_n)ᵀ` (Definition 8.12). -/
def pluginSampleCov {Ω : Type*} {m ℓ : ℕ}
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin ℓ))
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (n : ℕ) (ω : Ω) : Matrix (Fin ℓ) (Fin ℓ) ℝ :=
  Matrix.of fun r s =>
    ((n : ℝ) - 1)⁻¹ * ∑ i ∈ Finset.range n,
      (g (X i ω) r - pluginSampleMean g X n ω r) * (g (X i ω) s - pluginSampleMean g X n ω s)

/-- PSE Theorem 8.10.
Plug-in transposed Jacobian `Ĥ_n = (D h(θ̂_n))ᵀ` (`ℓ × k` matrix, matching Hansen's `H = ∂hᵀ/∂θ`). -/
def pluginTransposedJacobian {Ω : Type*} {m ℓ k : ℕ}
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin ℓ))
    (h : EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin k))
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (n : ℕ) (ω : Ω) : Matrix (Fin ℓ) (Fin k) ℝ :=
  (clmToMatrix (fderiv ℝ h (pluginSampleMean g X n ω)))ᵀ

/-- PSE Theorem 8.10.
Plug-in asymptotic covariance matrix estimator `V̂_β = Ĥᵀ V̂ Ĥ` (`k × k` matrix, Definition 8.12). -/
def pluginAsympCov {Ω : Type*} {m ℓ k : ℕ}
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin ℓ))
    (h : EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin k))
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (n : ℕ) (ω : Ω) : Matrix (Fin k) (Fin k) ℝ :=
  let H_hat := pluginTransposedJacobian g h X n ω
  H_hatᵀ * pluginSampleCov g X n ω * H_hat

/-- PSE Theorem 8.9.
Plug-in Asymptotic Normality: if `X_i` are i.i.d. in `ℝ^m`, `g : ℝ^m → ℝ^ℓ` is measurable with
`MemLp (g ∘ X_0) 2 P`, `θ = P[g ∘ X_0]`, and `h : ℝ^ℓ → ℝ^k` is measurable with
`HasFDerivAt h H' θ` (`H' = 0` and singular `V_β` allowed), then for `β̂_n = h(θ̂_n)`,
`√n • (β̂_n - h(θ))` converges in distribution to `multivariateGaussian 0 (asympCov g H' X P)`. -/
theorem theorem_8_9
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {m ℓ k : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin ℓ)} (hg_meas : Measurable g)
    (hL2 : MemLp (fun ω => g (X 0 ω)) 2 P)
    {h : EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin k)} (hh_meas : Measurable h)
    {H' : EuclideanSpace ℝ (Fin ℓ) →L[ℝ] EuclideanSpace ℝ (Fin k)}
    (hh_deriv : HasFDerivAt h H' (P[fun ω => g (X 0 ω)]))
    {Y : Ω' → EuclideanSpace ℝ (Fin k)}
    (hY : HasLaw Y (multivariateGaussian 0 (asympCov g H' X P)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω =>
        Real.sqrt (n : ℝ) • (h (pluginSampleMean g X n ω) - h (P[fun ω => g (X 0 ω)])))
      atTop Y (fun _ => P) P' := by
  let Zg : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ) := fun i ω => g (X i ω)
  have hZg_indep : iIndepFun Zg P := hindep.comp (fun _ => g) (fun _ => hg_meas)
  have hZg_ident : ∀ i, IdentDistrib (Zg i) (Zg 0) P P := fun i => (hident i).comp hg_meas
  have hZg_aem : ∀ i, AEMeasurable (Zg i) P := fun i => (hZg_ident i).aemeasurable_fst
  have hθ_aem : ∀ n, AEMeasurable (pluginSampleMean g X n) P := fun n =>
    (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ => hZg_aem i).const_smul (n : ℝ)⁻¹
  set V : Matrix (Fin ℓ) (Fin ℓ) ℝ := covMatrix (Zg 0) P
  have hV_psd : V.PosSemidef := covMatrix_posSemidef hL2
  let P_lim : Measure (EuclideanSpace ℝ (Fin ℓ)) := multivariateGaussian 0 V
  have hξ_law : HasLaw (id : EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin ℓ)) P_lim P_lim :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hclt := theorem_8_5 hZg_indep hZg_ident hL2 hξ_law
  have hscale_eq :
      (fun (n : ℕ) ω => (Real.sqrt (n : ℝ))⁻¹ • (∑ j ∈ Finset.range n, Zg j ω - n • P[Zg 0])) =
      fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (pluginSampleMean g X n ω - P[Zg 0]) := by
    ext n ω i
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [pluginSampleMean]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hsn_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      simp only [pluginSampleMean, Zg, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, nsmul_eq_mul]
      field_simp [hn_pos.ne', hsn_ne]
      rw [hsq]
  rw [hscale_eq] at hclt
  exact theorem_8_8_part2 hθ_aem hh_meas hh_deriv hV_psd hξ_law hY hclt

private lemma tendstoInMeasure_add_const
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℕ → Ω → ℝ} {a b : ℝ}
    (hX : TendstoInMeasure μ X atTop (fun _ => a))
    (hY : TendstoInMeasure μ Y atTop (fun _ => b)) :
    TendstoInMeasure μ (fun n ω => X n ω + Y n ω) atTop (fun _ => a + b) := by
  rw [tendstoInMeasure_iff_norm] at hX hY ⊢
  intro ε hε
  have hsum : Tendsto (fun n => μ {ω | ε / 2 ≤ ‖X n ω - a‖} + μ {ω | ε / 2 ≤ ‖Y n ω - b‖})
      atTop (𝓝 0) := by
    simpa using (hX (ε / 2) (half_pos hε)).add (hY (ε / 2) (half_pos hε))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) fun n => ?_
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  change ε ≤ ‖(X n ω + Y n ω) - (a + b)‖ at hω
  have htri : ‖(X n ω + Y n ω) - (a + b)‖ ≤ ‖X n ω - a‖ + ‖Y n ω - b‖ := by
    rw [show (X n ω + Y n ω) - (a + b) = (X n ω - a) + (Y n ω - b) from by ring]
    exact norm_add_le _ _
  by_contra hnot
  rcases not_or.mp hnot with ⟨h1, h2⟩
  linarith [not_le.mp h1, not_le.mp h2]

private lemma tendstoInMeasure_sub_const
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℕ → Ω → ℝ} {a b : ℝ}
    (hX : TendstoInMeasure μ X atTop (fun _ => a))
    (hY : TendstoInMeasure μ Y atTop (fun _ => b)) :
    TendstoInMeasure μ (fun n ω => X n ω - Y n ω) atTop (fun _ => a - b) := by
  rw [tendstoInMeasure_iff_norm] at hX hY ⊢
  intro ε hε
  have hsum : Tendsto (fun n => μ {ω | ε / 2 ≤ ‖X n ω - a‖} + μ {ω | ε / 2 ≤ ‖Y n ω - b‖})
      atTop (𝓝 0) := by
    simpa using (hX (ε / 2) (half_pos hε)).add (hY (ε / 2) (half_pos hε))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) fun n => ?_
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  change ε ≤ ‖(X n ω - Y n ω) - (a - b)‖ at hω
  have htri : ‖(X n ω - Y n ω) - (a - b)‖ ≤ ‖X n ω - a‖ + ‖Y n ω - b‖ := by
    rw [show (X n ω - Y n ω) - (a - b) = (X n ω - a) - (Y n ω - b) from by ring]
    exact norm_sub_le _ _
  by_contra hnot
  rcases not_or.mp hnot with ⟨h1, h2⟩
  linarith [not_le.mp h1, not_le.mp h2]

private lemma tendstoInMeasure_mul_const
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℕ → Ω → ℝ} {a b : ℝ}
    (hX : TendstoInMeasure μ X atTop (fun _ => a))
    (hY : TendstoInMeasure μ Y atTop (fun _ => b)) :
    TendstoInMeasure μ (fun n ω => X n ω * Y n ω) atTop (fun _ => a * b) := by
  rw [tendstoInMeasure_iff_norm] at hX hY ⊢
  intro ε hε
  set K : ℝ := 1 + |a| + |b|
  have hK_pos : 0 < K := by dsimp [K]; positivity
  set δ : ℝ := min 1 (ε / (2 * K))
  have hδ_pos : 0 < δ := lt_min one_pos (div_pos hε (by positivity))
  have hsum : Tendsto (fun n => μ {ω | δ ≤ ‖X n ω - a‖} + μ {ω | δ ≤ ‖Y n ω - b‖})
      atTop (𝓝 0) := by
    simpa using (hX δ hδ_pos).add (hY δ hδ_pos)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) fun n => ?_
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  change ε ≤ ‖X n ω * Y n ω - a * b‖ at hω
  by_contra hnot
  rcases not_or.mp hnot with ⟨h1, h2⟩
  have hx : |X n ω - a| < δ := by simpa [Real.norm_eq_abs] using not_le.mp h1
  have hy : |Y n ω - b| < δ := by simpa [Real.norm_eq_abs] using not_le.mp h2
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδK : δ * K ≤ ε / 2 := by
    have hle : δ ≤ ε / (2 * K) := min_le_right _ _
    calc δ * K ≤ (ε / (2 * K)) * K := mul_le_mul_of_nonneg_right hle hK_pos.le
      _ = ε / 2 := by field_simp [hK_pos.ne']
  have hid : X n ω * Y n ω - a * b =
      (X n ω - a) * (Y n ω - b) + b * (X n ω - a) + a * (Y n ω - b) := by ring
  have hprod_le : |X n ω * Y n ω - a * b| < ε := by
    rw [hid]
    have h_ab : |(X n ω - a) * (Y n ω - b) + b * (X n ω - a) + a * (Y n ω - b)| ≤
        |X n ω - a| * |Y n ω - b| + |b| * |X n ω - a| + |a| * |Y n ω - b| := by
      calc |(X n ω - a) * (Y n ω - b) + b * (X n ω - a) + a * (Y n ω - b)|
          ≤ |(X n ω - a) * (Y n ω - b) + b * (X n ω - a)| + |a * (Y n ω - b)| := abs_add_le _ _
        _ ≤ |X n ω - a| * |Y n ω - b| + |b| * |X n ω - a| + |a| * |Y n ω - b| := by
            rw [← abs_mul, ← abs_mul, ← abs_mul]
            linarith [abs_add_le ((X n ω - a) * (Y n ω - b)) (b * (X n ω - a))]
    have hxy : |X n ω - a| * |Y n ω - b| ≤ δ * 1 :=
      mul_le_mul hx.le (hy.le.trans hδ1) (abs_nonneg _) hδ_pos.le
    have hbx : |b| * |X n ω - a| ≤ |b| * δ := mul_le_mul_of_nonneg_left hx.le (abs_nonneg _)
    have hay : |a| * |Y n ω - b| ≤ |a| * δ := mul_le_mul_of_nonneg_left hy.le (abs_nonneg _)
    have hsum_δ : δ * 1 + |b| * δ + |a| * δ = δ * K := by dsimp [K]; ring
    linarith
  have hω' : ε ≤ |X n ω * Y n ω - a * b| := by simpa [Real.norm_eq_abs] using hω
  linarith

private lemma tendstoInMeasure_finsetSum_const
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (s : Finset ι)
    {X : ι → ℕ → Ω → ℝ} {a : ι → ℝ}
    (hX : ∀ i ∈ s, TendstoInMeasure μ (X i) atTop (fun _ => a i)) :
    TendstoInMeasure μ (fun n ω => ∑ i ∈ s, X i n ω) atTop (fun _ => ∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    simp [not_le.mpr hε]
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact tendstoInMeasure_add_const (hX j (Finset.mem_insert_self j s))
      (ih fun i hi => hX i (Finset.mem_insert_of_mem hi))

/-- PSE Theorem 8.10.
Entrywise consistency in probability of the sample covariance estimator `pluginSampleCov`:
`V̂_n r s →_p covMatrix (g ∘ X_0) P r s` under `MemLp (g ∘ X_0) 2 P`. -/
theorem theorem_8_10_sampleCov
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m ℓ : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin ℓ)} (hg_meas : Measurable g)
    (hL2 : MemLp (fun ω => g (X 0 ω)) 2 P) :
    ∀ r s : Fin ℓ,
      TendstoInMeasure P (fun n ω => pluginSampleCov g X n ω r s) atTop
        (fun _ => covMatrix (fun ω => g (X 0 ω)) P r s) := by
  intro r s
  let Zg : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ) := fun i ω => g (X i ω)
  have hZg_indep : iIndepFun Zg P := hindep.comp (fun _ => g) (fun _ => hg_meas)
  have hZg_ident : ∀ i, IdentDistrib (Zg i) (Zg 0) P P := fun i => (hident i).comp hg_meas
  have hθ_inm : TendstoInMeasure P (pluginSampleMean g X) atTop (fun _ => P[Zg 0]) :=
    Hansen_PSE.Ch07.theorem_7_6 hZg_indep hZg_ident (hL2.integrable one_le_two)
  have hθ_coord : ∀ a : Fin ℓ,
      TendstoInMeasure P (fun n ω => pluginSampleMean g X n ω a) atTop (fun _ => (P[Zg 0]) a) :=
    Hansen_PSE.Common.tendstoInMeasure_euclideanSpace_iff_coord.mp hθ_inm
  have hmean_coord : ∀ a : Fin ℓ, (P[Zg 0]) a = ∫ ω, Zg 0 ω a ∂P := fun a => by
    let proj_a : EuclideanSpace ℝ (Fin ℓ) →L[ℝ] ℝ := EuclideanSpace.proj a
    simpa [proj_a] using (proj_a.integral_comp_comm (hL2.integrable one_le_two)).symm
  let W : ℕ → Ω → ℝ := fun i ω => Zg i ω r * Zg i ω s
  have hW_meas : Measurable (fun v : EuclideanSpace ℝ (Fin ℓ) => v r * v s) :=
    ((PiLp.continuous_apply 2 _ r).mul (PiLp.continuous_apply 2 _ s)).measurable
  have hW_indep : iIndepFun W P := hZg_indep.comp _ (fun _ => hW_meas)
  have hW_ident : ∀ i, IdentDistrib (W i) (W 0) P P := fun i => (hZg_ident i).comp hW_meas
  have hZr_L2 : MemLp (fun ω => Zg 0 ω r) 2 P := hL2.eval_piLp r
  have hZs_L2 : MemLp (fun ω => Zg 0 ω s) 2 P := hL2.eval_piLp s
  have hW_int : Integrable (W 0) P := hZr_L2.integrable_mul hZs_L2
  have hW_mean : P[W 0] = covMatrix (Zg 0) P r s + (P[Zg 0]) r * (P[Zg 0]) s := by
    rw [hmean_coord r, hmean_coord s]
    dsimp [covMatrix, W]
    have hcov := covariance_eq_sub hZr_L2 hZs_L2
    change (∫ ω, Zg 0 ω r * Zg 0 ω s ∂P) = _
    have hmul_eq : (∫ ω, (fun ω' => Zg 0 ω' r * Zg 0 ω' s) ω ∂P) =
        ∫ ω, ((fun ω' => Zg 0 ω' r) * (fun ω' => Zg 0 ω' s)) ω ∂P := rfl
    linarith [hcov, hmul_eq]
  have hW_inm : TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, W i ω)
      atTop (fun _ => P[W 0]) :=
    Hansen_PSE.Ch07.theorem_7_4 hW_indep hW_ident hW_int
  have hratio_inm : TendstoInMeasure P (fun (n : ℕ) (_ : Ω) => (n : ℝ) / ((n : ℝ) - 1))
      atTop (fun _ => (1 : ℝ)) := by
    have hratio : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 1) := by
      have hev : (fun n : ℕ => (1 - (n : ℝ)⁻¹)⁻¹) =ᶠ[atTop]
          fun n : ℕ => (n : ℝ) / ((n : ℝ) - 1) := by
        filter_upwards [eventually_ge_atTop 2] with n _hn
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        field_simp [hn0]
      refine Tendsto.congr' hev ?_
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - (n : ℝ)⁻¹) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      simpa using h1.inv₀ (by norm_num)
    exact tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (ae_of_all P fun _ => hratio)
  have hdiff_inm := tendstoInMeasure_mul_const hratio_inm
    (tendstoInMeasure_sub_const hW_inm (tendstoInMeasure_mul_const (hθ_coord r) (hθ_coord s)))
  have hlim_val : 1 * (P[W 0] - (P[Zg 0]) r * (P[Zg 0]) s) = covMatrix (Zg 0) P r s := by
    rw [hW_mean]; ring
  rw [hlim_val] at hdiff_inm
  refine hdiff_inm.congr' ?_ (Eventually.of_forall fun _ => rfl)
  filter_upwards [eventually_ge_atTop 2] with n hn
  refine ae_of_all P fun ω => ?_
  have hn_pos : 0 < n := by omega
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  dsimp [pluginSampleCov, W, Zg]
  set mr := pluginSampleMean g X n ω r
  set ms := pluginSampleMean g X n ω s
  have hsum_r : ∑ i ∈ Finset.range n, g (X i ω) r = (n : ℝ) * mr := by
    have hm : mr = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (X i ω) r := by
      simp [mr, pluginSampleMean]
    rw [hm]; field_simp [hn0]
  have hsum_s : ∑ i ∈ Finset.range n, g (X i ω) s = (n : ℝ) * ms := by
    have hm : ms = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (X i ω) s := by
      simp [ms, pluginSampleMean]
    rw [hm]; field_simp [hn0]
  have hexp_sum : (∑ i ∈ Finset.range n, (g (X i ω) r - mr) * (g (X i ω) s - ms)) =
      (∑ i ∈ Finset.range n, g (X i ω) r * g (X i ω) s) - (n : ℝ) * (mr * ms) := by
    have hterm : ∀ i, (g (X i ω) r - mr) * (g (X i ω) s - ms) =
        (g (X i ω) r * g (X i ω) s - g (X i ω) r * ms) - mr * g (X i ω) s + mr * ms :=
      fun _ => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      hsum_r, hsum_s]
    ring
  rw [hexp_sum]
  field_simp [hn0, hn1]

/-- PSE Theorem 8.10.
Consistency in probability of the plug-in asymptotic covariance matrix estimator `V̂_β = Ĥᵀ V̂ Ĥ`:
under the hypotheses of Theorem 8.9 together with `ContinuousAt (fderiv ℝ h) θ`, every entry
`pluginAsympCov g h X n · a b` converges in probability (`TendstoInMeasure`) to
`asympCov g H' X P a b`. -/
theorem theorem_8_10
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m ℓ k : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin ℓ)} (hg_meas : Measurable g)
    (hL2 : MemLp (fun ω => g (X 0 ω)) 2 P)
    {h : EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin k)}
    {H' : EuclideanSpace ℝ (Fin ℓ) →L[ℝ] EuclideanSpace ℝ (Fin k)}
    (hh_deriv : HasFDerivAt h H' (P[fun ω => g (X 0 ω)]))
    (hh_cont : ContinuousAt (fderiv ℝ h) (P[fun ω => g (X 0 ω)])) :
    ∀ a b : Fin k,
      TendstoInMeasure P (fun n ω => pluginAsympCov g h X n ω a b) atTop
        (fun _ => asympCov g H' X P a b) := by
  intro a b
  let Zg : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ) := fun i ω => g (X i ω)
  set θ := P[Zg 0]
  have hZg_indep : iIndepFun Zg P := hindep.comp (fun _ => g) (fun _ => hg_meas)
  have hZg_ident : ∀ i, IdentDistrib (Zg i) (Zg 0) P P := fun i => (hident i).comp hg_meas
  have hθ_inm : TendstoInMeasure P (pluginSampleMean g X) atTop (fun _ => θ) :=
    Hansen_PSE.Ch07.theorem_7_6 hZg_indep hZg_ident (hL2.integrable one_le_two)
  have hV_inm := theorem_8_10_sampleCov hindep hident hg_meas hL2
  have hH_inm : ∀ (c : Fin k) (r : Fin ℓ),
      TendstoInMeasure P (fun n ω => clmToMatrix (fderiv ℝ h (pluginSampleMean g X n ω)) c r)
        atTop (fun _ => clmToMatrix H' c r) := by
    intro c r
    have hcont_cr : ContinuousAt (fun u => clmToMatrix (fderiv ℝ h u) c r) θ :=
      (continuous_clmToMatrix_apply c r).continuousAt.comp hh_cont
    have hm := Hansen_PSE.Common.tendstoInMeasure_comp_continuousAt_const hcont_cr hθ_inm
    rwa [hh_deriv.fderiv] at hm
  have hprod_entry : ∀ n ω, pluginAsympCov g h X n ω a b =
      ∑ r : Fin ℓ, ∑ s : Fin ℓ,
        (clmToMatrix (fderiv ℝ h (pluginSampleMean g X n ω)) a r * pluginSampleCov g X n ω r s) *
          clmToMatrix (fderiv ℝ h (pluginSampleMean g X n ω)) b s := by
    intro n ω
    simp only [pluginAsympCov, pluginTransposedJacobian, transpose_transpose, Matrix.mul_apply,
      Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hlim_entry : asympCov g H' X P a b =
      ∑ r : Fin ℓ, ∑ s : Fin ℓ,
        (clmToMatrix H' a r * covMatrix (Zg 0) P r s) * clmToMatrix H' b s := by
    simp only [asympCov, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  simp_rw [hprod_entry, hlim_entry]
  refine tendstoInMeasure_finsetSum_const Finset.univ fun r _ => ?_
  refine tendstoInMeasure_finsetSum_const Finset.univ fun s _ => ?_
  exact tendstoInMeasure_mul_const (tendstoInMeasure_mul_const (hH_inm a r) (hV_inm r s))
    (hH_inm b s)

/-- PSE Theorem 8.11.
Studentized t-ratio asymptotic normality (`k = 1`): under the assumptions of Theorems 8.9 and 8.10
together with the non-degeneracy guard `0 < V_β` (`asympCov g H' X P 0 0 > 0`), the studentized
statistic `T_n = √n (β̂_n - β) / √V̂_β` converges in distribution to `gaussianReal 0 1`. -/
theorem theorem_8_11
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {m ℓ : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin ℓ)} (hg_meas : Measurable g)
    (hL2 : MemLp (fun ω => g (X 0 ω)) 2 P)
    {h : EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin 1)} (hh_meas : Measurable h)
    {H' : EuclideanSpace ℝ (Fin ℓ) →L[ℝ] EuclideanSpace ℝ (Fin 1)}
    (hh_deriv : HasFDerivAt h H' (P[fun ω => g (X 0 ω)]))
    (hh_cont : ContinuousAt (fderiv ℝ h) (P[fun ω => g (X 0 ω)]))
    (hVβ_pos : 0 < asympCov g H' X P 0 0)
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω =>
        Real.sqrt (n : ℝ) * (h (pluginSampleMean g X n ω) 0 - h (P[fun ω => g (X 0 ω)]) 0) /
          Real.sqrt (pluginAsympCov g h X n ω 0 0))
      atTop Z (fun _ => P) P' := by
  set Vβ_mat : Matrix (Fin 1) (Fin 1) ℝ := asympCov g H' X P
  set Vβ : ℝ := Vβ_mat 0 0
  have hVβ_psd : Vβ_mat.PosSemidef := by
    have hV_psd : (covMatrix (fun ω => g (X 0 ω)) P).PosSemidef := covMatrix_posSemidef hL2
    have h1 := hV_psd.mul_mul_conjTranspose_same (clmToMatrix H')
    rwa [conjTranspose_eq_transpose_of_trivial] at h1
  let P_mv : Measure (EuclideanSpace ℝ (Fin 1)) := multivariateGaussian 0 Vβ_mat
  have hY_law : HasLaw (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) P_mv P_mv :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hvec := theorem_8_9 hindep hident hg_meas hL2 hh_meas hh_deriv hY_law
  have hnum : TendstoInDistribution
      (fun (n : ℕ) ω =>
        Real.sqrt (n : ℝ) * (h (pluginSampleMean g X n ω) 0 - h (P[fun ω => g (X 0 ω)]) 0))
      atTop (fun y : EuclideanSpace ℝ (Fin 1) => y 0) (fun _ => P) P_mv :=
    hvec.continuous_comp (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0)
  have hy0_law : HasLaw (fun y : EuclideanSpace ℝ (Fin 1) => y 0)
      (gaussianReal 0 Vβ.toNNReal) P_mv := by
    have hmp := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin 1)))
      hVβ_psd (i := (0 : Fin 1))
    exact ⟨hmp.measurable.aemeasurable, by simpa using hmp.map_eq⟩
  have hVhat_inm := theorem_8_10 hindep hident hg_meas hL2 hh_deriv hh_cont 0 0
  have hsqrt_inm : TendstoInMeasure P (fun n ω => Real.sqrt (pluginAsympCov g h X n ω 0 0))
      atTop (fun _ => Real.sqrt Vβ) :=
    Hansen_PSE.Common.tendstoInMeasure_comp_continuousAt_const
      Real.continuous_sqrt.continuousAt hVhat_inm
  let Zg : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ) := fun i ω => g (X i ω)
  have hZg_aem : ∀ i, AEMeasurable (Zg i) P :=
    fun i => ((hident i).comp hg_meas).aemeasurable_fst
  have hθ_aem : ∀ n, AEMeasurable (pluginSampleMean g X n) P := fun n =>
    (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ => hZg_aem i).const_smul (n : ℝ)⁻¹
  have hVcov_aem : ∀ (n : ℕ) (r s : Fin ℓ),
      AEMeasurable (fun ω => pluginSampleCov g X n ω r s) P := by
    intro n r s
    dsimp [pluginSampleCov]
    refine (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ => ?_).const_mul _
    have hi_r : AEMeasurable (fun ω => Zg i ω r) P :=
      (PiLp.continuous_apply 2 _ r).measurable.comp_aemeasurable (hZg_aem i)
    have hi_s : AEMeasurable (fun ω => Zg i ω s) P :=
      (PiLp.continuous_apply 2 _ s).measurable.comp_aemeasurable (hZg_aem i)
    have hm_r : AEMeasurable (fun ω => pluginSampleMean g X n ω r) P :=
      (PiLp.continuous_apply 2 _ r).measurable.comp_aemeasurable (hθ_aem n)
    have hm_s : AEMeasurable (fun ω => pluginSampleMean g X n ω s) P :=
      (PiLp.continuous_apply 2 _ s).measurable.comp_aemeasurable (hθ_aem n)
    exact (hi_r.sub hm_r).mul (hi_s.sub hm_s)
  have hVβhat_aem : ∀ n, AEMeasurable (fun ω => Real.sqrt (pluginAsympCov g h X n ω 0 0)) P := by
    intro n
    refine AEMeasurable.sqrt ?_
    have hprod_entry : (fun ω => pluginAsympCov g h X n ω 0 0) = fun ω =>
        ∑ r : Fin ℓ, ∑ s : Fin ℓ,
          (clmToMatrix (fderiv ℝ h (pluginSampleMean g X n ω)) 0 r *
            pluginSampleCov g X n ω r s) *
            clmToMatrix (fderiv ℝ h (pluginSampleMean g X n ω)) 0 s := by
      ext ω
      simp only [pluginAsympCov, pluginTransposedJacobian, transpose_transpose, Matrix.mul_apply,
        Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hprod_entry]
    refine Finset.aemeasurable_fun_sum Finset.univ fun r _ =>
      Finset.aemeasurable_fun_sum Finset.univ fun s _ => ?_
    have hJr : AEMeasurable (fun ω =>
        clmToMatrix (fderiv ℝ h (pluginSampleMean g X n ω)) 0 r) P :=
      (measurable_clmToMatrix_fderiv_apply h 0 r).comp_aemeasurable (hθ_aem n)
    have hJs : AEMeasurable (fun ω =>
        clmToMatrix (fderiv ℝ h (pluginSampleMean g X n ω)) 0 s) P :=
      (measurable_clmToMatrix_fderiv_apply h 0 s).comp_aemeasurable (hθ_aem n)
    exact (hJr.mul (hVcov_aem n r s)).mul hJs
  have hsVβ_pos : 0 < Real.sqrt Vβ := Real.sqrt_pos.mpr hVβ_pos
  have hquot := theorem_8_7_part3 hnum hsqrt_inm hVβhat_aem hsVβ_pos.ne'
  have hstd_law : P_mv.map (fun y : EuclideanSpace ℝ (Fin 1) => y 0 / Real.sqrt Vβ) =
      P'.map Z := by
    have hg_div := gaussianReal_div_const hy0_law (Real.sqrt Vβ)
    have hm0 : (0 : ℝ) / Real.sqrt Vβ = 0 := zero_div _
    have hv1 : Vβ.toNNReal / NNReal.mk (Real.sqrt Vβ ^ 2) (sq_nonneg _) = 1 := by
      apply NNReal.eq
      simp only [NNReal.coe_div, Real.coe_toNNReal _ hVβ_pos.le, NNReal.coe_mk, NNReal.coe_one,
        Real.sq_sqrt hVβ_pos.le, div_self hVβ_pos.ne']
    rw [hm0, hv1] at hg_div
    exact hg_div.map_eq.trans hZ.map_eq.symm
  have : IsProbabilityMeasure
      (P_mv.map (fun y : EuclideanSpace ℝ (Fin 1) => y 0 / Real.sqrt Vβ)) :=
    isProbabilityMeasure_map_of_aemeasurable hquot.aemeasurable_limit
  have : IsProbabilityMeasure (P'.map Z) :=
    isProbabilityMeasure_map_of_aemeasurable hZ.aemeasurable
  refine ⟨hquot.forall_aemeasurable, hZ.aemeasurable, ?_⟩
  have hpt : (⟨P_mv.map (fun y : EuclideanSpace ℝ (Fin 1) => y 0 / Real.sqrt Vβ),
      inferInstance⟩ : ProbabilityMeasure ℝ) = ⟨P'.map Z, inferInstance⟩ := Subtype.ext hstd_law
  rw [← hpt]
  exact hquot.tendsto

end Hansen_PSE.Ch08
