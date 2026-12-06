import Hansen_PSE.Common.StudentT
import Hansen_PSE.Ch03.StudentTLogisticChiSq
import Hansen_PSE.Ch03.GammaFNoncentralTailLaws
import StatLean.Bayesian.Decision.SquaredLoss
import StatLean.MultipleTesting.ForMathlib.GammaMoments
import Mathlib.Probability.Kernel.Composition.WithDensity
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
PSE Chapter 16, Part 1: Quadratic-Loss Bayes Optimality and the Normal-Gamma Hierarchy
(Sections 16.4 and 16.6).
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Hansen_PSE.Ch16

private lemma map_withDensity_comp_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {f : α → β} (hf : Measurable f) {g : β → ℝ≥0∞} (hg : Measurable g) :
    (μ.withDensity (g ∘ f)).map f = (μ.map f).withDensity g := by
  ext s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs), withDensity_apply _ hs,
    ← lintegral_indicator (hf hs), ← lintegral_indicator hs, lintegral_map (hg.indicator hs) hf]
  refine lintegral_congr fun x => ?_
  by_cases hx : f x ∈ s <;> simp [hx]

/-! ### Section 16.4: Quadratic-Loss Optimality of the Posterior Mean -/

/-- PSE Result (16.4 optimality under quadratic loss).
Vector bias-variance decomposition on `EuclideanSpace ℝ (Fin k)`: for any probability measure `ρ`
with finite second moment (`MemLp id 2 ρ`) and any action `T`,
`∫ ‖θ - T‖² dρ = ∫ ‖θ - ∫ u dρ‖² dρ + ‖∫ u dρ - T‖²`. -/
theorem integral_norm_sub_sq_eq {k : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure ρ]
    (hρ : MemLp (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) 2 ρ)
    (T : EuclideanSpace ℝ (Fin k)) :
    (∫ θ, ‖θ - T‖ ^ 2 ∂ρ) =
      (∫ θ, ‖θ - ∫ u, u ∂ρ‖ ^ 2 ∂ρ) + ‖(∫ u, u ∂ρ) - T‖ ^ 2 := by
  set m : EuclideanSpace ℝ (Fin k) := ∫ u, u ∂ρ
  have hm_int : Integrable (fun x : EuclideanSpace ℝ (Fin k) => x) ρ :=
    hρ.integrable one_le_two
  have hsub_int : Integrable (fun θ => θ - m) ρ := hm_int.sub (integrable_const m)
  have hsub_L2 : MemLp (fun θ => θ - m) 2 ρ := hρ.sub (memLp_const m)
  have hsq_m_int : Integrable (fun θ => ‖θ - m‖ ^ 2) ρ := hsub_L2.integrable_norm_pow two_ne_zero
  let L : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ := innerSL ℝ (m - T)
  have hL_int : Integrable (fun θ => L (θ - m)) ρ := L.integrable_comp hsub_int
  have hL_zero : ∫ θ, L (θ - m) ∂ρ = 0 := by
    rw [L.integral_comp_comm hsub_int, integral_sub hm_int (integrable_const m),
      integral_const, probReal_univ, one_smul]
    change L (m - m) = 0
    rw [sub_self, map_zero]
  have hpt : ∀ θ : EuclideanSpace ℝ (Fin k),
      ‖θ - T‖ ^ 2 = (‖θ - m‖ ^ 2 + 2 * L (θ - m)) + ‖m - T‖ ^ 2 := by
    intro θ
    have hsplit : θ - T = (θ - m) + (m - T) := by abel
    rw [hsplit, norm_add_sq_real]
    have hsym : ⟪θ - m, m - T⟫ = L (θ - m) := real_inner_comm _ _
    rw [hsym]
  have hcongr : (∫ θ, ‖θ - T‖ ^ 2 ∂ρ) =
      ∫ θ, ((‖θ - m‖ ^ 2 + 2 * L (θ - m)) + ‖m - T‖ ^ 2) ∂ρ :=
    integral_congr_ae (ae_of_all _ hpt)
  have h12_int : Integrable (fun θ => ‖θ - m‖ ^ 2 + 2 * L (θ - m)) ρ :=
    hsq_m_int.add (hL_int.const_mul 2)
  rw [hcongr,
    integral_add (f := fun θ => ‖θ - m‖ ^ 2 + 2 * L (θ - m))
      (g := fun _ => ‖m - T‖ ^ 2) h12_int (integrable_const _),
    integral_add (f := fun θ => ‖θ - m‖ ^ 2)
      (g := fun θ => 2 * L (θ - m)) hsq_m_int (hL_int.const_mul 2),
    integral_const_mul, hL_zero, mul_zero, add_zero,
    integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- PSE Result (16.4 optimality under quadratic loss).
For any probability measure `ρ` on `EuclideanSpace ℝ (Fin k)` with finite second moment
(`MemLp id 2 ρ`), the mean `∫ θ dρ` uniquely minimizes expected squared Euclidean loss
`T ↦ ∫ ‖θ - T‖² dρ`. -/
theorem result_16_4_optimality_quadratic_loss {k : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure ρ]
    (hρ : MemLp (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) 2 ρ) :
    (∀ T : EuclideanSpace ℝ (Fin k),
      (∫ θ, ‖θ - ∫ u, u ∂ρ‖ ^ 2 ∂ρ) ≤ ∫ θ, ‖θ - T‖ ^ 2 ∂ρ) ∧
    (∀ T : EuclideanSpace ℝ (Fin k),
      (∫ θ, ‖θ - T‖ ^ 2 ∂ρ) = (∫ θ, ‖θ - ∫ u, u ∂ρ‖ ^ 2 ∂ρ) ↔ T = ∫ u, u ∂ρ) := by
  refine ⟨fun T => ?_, fun T => ?_⟩
  · rw [integral_norm_sub_sq_eq ρ hρ T]
    linarith [sq_nonneg ‖(∫ u, u ∂ρ) - T‖]
  · rw [integral_norm_sub_sq_eq ρ hρ T]
    constructor
    · intro h
      have h0 : ‖(∫ u, u ∂ρ) - T‖ ^ 2 = 0 := by linarith
      have hn0 : ‖(∫ u, u ∂ρ) - T‖ = 0 := sq_eq_zero_iff.mp h0
      exact (sub_eq_zero.mp (norm_eq_zero.mp hn0)).symm
    · rintro rfl
      simp

/-- PSE Result (16.4 optimality under quadratic loss).
Moment-free `lintegral` optimality of `∫ u dρ` on `EuclideanSpace ℝ (Fin k)`: without any second-moment
hypothesis, `∫⁻ θ, ‖θ - ∫ u dρ‖ₑ ^ 2 dρ ≤ ∫⁻ θ, ‖θ - T‖ₑ ^ 2 dρ` for every `T`. -/
theorem result_16_4_optimality_quadratic_loss_lintegral {k : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure ρ]
    (T : EuclideanSpace ℝ (Fin k)) :
    (∫⁻ θ, ‖θ - ∫ u, u ∂ρ‖ₑ ^ 2 ∂ρ) ≤ ∫⁻ θ, ‖θ - T‖ₑ ^ 2 ∂ρ := by
  have hbridge : ∀ a : EuclideanSpace ℝ (Fin k), ∀ θ : EuclideanSpace ℝ (Fin k),
      ‖θ - a‖ₑ ^ 2 = ENNReal.ofReal (‖θ - a‖ ^ 2) := by
    intro a θ
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  by_cases hρ : MemLp (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) 2 ρ
  · have hint_a : ∀ a : EuclideanSpace ℝ (Fin k), Integrable (fun θ => ‖θ - a‖ ^ 2) ρ :=
      fun a => (hρ.sub (memLp_const a)).integrable_norm_pow two_ne_zero
    rw [lintegral_congr (hbridge _), lintegral_congr (hbridge _),
      ← ofReal_integral_eq_lintegral_ofReal (hint_a _) (ae_of_all _ fun _ => sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal (hint_a _) (ae_of_all _ fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal ((result_16_4_optimality_quadratic_loss ρ hρ).1 T)
  · have htop : (∫⁻ θ, ‖θ - T‖ₑ ^ 2 ∂ρ) = ⊤ := by
      by_contra hne
      apply hρ
      have hmemsub : MemLp (fun θ : EuclideanSpace ℝ (Fin k) => θ - T) 2 ρ := by
        have hsm : AEStronglyMeasurable (fun θ : EuclideanSpace ℝ (Fin k) => θ - T) ρ :=
          (continuous_id.sub continuous_const).aestronglyMeasurable
        rw [MemLp, eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hsm]
        simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat, one_div]
        exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hne
      have hadd := hmemsub.add (memLp_const (μ := ρ) T)
      have hcancel : ((fun θ : EuclideanSpace ℝ (Fin k) => θ - T) + fun _ => T) = id := by
        ext θ; simp
      rwa [hcancel] at hadd
    rw [htop]
    exact le_top

/-- PSE Result (16.4 optimality under quadratic loss).
Integrated Bayes-estimator optimality of the scalar posterior mean under quadratic loss
(via `StatLean.Bayesian.posteriorMean_isBayesEstimator_sqLoss`). -/
theorem result_16_4_optimality_quadratic_loss_bayesEstimator
    {𝓧 : Type*} [MeasurableSpace 𝓧] (P : Kernel ℝ 𝓧) [IsFiniteKernel P]
    (π₀ : Measure ℝ) [IsFiniteMeasure π₀] :
    StatLean.Bayesian.IsBayesEstimator StatLean.Bayesian.sqLoss P
      (Kernel.deterministic (StatLean.Bayesian.posteriorMean P π₀)
        (StatLean.Bayesian.measurable_posteriorMean P π₀)) π₀ :=
  StatLean.Bayesian.posteriorMean_isBayesEstimator_sqLoss P π₀

/-! ### Section 16.6: Normal-Gamma Distribution, Means, and Scaled Student t Marginal -/

/-- PSE Result (16.6 normal-gamma means).
Precision-parametrized Gaussian Lebesgue density `N(μ, 1 / (λ ν))` for `λ ν > 0`, falling back to
`N(μ, 1)` on `λ ν ≤ 0` so that the induced kernel is Markov everywhere on `ℝ`. -/
def normalPrecDensity (μ lam ν x : ℝ) : ℝ≥0∞ :=
  if 0 < lam * ν then gaussianPDF μ (1 / (lam * ν)).toNNReal x else gaussianPDF μ 1 x

/-- PSE Result (16.6 normal-gamma means).
Joint measurability of `normalPrecDensity μ lam` in `(ν, x)`. -/
lemma measurable_uncurry_normalPrecDensity (μ lam : ℝ) :
    Measurable (Function.uncurry (normalPrecDensity μ lam)) := by
  change Measurable (fun p : ℝ × ℝ =>
    if 0 < lam * p.1 then gaussianPDF μ (1 / (lam * p.1)).toNNReal p.2 else gaussianPDF μ 1 p.2)
  refine Measurable.ite (measurableSet_lt measurable_const (measurable_const.mul measurable_fst)) ?_ ?_
  · refine Measurable.ennreal_ofReal ?_
    have hg : Measurable (fun q : ℝ × ℝ≥0 × ℝ => gaussianPDFReal q.1 q.2.1 q.2.2) :=
      measurable_uncurry_gaussianPDFReal
    exact hg.comp (measurable_const.prodMk
      (((measurable_const.div (measurable_const.mul measurable_fst)).real_toNNReal).prodMk
        measurable_snd))
  · exact (measurable_gaussianPDFReal μ 1).ennreal_ofReal.comp measurable_snd

/-- PSE Result (16.6 normal-gamma means).
Conditional Gaussian Markov kernel `ν ↦ N(μ, 1 / (λ ν))` (for `λ ν > 0`, `N(μ, 1)` otherwise). -/
def normalGammaKernel (μ lam : ℝ) : Kernel ℝ ℝ :=
  Kernel.withDensity (Kernel.const ℝ volume) (normalPrecDensity μ lam)

/-- PSE Result (16.6 normal-gamma means).
`normalGammaKernel μ lam` is a Markov kernel for all real `μ` and `lam`. -/
instance isMarkovKernel_normalGammaKernel (μ lam : ℝ) :
    IsMarkovKernel (normalGammaKernel μ lam) := by
  refine ⟨fun ν => ⟨?_⟩⟩
  rw [normalGammaKernel, Kernel.withDensity_apply _ (measurable_uncurry_normalPrecDensity μ lam),
    Kernel.const_apply, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  unfold normalPrecDensity
  split_ifs with hpos
  · have hv : (1 / (lam * ν)).toNNReal ≠ 0 := by
      rw [ne_eq, Real.toNNReal_eq_zero, not_le]
      exact one_div_pos.mpr hpos
    exact lintegral_gaussianPDF_eq_one μ hv
  · exact lintegral_gaussianPDF_eq_one μ one_ne_zero

/-- PSE Result (16.6 normal-gamma means).
For `0 < lam` and `0 < ν`, `normalGammaKernel μ lam ν = gaussianReal μ (1 / (lam * ν)).toNNReal`. -/
theorem normalGammaKernel_apply_of_pos {μ lam ν : ℝ} (hlam : 0 < lam) (hν : 0 < ν) :
    normalGammaKernel μ lam ν = gaussianReal μ (1 / (lam * ν)).toNNReal := by
  have hpos : 0 < lam * ν := mul_pos hlam hν
  have hv : (1 / (lam * ν)).toNNReal ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero, not_le]
    exact one_div_pos.mpr hpos
  rw [normalGammaKernel, Kernel.withDensity_apply _ (measurable_uncurry_normalPrecDensity μ lam),
    Kernel.const_apply, gaussianReal_of_var_ne_zero μ hv]
  congr 1
  ext x
  simp [normalPrecDensity, hpos]

/-- PSE Result (16.6 normal-gamma means).
Un-swapped composition-product `gammaMeasure α β ⊗ₘ normalGammaKernel μ lam` on `(ν, x) : ℝ × ℝ`. -/
def normalGammaCompProd (μ lam α β : ℝ) : Measure (ℝ × ℝ) :=
  (ProbabilityTheory.gammaMeasure α β) ⊗ₘ (normalGammaKernel μ lam)

/-- PSE Result (16.6 normal-gamma means).
The Normal-Gamma hierarchical law `NormalGamma(μ, λ, α, β)` on `(X, ν) : ℝ × ℝ` (Definition 16.6),
obtained from `gammaMeasure α β ⊗ₘ normalGammaKernel μ lam` in `(X, ν)` coordinate order. -/
def normalGammaMeasure (μ lam α β : ℝ) : Measure (ℝ × ℝ) :=
  (normalGammaCompProd μ lam α β).map Prod.swap

/-- PSE Result (16.6 normal-gamma means).
`normalGammaCompProd μ lam α β` is a probability measure whenever `0 < α` and `0 < β`. -/
theorem isProbabilityMeasure_normalGammaCompProd {α β : ℝ} (μ lam : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    IsProbabilityMeasure (normalGammaCompProd μ lam α β) := by
  have : IsProbabilityMeasure (gammaMeasure α β) := isProbabilityMeasure_gammaMeasure hα hβ
  dsimp [normalGammaCompProd]
  infer_instance

/-- PSE Result (16.6 normal-gamma means).
`normalGammaMeasure μ lam α β` is a probability measure whenever `0 < α` and `0 < β`. -/
theorem isProbabilityMeasure_normalGammaMeasure {α β : ℝ} (μ lam : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    IsProbabilityMeasure (normalGammaMeasure μ lam α β) := by
  have : IsProbabilityMeasure (normalGammaCompProd μ lam α β) :=
    isProbabilityMeasure_normalGammaCompProd μ lam hα hβ
  exact ⟨by rw [normalGammaMeasure, Measure.map_apply measurable_swap MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

/-- PSE Result (16.6 normal-gamma means).
Normalized real joint Lebesgue density of `(X, ν) ~ NormalGamma(μ, λ, α, β)` (corrected
Definition 16.6, including the `1 / Γ(α)` normalization factor). -/
def normalGammaPDFReal (μ lam α β : ℝ) (p : ℝ × ℝ) : ℝ :=
  if 0 < p.2 then
    lam ^ ((1 : ℝ) / 2) * β ^ α / (Real.Gamma α * Real.sqrt (2 * Real.pi)) *
      p.2 ^ (α - 1 / 2) * Real.exp (-p.2 * (β + lam * (p.1 - μ) ^ 2 / 2))
  else 0

/-- PSE Result (16.6 normal-gamma means).
`ℝ≥0∞`-valued normalized joint Lebesgue density of `NormalGamma(μ, λ, α, β)`. -/
def normalGammaPDF (μ lam α β : ℝ) (p : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (normalGammaPDFReal μ lam α β p)

/-- PSE Result (16.6 normal-gamma means).
Measurability of `normalGammaPDFReal μ lam α β`. -/
@[fun_prop]
theorem measurable_normalGammaPDFReal (μ lam α β : ℝ) :
    Measurable (normalGammaPDFReal μ lam α β) := by
  unfold normalGammaPDFReal
  refine Measurable.ite (measurableSet_lt measurable_const measurable_snd) ?_ measurable_const
  exact ((measurable_const.mul (measurable_snd.pow_const (α - 1 / 2))).mul
    (Real.measurable_exp.comp
      ((measurable_snd.neg).mul
        (measurable_const.add
          ((measurable_const.mul ((measurable_fst.sub_const μ).pow_const 2)).div_const 2)))))

/-- PSE Result (16.6 normal-gamma means).
Measurability of `normalGammaPDF μ lam α β`. -/
@[fun_prop]
theorem measurable_normalGammaPDF (μ lam α β : ℝ) :
    Measurable (normalGammaPDF μ lam α β) :=
  (measurable_normalGammaPDFReal μ lam α β).ennreal_ofReal

/-- PSE Result (16.6 normal-gamma means).
Joint Lebesgue density representation: for `0 < lam`, `0 < α`, `0 < β`,
`normalGammaMeasure μ lam α β = (volume : Measure (ℝ × ℝ)).withDensity (normalGammaPDF μ lam α β)`. -/
theorem normalGammaMeasure_eq_withDensity {μ lam α β : ℝ}
    (hlam : 0 < lam) (hα : 0 < α) (hβ : 0 < β) :
    normalGammaMeasure μ lam α β =
      (volume : Measure (ℝ × ℝ)).withDensity (normalGammaPDF μ lam α β) := by
  have hg_meas : Measurable (gammaPDF α β) := (measurable_gammaPDFReal α β).ennreal_ofReal
  have hk_meas : Measurable (Function.uncurry (normalPrecDensity μ lam)) :=
    measurable_uncurry_normalPrecDensity μ lam
  have : IsMarkovKernel (Kernel.withDensity (Kernel.const ℝ volume) (normalPrecDensity μ lam)) := by
    rw [← normalGammaKernel]; infer_instance
  have hcomp : normalGammaCompProd μ lam α β =
      (volume.prod volume).withDensity
        (fun q : ℝ × ℝ => gammaPDF α β q.1 * normalPrecDensity μ lam q.1 q.2) := by
    rw [normalGammaCompProd, gammaMeasure, normalGammaKernel,
      Measure.withDensity_compProd_withDensity hg_meas hk_meas, Measure.compProd_const]
  have hswap_mp : MeasurePreserving Prod.swap (volume.prod volume : Measure (ℝ × ℝ))
      (volume.prod volume : Measure (ℝ × ℝ)) := Measure.measurePreserving_swap
  have hvol_eq : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
  rw [normalGammaMeasure, hcomp]
  set f_swapped : ℝ × ℝ → ℝ≥0∞ :=
    fun p => gammaPDF α β p.2 * normalPrecDensity μ lam p.2 p.1
  have hf_sw_meas : Measurable f_swapped :=
    (hg_meas.comp measurable_snd).mul (hk_meas.comp measurable_swap)
  have hcomp_swap : f_swapped ∘ Prod.swap =
      fun q : ℝ × ℝ => gammaPDF α β q.1 * normalPrecDensity μ lam q.1 q.2 := by
    ext q; rfl
  rw [← hcomp_swap, map_withDensity_comp_eq _ measurable_swap hf_sw_meas, hswap_mp.map_eq, hvol_eq]
  refine withDensity_congr_ae ?_
  have hnull : (volume.prod volume : Measure (ℝ × ℝ)) (univ ×ˢ {(0 : ℝ)}) = 0 := by
    rw [Measure.prod_prod, Real.volume_singleton, mul_zero]
  have hae : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), p.2 ≠ 0 := by
    rw [ae_iff]
    refine measure_mono_null (fun p hp => ?_) hnull
    have hp0 : p.2 = 0 := not_not.mp hp
    exact ⟨trivial, hp0⟩
  filter_upwards [hae] with p hp2
  rcases lt_trichotomy p.2 0 with hneg | heq | hpos
  · have h1 : gammaPDF α β p.2 = 0 := gammaPDF_of_neg hneg
    have h2 : normalGammaPDF μ lam α β p = 0 := by
      rw [normalGammaPDF, normalGammaPDFReal, ite_eq_right (not_lt.mpr hneg.le), ENNReal.ofReal_zero]
    simp [f_swapped, h1, h2]
  · exact absurd heq hp2
  · have hlamν : 0 < lam * p.2 := mul_pos hlam hpos
    have htoNN : ((1 / (lam * p.2)).toNNReal : ℝ) = 1 / (lam * p.2) :=
      Real.coe_toNNReal _ (one_div_pos.mpr hlamν).le
    dsimp [f_swapped]
    rw [normalPrecDensity, ite_eq_left hlamν, gammaPDF, gaussianPDF,
      ← ENNReal.ofReal_mul (gammaPDFReal_nonneg hα hβ p.2), normalGammaPDF]
    congr 1
    rw [gammaPDFReal, ite_eq_left hpos.le, gaussianPDFReal_def, htoNN,
      normalGammaPDFReal, ite_eq_left hpos]
    have hsqrt_div : (Real.sqrt (2 * Real.pi * (1 / (lam * p.2))))⁻¹ =
        lam ^ ((1 : ℝ) / 2) * p.2 ^ ((1 : ℝ) / 2) / Real.sqrt (2 * Real.pi) := by
      have h2pi : 0 < 2 * Real.pi := by positivity
      have hrew : 2 * Real.pi * (1 / (lam * p.2)) = (2 * Real.pi) / (lam * p.2) := by ring
      rw [hrew, Real.sqrt_div h2pi.le, inv_div, Real.sqrt_mul hlam.le,
        Real.sqrt_eq_rpow lam, Real.sqrt_eq_rpow p.2]
    have hpow : p.2 ^ (α - 1) * p.2 ^ ((1 : ℝ) / 2) = p.2 ^ (α - 1 / 2) := by
      rw [← Real.rpow_add hpos]
      congr 1; ring
    have hexp_arg : -(p.1 - μ) ^ 2 / (2 * (1 / (lam * p.2))) =
        -p.2 * (lam * (p.1 - μ) ^ 2 / 2) := by
      field_simp [hlam.ne', hpos.ne']
    have hexp : Real.exp (-(β * p.2)) * Real.exp (-(p.1 - μ) ^ 2 / (2 * (1 / (lam * p.2)))) =
        Real.exp (-p.2 * (β + lam * (p.1 - μ) ^ 2 / 2)) := by
      rw [hexp_arg, ← Real.exp_add]
      congr 1; ring
    rw [hsqrt_div]
    calc
      β ^ α / Real.Gamma α * p.2 ^ (α - 1) * Real.exp (-(β * p.2)) *
          (lam ^ ((1 : ℝ) / 2) * p.2 ^ ((1 : ℝ) / 2) / Real.sqrt (2 * Real.pi) *
            Real.exp (-(p.1 - μ) ^ 2 / (2 * (1 / (lam * p.2)))))
        = lam ^ ((1 : ℝ) / 2) * β ^ α / (Real.Gamma α * Real.sqrt (2 * Real.pi)) *
            (p.2 ^ (α - 1) * p.2 ^ ((1 : ℝ) / 2)) *
            (Real.exp (-(β * p.2)) * Real.exp (-(p.1 - μ) ^ 2 / (2 * (1 / (lam * p.2))))) := by
          field_simp [(Real.Gamma_pos_of_pos hα).ne',
            (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']
      _ = lam ^ ((1 : ℝ) / 2) * β ^ α / (Real.Gamma α * Real.sqrt (2 * Real.pi)) *
            p.2 ^ (α - 1 / 2) * Real.exp (-p.2 * (β + lam * (p.1 - μ) ^ 2 / 2)) := by
          rw [hpow, hexp]

/-- PSE Result (16.6 normal-gamma means).
The precision (`Prod.snd`) marginal of `normalGammaMeasure μ lam α β` is `gammaMeasure α β`. -/
theorem normalGammaMeasure_snd (μ lam α β : ℝ) :
    (normalGammaMeasure μ lam α β).map Prod.snd = ProbabilityTheory.gammaMeasure α β := by
  have : SFinite (gammaMeasure α β) := by rw [gammaMeasure]; infer_instance
  rw [normalGammaMeasure, Measure.map_map measurable_snd measurable_swap]
  have hcomp : Prod.snd ∘ (Prod.swap : ℝ × ℝ → ℝ × ℝ) = Prod.fst := rfl
  rw [hcomp]
  exact Measure.fst_compProd (gammaMeasure α β) (normalGammaKernel μ lam)

/-- PSE Result (16.6 scaled t marginal).
For `0 < lam`, `0 < α`, `0 < β` and squared scale `s = β / (lam * α)`, the `X`-marginal
(`Prod.fst`) of `normalGammaMeasure μ lam α β` has Lebesgue density
`Γ(α + 1/2) / (Γ(α) √(2π α s)) * (1 + (x - μ)² / (2 α s))^{-(α + 1/2)}` and equals the location-scale
Student `t` law `(studentT (2 * α)).map (fun t => μ + √s * t)`. -/
theorem result_16_6_scaled_t_marginal (μ : ℝ) {lam α β : ℝ}
    (hlam : 0 < lam) (hα : 0 < α) (hβ : 0 < β) :
    let s := β / (lam * α)
    (normalGammaMeasure μ lam α β).map Prod.fst =
      volume.withDensity (fun x => ENNReal.ofReal
        (Real.Gamma (α + 1 / 2) / (Real.Gamma α * Real.sqrt (2 * Real.pi * α * s)) *
          (1 + (x - μ) ^ 2 / (2 * α * s)) ^ (-(α + 1 / 2)))) ∧
    (normalGammaMeasure μ lam α β).map Prod.fst =
      (Hansen_PSE.Common.studentT (2 * α)).map (fun t => μ + Real.sqrt s * t) := by
  intro s
  have hs : 0 < s := by dsimp [s]; positivity
  have hα_half : 0 < α + 1 / 2 := by linarith
  have hinner : ∀ x : ℝ,
      (∫⁻ ν : ℝ, normalGammaPDF μ lam α β (x, ν)) =
        ENNReal.ofReal
          (Real.Gamma (α + 1 / 2) / (Real.Gamma α * Real.sqrt (2 * Real.pi * α * s)) *
            (1 + (x - μ) ^ 2 / (2 * α * s)) ^ (-(α + 1 / 2))) := by
    intro x
    have hsplit : (∫⁻ ν : ℝ, normalGammaPDF μ lam α β (x, ν)) =
        (∫⁻ ν in Iic (0 : ℝ), normalGammaPDF μ lam α β (x, ν)) +
          (∫⁻ ν in Ioi (0 : ℝ), normalGammaPDF μ lam α β (x, ν)) := by
      rw [← setLIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
        lintegral_union measurableSet_Ioi (Iic_disjoint_Ioi le_rfl)]
    have hleft : (∫⁻ ν in Iic (0 : ℝ), normalGammaPDF μ lam α β (x, ν)) = 0 := by
      rw [setLIntegral_congr_fun measurableSet_Iic (g := fun _ => 0)]
      · simp
      · intro ν hν
        change normalGammaPDF μ lam α β (x, ν) = 0
        rw [normalGammaPDF, normalGammaPDFReal, ite_eq_right (not_lt.mpr hν), ENNReal.ofReal_zero]
    rw [hsplit, hleft, zero_add]
    set B : ℝ := β + lam * (x - μ) ^ 2 / 2 with hB_def
    have hB_pos : 0 < B := by rw [hB_def]; positivity
    set C : ℝ := lam ^ ((1 : ℝ) / 2) * β ^ α / (Real.Gamma α * Real.sqrt (2 * Real.pi)) with hC_def
    have hC_pos : 0 < C := by rw [hC_def]; positivity
    have hcongr : (∫⁻ ν in Ioi (0 : ℝ), normalGammaPDF μ lam α β (x, ν)) =
        ∫⁻ ν in Ioi (0 : ℝ),
          ENNReal.ofReal (C * (ν ^ ((α + 1 / 2) - 1) * Real.exp (-(B * ν)))) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun ν hν => ?_
      rw [mem_Ioi] at hν
      rw [normalGammaPDF, normalGammaPDFReal, ite_eq_left hν]
      congr 1
      have hexp_eq : α - 1 / 2 = (α + 1 / 2) - 1 := by ring
      have harg_eq : -ν * B = -(B * ν) := by ring
      rw [← hB_def, ← hC_def, hexp_eq, harg_eq]
      ring
    rw [hcongr]
    have hint : IntegrableOn
        (fun ν : ℝ => C * (ν ^ ((α + 1 / 2) - 1) * Real.exp (-(B * ν)))) (Ioi 0) volume := by
      have hbase := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (α + 1 / 2) - 1)
        (b := B) (by linarith) (by norm_num) hB_pos
      refine IntegrableOn.congr_fun (hbase.const_mul C) (fun ν _ => ?_) measurableSet_Ioi
      change C * (ν ^ ((α + 1 / 2) - 1) * Real.exp (-B * ν ^ (1 : ℝ))) = _
      rw [Real.rpow_one, neg_mul]
    have hnn : ∀ᵐ ν ∂volume.restrict (Ioi (0 : ℝ)),
        0 ≤ C * (ν ^ ((α + 1 / 2) - 1) * Real.exp (-(B * ν))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with ν hν
      rw [mem_Ioi] at hν
      positivity
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_const_mul,
      Real.integral_rpow_mul_exp_neg_mul_Ioi hα_half hB_pos]
    congr 1
    have h2αs : 2 * α * s = 2 * β / lam := by
      dsimp [s]; field_simp [hlam.ne', hα.ne']
    have hB_factor : B = β * (1 + (x - μ) ^ 2 / (2 * α * s)) := by
      rw [hB_def, h2αs]
      field_simp [hlam.ne', hβ.ne']
    have h1_pos : 0 < 1 + (x - μ) ^ 2 / (2 * α * s) := by positivity
    have h1B : (1 / B) ^ (α + 1 / 2) =
        β ^ (-(α + 1 / 2)) * (1 + (x - μ) ^ 2 / (2 * α * s)) ^ (-(α + 1 / 2)) := by
      rw [hB_factor, one_div, mul_inv,
        Real.mul_rpow (inv_nonneg.mpr hβ.le) (inv_nonneg.mpr h1_pos.le),
        Real.inv_rpow hβ.le, ← Real.rpow_neg hβ.le,
        Real.inv_rpow h1_pos.le, ← Real.rpow_neg h1_pos.le]
    have hβ_pow : β ^ α * β ^ (-(α + 1 / 2)) = (Real.sqrt β)⁻¹ := by
      rw [← Real.rpow_add hβ, show α + -(α + 1 / 2) = -(1 / 2 : ℝ) from by ring,
        Real.rpow_neg hβ.le, ← Real.sqrt_eq_rpow]
    have hsqrt_denom : Real.sqrt (2 * Real.pi * α * s) =
        Real.sqrt (2 * Real.pi) * Real.sqrt β / lam ^ ((1 : ℝ) / 2) := by
      have hprod : 2 * Real.pi * α * s = (2 * Real.pi * β) / lam := by
        dsimp [s]; field_simp [hlam.ne', hα.ne']
      rw [hprod, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_eq_rpow lam]
    rw [h1B, hC_def, hsqrt_denom]
    have hlam_pow_ne : lam ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hlam _).ne'
    have hsqrtβ_ne : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
    have hsqrt2pi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hGα_ne : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
    calc
      lam ^ ((1 : ℝ) / 2) * β ^ α / (Real.Gamma α * Real.sqrt (2 * Real.pi)) *
          (β ^ (-(α + 1 / 2)) * (1 + (x - μ) ^ 2 / (2 * α * s)) ^ (-(α + 1 / 2)) *
            Real.Gamma (α + 1 / 2))
        = lam ^ ((1 : ℝ) / 2) * (β ^ α * β ^ (-(α + 1 / 2))) * Real.Gamma (α + 1 / 2) /
            (Real.Gamma α * Real.sqrt (2 * Real.pi)) *
            (1 + (x - μ) ^ 2 / (2 * α * s)) ^ (-(α + 1 / 2)) := by ring
      _ = Real.Gamma (α + 1 / 2) /
            (Real.Gamma α * (Real.sqrt (2 * Real.pi) * Real.sqrt β / lam ^ ((1 : ℝ) / 2))) *
            (1 + (x - μ) ^ 2 / (2 * α * s)) ^ (-(α + 1 / 2)) := by
          rw [hβ_pow]
          field_simp [hlam_pow_ne, hsqrtβ_ne, hsqrt2pi_ne, hGα_ne]
  have hpart1 : (normalGammaMeasure μ lam α β).map Prod.fst =
      volume.withDensity (fun x => ENNReal.ofReal
        (Real.Gamma (α + 1 / 2) / (Real.Gamma α * Real.sqrt (2 * Real.pi * α * s)) *
          (1 + (x - μ) ^ 2 / (2 * α * s)) ^ (-(α + 1 / 2)))) := by
    ext A hA
    rw [Measure.map_apply measurable_fst hA, normalGammaMeasure_eq_withDensity hlam hα hβ,
      withDensity_apply _ (measurable_fst hA), withDensity_apply _ hA,
      ← lintegral_indicator (measurable_fst hA), ← lintegral_indicator hA]
    have hvol_prod : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
    rw [hvol_prod, lintegral_prod _
      ((measurable_normalGammaPDF μ lam α β).indicator (measurable_fst hA)).aemeasurable]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ A
    · have hind : (fun ν : ℝ => ((Prod.fst ⁻¹' A).indicator (normalGammaPDF μ lam α β) (x, ν))) =
          fun ν : ℝ => normalGammaPDF μ lam α β (x, ν) := by
        ext ν
        have hmem : (x, ν) ∈ Prod.fst ⁻¹' A := hx
        exact indicator_of_mem hmem _
      rw [hind, indicator_of_mem hx, hinner x]
    · have hind : (fun ν : ℝ => ((Prod.fst ⁻¹' A).indicator (normalGammaPDF μ lam α β) (x, ν))) =
          fun _ : ℝ => 0 := by
        ext ν
        have hmem : (x, ν) ∉ Prod.fst ⁻¹' A := hx
        exact indicator_of_notMem hmem _
      rw [hind, lintegral_zero, indicator_of_notMem hx]
  refine ⟨hpart1, ?_⟩
  rw [hpart1]
  set σ : ℝ := Real.sqrt s with hσ_def
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hs
  let φ : ℝ → ℝ := fun t => μ + σ * t
  have hφ_meas : Measurable φ := measurable_const.add (measurable_const.mul measurable_id)
  have hvol_φ : (volume : Measure ℝ).map φ = ENNReal.ofReal σ⁻¹ • volume := by
    have hcomp : φ = (fun y => μ + y) ∘ (fun t => σ * t) := by ext t; rfl
    rw [hcomp, ← Measure.map_map (measurable_const_add μ) (measurable_const_mul σ),
      Real.map_volume_mul_left hσ_pos.ne',
      Measure.map_smul _ (measurable_const_add μ).aemeasurable,
      map_add_left_eq_self, abs_of_pos (inv_pos.mpr hσ_pos)]
  set g : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal
    (Real.Gamma (α + 1 / 2) / (Real.Gamma α * Real.sqrt (2 * Real.pi * α * s)) *
      (1 + (x - μ) ^ 2 / (2 * α * s)) ^ (-(α + 1 / 2)))
  have hg_meas : Measurable g := by
    refine Measurable.ennreal_ofReal ?_
    exact measurable_const.mul
      (((measurable_const.add (((measurable_id.sub_const μ).pow_const 2).div_const _))).pow_const _)
  have ht_eq : ENNReal.ofReal σ • (g ∘ φ) = Hansen_PSE.Common.studentTPDF (2 * α) := by
    ext t
    simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, g, φ,
      Hansen_PSE.Common.studentTPDF, Hansen_PSE.Common.studentTPDFReal]
    rw [← ENNReal.ofReal_mul hσ_pos.le]
    congr 1
    have hσ2 : σ ^ 2 = s := Real.sq_sqrt hs.le
    have harg : (μ + σ * t - μ) ^ 2 / (2 * α * s) = t ^ 2 / (2 * α) := by
      have hsub : μ + σ * t - μ = σ * t := by ring
      rw [hsub, mul_pow, hσ2]
      field_simp [hs.ne', hα.ne']
    have hexp1 : (2 * α + 1) / 2 = α + 1 / 2 := by ring
    have hexp2 : -(2 * α + 1) / 2 = -(α + 1 / 2) := by ring
    have hexp3 : 2 * α / 2 = α := by ring
    have hsqrt_eq : Real.sqrt (2 * Real.pi * α * s) = σ * Real.sqrt (2 * α * Real.pi) := by
      rw [hσ_def, ← Real.sqrt_mul hs.le]
      congr 1; ring
    rw [harg, hexp1, hexp2, hexp3, hsqrt_eq]
    field_simp [hσ_pos.ne', (Real.Gamma_pos_of_pos hα).ne',
      (Real.sqrt_pos.mpr (by positivity : 0 < 2 * α * Real.pi)).ne']
  rw [Hansen_PSE.Common.studentT, ← ht_eq,
    withDensity_smul' _ _ ENNReal.ofReal_ne_top,
    Measure.map_smul _ hφ_meas.aemeasurable,
    map_withDensity_comp_eq _ hφ_meas hg_meas, hvol_φ,
    withDensity_smul_measure, smul_smul,
    ← ENNReal.ofReal_mul hσ_pos.le, mul_inv_cancel₀ hσ_pos.ne',
    ENNReal.ofReal_one, one_smul]

/-- PSE Result (16.6 normal-gamma means).
First moments of `(X, ν) ~ NormalGamma(μ, λ, α, β)` (`0 < lam`, `0 < α`, `0 < β`):
`𝔼[ν] = α / β` unconditionally, and when `1 / 2 < α`, `X` (`Prod.fst`) is integrable and
`𝔼[X] = μ`. -/
theorem result_16_6_normal_gamma_means (μ : ℝ) {lam α β : ℝ}
    (hlam : 0 < lam) (hα : 0 < α) (hβ : 0 < β) :
    (∫ p, p.2 ∂(normalGammaMeasure μ lam α β) = α / β) ∧
      (1 / 2 < α →
        Integrable Prod.fst (normalGammaMeasure μ lam α β) ∧
          ∫ p, p.1 ∂(normalGammaMeasure μ lam α β) = μ) := by
  refine ⟨?_, fun hα12 => ?_⟩
  · have hsnd := normalGammaMeasure_snd μ lam α β
    have hmap : ∫ p, p.2 ∂(normalGammaMeasure μ lam α β) =
        ∫ ν, ν ∂((normalGammaMeasure μ lam α β).map Prod.snd) :=
      (integral_map measurable_snd.aemeasurable aestronglyMeasurable_id).symm
    rw [hmap, hsnd]
    exact StatLean.MultipleTesting.integral_id_gammaMeasure hα hβ
  · have hfst := (result_16_6_scaled_t_marginal μ hlam hα hβ).2
    set s : ℝ := β / (lam * α)
    have h2α : 1 < 2 * α := by linarith
    obtain ⟨ht_int, ht_mean⟩ := Hansen_PSE.Ch03.result_3_14_student_t_moments_part1 h2α
    have ht_int' : Integrable (fun t : ℝ => t) (Hansen_PSE.Common.studentT (2 * α)) := ht_int
    have : IsProbabilityMeasure (Hansen_PSE.Common.studentT (2 * α)) :=
      Hansen_PSE.Common.isProbabilityMeasure_studentT (by linarith)
    let φ : ℝ → ℝ := fun t => μ + Real.sqrt s * t
    have hφ_meas : Measurable φ := measurable_const.add (measurable_const.mul measurable_id)
    have hφ_int : Integrable φ (Hansen_PSE.Common.studentT (2 * α)) :=
      (integrable_const μ).add (ht_int'.const_mul (Real.sqrt s))
    have hid_int_map : Integrable (id : ℝ → ℝ) ((normalGammaMeasure μ lam α β).map Prod.fst) := by
      rw [hfst, integrable_map_measure aestronglyMeasurable_id hφ_meas.aemeasurable]
      exact hφ_int
    have hfst_int : Integrable Prod.fst (normalGammaMeasure μ lam α β) :=
      (integrable_map_measure aestronglyMeasurable_id measurable_fst.aemeasurable).mp hid_int_map
    refine ⟨hfst_int, ?_⟩
    calc
      ∫ p, p.1 ∂(normalGammaMeasure μ lam α β)
        = ∫ x, x ∂((normalGammaMeasure μ lam α β).map Prod.fst) :=
          (integral_map measurable_fst.aemeasurable aestronglyMeasurable_id).symm
      _ = ∫ x, x ∂((Hansen_PSE.Common.studentT (2 * α)).map φ) := by rw [hfst]
      _ = ∫ t, (μ + Real.sqrt s * t) ∂(Hansen_PSE.Common.studentT (2 * α)) :=
          integral_map hφ_meas.aemeasurable aestronglyMeasurable_id
      _ = μ + Real.sqrt s * ∫ t, t ∂(Hansen_PSE.Common.studentT (2 * α)) := by
          rw [integral_add (f := fun _ : ℝ => μ) (g := fun t : ℝ => Real.sqrt s * t)
              (integrable_const μ) (ht_int'.const_mul (Real.sqrt s)),
            integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
      _ = μ := by rw [ht_mean, mul_zero, add_zero]

/-- PSE Result (16.6 normal-gamma means).
`compProd` coordinate version of Result 16.6 on `gammaMeasure α β ⊗ₘ normalGammaKernel μ lam`:
`∫ q.1 = α / β`, and for `1 / 2 < α`, `Integrable Prod.snd` and `∫ q.2 = μ`. -/
theorem result_16_6_normal_gamma_means_compProd (μ : ℝ) {lam α β : ℝ}
    (hlam : 0 < lam) (hα : 0 < α) (hβ : 0 < β) :
    (∫ q, q.1 ∂(normalGammaCompProd μ lam α β) = α / β) ∧
      (1 / 2 < α →
        Integrable Prod.snd (normalGammaCompProd μ lam α β) ∧
          ∫ q, q.2 ∂(normalGammaCompProd μ lam α β) = μ) := by
  obtain ⟨hν, hX⟩ := result_16_6_normal_gamma_means μ hlam hα hβ
  refine ⟨?_, fun hα12 => ?_⟩
  · rw [← hν, normalGammaMeasure, integral_map measurable_swap.aemeasurable
      measurable_snd.aestronglyMeasurable]
    rfl
  · obtain ⟨hint, hm⟩ := hX hα12
    have hsnd_int : Integrable Prod.snd (normalGammaCompProd μ lam α β) := by
      rw [normalGammaMeasure,
        integrable_map_measure measurable_fst.aestronglyMeasurable measurable_swap.aemeasurable]
        at hint
      exact hint
    refine ⟨hsnd_int, ?_⟩
    exact (integral_map measurable_swap.aemeasurable
      measurable_fst.aestronglyMeasurable).symm.trans hm

/-- PSE Result (16.6 normal-gamma means).
Necessity of the guard `1 / 2 < α`: for `0 < α ≤ 1 / 2` the `X`-coordinate (`Prod.fst`) of
`NormalGamma(μ, λ, α, β)` is not integrable (its marginal is a scaled Student `t_{2α}` with
`2α ≤ 1`), so `𝔼[X] = μ` has no Lebesgue meaning there. -/
theorem result_16_6_normal_gamma_means_not_integrable (μ : ℝ) {lam α β : ℝ}
    (hlam : 0 < lam) (hα : 0 < α) (hβ : 0 < β) (hα12 : α ≤ 1 / 2) :
    ¬ Integrable Prod.fst (normalGammaMeasure μ lam α β) := by
  intro hint
  have hfst := (result_16_6_scaled_t_marginal μ hlam hα hβ).2
  set s : ℝ := β / (lam * α)
  have hs : 0 < s := by positivity
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have : IsProbabilityMeasure (Hansen_PSE.Common.studentT (2 * α)) :=
    Hansen_PSE.Common.isProbabilityMeasure_studentT (by linarith)
  let φ : ℝ → ℝ := fun t => μ + Real.sqrt s * t
  have hφ_meas : Measurable φ := measurable_const.add (measurable_const.mul measurable_id)
  have hid_map : Integrable (id : ℝ → ℝ) ((normalGammaMeasure μ lam α β).map Prod.fst) :=
    (integrable_map_measure aestronglyMeasurable_id measurable_fst.aemeasurable).mpr hint
  rw [hfst, integrable_map_measure aestronglyMeasurable_id hφ_meas.aemeasurable] at hid_map
  have ht : Integrable (fun t : ℝ => t) (Hansen_PSE.Common.studentT (2 * α)) := by
    have h1 : Integrable (fun t : ℝ => (Real.sqrt s)⁻¹ * ((μ + Real.sqrt s * t) - μ))
        (Hansen_PSE.Common.studentT (2 * α)) :=
      (hid_map.sub (integrable_const μ)).const_mul _
    refine h1.congr (ae_of_all _ fun t => ?_)
    dsimp only
    rw [add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ hsq.ne', one_mul]
  have habs : Integrable (fun x : ℝ => |x| ^ (1 : ℝ)) (Hansen_PSE.Common.studentT (2 * α)) := by
    refine ht.abs.congr (ae_of_all _ fun x => ?_)
    simp
  have h := (Hansen_PSE.Ch03.result_3_14_student_t_moments_part3 (r := 2 * α) (p := 1)
    (by linarith) zero_le_one).mp habs
  linarith

end Hansen_PSE.Ch16
