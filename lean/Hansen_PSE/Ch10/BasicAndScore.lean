import Hansen_PSE.Common.CramerRao
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Topology.Order.LocalExtr
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
Chapter 10, Sections 10.2-10.7: Likelihood, Identification, Invariance, and Zero-Mean Score.

Formalizes `Theorem 10.1`, `Theorem 10.2`, `Result (10.4 likelihood analog principle)`,
`Theorem 10.3`, `Result (10.7 score at an interior maximum)`, and `Theorem 10.4` of
Hansen (2022), *Probability and Statistics for Economists*, along with core Chapter 10
likelihood, Hessian, and Radon-Nikodym log-likelihood-ratio definitions.
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Matrix Finset InformationTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Hansen_PSE.Ch10

open Hansen_PSE.Common AsymptoticStatistics

/-! ### Core Chapter 10 Definitions -/

/-- PSE Theorem 10.2.
Model probability measure `P_θ = μ.withDensity (ENNReal.ofReal ∘ M.density θ)`. -/
def parametricMeasure {𝒳 Θ : Type*} [MeasurableSpace 𝒳]
    (M : ParametricFamily 𝒳 Θ) (μ : Measure 𝒳) (θ : Θ) : Measure 𝒳 :=
  μ.withDensity (fun x => ENNReal.ofReal (M.density θ x))

/-- PSE Theorem 10.2.
Expected log-density `ℓ(θ) = E_Q[log f(θ, X)]`. -/
def expectedLogLik {𝒳 Θ : Type*} [MeasurableSpace 𝒳]
    (f : Θ → 𝒳 → ℝ) (Q : Measure 𝒳) (θ : Θ) : ℝ :=
  ∫ x, Real.log (f θ x) ∂Q

/-- PSE Theorem 10.1.
Sample likelihood `L_n(θ) = ∏_{i < n} f(θ, X_i(ω))`. -/
def sampleLik {𝒳 Ω Θ : Type*}
    (f : Θ → 𝒳 → ℝ) (X : ℕ → Ω → 𝒳) (n : ℕ) (ω : Ω) (θ : Θ) : ℝ :=
  ∏ i ∈ Finset.range n, f θ (X i ω)

/-- PSE Theorem 10.1.
Sample log-likelihood `ℓ_n(θ) = ∑_{i < n} log f(θ, X_i(ω))`. -/
def sampleLogLik {𝒳 Ω Θ : Type*}
    (f : Θ → 𝒳 → ℝ) (X : ℕ → Ω → 𝒳) (n : ℕ) (ω : Ω) (θ : Θ) : ℝ :=
  ∑ i ∈ Finset.range n, Real.log (f θ (X i ω))

/-- PSE Result (10.4 likelihood analog principle).
Average sample log-likelihood `ℓ̄_n(θ) = n⁻¹ ℓ_n(θ)`. -/
def sampleAvgLogLik {𝒳 Ω Θ : Type*}
    (f : Θ → 𝒳 → ℝ) (X : ℕ → Ω → 𝒳) (n : ℕ) (ω : Ω) (θ : Θ) : ℝ :=
  (n : ℝ)⁻¹ * sampleLogLik f X n ω θ

/-- PSE Theorem 10.3.
Induced (profile) likelihood `L*(β) = ⨆_{θ ∈ Θ : h(θ) = β} L(θ)`. -/
def inducedLikelihood {E F : Type*} (Θ : Set E) (h : E → F) (L : E → ℝ) (β : F) : ℝ :=
  ⨆ θ : {θ : E // θ ∈ Θ ∧ h θ = β}, L θ.1

/-- PSE Result (10.7 expected single-observation Hessian).
Coordinate `m × m` Hessian matrix of `g : ℝ^m → ℝ` at `θ`. -/
def hessianMatrix {m : ℕ} (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (θ : EuclideanSpace ℝ (Fin m)) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j =>
    fderiv ℝ (fderiv ℝ g) θ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- PSE Result (10.7 expected single-observation Hessian).
Expected Hessian function `H(θ) = -∇²_θ E_Q[log f(θ, X)]`. -/
def expectedHessianFunc {𝒳 : Type*} [MeasurableSpace 𝒳] {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → 𝒳 → ℝ) (Q : Measure 𝒳)
    (θ : EuclideanSpace ℝ (Fin m)) : Matrix (Fin m) (Fin m) ℝ :=
  -hessianMatrix (expectedLogLik f Q) θ

/-- PSE Result (10.7 expected single-observation Hessian).
Population expected Hessian `H = H(θ₀)`. -/
def expectedHessian {𝒳 : Type*} [MeasurableSpace 𝒳] {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → 𝒳 → ℝ) (Q : Measure 𝒳)
    (θ₀ : EuclideanSpace ℝ (Fin m)) : Matrix (Fin m) (Fin m) ℝ :=
  expectedHessianFunc f Q θ₀

/-! ### Shared Radon-Nikodym / KLIC Density Bridge -/

/-- PSE Theorem 10.2.
Support containment `0 < f x → 0 < g x` `μ`-a.e. implies absolute continuity of the
corresponding `withDensity` measures. -/
lemma withDensity_ac_of_pos_imp {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳}
    {f g : 𝒳 → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hsupp : ∀ᵐ x ∂μ, 0 < f x → 0 < g x) :
    μ.withDensity (fun x => ENNReal.ofReal (f x)) ≪
      μ.withDensity (fun x => ENNReal.ofReal (g x)) := by
  refine Measure.AbsolutelyContinuous.mk fun s _hs hgs => ?_
  rw [withDensity_apply_eq_zero hg_meas.ennreal_ofReal] at hgs
  rw [withDensity_apply_eq_zero hf_meas.ennreal_ofReal]
  have hsub : {x | ENNReal.ofReal (f x) ≠ 0} ∩ s ⊆
      ({x | ENNReal.ofReal (g x) ≠ 0} ∩ s) ∪ {x | ¬ (0 < f x → 0 < g x)} := by
    intro x ⟨hfx, hxs⟩
    by_cases himp : 0 < f x → 0 < g x
    · left
      have hfpos : 0 < f x := ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hfx)
      exact ⟨(ENNReal.ofReal_pos.mpr (himp hfpos)).ne', hxs⟩
    · exact Or.inr himp
  exact measure_mono_null hsub (measure_union_null hgs (mem_ae_iff.mp hsupp))

/-- PSE Theorem 10.12.
Radon-Nikodym log-likelihood-ratio bridge for `withDensity` measures: when `P_f ≪ P_g` for
nonnegative measurable densities `f, g` wrt `σ`-finite `μ`, `llr P_f P_g` agrees `P_f`-almost
everywhere with both `log(f / g)` and `log f - log g` (and `0 < f x ∧ 0 < g x` `P_f`-a.e.). -/
lemma llr_withDensity_ae {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [SigmaFinite μ]
    {f g : 𝒳 → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hac : μ.withDensity (fun x => ENNReal.ofReal (f x)) ≪
      μ.withDensity (fun x => ENNReal.ofReal (g x))) :
    let P_f := μ.withDensity (fun x => ENNReal.ofReal (f x))
    let P_g := μ.withDensity (fun x => ENNReal.ofReal (g x))
    (∀ᵐ x ∂P_f, 0 < f x ∧ 0 < g x) ∧
      (llr P_f P_g =ᵐ[P_f] fun x => Real.log (f x / g x)) ∧
      (llr P_f P_g =ᵐ[P_f] fun x => Real.log (f x) - Real.log (g x)) := by
  intro P_f P_g
  let Z_g : Set 𝒳 := {x | g x = 0}
  have hPg_Zg : P_g Z_g = 0 := by
    dsimp [P_g]
    rw [withDensity_apply_eq_zero hg_meas.ennreal_ofReal]
    have hempty : {x | ENNReal.ofReal (g x) ≠ 0} ∩ Z_g = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hne hgx
      simp [Z_g] at hgx
      simp [hgx] at hne
    rw [hempty, measure_empty]
  have hPf_Zg : P_f Z_g = 0 := hac hPg_Zg
  have hμ_inter : μ ({x | ENNReal.ofReal (f x) ≠ 0} ∩ Z_g) = 0 :=
    (withDensity_apply_eq_zero hf_meas.ennreal_ofReal).mp hPf_Zg
  have hae_mul : ((fun x => ENNReal.ofReal (g x)) * (fun x => ENNReal.ofReal (f x / g x))) =ᵐ[μ]
      fun x => ENNReal.ofReal (f x) := by
    have hae_not_inter : ∀ᵐ x ∂μ, x ∉ ({x | ENNReal.ofReal (f x) ≠ 0} ∩ Z_g) := by
      rw [ae_iff]
      exact measure_mono_null (fun x hx => by simpa using hx) hμ_inter
    filter_upwards [hae_not_inter] with x hx
    dsimp only [Pi.mul_apply]
    by_cases hgx : g x = 0
    · have hfx0 : ENNReal.ofReal (f x) = 0 := by
        by_contra hne
        exact hx ⟨hne, hgx⟩
      rw [hgx, ENNReal.ofReal_zero, zero_mul, hfx0]
    · rw [← ENNReal.ofReal_mul (hg_nn x), mul_div_cancel₀ _ hgx]
  have hwd_ratio : P_g.withDensity (fun x => ENNReal.ofReal (f x / g x)) = P_f := by
    dsimp [P_g, P_f]
    have hmul := withDensity_mul μ (f := fun x => ENNReal.ofReal (g x))
      (g := fun x => ENNReal.ofReal (f x / g x))
      hg_meas.ennreal_ofReal (Measurable.ennreal_ofReal (hf_meas.div hg_meas))
    rw [← hmul]
    exact withDensity_congr_ae hae_mul
  have hrn_eq_wd : P_g.withDensity (P_f.rnDeriv P_g) = P_f :=
    Measure.withDensity_rnDeriv_eq P_f P_g hac
  have hrn_Pg : P_f.rnDeriv P_g =ᵐ[P_g] fun x => ENNReal.ofReal (f x / g x) :=
    (withDensity_eq_iff_of_sigmaFinite (Measure.measurable_rnDeriv P_f P_g).aemeasurable
      (Measurable.ennreal_ofReal (hf_meas.div hg_meas)).aemeasurable).mp
      (hrn_eq_wd.trans hwd_ratio.symm)
  have hrn_Pf : P_f.rnDeriv P_g =ᵐ[P_f] fun x => ENNReal.ofReal (f x / g x) :=
    hac.ae_le hrn_Pg
  have hpos_f : ∀ᵐ x ∂P_f, 0 < f x := by
    dsimp [P_f]
    rw [ae_withDensity_iff hf_meas.ennreal_ofReal]
    exact ae_of_all μ fun x hx => ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hx)
  have hpos_g : ∀ᵐ x ∂P_f, 0 < g x := by
    have hnot_Zg : ∀ᵐ x ∂P_f, x ∉ Z_g := by
      rw [ae_iff]
      exact measure_mono_null (fun x hx => by simpa using hx) hPf_Zg
    filter_upwards [hnot_Zg] with x hx
    exact lt_of_le_of_ne (hg_nn x) (Ne.symm hx)
  have hllr_div : llr P_f P_g =ᵐ[P_f] fun x => Real.log (f x / g x) := by
    filter_upwards [hrn_Pf] with x hx
    simp only [llr_def, hx]
    rw [ENNReal.toReal_ofReal (div_nonneg (hf_nn x) (hg_nn x))]
  have hllr_sub : llr P_f P_g =ᵐ[P_f] fun x => Real.log (f x) - Real.log (g x) := by
    filter_upwards [hllr_div, hpos_f, hpos_g] with x hx hfx hgx
    rw [hx, Real.log_div hfx.ne' hgx.ne']
  exact ⟨hpos_f.and hpos_g, hllr_div, hllr_sub⟩

/-! ### Likelihood, Identification, Invariance, and Zero-Mean Score -/

/-- PSE Theorem 10.1.
Equivalence of likelihood and log-likelihood maximization on `Θ` at `θ_hat ∈ Θ` when `L > 0` on `Θ`. -/
theorem theorem_10_1 {Θ_type : Type*} {Θ : Set Θ_type} {L : Θ_type → ℝ} {θ_hat : Θ_type}
    (hθ_hat : θ_hat ∈ Θ) (hpos : ∀ θ ∈ Θ, 0 < L θ) :
    IsMaxOn L Θ θ_hat ↔ IsMaxOn (Real.log ∘ L) Θ θ_hat := by
  simp only [IsMaxOn, IsMaxFilter, eventually_principal, Function.comp_apply]
  refine ⟨fun h θ hθ => (Real.log_le_log_iff (hpos θ hθ) (hpos θ_hat hθ_hat)).mpr (h θ hθ),
    fun h θ hθ => (Real.log_le_log_iff (hpos θ hθ) (hpos θ_hat hθ_hat)).mp (h θ hθ)⟩

/-- PSE Theorem 10.1.
Equality of constrained maximizer sets `{θ ∈ Θ | IsMaxOn L Θ θ} = {θ ∈ Θ | IsMaxOn (log ∘ L) Θ θ}`. -/
theorem theorem_10_1_argmax {Θ_type : Type*} {Θ : Set Θ_type} {L : Θ_type → ℝ}
    (hpos : ∀ θ ∈ Θ, 0 < L θ) :
    {θ ∈ Θ | IsMaxOn L Θ θ} = {θ ∈ Θ | IsMaxOn (Real.log ∘ L) Θ θ} := by
  ext θ
  simp only [Set.mem_sep_iff]
  exact and_congr_right fun hθ => theorem_10_1 hθ hpos

/-- PSE Theorem 10.2.
Gibbs log-ratio representation `ℓ(θ₀) - ℓ(θ) = ∫ log(f(θ₀, x) / f(θ, x)) dP_{θ₀}`. -/
theorem theorem_10_2_gibbs_diff {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [SigmaFinite μ]
    {m : ℕ} (M : ParametricFamily 𝒳 (EuclideanSpace ℝ (Fin m)))
    {Θ : Set (EuclideanSpace ℝ (Fin m))} {θ₀ : EuclideanSpace ℝ (Fin m)} (hθ₀ : θ₀ ∈ Θ)
    (hint : ∀ θ ∈ Θ, Integrable (fun x => Real.log (M.density θ x)) (parametricMeasure M μ θ₀))
    (hsupp : ∀ θ ∈ Θ, ∀ᵐ x ∂μ, 0 < M.density θ₀ x → 0 < M.density θ x)
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) :
    expectedLogLik M.density (parametricMeasure M μ θ₀) θ₀ -
        expectedLogLik M.density (parametricMeasure M μ θ₀) θ =
      ∫ x, Real.log (M.density θ₀ x / M.density θ x) ∂(parametricMeasure M μ θ₀) := by
  have hac := withDensity_ac_of_pos_imp (M.density_meas θ₀) (M.density_meas θ) (hsupp θ hθ)
  obtain ⟨hpos_ae, _, _⟩ := llr_withDensity_ae (M.density_meas θ₀) (M.density_meas θ)
    (M.density_nonneg θ₀) (M.density_nonneg θ) hac
  unfold expectedLogLik
  rw [← integral_sub (hint θ₀ hθ₀) (hint θ hθ)]
  refine integral_congr_ae ?_
  filter_upwards [hpos_ae] with x ⟨h0, h1⟩
  exact (Real.log_div h0.ne' h1.ne').symm

/-- PSE Theorem 10.2.
Under correct specification, the true parameter `θ₀ ∈ Θ` maximizes `ℓ(θ) = E_{θ₀}[log f(θ, X)]`
over `Θ`, with strict inequality `ℓ(θ) < ℓ(θ₀)` at `θ ∈ Θ` if and only if `P_θ ≠ P_{θ₀}`. -/
theorem theorem_10_2 {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [SigmaFinite μ]
    {m : ℕ} (M : ParametricFamily 𝒳 (EuclideanSpace ℝ (Fin m))) (hPDF : IsPDFOf M μ)
    {Θ : Set (EuclideanSpace ℝ (Fin m))} {θ₀ : EuclideanSpace ℝ (Fin m)} (hθ₀ : θ₀ ∈ Θ)
    (hint : ∀ θ ∈ Θ, Integrable (fun x => Real.log (M.density θ x)) (parametricMeasure M μ θ₀))
    (hsupp : ∀ θ ∈ Θ, ∀ᵐ x ∂μ, 0 < M.density θ₀ x → 0 < M.density θ x) :
    IsMaxOn (expectedLogLik M.density (parametricMeasure M μ θ₀)) Θ θ₀ ∧
      ∀ θ ∈ Θ,
        (expectedLogLik M.density (parametricMeasure M μ θ₀) θ <
            expectedLogLik M.density (parametricMeasure M μ θ₀) θ₀ ↔
          parametricMeasure M μ θ ≠ parametricMeasure M μ θ₀) := by
  have hprob : ∀ θ, IsProbabilityMeasure (parametricMeasure M μ θ) :=
    isProbabilityMeasure_withDensity_parametric M μ hPDF
  have hkl : ∀ θ ∈ Θ,
      klDiv (parametricMeasure M μ θ₀) (parametricMeasure M μ θ) ≠ ∞ ∧
      (klDiv (parametricMeasure M μ θ₀) (parametricMeasure M μ θ)).toReal =
        expectedLogLik M.density (parametricMeasure M μ θ₀) θ₀ -
          expectedLogLik M.density (parametricMeasure M μ θ₀) θ := by
    intro θ hθ
    have : IsProbabilityMeasure (parametricMeasure M μ θ₀) := hprob θ₀
    have : IsProbabilityMeasure (parametricMeasure M μ θ) := hprob θ
    have hac : parametricMeasure M μ θ₀ ≪ parametricMeasure M μ θ :=
      withDensity_ac_of_pos_imp (M.density_meas θ₀) (M.density_meas θ) (hsupp θ hθ)
    have hllr_sub : llr (parametricMeasure M μ θ₀) (parametricMeasure M μ θ)
        =ᵐ[parametricMeasure M μ θ₀]
        fun x => Real.log (M.density θ₀ x) - Real.log (M.density θ x) :=
      (llr_withDensity_ae (M.density_meas θ₀) (M.density_meas θ)
        (M.density_nonneg θ₀) (M.density_nonneg θ) hac).2.2
    have hllr_int : Integrable (llr (parametricMeasure M μ θ₀) (parametricMeasure M μ θ))
        (parametricMeasure M μ θ₀) :=
      ((hint θ₀ hθ₀).sub (hint θ hθ)).congr hllr_sub.symm
    have hne_top : klDiv (parametricMeasure M μ θ₀) (parametricMeasure M μ θ) ≠ ∞ :=
      klDiv_ne_top hac hllr_int
    have htr : (klDiv (parametricMeasure M μ θ₀) (parametricMeasure M μ θ)).toReal =
        expectedLogLik M.density (parametricMeasure M μ θ₀) θ₀ -
          expectedLogLik M.density (parametricMeasure M μ θ₀) θ := by
      rw [toReal_klDiv_of_measure_eq hac (by simp), integral_congr_ae hllr_sub,
        integral_sub (hint θ₀ hθ₀) (hint θ hθ)]
      rfl
    exact ⟨hne_top, htr⟩
  refine ⟨fun θ hθ => ?_, fun θ hθ => ?_⟩
  · change expectedLogLik M.density (parametricMeasure M μ θ₀) θ ≤
      expectedLogLik M.density (parametricMeasure M μ θ₀) θ₀
    have hnn : 0 ≤ (klDiv (parametricMeasure M μ θ₀) (parametricMeasure M μ θ)).toReal :=
      ENNReal.toReal_nonneg
    rw [(hkl θ hθ).2] at hnn
    linarith
  · have : IsProbabilityMeasure (parametricMeasure M μ θ₀) := hprob θ₀
    have : IsProbabilityMeasure (parametricMeasure M μ θ) := hprob θ
    obtain ⟨hne_top, htr⟩ := hkl θ hθ
    have hpos_iff :
        0 < expectedLogLik M.density (parametricMeasure M μ θ₀) θ₀ -
          expectedLogLik M.density (parametricMeasure M μ θ₀) θ ↔
          parametricMeasure M μ θ ≠ parametricMeasure M μ θ₀ := by
      rw [← htr, ENNReal.toReal_pos_iff, pos_iff_ne_zero]
      refine ⟨fun h => fun heq => h.1 ((klDiv_eq_zero_iff).mpr heq.symm),
        fun hne => ⟨fun hz => hne ((klDiv_eq_zero_iff).mp hz).symm, hne_top.lt_top⟩⟩
    exact ⟨fun hlt => hpos_iff.mp (sub_pos.mpr hlt), fun hne => sub_pos.mp (hpos_iff.mpr hne)⟩

/-- PSE Result (10.4 likelihood analog principle).
Under correct specification with `1 ≤ n` and positive sample densities on `Θ`, `θ₀` maximizes the
population expected log-density `ℓ` on `Θ` while `θ_hat ∈ Θ` maximizes `L_n` on `Θ` if and only if
`θ_hat` maximizes the sample analog `ℓ̄_n = n⁻¹ ℓ_n` on `Θ`. -/
theorem result_10_4_likelihood_analog_principle
    {𝒳 Ω : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [SigmaFinite μ]
    {m : ℕ} (M : ParametricFamily 𝒳 (EuclideanSpace ℝ (Fin m))) (hPDF : IsPDFOf M μ)
    {Θ : Set (EuclideanSpace ℝ (Fin m))} {θ₀ : EuclideanSpace ℝ (Fin m)} (hθ₀ : θ₀ ∈ Θ)
    (hint : ∀ θ ∈ Θ, Integrable (fun x => Real.log (M.density θ x)) (parametricMeasure M μ θ₀))
    (hsupp : ∀ θ ∈ Θ, ∀ᵐ x ∂μ, 0 < M.density θ₀ x → 0 < M.density θ x)
    {X : ℕ → Ω → 𝒳} {n : ℕ} (hn : 1 ≤ n) {ω : Ω}
    {θ_hat : EuclideanSpace ℝ (Fin m)} (hθ_hat : θ_hat ∈ Θ)
    (hpos_sample : ∀ θ ∈ Θ, ∀ i ∈ Finset.range n, 0 < M.density θ (X i ω)) :
    IsMaxOn (expectedLogLik M.density (parametricMeasure M μ θ₀)) Θ θ₀ ∧
      (IsMaxOn (sampleLik M.density X n ω) Θ θ_hat ↔
        IsMaxOn (sampleAvgLogLik M.density X n ω) Θ θ_hat) := by
  refine ⟨(theorem_10_2 M hPDF hθ₀ hint hsupp).1, ?_⟩
  have hL_pos : ∀ θ ∈ Θ, 0 < sampleLik M.density X n ω θ :=
    fun θ hθ => Finset.prod_pos fun i hi => hpos_sample θ hθ i hi
  have hlog_eq : ∀ θ ∈ Θ, Real.log (sampleLik M.density X n ω θ) = sampleLogLik M.density X n ω θ := by
    intro θ hθ
    unfold sampleLik sampleLogLik
    exact Real.log_prod fun i hi => (hpos_sample θ hθ i hi).ne'
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [theorem_10_1 hθ_hat hL_pos]
  simp only [IsMaxOn, IsMaxFilter, eventually_principal, Function.comp_apply, sampleAvgLogLik]
  refine ⟨fun h θ hθ => ?_, fun h θ hθ => ?_⟩
  · rw [← hlog_eq θ hθ, ← hlog_eq θ_hat hθ_hat]
    exact mul_le_mul_of_nonneg_left (h θ hθ) (inv_pos.mpr hn_pos).le
  · have hm := h θ hθ
    rw [← hlog_eq θ hθ, ← hlog_eq θ_hat hθ_hat] at hm
    exact le_of_mul_le_mul_left hm (inv_pos.mpr hn_pos)

/-- PSE Theorem 10.3.
Zehna's invariance theorem for the MLE: if `θ_hat ∈ Θ` maximizes `L` on `Θ`, then for any
transformation `h : E → F`, `h(θ_hat)` maximizes the induced likelihood `L*` on `h '' Θ` and
`L*(h(θ_hat)) = L(θ_hat)`. -/
theorem theorem_10_3 {E F : Type*} {Θ : Set E} (h : E → F) {L : E → ℝ} {θ_hat : E}
    (hθ_hat : θ_hat ∈ Θ) (hmax : IsMaxOn L Θ θ_hat) :
    IsMaxOn (inducedLikelihood Θ h L) (h '' Θ) (h θ_hat) ∧
      inducedLikelihood Θ h L (h θ_hat) = L θ_hat := by
  have hbdd : ∀ β : F, BddAbove (Set.range fun θ : {θ : E // θ ∈ Θ ∧ h θ = β} => L θ.1) := by
    intro β
    refine ⟨L θ_hat, ?_⟩
    rintro _ ⟨θ, rfl⟩
    exact hmax θ.2.1
  have heval : inducedLikelihood Θ h L (h θ_hat) = L θ_hat := by
    unfold inducedLikelihood
    have : Nonempty {θ : E // θ ∈ Θ ∧ h θ = h θ_hat} := ⟨⟨θ_hat, hθ_hat, rfl⟩⟩
    exact le_antisymm (ciSup_le fun (θ : {θ : E // θ ∈ Θ ∧ h θ = h θ_hat}) => hmax θ.2.1)
      (le_ciSup (hbdd (h θ_hat)) ⟨θ_hat, hθ_hat, rfl⟩)
  refine ⟨?_, heval⟩
  rintro β ⟨θ, hθ, rfl⟩
  change inducedLikelihood Θ h L (h θ) ≤ inducedLikelihood Θ h L (h θ_hat)
  rw [heval]
  unfold inducedLikelihood
  have : Nonempty {u : E // u ∈ Θ ∧ h u = h θ} := ⟨⟨θ, hθ, rfl⟩⟩
  exact ciSup_le fun (u : {u : E // u ∈ Θ ∧ h u = h θ}) => hmax u.2.1

/-- PSE Result (10.7 score at an interior maximum).
First-order optimality condition: if `θ_hat ∈ interior Θ` maximizes `ℓ_n` on `Θ` and `ℓ_n` has
Fréchet derivative `D` at `θ_hat`, then `D = 0`. -/
theorem result_10_7_score_at_interior_maximum
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Θ : Set E} {ℓ_n : E → ℝ} {θ_hat : E} {D : E →L[ℝ] ℝ}
    (hint : θ_hat ∈ interior Θ) (hmax : IsMaxOn ℓ_n Θ θ_hat)
    (hderiv : HasFDerivAt ℓ_n D θ_hat) :
    D = 0 := by
  have hnhds : Θ ∈ 𝓝 θ_hat :=
    Filter.mem_of_superset (isOpen_interior.mem_nhds hint) interior_subset
  exact (hmax.isLocalMax hnhds).hasFDerivAt_eq_zero hderiv

/-- PSE Result (10.7 score at an interior maximum).
Gradient form of first-order interior optimality: `gradient ℓ_n θ_hat = 0`. -/
theorem result_10_7_score_at_interior_maximum_gradient
    {m : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {ℓ_n : EuclideanSpace ℝ (Fin m) → ℝ} {θ_hat : EuclideanSpace ℝ (Fin m)}
    (hint : θ_hat ∈ interior Θ) (hmax : IsMaxOn ℓ_n Θ θ_hat)
    (hdiff : DifferentiableAt ℝ ℓ_n θ_hat) :
    gradient ℓ_n θ_hat = 0 := by
  have hD := result_10_7_score_at_interior_maximum hint hmax hdiff.hasFDerivAt
  rw [gradient, hD, map_zero]

/-- PSE Theorem 10.4.
Under correct specification, interior `θ₀ ∈ interior Θ`, parameter-independent positive support
`0 < f θ x`, and dominated local differentiability on `ball θ₀ r` (`r > 0`), the efficient score
`s(θ₀, X)` is integrable and has expectation zero under `Q = P_{θ₀}`. -/
theorem theorem_10_4 {𝒳 : Type*} [MeasurableSpace 𝒳] {m : ℕ}
    (M : ParametricFamily 𝒳 (EuclideanSpace ℝ (Fin m))) (μ : Measure 𝒳)
    (hPDF : IsPDFOf M μ)
    {Θ : Set (EuclideanSpace ℝ (Fin m))} {θ₀ : EuclideanSpace ℝ (Fin m)}
    (_hθ₀_int : θ₀ ∈ interior Θ) {r : ℝ} (hr : 0 < r)
    (hf_pos : ∀ θ x, 0 < M.density θ x)
    {f' : EuclideanSpace ℝ (Fin m) → 𝒳 → (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)}
    (hf_diff : ∀ᵐ x ∂μ, ∀ θ ∈ Metric.ball θ₀ r,
      HasFDerivAt (fun u => M.density u x) (f' θ x) θ)
    {F : 𝒳 → ℝ} (hF_int : Integrable F μ)
    (hf_bound : ∀ᵐ x ∂μ, ∀ θ ∈ Metric.ball θ₀ r, ‖f' θ x‖ ≤ F x) :
    Integrable (obsScore M.density θ₀) (parametricMeasure M μ θ₀) ∧
      (∫ x, obsScore M.density θ₀ x ∂(parametricMeasure M μ θ₀)) = 0 :=
  integrable_and_integral_obsScore_eq_zero M μ hPDF hr hf_pos hf_diff hF_int hf_bound

/-- PSE Theorem 10.3.
Set form of the invariance property: when `L` attains its supremum on every fiber
`{u ∈ Θ | h u = h θ}`, `h '' (argmax_Θ L) = argmax_{h '' Θ} L*`, where `L* = inducedLikelihood Θ h L`. -/
theorem theorem_10_3_image_argmax {E F : Type*} {Θ : Set E} (h : E → F) {L : E → ℝ}
    (hattain : ∀ θ ∈ Θ, ∃ u ∈ Θ, h u = h θ ∧ ∀ v ∈ Θ, h v = h θ → L v ≤ L u) :
    h '' {θ ∈ Θ | IsMaxOn L Θ θ} =
      {β ∈ h '' Θ | IsMaxOn (inducedLikelihood Θ h L) (h '' Θ) β} := by
  have hbdd : ∀ β : F, BddAbove (Set.range fun θ : {θ : E // θ ∈ Θ ∧ h θ = β} => L θ.1) := by
    intro β
    by_cases hne : ∃ θ, θ ∈ Θ ∧ h θ = β
    · obtain ⟨θ, hθ, rfl⟩ := hne
      obtain ⟨u, -, -, hu_max⟩ := hattain θ hθ
      refine ⟨L u, ?_⟩
      rintro _ ⟨v, rfl⟩
      exact hu_max v.1 v.2.1 v.2.2
    · refine ⟨0, ?_⟩
      rintro _ ⟨v, rfl⟩
      exact absurd ⟨v.1, v.2⟩ hne
  ext β
  constructor
  · rintro ⟨θ, ⟨hθ, hθmax⟩, rfl⟩
    exact ⟨⟨θ, hθ, rfl⟩, (theorem_10_3 h hθ hθmax).1⟩
  · rintro ⟨⟨θ, hθ, rfl⟩, hβmax⟩
    obtain ⟨u, hu, hhu, hu_max⟩ := hattain θ hθ
    refine ⟨u, ⟨hu, ?_⟩, hhu⟩
    have hLu : inducedLikelihood Θ h L (h θ) = L u := by
      unfold inducedLikelihood
      have : Nonempty {v : E // v ∈ Θ ∧ h v = h θ} := ⟨⟨θ, hθ, rfl⟩⟩
      exact le_antisymm (ciSup_le fun v => hu_max v.1 v.2.1 v.2.2)
        (le_ciSup (hbdd (h θ)) ⟨u, hu, hhu⟩)
    intro v hv
    change L v ≤ L u
    calc L v ≤ inducedLikelihood Θ h L (h v) := le_ciSup (hbdd (h v)) ⟨v, hv, rfl⟩
      _ ≤ inducedLikelihood Θ h L (h θ) := hβmax ⟨v, hv, rfl⟩
      _ = L u := hLu

/-- PSE Theorem 10.4.
Zero-mean efficient score with no positivity hypothesis on the densities: under dominated local
differentiability of `θ ↦ f(θ, x)` on `ball θ₀ r` (`r > 0`), `s(θ₀, X)` is `P_{θ₀}`-integrable with
mean zero. At `μ`-a.e. `x` with `f(θ₀, x) = 0`, `θ₀` minimizes `θ ↦ f(θ, x) ≥ 0`, so
`∇_θ f(θ₀, x) = 0`. Models with a proper, parameter-free support are therefore covered. -/
theorem theorem_10_4_of_nonneg {𝒳 : Type*} [MeasurableSpace 𝒳] {m : ℕ}
    (M : ParametricFamily 𝒳 (EuclideanSpace ℝ (Fin m))) (μ : Measure 𝒳)
    (hPDF : IsPDFOf M μ)
    {θ₀ : EuclideanSpace ℝ (Fin m)} {r : ℝ} (hr : 0 < r)
    {f' : EuclideanSpace ℝ (Fin m) → 𝒳 → (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)}
    (hf_diff : ∀ᵐ x ∂μ, ∀ θ ∈ Metric.ball θ₀ r,
      HasFDerivAt (fun u => M.density u x) (f' θ x) θ)
    {F : 𝒳 → ℝ} (hF_int : Integrable F μ)
    (hf_bound : ∀ᵐ x ∂μ, ∀ θ ∈ Metric.ball θ₀ r, ‖f' θ x‖ ≤ F x) :
    Integrable (obsScore M.density θ₀) (parametricMeasure M μ θ₀) ∧
      (∫ x, obsScore M.density θ₀ x ∂(parametricMeasure M μ θ₀)) = 0 := by
  unfold parametricMeasure
  have hball_nhds : Metric.ball θ₀ r ∈ 𝓝 θ₀ := Metric.ball_mem_nhds θ₀ hr
  have hf'_aesm : AEStronglyMeasurable (f' θ₀) μ :=
    aestronglyMeasurable_fderiv_of_hasFDerivAt hr
      (fun θ _ => (M.density_meas θ).aemeasurable)
      (hf_diff.mono fun x hx => hx θ₀ (Metric.mem_ball_self hr))
  have hderiv_int : HasFDerivAt (fun θ => ∫ x, M.density θ x ∂μ) (∫ x, f' θ₀ x ∂μ) θ₀ :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le hball_nhds
      (Eventually.of_forall fun θ => (M.density_meas θ).aestronglyMeasurable)
      (hPDF.density_integrable θ₀) hf'_aesm hf_bound hF_int hf_diff
  have hconst_int : HasFDerivAt (fun θ => ∫ x, M.density θ x ∂μ)
      (0 : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) θ₀ := by
    have heq : (fun θ => ∫ x, M.density θ x ∂μ) =ᶠ[𝓝 θ₀] fun _ => (1 : ℝ) :=
      Eventually.of_forall fun θ => hPDF.density_integral_eq_one θ
    exact (hasFDerivAt_const (1 : ℝ) θ₀).congr_of_eventuallyEq heq
  have hint_f'_zero : (∫ x, f' θ₀ x ∂μ) = 0 := hderiv_int.unique hconst_int
  have hf'_int : Integrable (f' θ₀) μ := by
    refine hF_int.mono' hf'_aesm ?_
    filter_upwards [hf_bound] with x hx
    exact hx θ₀ (Metric.mem_ball_self hr)
  let D : StrongDual ℝ (EuclideanSpace ℝ (Fin m)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm.toLinearIsometry.toContinuousLinearMap
  have hsmul_eq : (fun x => (ENNReal.ofReal (M.density θ₀ x)).toReal • obsScore M.density θ₀ x)
      =ᵐ[μ] fun x => D (f' θ₀ x) := by
    filter_upwards [hf_diff] with x hx
    have hx0 := hx θ₀ (Metric.mem_ball_self hr)
    rcases (M.density_nonneg θ₀ x).lt_or_eq with hpos | hzero
    · have hlog : HasFDerivAt (fun u => Real.log (M.density u x))
          ((M.density θ₀ x)⁻¹ • f' θ₀ x) θ₀ := hx0.log hpos.ne'
      dsimp [obsScore, D]
      rw [ENNReal.toReal_ofReal hpos.le, gradient, hlog.fderiv, map_smul,
        smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    · have hmin : IsLocalMin (fun u => M.density u x) θ₀ :=
        Filter.Eventually.of_forall fun u => by
          show M.density θ₀ x ≤ M.density u x
          rw [← hzero]
          exact M.density_nonneg u x
      have hf'0 : f' θ₀ x = 0 := hmin.hasFDerivAt_eq_zero hx0
      rw [hf'0, map_zero, ← hzero, ENNReal.ofReal_zero, ENNReal.toReal_zero, zero_smul]
  have hDsymm_int : Integrable (fun x => D (f' θ₀ x)) μ := D.integrable_comp hf'_int
  have hdens_meas : Measurable (fun x => ENNReal.ofReal (M.density θ₀ x)) :=
    (M.density_meas θ₀).ennreal_ofReal
  have hdens_lt_top : ∀ᵐ x ∂μ, ENNReal.ofReal (M.density θ₀ x) < ∞ :=
    ae_of_all μ fun _ => ENNReal.ofReal_lt_top
  have hs_int : Integrable (obsScore M.density θ₀)
      (μ.withDensity fun x => ENNReal.ofReal (M.density θ₀ x)) :=
    (integrable_withDensity_iff_integrable_smul' hdens_meas hdens_lt_top).mpr
      (hDsymm_int.congr hsmul_eq.symm)
  have hs_zero : (∫ x, obsScore M.density θ₀ x
      ∂(μ.withDensity fun x => ENNReal.ofReal (M.density θ₀ x))) = 0 := by
    rw [integral_withDensity_eq_integral_toReal_smul hdens_meas hdens_lt_top,
      integral_congr_ae hsmul_eq,
      D.integral_comp_comm hf'_int,
      hint_f'_zero, map_zero]
  exact ⟨hs_int, hs_zero⟩

end Hansen_PSE.Ch10
