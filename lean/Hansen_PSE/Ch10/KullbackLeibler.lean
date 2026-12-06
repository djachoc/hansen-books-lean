import Hansen_PSE.Ch10.BasicAndScore

/-!
Chapter 10, Sections 10.16-10.17: Kullback-Leibler Divergence and Approximating Models.

Formalizes `Theorem 10.12`, `Theorem 10.13`, `Definition 10.12` (`IsPseudoTrueParam`), and
`Theorem 10.14` of Hansen (2022), *Probability and Statistics for Economists*.
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Matrix Finset InformationTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Hansen_PSE.Ch10

open Hansen_PSE.Common AsymptoticStatistics

/-- PSE Theorem 10.12.
Integral bridge between Hansen's density KLIC `∫ f(x) log(f(x) / g(x)) dμ` and Mathlib's
`(klDiv P_f P_g).toReal` when the divergence is finite and `P_f ≪ P_g` are probability measures with densities `f, g ≥ 0`. -/
theorem theorem_10_12_bridge {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [SigmaFinite μ]
    {f g : 𝒳 → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hPf_prob : IsProbabilityMeasure (μ.withDensity fun x => ENNReal.ofReal (f x)))
    (hPg_prob : IsProbabilityMeasure (μ.withDensity fun x => ENNReal.ofReal (g x)))
    (hac : μ.withDensity (fun x => ENNReal.ofReal (f x)) ≪
      μ.withDensity (fun x => ENNReal.ofReal (g x)))
    (_hfin : klDiv (μ.withDensity fun x => ENNReal.ofReal (f x))
      (μ.withDensity fun x => ENNReal.ofReal (g x)) ≠ ∞) :
    (klDiv (μ.withDensity fun x => ENNReal.ofReal (f x))
        (μ.withDensity fun x => ENNReal.ofReal (g x))).toReal =
      ∫ x, f x * Real.log (f x / g x) ∂μ := by
  obtain ⟨_, hllr_div, _⟩ := llr_withDensity_ae hf_meas hg_meas hf_nn hg_nn hac
  rw [toReal_klDiv_of_measure_eq hac (by simp), integral_congr_ae hllr_div,
    integral_withDensity_eq_integral_toReal_smul hf_meas.ennreal_ofReal
      (ae_of_all μ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all μ fun x => ?_)
  simp [ENNReal.toReal_ofReal (hf_nn x)]

/-- PSE Theorem 10.12.
Properties of Kullback-Leibler divergence between `P_f = μ.withDensity (ofReal ∘ f)` and
`P_g = μ.withDensity (ofReal ∘ g)`:
(1) `klDiv P_f P_f = 0`.
(2) `0 ≤ klDiv P_f P_g` (and `0 ≤ ∫ f log(f / g) dμ` when `P_f ≪ P_g`).
(3) `klDiv P_f P_f ≤ klDiv P_f P_g`, with equality `klDiv P_f P_g = 0 ↔ P_f = P_g`. -/
theorem theorem_10_12 {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [SigmaFinite μ]
    {f g : 𝒳 → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hPf_prob : IsProbabilityMeasure (μ.withDensity fun x => ENNReal.ofReal (f x)))
    (hPg_prob : IsProbabilityMeasure (μ.withDensity fun x => ENNReal.ofReal (g x))) :
    let P_f := μ.withDensity (fun x => ENNReal.ofReal (f x))
    let P_g := μ.withDensity (fun x => ENNReal.ofReal (g x))
    klDiv P_f P_f = 0 ∧
      0 ≤ klDiv P_f P_g ∧
      (P_f ≪ P_g → klDiv P_f P_g ≠ ∞ →
        (0 ≤ ∫ x, f x * Real.log (f x / g x) ∂μ) ∧
        ((∫ x, f x * Real.log (f x / g x) ∂μ) = 0 ↔ P_f = P_g)) ∧
      klDiv P_f P_f ≤ klDiv P_f P_g ∧
      (klDiv P_f P_g = 0 ↔ P_f = P_g) := by
  intro P_f P_g
  refine ⟨klDiv_self P_f, zero_le, fun hac hfin => ?_, ?_, klDiv_eq_zero_iff⟩
  · rw [← theorem_10_12_bridge hf_meas hg_meas hf_nn hg_nn hPf_prob hPg_prob hac hfin]
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    constructor
    · intro hz
      apply klDiv_eq_zero_iff.mp
      by_contra hne
      exact (ENNReal.toReal_pos hne hfin).ne' hz
    · intro hEq
      change (klDiv P_f P_g).toReal = 0
      rw [hEq, klDiv_self, ENNReal.toReal_zero]
  · rw [klDiv_self P_f]
    exact zero_le

/-- PSE Theorem 10.13.
Under correct specification, `θ₀` minimizes `θ ↦ klDiv P_{θ₀} P_θ` over `Θ`, and `θ₀` is the
unique minimizer in `Θ` if and only if the family is point-identified at `θ₀`
(`∀ θ ∈ Θ, θ ≠ θ₀ → P_θ ≠ P_{θ₀}`). -/
theorem theorem_10_13 {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [SigmaFinite μ]
    {m : ℕ} (M : ParametricFamily 𝒳 (EuclideanSpace ℝ (Fin m))) (hPDF : IsPDFOf M μ)
    {Θ : Set (EuclideanSpace ℝ (Fin m))} {θ₀ : EuclideanSpace ℝ (Fin m)} (_hθ₀ : θ₀ ∈ Θ) :
    (∀ θ ∈ Θ, klDiv (parametricMeasure M μ θ₀) (parametricMeasure M μ θ₀) ≤
      klDiv (parametricMeasure M μ θ₀) (parametricMeasure M μ θ)) ∧
    ((∀ θ ∈ Θ, θ ≠ θ₀ →
        klDiv (parametricMeasure M μ θ₀) (parametricMeasure M μ θ₀) <
          klDiv (parametricMeasure M μ θ₀) (parametricMeasure M μ θ)) ↔
      (∀ θ ∈ Θ, θ ≠ θ₀ → parametricMeasure M μ θ ≠ parametricMeasure M μ θ₀)) := by
  have : ∀ θ, IsProbabilityMeasure (parametricMeasure M μ θ) :=
    isProbabilityMeasure_withDensity_parametric M μ hPDF
  refine ⟨fun θ _ => by rw [klDiv_self]; exact zero_le, ?_⟩
  simp_rw [klDiv_self, pos_iff_ne_zero, ne_eq, klDiv_eq_zero_iff]
  refine ⟨fun h θ hθ hne heq => h θ hθ hne heq.symm,
    fun h θ hθ hne heq => h θ hθ hne heq.symm⟩

/-- PSE Theorem 10.14.
Definition 10.12: `θ_star` is a pseudo-true parameter on `Θ` for true distribution `Q` if
`θ_star ∈ Θ` and `θ_star` minimizes `θ ↦ klDiv Q (parametricMeasure M μ θ)` over `Θ`. -/
def IsPseudoTrueParam {𝒳 : Type*} [MeasurableSpace 𝒳] {m : ℕ}
    (M : ParametricFamily 𝒳 (EuclideanSpace ℝ (Fin m))) (μ : Measure 𝒳)
    (Q : Measure 𝒳) (Θ : Set (EuclideanSpace ℝ (Fin m)))
    (θ_star : EuclideanSpace ℝ (Fin m)) : Prop :=
  θ_star ∈ Θ ∧ IsMinOn (fun θ => klDiv Q (parametricMeasure M μ θ)) Θ θ_star

/-- PSE Theorem 10.14.
Under mis-specification with true density `g` (`P_g = μ.withDensity (ofReal ∘ g)`), finite entropy
`Integrable (log ∘ g) P_g`, `∀ θ ∈ Θ, Integrable (log ∘ f_θ) P_g`, and `∀ θ ∈ Θ, P_g ≪ P_θ`:
(1) for every `θ ∈ Θ`, `klDiv P_g P_θ ≠ ∞` and `(klDiv P_g P_θ).toReal = ∫ g log g dμ - ℓ(θ)`.
(2) for `θ_star ∈ Θ`, `IsMinOn (klDiv P_g ∘ P_·) Θ θ_star ↔ IsMaxOn ℓ Θ θ_star`. -/
theorem theorem_10_14 {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [SigmaFinite μ]
    {m : ℕ} (M : ParametricFamily 𝒳 (EuclideanSpace ℝ (Fin m))) (hPDF : IsPDFOf M μ)
    {g : 𝒳 → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x)
    (hPg_prob : IsProbabilityMeasure (μ.withDensity fun x => ENNReal.ofReal (g x)))
    {Θ : Set (EuclideanSpace ℝ (Fin m))}
    (hent : Integrable (fun x => Real.log (g x)) (μ.withDensity fun x => ENNReal.ofReal (g x)))
    (hlog_f : ∀ θ ∈ Θ,
      Integrable (fun x => Real.log (M.density θ x)) (μ.withDensity fun x => ENNReal.ofReal (g x)))
    (hac : ∀ θ ∈ Θ, μ.withDensity (fun x => ENNReal.ofReal (g x)) ≪ parametricMeasure M μ θ)
    {θ_star : EuclideanSpace ℝ (Fin m)} (hθ_star : θ_star ∈ Θ) :
    let P_g := μ.withDensity (fun x => ENNReal.ofReal (g x))
    (∀ θ ∈ Θ,
      klDiv P_g (parametricMeasure M μ θ) ≠ ∞ ∧
      (klDiv P_g (parametricMeasure M μ θ)).toReal =
        (∫ x, g x * Real.log (g x) ∂μ) - expectedLogLik M.density P_g θ) ∧
    (IsMinOn (fun θ => klDiv P_g (parametricMeasure M μ θ)) Θ θ_star ↔
      IsMaxOn (expectedLogLik M.density P_g) Θ θ_star) := by
  intro P_g
  have hprob : ∀ θ, IsProbabilityMeasure (parametricMeasure M μ θ) :=
    isProbabilityMeasure_withDensity_parametric M μ hPDF
  have hent_μ : (∫ x, Real.log (g x) ∂P_g) = ∫ x, g x * Real.log (g x) ∂μ := by
    dsimp [P_g]
    rw [integral_withDensity_eq_integral_toReal_smul hg_meas.ennreal_ofReal
      (ae_of_all μ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all μ fun x => ?_)
    simp [ENNReal.toReal_ofReal (hg_nn x)]
  have hdecomp : ∀ θ ∈ Θ,
      klDiv P_g (parametricMeasure M μ θ) ≠ ∞ ∧
      (klDiv P_g (parametricMeasure M μ θ)).toReal =
        (∫ x, g x * Real.log (g x) ∂μ) - expectedLogLik M.density P_g θ := by
    intro θ hθ
    have : IsProbabilityMeasure (parametricMeasure M μ θ) := hprob θ
    have hllr_sub : llr P_g (parametricMeasure M μ θ) =ᵐ[P_g]
        fun x => Real.log (g x) - Real.log (M.density θ x) :=
      (llr_withDensity_ae hg_meas (M.density_meas θ)
        hg_nn (M.density_nonneg θ) (hac θ hθ)).2.2
    have hllr_int : Integrable (llr P_g (parametricMeasure M μ θ)) P_g :=
      (hent.sub (hlog_f θ hθ)).congr hllr_sub.symm
    refine ⟨klDiv_ne_top (hac θ hθ) hllr_int, ?_⟩
    rw [toReal_klDiv_of_measure_eq (hac θ hθ) (by simp), integral_congr_ae hllr_sub,
      integral_sub hent (hlog_f θ hθ), hent_μ]
    rfl
  refine ⟨hdecomp, ?_⟩
  simp only [IsMinOn, IsMaxOn, IsMinFilter, IsMaxFilter, eventually_principal]
  obtain ⟨hne_star, htr_star⟩ := hdecomp θ_star hθ_star
  refine ⟨fun hmin θ hθ => ?_, fun hmax θ hθ => ?_⟩
  · obtain ⟨hne_θ, htr_θ⟩ := hdecomp θ hθ
    have hle := ENNReal.toReal_mono hne_θ (hmin θ hθ)
    rw [htr_star, htr_θ] at hle
    linarith
  · obtain ⟨hne_θ, htr_θ⟩ := hdecomp θ hθ
    rw [← ENNReal.toReal_le_toReal hne_star hne_θ, htr_star, htr_θ]
    linarith [hmax θ hθ]

end Hansen_PSE.Ch10
