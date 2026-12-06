import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Tactic

noncomputable section

open Filter Set MeasureTheory
open scoped Topology InnerProductSpace

namespace Hansen_METRICS.Ch21

abbrev runningSigma {Ω : Type*} (X : Ω → ℝ) : MeasurableSpace Ω :=
  MeasurableSpace.comap X inferInstance

abbrev controlSigma {Ω : Type*} {k : ℕ} (X : Ω → ℝ)
    (Z : Ω → EuclideanSpace ℝ (Fin k)) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω => (X ω, Z ω)) inferInstance

/-- ECON Theorem 21.1. The observed outcome in a sharp design selects the
potential outcome by the running variable and cutoff. -/
def sharpOutcome {Ω : Type*} (X Y₀ Y₁ : Ω → ℝ) (c : ℝ) : Ω → ℝ :=
  (X ⁻¹' Iio c).indicator Y₀ + (X ⁻¹' Iio c)ᶜ.indicator Y₁

/-- ECON Theorem 21.1. The sharp design selects the relevant conditional mean
on each side of the cutoff. -/
def sharpMean (m₀ m₁ : ℝ → ℝ) (c x : ℝ) : ℝ :=
  if x < c then m₀ x else m₁ x

private theorem condExp_sharpOutcome {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {X Y₀ Y₁ g₀ g₁ : Ω → ℝ} {c : ℝ} (hcut : MeasurableSet[m] (X ⁻¹' Iio c))
    (hY₀ : Integrable Y₀ μ) (hY₁ : Integrable Y₁ μ)
    (hg₀ : μ[Y₀ | m] =ᵐ[μ] g₀) (hg₁ : μ[Y₁ | m] =ᵐ[μ] g₁) :
    μ[sharpOutcome X Y₀ Y₁ c | m] =ᵐ[μ] fun ω => if X ω < c then g₀ ω else g₁ ω := by
  have hI₀ := condExp_indicator hY₀ hcut
  have hI₁ := condExp_indicator hY₁ hcut.compl
  have hA := condExp_add (hY₀.indicator (hm _ hcut))
    (hY₁.indicator (hm _ hcut.compl)) m
  filter_upwards [hI₀, hI₁, hA, hg₀, hg₁] with ω h₀ h₁ hA h₀' h₁'
  change μ[sharpOutcome X Y₀ Y₁ c | m] ω = _ at hA
  rw [hA]
  simp only [Pi.add_apply, h₀, h₁]
  by_cases h : X ω < c
  · simp [Set.indicator, h, h₀']
  · simp [Set.indicator, h, h₁']

private theorem sharpMean_oneSided {m₀ m₁ : ℝ → ℝ} {c : ℝ}
    (h₀ : ContinuousAt m₀ c) (h₁ : ContinuousAt m₁ c) :
    Tendsto (sharpMean m₀ m₁ c) (𝓝[>] c) (𝓝 (m₁ c)) ∧
      Tendsto (sharpMean m₀ m₁ c) (𝓝[<] c) (𝓝 (m₀ c)) := by
  refine ⟨(tendsto_nhdsWithin_of_tendsto_nhds h₁).congr' ?_,
    (tendsto_nhdsWithin_of_tendsto_nhds h₀).congr' ?_⟩
  · apply eventually_nhdsWithin_of_forall
    intro x hx
    exact (ite_eq_right (not_lt_of_ge (le_of_lt (mem_Ioi.mp hx)))).symm
  · apply eventually_nhdsWithin_of_forall
    intro x hx
    exact (ite_eq_left (mem_Iio.mp hx)).symm

/-- ECON Theorem 21.1. The sharp regression-discontinuity limits identify the
conditional treatment contrast at the cutoff, using continuous potential-outcome means. -/
theorem theorem_21_1 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y₀ Y₁ : Ω → ℝ} (hX : Measurable X)
    (hY₀ : Integrable Y₀ μ) (hY₁ : Integrable Y₁ μ) (m₀ m₁ : ℝ → ℝ) (c : ℝ)
    (hg₀ : μ[Y₀ | MeasurableSpace.comap X inferInstance] =ᵐ[μ] m₀ ∘ X)
    (hg₁ : μ[Y₁ | MeasurableSpace.comap X inferInstance] =ᵐ[μ] m₁ ∘ X)
    (h₀ : ContinuousAt m₀ c) (h₁ : ContinuousAt m₁ c) :
    (μ[sharpOutcome X Y₀ Y₁ c | (runningSigma X)] =ᵐ[μ] sharpMean m₀ m₁ c ∘ X) ∧
    Tendsto (sharpMean m₀ m₁ c) (𝓝[>] c) (𝓝 (m₁ c)) ∧
    Tendsto (sharpMean m₀ m₁ c) (𝓝[<] c) (𝓝 (m₀ c)) ∧
    (μ[Y₁ - Y₀ | (runningSigma X)] =ᵐ[μ] (m₁ - m₀) ∘ X) := by
  have hcut : MeasurableSet[(runningSigma X)] (X ⁻¹' Iio c) :=
    ⟨Iio c, measurableSet_Iio, rfl⟩
  obtain ⟨hr, hl⟩ := sharpMean_oneSided h₀ h₁
  refine ⟨condExp_sharpOutcome hX.comap_le hcut hY₀ hY₁ hg₀ hg₁, hr, hl, ?_⟩
  filter_upwards [condExp_sub hY₁ hY₀ (runningSigma X), hg₀, hg₁] with ω hω hω₀ hω₁
  simpa only [Pi.sub_apply, Function.comp_apply, hω₀, hω₁] using hω

/-- ECON Theorem 21.1. Identification from the observed CEF: every version `m` of
`E[Y | X]` that has one-sided limits at the cutoff has the limits `m₁ c` and `m₀ c`,
provided `X` puts positive mass on every one-sided neighbourhood of `c`. -/
theorem theorem_21_1_version_limits {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y₀ Y₁ : Ω → ℝ} (hX : Measurable X)
    (hY₀ : Integrable Y₀ μ) (hY₁ : Integrable Y₁ μ) (m₀ m₁ : ℝ → ℝ) (c : ℝ)
    (hg₀ : μ[Y₀ | MeasurableSpace.comap X inferInstance] =ᵐ[μ] m₀ ∘ X)
    (hg₁ : μ[Y₁ | MeasurableSpace.comap X inferInstance] =ᵐ[μ] m₁ ∘ X)
    (h₀ : ContinuousAt m₀ c) (h₁ : ContinuousAt m₁ c)
    (hRight : ∀ b, c < b → μ (X ⁻¹' Ioo c b) ≠ 0)
    (hLeft : ∀ a, a < c → μ (X ⁻¹' Ioo a c) ≠ 0)
    (m : ℝ → ℝ)
    (hm : μ[sharpOutcome X Y₀ Y₁ c | MeasurableSpace.comap X inferInstance] =ᵐ[μ] m ∘ X)
    {Lp Lm : ℝ} (hLp : Tendsto m (𝓝[>] c) (𝓝 Lp)) (hLm : Tendsto m (𝓝[<] c) (𝓝 Lm)) :
    Lp = m₁ c ∧ Lm = m₀ c ∧ Lp - Lm = m₁ c - m₀ c := by
  obtain ⟨hce, hr, hl, -⟩ := theorem_21_1 hX hY₀ hY₁ m₀ m₁ c hg₀ hg₁ h₀ h₁
  have hae : ∀ᵐ ω ∂μ, m (X ω) = sharpMean m₀ m₁ c (X ω) := by
    filter_upwards [hm, hce] with ω h1 h2
    exact h1.symm.trans h2
  have hfreq : ∀ s : Set ℝ, μ (X ⁻¹' s) ≠ 0 → ∃ x ∈ s, m x = sharpMean m₀ m₁ c x := by
    intro s hs
    by_contra hcon
    push Not at hcon
    exact hs (measure_mono_null (fun ω hω => hcon (X ω) hω) (ae_iff.mp hae))
  have hR : ∃ᶠ x in 𝓝[>] c, m x = sharpMean m₀ m₁ c x :=
    (nhdsGT_basis c).frequently_iff.mpr fun b hb => hfreq _ (hRight b hb)
  have hLf : ∃ᶠ x in 𝓝[<] c, m x = sharpMean m₀ m₁ c x :=
    (nhdsLT_basis c).frequently_iff.mpr fun a ha => hfreq _ (hLeft a ha)
  have eP := tendsto_nhds_unique_of_frequently_eq hLp hr hR
  have eM := tendsto_nhds_unique_of_frequently_eq hLm hl hLf
  exact ⟨eP, eM, by rw [eP, eM]⟩

/-- ECON Result (21.7 identification in partially linear RDD with covariates). A
common linear control term cancels at each fixed control value and under conditioning
on the running variable alone. -/
theorem result_21_7_identification_partially_linear_rdd {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {k : ℕ}
    {X Y₀ Y₁ : Ω → ℝ} {Z : Ω → EuclideanSpace ℝ (Fin k)}
    (hX : Measurable X) (hZ : Measurable Z)
    (hY₀ : Integrable Y₀ μ) (hY₁ : Integrable Y₁ μ)
    (m₀ m₁ : ℝ → ℝ) (hm₀ : Measurable m₀) (hm₁ : Measurable m₁)
    (c : ℝ) (β : EuclideanSpace ℝ (Fin k))
    (hg₀ : μ[Y₀ | MeasurableSpace.comap (fun ω => (X ω, Z ω)) inferInstance] =ᵐ[μ]
      fun ω => m₀ (X ω) + ⟪β, Z ω⟫_ℝ)
    (hg₁ : μ[Y₁ | MeasurableSpace.comap (fun ω => (X ω, Z ω)) inferInstance] =ᵐ[μ]
      fun ω => m₁ (X ω) + ⟪β, Z ω⟫_ℝ)
    (h₀ : ContinuousAt m₀ c) (h₁ : ContinuousAt m₁ c) :
    let m := fun x z => sharpMean m₀ m₁ c x + ⟪β, z⟫_ℝ
    (μ[sharpOutcome X Y₀ Y₁ c | (controlSigma X Z)] =ᵐ[μ] fun ω => m (X ω) (Z ω)) ∧
    (∀ z, Tendsto (fun x => m x z) (𝓝[>] c) (𝓝 (m₁ c + ⟪β, z⟫_ℝ)) ∧
      Tendsto (fun x => m x z) (𝓝[<] c) (𝓝 (m₀ c + ⟪β, z⟫_ℝ))) ∧
    (μ[Y₁ - Y₀ | (runningSigma X)] =ᵐ[μ] (m₁ - m₀) ∘ X) := by
  let XZ := fun ω => (X ω, Z ω)
  have hXZ : Measurable XZ := hX.prodMk hZ
  have hXZ' : Measurable[(controlSigma X Z)] XZ := Measurable.of_comap_le le_rfl
  have hX' : Measurable[(controlSigma X Z)] X := measurable_fst.comp hXZ'
  have hle : (runningSigma X) ≤ (controlSigma X Z) := hX'.comap_le
  have hcut : MeasurableSet[(controlSigma X Z)] (X ⁻¹' Iio c) := hX' measurableSet_Iio
  obtain ⟨hr, hl⟩ := sharpMean_oneSided h₀ h₁
  refine ⟨?_, fun z => ⟨hr.add tendsto_const_nhds, hl.add tendsto_const_nhds⟩, ?_⟩
  · apply (condExp_sharpOutcome hXZ.comap_le hcut hY₀ hY₁ hg₀ hg₁).trans
    exact .of_forall fun ω => by by_cases h : X ω < c <;> simp [sharpMean, h]
  · have hdiff : μ[Y₁ - Y₀ | (controlSigma X Z)] =ᵐ[μ] (m₁ - m₀) ∘ X := by
      filter_upwards [condExp_sub hY₁ hY₀ (controlSigma X Z), hg₀, hg₁] with ω hw hw₀ hw₁
      simpa only [Pi.sub_apply, Function.comp_apply, hw₀, hw₁, add_sub_add_right_eq_sub] using hw
    have hsm : StronglyMeasurable[(runningSigma X)] ((m₁ - m₀) ∘ X) :=
      ((hm₁.sub hm₀).comp (Measurable.of_comap_le le_rfl : Measurable[(runningSigma X)] X)).stronglyMeasurable
    have hint : Integrable ((m₁ - m₀) ∘ X) μ := integrable_condExp.congr hdiff
    have hcond := condExp_congr_ae (m := (runningSigma X)) hdiff
    exact (condExp_condExp_of_le hle hXZ.comap_le).symm.trans
      (hcond.trans (.of_forall fun ω =>
        congrFun (condExp_of_stronglyMeasurable hX.comap_le hsm hint) ω))

/-- The observed conditional mean jump minus the conditional control-index jump
identifies the treatment effect, even if the distribution of controls changes at the cutoff. -/
theorem result_21_7_identification_partially_linear_rdd_version_limits
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y₀ Y₁ B : Ω → ℝ} (hX : Measurable X)
    (hY₀ : Integrable Y₀ μ) (hY₁ : Integrable Y₁ μ) (hB : Integrable B μ)
    (m₀ m₁ m z : ℝ → ℝ) (c : ℝ)
    (h₀ : ContinuousAt m₀ c) (h₁ : ContinuousAt m₁ c)
    (hg₀ : μ[Y₀ - B | runningSigma X] =ᵐ[μ] m₀ ∘ X)
    (hg₁ : μ[Y₁ - B | runningSigma X] =ᵐ[μ] m₁ ∘ X)
    (hm : μ[sharpOutcome X Y₀ Y₁ c | runningSigma X] =ᵐ[μ] m ∘ X)
    (hz : μ[B | runningSigma X] =ᵐ[μ] z ∘ X)
    (hRight : ∀ b, c < b → μ (X ⁻¹' Ioo c b) ≠ 0)
    (hLeft : ∀ a, a < c → μ (X ⁻¹' Ioo a c) ≠ 0)
    {mp mm zp zm : ℝ}
    (hmp : Tendsto m (𝓝[>] c) (𝓝 mp)) (hmm : Tendsto m (𝓝[<] c) (𝓝 mm))
    (hzp : Tendsto z (𝓝[>] c) (𝓝 zp)) (hzm : Tendsto z (𝓝[<] c) (𝓝 zm)) :
    mp - mm - (zp - zm) = m₁ c - m₀ c := by
  classical
  have hEq : sharpOutcome X (Y₀ - B) (Y₁ - B) c = sharpOutcome X Y₀ Y₁ c - B := by
    funext ω
    by_cases h : X ω < c <;> simp [sharpOutcome, h]
  have hY : Integrable (sharpOutcome X Y₀ Y₁ c) μ := by
    have hcut : MeasurableSet (X ⁻¹' Iio c) := hX measurableSet_Iio
    exact (hY₀.indicator hcut).add (hY₁.indicator hcut.compl)
  have hadj : μ[sharpOutcome X (Y₀ - B) (Y₁ - B) c | runningSigma X] =ᵐ[μ] (m - z) ∘ X := by
    rw [hEq]
    filter_upwards [condExp_sub hY hB (runningSigma X), hm, hz] with ω hω h₁ω h₂ω
    simpa only [Pi.sub_apply, Function.comp_apply, h₁ω, h₂ω] using hω
  have h := (theorem_21_1_version_limits hX (hY₀.sub hB) (hY₁.sub hB) m₀ m₁ c
    hg₀ hg₁ h₀ h₁ hRight hLeft (m - z) hadj (hmp.sub hzp) (hmm.sub hzm)).2.2
  linarith only [h]

/-- ECON Theorem 21.2. With a nonzero propensity jump and conditional
uncorrelatedness near the cutoff, the fuzzy discontinuity ratio identifies
the conditional average treatment effect at the cutoff. -/
theorem theorem_21_2 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y₀ Y₁ D : Ω → ℝ} (_hX : Measurable X)
    (hY₀ : Integrable Y₀ μ) (hY₁ : Integrable Y₁ μ)
    (hD : Measurable D) (hBinary : ∀ ω, D ω = 0 ∨ D ω = 1)
    (m₀ m₁ p : ℝ → ℝ) (c δ pPlus pMinus : ℝ) (hδ : 0 < δ)
    (hg₀ : μ[Y₀ | MeasurableSpace.comap X inferInstance] =ᵐ[μ] m₀ ∘ X)
    (hg₁ : μ[Y₁ | MeasurableSpace.comap X inferInstance] =ᵐ[μ] m₁ ∘ X)
    (hgp : μ[D | MeasurableSpace.comap X inferInstance] =ᵐ[μ] p ∘ X)
    (hunc :
      let θ := Y₁ - Y₀
      ∀ᵐ ω ∂μ, |X ω - c| < δ →
        μ[θ * D | (runningSigma X)] ω = μ[θ | (runningSigma X)] ω * μ[D | (runningSigma X)] ω)
    (h₀ : ContinuousAt m₀ c) (h₁ : ContinuousAt m₁ c)
    (hpPlus : Tendsto p (𝓝[>] c) (𝓝 pPlus)) (hpMinus : Tendsto p (𝓝[<] c) (𝓝 pMinus))
    (hjump : pPlus ≠ pMinus) :
    let Y := Y₀ + (Y₁ - Y₀) * D
    let m := m₀ + (m₁ - m₀) * p
    let mPlus := m₀ c + (m₁ c - m₀ c) * pPlus
    let mMinus := m₀ c + (m₁ c - m₀ c) * pMinus
    (∃ r > 0, ∀ᵐ ω ∂μ, |X ω - c| < r → μ[Y | (runningSigma X)] ω = m (X ω)) ∧
    Tendsto m (𝓝[>] c) (𝓝 mPlus) ∧ Tendsto m (𝓝[<] c) (𝓝 mMinus) ∧
    (μ[Y₁ - Y₀ | (runningSigma X)] =ᵐ[μ] (m₁ - m₀) ∘ X) ∧
    (mPlus - mMinus) / (pPlus - pMinus) = m₁ c - m₀ c := by
  have hθ := hY₁.sub hY₀
  have hd : Integrable ((Y₁ - Y₀) * D) μ := by
    refine hθ.norm.mono' (hθ.aestronglyMeasurable.mul hD.aestronglyMeasurable)
      (.of_forall fun ω => ?_)
    rcases hBinary ω with h | h <;> simp [Pi.mul_apply, h, Real.norm_eq_abs]
  have hc : μ[Y₁ - Y₀ | (runningSigma X)] =ᵐ[μ] (m₁ - m₀) ∘ X := by
    filter_upwards [condExp_sub hY₁ hY₀ (runningSigma X), hg₀, hg₁] with ω hw hw₀ hw₁
    simpa only [Pi.sub_apply, Function.comp_apply, hw₀, hw₁] using hw
  have hr₀ := tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi c) h₀
  have hr₁ := tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi c) h₁
  have hl₀ := tendsto_nhdsWithin_of_tendsto_nhds (s := Iio c) h₀
  have hl₁ := tendsto_nhdsWithin_of_tendsto_nhds (s := Iio c) h₁
  refine ⟨?_, hr₀.add ((hr₁.sub hr₀).mul hpPlus), hl₀.add ((hl₁.sub hl₀).mul hpMinus), hc, ?_⟩
  · refine ⟨δ, hδ, ?_⟩
    filter_upwards [condExp_add hY₀ hd (runningSigma X), hg₀, hc, hgp, hunc] with ω hA hω₀ hωθ hωp hu
    intro hw
    rw [hA]
    simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Function.comp_apply, hω₀, hu hw, hωθ, hωp]
  · field_simp [sub_ne_zero.mpr hjump]
    ring

/-- ECON Theorem 21.2. Identification from the observed CEF: for every version `mY` of
`E[Y | X]` with one-sided limits `Lp`, `Lm` at the cutoff, the fuzzy Wald ratio
`(Lp - Lm) / (p(c+) - p(c-))` equals `m₁ c - m₀ c`, provided `X` puts positive mass on
every one-sided neighbourhood of `c`. -/
theorem theorem_21_2_version_limits {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y₀ Y₁ D : Ω → ℝ} (hX : Measurable X)
    (hY₀ : Integrable Y₀ μ) (hY₁ : Integrable Y₁ μ)
    (hD : Measurable D) (hBinary : ∀ ω, D ω = 0 ∨ D ω = 1)
    (m₀ m₁ p : ℝ → ℝ) (c δ pPlus pMinus : ℝ) (hδ : 0 < δ)
    (hg₀ : μ[Y₀ | MeasurableSpace.comap X inferInstance] =ᵐ[μ] m₀ ∘ X)
    (hg₁ : μ[Y₁ | MeasurableSpace.comap X inferInstance] =ᵐ[μ] m₁ ∘ X)
    (hgp : μ[D | MeasurableSpace.comap X inferInstance] =ᵐ[μ] p ∘ X)
    (hunc :
      let θ := Y₁ - Y₀
      ∀ᵐ ω ∂μ, |X ω - c| < δ →
        μ[θ * D | MeasurableSpace.comap X inferInstance] ω =
          μ[θ | MeasurableSpace.comap X inferInstance] ω *
            μ[D | MeasurableSpace.comap X inferInstance] ω)
    (h₀ : ContinuousAt m₀ c) (h₁ : ContinuousAt m₁ c)
    (hpPlus : Tendsto p (𝓝[>] c) (𝓝 pPlus)) (hpMinus : Tendsto p (𝓝[<] c) (𝓝 pMinus))
    (hjump : pPlus ≠ pMinus)
    (hRight : ∀ b, c < b → μ (X ⁻¹' Ioo c b) ≠ 0)
    (hLeft : ∀ a, a < c → μ (X ⁻¹' Ioo a c) ≠ 0)
    (mY : ℝ → ℝ)
    (hmY : μ[Y₀ + (Y₁ - Y₀) * D | MeasurableSpace.comap X inferInstance] =ᵐ[μ] mY ∘ X)
    {Lp Lm : ℝ} (hLp : Tendsto mY (𝓝[>] c) (𝓝 Lp)) (hLm : Tendsto mY (𝓝[<] c) (𝓝 Lm)) :
    (Lp - Lm) / (pPlus - pMinus) = m₁ c - m₀ c := by
  obtain ⟨⟨r, hr, hloc⟩, hmr, hml, -, hratio⟩ :=
    theorem_21_2 hX hY₀ hY₁ hD hBinary m₀ m₁ p c δ pPlus pMinus hδ hg₀ hg₁ hgp hunc
      h₀ h₁ hpPlus hpMinus hjump
  have hae : ∀ᵐ ω ∂μ, |X ω - c| < r → mY (X ω) = (m₀ + (m₁ - m₀) * p) (X ω) := by
    filter_upwards [hmY, hloc] with ω h1 h2 hw
    exact h1.symm.trans (h2 hw)
  have hfreq : ∀ s : Set ℝ, μ (X ⁻¹' s) ≠ 0 → (∀ x ∈ s, |x - c| < r) →
      ∃ x ∈ s, mY x = (m₀ + (m₁ - m₀) * p) x := by
    intro s hs hsr
    by_contra hcon
    push Not at hcon
    refine hs (measure_mono_null (fun ω hω => ?_) (ae_iff.mp hae))
    exact fun h => hcon (X ω) hω (h (hsr _ hω))
  have hR : ∃ᶠ x in 𝓝[>] c, mY x = (m₀ + (m₁ - m₀) * p) x := by
    refine (nhdsGT_basis c).frequently_iff.mpr fun b hb => ?_
    obtain ⟨x, hx, hx'⟩ := hfreq (Ioo c (min b (c + r)))
      (hRight _ (lt_min hb (by linarith)))
      (fun x hx => by
        rw [abs_lt]
        constructor
        · linarith [hx.1]
        · linarith [hx.2.trans_le (min_le_right _ _)])
    exact ⟨x, ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩, hx'⟩
  have hLf : ∃ᶠ x in 𝓝[<] c, mY x = (m₀ + (m₁ - m₀) * p) x := by
    refine (nhdsLT_basis c).frequently_iff.mpr fun a ha => ?_
    obtain ⟨x, hx, hx'⟩ := hfreq (Ioo (max a (c - r)) c)
      (hLeft _ (max_lt ha (by linarith)))
      (fun x hx => by
        rw [abs_lt]
        constructor
        · linarith [(le_max_right a (c - r)).trans_lt hx.1]
        · linarith [hx.2])
    exact ⟨x, ⟨(le_max_left _ _).trans_lt hx.1, hx.2⟩, hx'⟩
  have eP := tendsto_nhds_unique_of_frequently_eq hLp hmr hR
  have eM := tendsto_nhds_unique_of_frequently_eq hLm hml hLf
  rw [eP, eM]
  exact hratio

end Hansen_METRICS.Ch21

