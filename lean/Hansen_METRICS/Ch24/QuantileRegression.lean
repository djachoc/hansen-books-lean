import StatLean.HypothesisTesting.ForMathlib.QuantileFunction
import StatLean.RobustStatistics.Regression.MRegression
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Independence.Conditional
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Basic.Real.Sign
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace Hansen_METRICS.Ch24

noncomputable section

/-- ECON Result (24.4 monotone equivariance of conditional quantiles). The lower quantile
of a probability measure at a level strictly between zero and one. -/
def lowerQuantile (μ : Measure ℝ) (τ : ℝ) : ℝ :=
  StatLean.HypothesisTesting.quantile (cdf μ) τ

private theorem lowerQuantile_le_iff (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {τ z : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1) :
    lowerQuantile μ τ ≤ z ↔ τ ≤ (μ (Iic z)).toReal := by
  change lowerQuantile μ τ ≤ z ↔ τ ≤ μ.real (Iic z)
  rw [← cdf_eq_real]
  apply StatLean.HypothesisTesting.quantile_le_iff (monotone_cdf μ)
    (fun y => (cdf μ).right_continuous y)
  · obtain ⟨y, hy⟩ := ((tendsto_cdf_atTop μ).eventually_const_lt hτ₁).exists
    exact ⟨y, hy.le⟩
  · obtain ⟨b, hb⟩ := eventually_atBot.mp
      ((tendsto_cdf_atBot μ).eventually_lt_const hτ₀)
    exact ⟨b, fun y hy => le_of_not_gt (fun hyb => (not_lt_of_ge hy) (hb y hyb.le))⟩

private theorem cdfReal_mono {μ : Measure ℝ} [IsFiniteMeasure μ] {s t : Set ℝ}
    (h : s ⊆ t) : (μ s).toReal ≤ (μ t).toReal :=
  ENNReal.toReal_mono (measure_ne_top μ t) (measure_mono h)

private theorem leftLim_cdf_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] (q : ℝ) :
    Function.leftLim (cdf μ) q = (μ (Iio q)).toReal := by
  have hm := (cdf μ).measure_Iio (tendsto_cdf_atBot μ) q
  rw [measure_cdf] at hm
  rw [hm, sub_zero]
  symm
  exact ENNReal.toReal_ofReal (ge_of_tendsto ((monotone_cdf μ).tendsto_leftLim q)
    (Filter.Eventually.of_forall (fun y => cdf_nonneg μ y)))

private theorem measure_below_lowerQuantile_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1) :
    (μ (Iio (lowerQuantile μ τ))).toReal ≤ τ := by
  let q := lowerQuantile μ τ
  have hprev (y : ℝ) (hy : y < q) : cdf μ y < τ :=
    lt_of_not_ge (fun h => (not_le_of_gt hy) ((lowerQuantile_le_iff μ hτ₀ hτ₁).2
      (by simpa only [cdf_eq_real, measureReal_def] using h)))
  have hlim : Function.leftLim (cdf μ) q ≤ τ := by
    refine le_of_tendsto ((monotone_cdf μ).tendsto_leftLim q) ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hprev y hy).le
  exact (leftLim_cdf_eq μ q).symm.trans_le hlim

private theorem lowerQuantile_map_monotone (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1) {φ : ℝ → ℝ} (hφ : Monotone φ) :
    lowerQuantile (μ.map φ) τ =
      if (μ (Iio (lowerQuantile μ τ))).toReal < τ
      then φ (lowerQuantile μ τ) else Function.leftLim φ (lowerQuantile μ τ) := by
  let q := lowerQuantile μ τ
  have : IsProbabilityMeasure (μ.map φ) :=
    (Measure.isProbabilityMeasure_map_iff hφ.measurable.aemeasurable).2 inferInstance
  have hstep (z : ℝ) :
      lowerQuantile (μ.map φ) τ ≤ z ↔ τ ≤ (μ (φ ⁻¹' Iic z)).toReal := by
    rw [lowerQuantile_le_iff (μ.map φ) hτ₀ hτ₁, Measure.map_apply hφ.measurable measurableSet_Iic]
  have hprev (y : ℝ) (hy : y < q) : (μ (Iic y)).toReal < τ :=
    lt_of_not_ge (fun h => (not_le_of_gt hy) ((lowerQuantile_le_iff μ hτ₀ hτ₁).2 h))
  change lowerQuantile (μ.map φ) τ =
    if (μ (Iio q)).toReal < τ then φ q else Function.leftLim φ q
  split_ifs with hatom
  · apply le_antisymm
    · exact (hstep _).2 ((lowerQuantile_le_iff μ hτ₀ hτ₁).1 (le_refl q) |>.trans
        (cdfReal_mono (fun x hx => hφ hx)))
    · by_contra! h
      have hs : φ ⁻¹' Iic (lowerQuantile (μ.map φ) τ) ⊆ Iio q := by
        intro x hx
        exact lt_of_not_ge (fun hqx => (not_le_of_gt h) ((hφ hqx).trans hx))
      exact not_le_of_gt hatom (((hstep _).1 le_rfl).trans (cdfReal_mono hs))
  · apply le_antisymm
    · refine (hstep _).2 ((le_of_not_gt hatom).trans (cdfReal_mono ?_))
      intro x hx
      exact hφ.le_leftLim hx
    · by_contra! h
      have hb : ∃ y < q, lowerQuantile (μ.map φ) τ < φ y := by
        have hf := hφ.tendsto_leftLim q
        have hev := hf.eventually_const_lt h
        exact ((show ∀ᶠ y in 𝓝[<] q, y ∈ Iio q from self_mem_nhdsWithin).and hev).exists
      obtain ⟨y, hy, hφy⟩ := hb
      have hs : φ ⁻¹' Iic (lowerQuantile (μ.map φ) τ) ⊆ Iic y := by
        intro x hx
        exact le_of_not_gt (fun hyx => (not_le_of_gt hφy) ((hφ hyx.le).trans hx))
      exact not_le_of_gt (hprev y hy) (((hstep _).1 le_rfl).trans (cdfReal_mono hs))

/-- ECON Result (24.4 monotone equivariance of conditional quantiles). For each conditional
law the transformed lower quantile is the transformation at the original quantile, or
its left limit when the mass strictly below that quantile reaches the target level.
Left continuity makes the two values equal. -/
theorem result_24_4_monotone_equivariance_conditional_quantiles
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {τ : ℝ}
    (hτ₀ : 0 < τ) (hτ₁ : τ < 1) {φ : ℝ → ℝ} (hφ : Monotone φ) :
    (lowerQuantile (μ.map φ) τ =
      if (μ (Iio (lowerQuantile μ τ))).toReal < τ
      then φ (lowerQuantile μ τ) else Function.leftLim φ (lowerQuantile μ τ)) ∧
    ((∀ y, ContinuousWithinAt φ (Iio y) y) →
      lowerQuantile (μ.map φ) τ = φ (lowerQuantile μ τ)) := by
  refine ⟨lowerQuantile_map_monotone μ hτ₀ hτ₁ hφ, fun hleft => ?_⟩
  rw [lowerQuantile_map_monotone μ hτ₀ hτ₁ hφ,
    leftLim_eq_of_tendsto (hleft (lowerQuantile μ τ))]
  exact ite_self _

private theorem openRay_eq_closedRay_of_noAtom (μ : Measure ℝ) (q : ℝ)
    (ha : μ {q} = 0) : (μ (Iio q)).toReal = (μ (Iic q)).toReal := by
  have h : μ (Iic q) = μ (Iio q) := by
    rw [← Iio_union_right, measure_union (by simp) (measurableSet_singleton q), ha, add_zero]
  rw [h]


open StatLean.RobustStatistics (checkLoss) in
private theorem checkLoss_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : Ω → ℝ} (hV : Integrable V P) (τ : ℝ) :
    Integrable (fun ω => checkLoss τ (V ω)) P := by
  exact (hV.const_mul τ).sup (hV.const_mul (τ - 1))

open StatLean.RobustStatistics (checkLoss) in
private theorem checkLoss_tangent {τ q t x : ℝ} (closed : Bool) :
    checkLoss τ (x - q) +
      (τ - (if closed then Iic q else Iio q).indicator (1 : ℝ → ℝ) x) * (q - t) ≤
      checkLoss τ (x - t) := by
  classical
  cases closed <;> simp only [Bool.false_eq_true, ↓reduceIte, Set.indicator_apply,
    Pi.one_apply, mem_Iio, mem_Iic]
  · by_cases h : x < q
    · rw [ite_eq_left h, show checkLoss τ (x - q) = (τ - 1) * (x - q) from
        max_eq_right (by linarith)]
      calc (τ - 1) * (x - q) + (τ - 1) * (q - t) = (τ - 1) * (x - t) := by ring
        _ ≤ checkLoss τ (x - t) := le_max_right _ _
    · rw [ite_eq_right h, sub_zero, show checkLoss τ (x - q) = τ * (x - q) from
        max_eq_left (by linarith [le_of_not_gt h])]
      calc τ * (x - q) + τ * (q - t) = τ * (x - t) := by ring
        _ ≤ checkLoss τ (x - t) := le_max_left _ _
  · by_cases h : x ≤ q
    · rw [ite_eq_left h, show checkLoss τ (x - q) = (τ - 1) * (x - q) from
        max_eq_right (by linarith)]
      calc (τ - 1) * (x - q) + (τ - 1) * (q - t) = (τ - 1) * (x - t) := by ring
        _ ≤ checkLoss τ (x - t) := le_max_right _ _
    · rw [ite_eq_right h, sub_zero, show checkLoss τ (x - q) = τ * (x - q) from
        max_eq_left (by linarith [lt_of_not_ge h])]
      calc τ * (x - q) + τ * (q - t) = τ * (x - t) := by ring
        _ ≤ checkLoss τ (x - t) := le_max_left _ _

open StatLean.RobustStatistics (checkLoss) in
private theorem populationRisk_tangent (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hY : Integrable (fun y : ℝ => y) μ) (τ q t : ℝ) (closed : Bool) :
    (∫ y, checkLoss τ (y - q) ∂μ) +
      (τ - (μ (if closed then Iic q else Iio q)).toReal) * (q - t) ≤
      ∫ y, checkLoss τ (y - t) ∂μ := by
  classical
  let s : Set ℝ := if closed then Iic q else Iio q
  have hs : MeasurableSet s := by cases closed <;> simp [s, measurableSet_Iic, measurableSet_Iio]
  have hsi : Integrable (s.indicator (1 : ℝ → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hs
  have hscore : Integrable (fun y => τ - s.indicator (1 : ℝ → ℝ) y) μ :=
    (integrable_const τ).sub hsi
  have hq := checkLoss_integrable (hY.sub (integrable_const q)) τ
  have ht := checkLoss_integrable (hY.sub (integrable_const t)) τ
  have hh := integral_mono (hq.add (hscore.mul_const (q - t))) ht (fun y => by
    exact checkLoss_tangent (τ := τ) (q := q) (t := t) (x := y) closed)
  simp only [Pi.add_apply] at hh
  rw [integral_add hq (hscore.mul_const (q - t)), integral_mul_const,
    integral_sub (integrable_const τ) hsi, integral_const, integral_indicator_one hs] at hh
  simpa only [s, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul,
    Pi.sub_apply] using hh

open StatLean.RobustStatistics (checkLoss) in
private theorem populationRisk_min_iff (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hY : Integrable (fun y : ℝ => y) μ) (τ q : ℝ) :
    IsMinOn (fun t => ∫ y, checkLoss τ (y - t) ∂μ) univ q ↔
      (μ (Iio q)).toReal ≤ τ ∧ τ ≤ (μ (Iic q)).toReal := by
  constructor
  · intro hmin
    constructor
    · by_contra! h
      have hf := monotone_cdf (μ := μ) |>.tendsto_leftLim q
      rw [leftLim_cdf_eq] at hf
      obtain ⟨y, hy, hyτ⟩ := ((show ∀ᶠ y in 𝓝[<] q, y ∈ Iio q from self_mem_nhdsWithin).and
        (hf.eventually_const_lt h)).exists
      obtain ⟨t, hyt, htq⟩ := exists_between (show y < q from hy)
      have hmass : τ < (μ (Iio t)).toReal := by
        rw [cdf_eq_real, measureReal_def] at hyτ
        exact hyτ.trans_le (cdfReal_mono (fun x hx => lt_of_le_of_lt hx hyt))
      have hstep := populationRisk_tangent μ hY τ t q false
      simp only [Bool.false_eq_true, ↓reduceIte] at hstep
      have hpos := mul_pos_of_neg_of_neg (sub_neg.mpr hmass) (sub_neg.mpr htq)
      have hmin' := hmin (mem_univ t)
      dsimp at hmin'
      linarith
    · by_contra! h
      have hf : Tendsto (cdf μ) (𝓝[>] q) (𝓝 (cdf μ q)) :=
        ((cdf μ).right_continuous q).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
      change μ.real (Iic q) < τ at h
      rw [← cdf_eq_real] at h
      obtain ⟨t, hqt, hmass⟩ := ((show ∀ᶠ y in 𝓝[>] q, y ∈ Ioi q from self_mem_nhdsWithin).and
        (hf.eventually_lt_const h)).exists
      have hstep := populationRisk_tangent μ hY τ t q true
      simp only [↓reduceIte] at hstep
      rw [cdf_eq_real, measureReal_def] at hmass
      have hpos := mul_pos (sub_pos.mpr hmass) (sub_pos.mpr hqt)
      have hmin' := hmin (mem_univ t)
      dsimp at hmin'
      linarith
  · rintro ⟨hopen, hclosed⟩ t -
    rcases le_or_gt t q with htq | hqt
    · have hstep := populationRisk_tangent μ hY τ q t false
      simp only [Bool.false_eq_true, ↓reduceIte] at hstep
      have hpos := mul_nonneg (sub_nonneg.mpr hopen) (sub_nonneg.mpr htq)
      dsimp
      linarith
    · have hstep := populationRisk_tangent μ hY τ q t true
      simp only [↓reduceIte] at hstep
      have hpos := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hclosed)
        (sub_nonpos.mpr hqt.le)
      dsimp
      linarith

open StatLean.RobustStatistics (checkLoss) in
private theorem populationRisk_unique_iff (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hY : Integrable (fun y : ℝ => y) μ) {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1) :
    (∀ t, IsMinOn (fun z => ∫ y, checkLoss τ (y - z) ∂μ) univ t →
      t = lowerQuantile μ τ) ↔
      ∀ ε > 0, τ < cdf μ (lowerQuantile μ τ + ε) := by
  let q := lowerQuantile μ τ
  change (∀ t, _ → t = q) ↔ ∀ ε > 0, τ < cdf μ (q + ε)
  constructor
  · intro hu ε hε
    by_contra! h
    let t := q + ε / 2
    have hqt : q < t := by dsimp [t]; linarith
    have ht : t ≤ q + ε := by dsimp [t]; linarith
    have htmin := (populationRisk_min_iff μ hY τ t).2
      ⟨(cdfReal_mono (Iio_subset_Iic_self (a := t))).trans
          (by simpa only [cdf_eq_real, measureReal_def] using
            ((monotone_cdf (μ := μ)) ht).trans h),
        (lowerQuantile_le_iff μ hτ₀ hτ₁).1 hqt.le⟩
    exact (ne_of_gt hqt) (hu t htmin)
  · intro h t ht
    obtain ⟨hopen, hclosed⟩ := (populationRisk_min_iff μ hY τ t).1 ht
    have hqt := (lowerQuantile_le_iff μ hτ₀ hτ₁).2 hclosed
    apply le_antisymm _ hqt
    by_contra! hn
    let ε := (t - q) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hs : q + ε < t := by dsimp [ε]; linarith
    have hc := (cdfReal_mono (μ := μ) (s := Iic (q + ε)) (t := Iio t)
      (fun x hx => lt_of_le_of_lt hx hs)).trans hopen
    change μ.real (Iic (q + ε)) ≤ τ at hc
    rw [← cdf_eq_real] at hc
    exact (not_le_of_gt (h ε hε)) hc

open StatLean.RobustStatistics (checkLoss isMLocationRoot_checkScore_iff) in
private theorem score_integral_eq_zero_iff (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {τ q : ℝ} (hatom : ∀ t, μ {t} = 0) :
    (∫ y, (τ - if y - q < 0 then 1 else 0) ∂μ) = 0 ↔ cdf μ q = τ := by
  simpa only [StatLean.RobustStatistics.IsMLocationRoot, cdf_eq_real] using
    (isMLocationRoot_checkScore_iff (α := τ) (θ := q) hatom)

private theorem cdf_lowerQuantile_of_noAtom (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    (hatom : μ {lowerQuantile μ τ} = 0) : cdf μ (lowerQuantile μ τ) = τ := by
  rw [cdf_eq_real, measureReal_def, ← openRay_eq_closedRay_of_noAtom μ _ hatom]
  refine le_antisymm (measure_below_lowerQuantile_le μ hτ₀ hτ₁) ?_
  rw [openRay_eq_closedRay_of_noAtom μ _ hatom]
  exact (lowerQuantile_le_iff μ hτ₀ hτ₁).1 le_rfl

private theorem condDistrib_integrable_identity {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}
    {W : Ω → X} (hW : Measurable W) (hY : Integrable Y P) :
    ∀ᵐ x ∂P.map W, Integrable (fun y : ℝ => y) (condDistrib Y W P x) := by
  have hpair : Integrable (fun z : X × ℝ => z.2) (P.map fun ω => (W ω, Y ω)) :=
    (integrable_map_measure measurable_snd.aestronglyMeasurable
      (hW.aemeasurable.prodMk hY.aestronglyMeasurable.aemeasurable)).2 hY
  exact hpair.condDistrib_ae_map hW.aemeasurable hY.aestronglyMeasurable.aemeasurable

open StatLean.RobustStatistics (checkLoss) in
private theorem linearQuantile_min {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {Y : Ω → ℝ} {X : Ω → (Fin n → ℝ)}
    (hY : Integrable Y P) (hX : Measurable X)
    (hintX : ∀ j, Integrable (fun ω => X ω j) P)
    {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (β : Fin n → ℝ)
    (hmodel : ∀ᵐ x ∂P.map X, lowerQuantile (condDistrib Y X P x) τ = ∑ j, x j * β j) :
    IsMinOn (fun b => ∫ ω, checkLoss τ (Y ω - ∑ j, X ω j * b j) ∂P) univ β ∧
    ((∀ᵐ x ∂P.map X, ∀ ε > 0,
        τ < cdf (condDistrib Y X P x) (lowerQuantile (condDistrib Y X P x) τ + ε)) →
      (∀ d : Fin n → ℝ, d ≠ 0 → ¬ ∀ᵐ ω ∂P, ∑ j, X ω j * d j = 0) →
      ∀ b, IsMinOn (fun b => ∫ ω, checkLoss τ (Y ω - ∑ j, X ω j * b j) ∂P) univ b → b = β) := by
  let risk : (Fin n → ℝ) → Ω → ℝ :=
    fun b ω => checkLoss τ (Y ω - ∑ j, X ω j * b j)
  let ctrisk : (Fin n → ℝ) → Ω → ℝ :=
    fun b ω => P[risk b | MeasurableSpace.comap X inferInstance] ω
  let cRisk : (Fin n → ℝ) → (Fin n → ℝ) → ℝ :=
    fun b x => ∫ y, checkLoss τ (y - ∑ j, x j * b j) ∂condDistrib Y X P x
  have hirisk (b : Fin n → ℝ) : Integrable (risk b) P :=
    checkLoss_integrable (hY.sub (integrable_finsetSum Finset.univ
      (fun j _ => (hintX j).mul_const (b j)))) τ
  have hcirisk (b : Fin n → ℝ) : Integrable (ctrisk b) P := integrable_condExp
  have hc (b : Fin n → ℝ) : ctrisk b =ᵐ[P] fun ω => cRisk b (X ω) := by
    let f := fun z : (Fin n → ℝ) × ℝ => checkLoss τ (z.2 - ∑ j, z.1 j * b j)
    have hmf : StronglyMeasurable f := by
      apply Measurable.stronglyMeasurable
      unfold f checkLoss
      fun_prop
    exact condExp_prod_ae_eq_integral_condDistrib hX hY.aestronglyMeasurable.aemeasurable
      hmf (hirisk b)
  have htrim : IsFiniteMeasure (P.trim hX.comap_le) := isFiniteMeasure_trim _
  have htotal (b : Fin n → ℝ) : ∫ ω, ctrisk b ω ∂P = ∫ ω, risk b ω ∂P :=
    integral_condExp hX.comap_le
  have hmin (b : Fin n → ℝ) : ctrisk β ≤ᵐ[P] ctrisk b := by
    filter_upwards [hc β, hc b, ae_of_ae_map hX.aemeasurable hmodel,
      ae_of_ae_map hX.aemeasurable (condDistrib_integrable_identity hX hY)] with ω hβ hb hmod hint
    rw [hβ, hb]
    have hq := (populationRisk_min_iff (condDistrib Y X P (X ω)) hint τ
      (lowerQuantile (condDistrib Y X P (X ω)) τ)).2
      ⟨measure_below_lowerQuantile_le _ hτ₀ hτ₁,
        (lowerQuantile_le_iff _ hτ₀ hτ₁).1 le_rfl⟩
    simpa only [cRisk, hmod] using (isMinOn_iff.1 hq) _ (mem_univ _)
  have hmin' : IsMinOn (fun b => ∫ ω, risk b ω ∂P) univ β := by
    apply isMinOn_iff.2
    intro b _
    rw [← htotal β, ← htotal b]
    exact integral_mono_ae (hcirisk β) (hcirisk b) (hmin b)
  refine ⟨hmin', fun hu hnc b hb => ?_⟩
  have heq : ∫ ω, ctrisk β ω ∂P = ∫ ω, ctrisk b ω ∂P := by
    rw [htotal β, htotal b]
    exact le_antisymm (hmin' (mem_univ b)) (hb (mem_univ β))
  have heq' := (integral_eq_iff_of_ae_le (hcirisk β) (hcirisk b) (hmin b)).1 heq
  have hlin : ∀ᵐ ω ∂P, ∑ j, X ω j * b j = ∑ j, X ω j * β j := by
    filter_upwards [heq', hc β, hc b, ae_of_ae_map hX.aemeasurable hmodel,
      ae_of_ae_map hX.aemeasurable hu,
      ae_of_ae_map hX.aemeasurable (condDistrib_integrable_identity hX hY)] with ω he hβ hb hmod hu' hi
    rw [hβ, hb] at he
    let q := lowerQuantile (condDistrib Y X P (X ω)) τ
    have hq : IsMinOn (fun t => ∫ y, checkLoss τ (y - t) ∂condDistrib Y X P (X ω)) univ q :=
      (populationRisk_min_iff _ hi τ q).2
        ⟨measure_below_lowerQuantile_le _ hτ₀ hτ₁, (lowerQuantile_le_iff _ hτ₀ hτ₁).1 le_rfl⟩
    have hqb : IsMinOn (fun t => ∫ y, checkLoss τ (y - t) ∂condDistrib Y X P (X ω)) univ
        (∑ j, X ω j * b j) := by
      apply isMinOn_iff.2
      intro z hz
      have hh := isMinOn_iff.1 hq z hz
      change cRisk β (X ω) = cRisk b (X ω) at he
      simp only [q, hmod] at hh
      change cRisk b (X ω) ≤ _
      rw [← he]
      exact hh
    rw [← hmod]
    exact (populationRisk_unique_iff _ hi hτ₀ hτ₁).2 hu' _ hqb
  by_contra hne
  apply hnc (b - β) (sub_ne_zero.mpr hne)
  filter_upwards [hlin] with ω hω
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, hω, sub_self]

open StatLean.RobustStatistics (checkLoss) in
/-- ECON Theorem 24.2. Population quantiles solve the check-score equation for atomless
laws and minimize expected check loss for arbitrary integrable laws. The minimization
and score statements apply conditionally, and a linear conditional quantile minimizes
the population regression risk. -/
theorem theorem_24_2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {Y : Ω → ℝ} {X : Ω → (Fin n → ℝ)}
    (hX : Measurable X) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1) :
    (∀ q, (∀ t, μ {t} = 0) →
      ((∫ y, (τ - if y - q < 0 then 1 else 0) ∂μ) = 0 ↔ cdf μ q = τ)) ∧
    (Integrable (fun y : ℝ => y) μ →
      (∀ q, IsMinOn (fun t => ∫ y, checkLoss τ (y - t) ∂μ) univ q ↔
        (μ (Iio q)).toReal ≤ τ ∧ τ ≤ (μ (Iic q)).toReal) ∧
      ((∀ t, IsMinOn (fun z => ∫ y, checkLoss τ (y - z) ∂μ) univ t →
        t = lowerQuantile μ τ) ↔
        ∀ ε > 0, τ < cdf μ (lowerQuantile μ τ + ε))) ∧
    ((∀ᵐ x ∂P.map X, ∀ t : ℝ, (condDistrib Y X P x) {t} = 0) →
      ∀ᵐ x ∂P.map X, let ν := condDistrib Y X P x
        (∫ y, (τ - if y - lowerQuantile ν τ < 0 then 1 else 0) ∂ν) = 0) ∧
    (Integrable Y P → ∀ᵐ x ∂P.map X, let ν := condDistrib Y X P x
      IsMinOn (fun t => ∫ y, checkLoss τ (y - t) ∂ν) univ (lowerQuantile ν τ)) ∧
    (Integrable Y P → (∀ j, Integrable (fun ω => X ω j) P) → ∀ β : Fin n → ℝ,
      (∀ᵐ x ∂P.map X, lowerQuantile (condDistrib Y X P x) τ = ∑ j, x j * β j) →
      IsMinOn (fun b => ∫ ω, checkLoss τ (Y ω - ∑ j, X ω j * b j) ∂P) univ β ∧
      ((∀ᵐ x ∂P.map X, ∀ ε > 0,
        τ < cdf (condDistrib Y X P x) (lowerQuantile (condDistrib Y X P x) τ + ε)) →
        (∀ d : Fin n → ℝ, d ≠ 0 → ¬ ∀ᵐ ω ∂P, ∑ j, X ω j * d j = 0) →
        ∀ b, IsMinOn (fun b => ∫ ω, checkLoss τ (Y ω - ∑ j, X ω j * b j) ∂P) univ b → b = β)) := by
  refine ⟨fun _ => score_integral_eq_zero_iff μ,
    fun hi => ⟨populationRisk_min_iff μ hi τ, populationRisk_unique_iff μ hi hτ₀ hτ₁⟩,
    ?_, ?_, fun hY hintX β => linearQuantile_min hY hX hintX hτ₀ hτ₁ β⟩
  · intro h
    filter_upwards [h] with x hx
    exact (score_integral_eq_zero_iff _ hx).2 (cdf_lowerQuantile_of_noAtom _ hτ₀ hτ₁ (hx _))
  · intro hY
    filter_upwards [condDistrib_integrable_identity hX hY] with x hx
    exact (populationRisk_min_iff _ hx τ _).2
      ⟨measure_below_lowerQuantile_le _ hτ₀ hτ₁, (lowerQuantile_le_iff _ hτ₀ hτ₁).1 le_rfl⟩

private theorem medianSign_integral_eq_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℝ)
    (hatom : ∀ t, μ {t} = 0) (hm : cdf μ m = 1 / 2) :
    ∫ y, Real.sign (y - m) ∂μ = 0 := by
  have hne : ∀ᵐ y ∂μ, y ≠ m := by
    rw [ae_iff]
    simpa using hatom m
  have hval : (fun y => Real.sign (y - m)) =ᵐ[μ]
      fun y => 2 * ((1 / 2 : ℝ) - if y - m < 0 then 1 else 0) := by
    filter_upwards [hne] with y hy
    rcases lt_or_gt_of_ne hy with hy | hy
    · have hs : y - m < 0 := sub_neg.mpr hy
      rw [Real.sign_of_neg hs, ite_eq_left hs]
      norm_num
    · have hs : 0 < y - m := sub_pos.mpr hy
      rw [Real.sign_of_pos hs, ite_eq_right (not_lt_of_ge hs.le)]
      norm_num
  rw [integral_congr_ae hval, integral_const_mul, (score_integral_eq_zero_iff μ hatom).2 hm,
    mul_zero]

open StatLean.RobustStatistics (checkLoss checkLoss_half) in
private theorem median_risk_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (Z : Ω → ℝ) :
    (∫ ω, checkLoss (1 / 2) (Z ω) ∂P) = (∫ ω, |Z ω| ∂P) / 2 := by
  simp_rw [checkLoss_half, integral_div]

/-- ECON Theorem 24.1. Sign and absolute-loss characterizations of the median,
including conditional and linear median regression. -/
theorem theorem_24_1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {Y : Ω → ℝ} {X : Ω → (Fin n → ℝ)}
    (hX : Measurable X) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (∀ m, (∀ t, μ {t} = 0) → cdf μ m = 1 / 2 → (∫ y, Real.sign (y - m) ∂μ) = 0) ∧
    (Integrable (fun y : ℝ => y) μ →
      (∀ m, IsMinOn (fun t => ∫ y, |y - t| ∂μ) univ m ↔
        (μ (Iio m)).toReal ≤ 1 / 2 ∧ 1 / 2 ≤ (μ (Iic m)).toReal) ∧
      ((∀ t, IsMinOn (fun z => ∫ y, |y - z| ∂μ) univ t → t = lowerQuantile μ (1 / 2)) ↔
        ∀ ε > 0, 1 / 2 < cdf μ (lowerQuantile μ (1 / 2) + ε))) ∧
    ((∀ᵐ x ∂P.map X, ∀ t : ℝ, (condDistrib Y X P x) {t} = 0) →
      ∀ᵐ x ∂P.map X, let ν := condDistrib Y X P x
        (∫ y, Real.sign (y - lowerQuantile ν (1 / 2)) ∂ν) = 0) ∧
    (Integrable Y P → ∀ᵐ x ∂P.map X, let ν := condDistrib Y X P x
      IsMinOn (fun t => ∫ y, |y - t| ∂ν) univ (lowerQuantile ν (1 / 2))) ∧
    (Integrable Y P → (∀ j, Integrable (fun ω => X ω j) P) → ∀ β : Fin n → ℝ,
      (∀ᵐ x ∂P.map X, lowerQuantile (condDistrib Y X P x) (1 / 2) = ∑ j, x j * β j) →
      IsMinOn (fun b => ∫ ω, |Y ω - ∑ j, X ω j * b j| ∂P) univ β ∧
      ((∀ᵐ x ∂P.map X, ∀ ε > 0,
        1 / 2 < cdf (condDistrib Y X P x) (lowerQuantile (condDistrib Y X P x) (1 / 2) + ε)) →
        (∀ d : Fin n → ℝ, d ≠ 0 → ¬ ∀ᵐ ω ∂P, ∑ j, X ω j * d j = 0) →
        ∀ b, IsMinOn (fun b => ∫ ω, |Y ω - ∑ j, X ω j * b j| ∂P) univ b → b = β)) := by
  have h₀ : 0 < (1 / 2 : ℝ) := by norm_num
  have h₁ : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨_, hloc, _, hcond, hlinear⟩ := theorem_24_2 (P := P) (Y := Y) hX μ h₀ h₁
  refine ⟨medianSign_integral_eq_zero μ, ?_, ?_, ?_, ?_⟩
  · intro hi
    obtain ⟨hargs, hunique⟩ := hloc hi
    simp_rw [isMinOn_iff, median_risk_half, div_le_div_iff_of_pos_right
      (show (0 : ℝ) < 2 by norm_num)] at hargs hunique ⊢
    exact ⟨hargs, hunique⟩
  · intro h
    filter_upwards [h] with x hx
    exact medianSign_integral_eq_zero _ _ hx (cdf_lowerQuantile_of_noAtom _ h₀ h₁ (hx _))
  · intro hY
    filter_upwards [hcond hY] with x hx
    simpa only [isMinOn_iff, median_risk_half, div_le_div_iff_of_pos_right
      (show (0 : ℝ) < 2 by norm_num)] using hx
  · intro hY hIX β hmod
    simpa only [isMinOn_iff, median_risk_half, div_le_div_iff_of_pos_right
      (show (0 : ℝ) < 2 by norm_num)] using hlinear hY hIX β hmod

private theorem lowerQuantile_masses_of_noAtom (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (ha : ν {lowerQuantile ν τ} = 0) :
    (ν (Iio (lowerQuantile ν τ))).toReal = τ ∧ (ν (Iic (lowerQuantile ν τ))).toReal = τ := by
  have hle := measure_below_lowerQuantile_le ν hτ₀ hτ₁
  have hge := (lowerQuantile_le_iff ν hτ₀ hτ₁).1 le_rfl
  have heq : ν (Iic (lowerQuantile ν τ)) = ν (Iio (lowerQuantile ν τ)) := by
    rw [← Iio_union_right, measure_union (by simp) (measurableSet_singleton _), ha, add_zero]
  rw [heq] at hge ⊢
  exact ⟨le_antisymm hle hge, le_antisymm hle hge⟩

private theorem checkScore_integral_eq (ν : Measure ℝ) [IsProbabilityMeasure ν] (τ q : ℝ) :
    (∫ y, (τ - if y - q < 0 then 1 else 0) ∂ν) = τ - (ν (Iio q)).toReal := by
  have hind : (fun y : ℝ => (if y - q < 0 then (1 : ℝ) else 0)) = (Iio q).indicator 1 := by
    funext y
    simp [Set.indicator_apply, sub_neg]
  have hint : Integrable (fun y : ℝ => (if y - q < 0 then (1 : ℝ) else 0)) ν := by
    rw [hind]
    exact (integrable_const (1 : ℝ)).indicator measurableSet_Iio
  rw [integral_sub (integrable_const τ) hint, integral_const, hind,
    integral_indicator_one measurableSet_Iio]
  simp [measureReal_def]

private theorem sign_integral_eq_of_noAtom (ν : Measure ℝ) [IsProbabilityMeasure ν] (m : ℝ)
    (ha : ν {m} = 0) :
    ∫ y, Real.sign (y - m) ∂ν = 2 * ((1 / 2 : ℝ) - (ν (Iio m)).toReal) := by
  have hne : ∀ᵐ y ∂ν, y ≠ m := by
    rw [ae_iff]
    simpa using ha
  have hval : (fun y => Real.sign (y - m)) =ᵐ[ν]
      fun y => 2 * ((1 / 2 : ℝ) - if y - m < 0 then 1 else 0) := by
    filter_upwards [hne] with y hy
    rcases lt_or_gt_of_ne hy with hy | hy
    · have hs : y - m < 0 := sub_neg.mpr hy
      rw [Real.sign_of_neg hs, ite_eq_left hs]
      norm_num
    · have hs : 0 < y - m := sub_pos.mpr hy
      rw [Real.sign_of_pos hs, ite_eq_right (not_lt_of_ge hs.le)]
      norm_num
  rw [integral_congr_ae hval, integral_const_mul, checkScore_integral_eq]

/-- ECON Theorem 24.2. The conditional score equation (24.13) and `F(q_τ(x) | x) = τ` hold
for `P_X`-a.e. `x` as soon as the conditional law has no atom at its own lower
`τ`-quantile. Continuity of the whole conditional distribution function is not needed. -/
theorem theorem_24_2_noAtomAtQuantile {Ω B : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {X : Ω → B}
    {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    (hatom : ∀ᵐ x ∂P.map X,
      (condDistrib Y X P x) {lowerQuantile (condDistrib Y X P x) τ} = 0) :
    ∀ᵐ x ∂P.map X,
      cdf (condDistrib Y X P x) (lowerQuantile (condDistrib Y X P x) τ) = τ ∧
      (∫ y, (τ - if y - lowerQuantile (condDistrib Y X P x) τ < 0 then 1 else 0)
        ∂condDistrib Y X P x) = 0 := by
  filter_upwards [hatom] with x hx
  obtain ⟨h1, h2⟩ := lowerQuantile_masses_of_noAtom (condDistrib Y X P x) hτ₀ hτ₁ hx
  refine ⟨?_, ?_⟩
  · rw [cdf_eq_real, measureReal_def]
    exact h2
  · rw [checkScore_integral_eq, h1, sub_self]

/-- ECON Theorem 24.1. The conditional sign equation (24.4) and `F(m(x) | x) = 1/2` hold
for `P_X`-a.e. `x` as soon as the conditional law has no atom at its own lower median.
Continuity of the whole conditional distribution function is not needed. -/
theorem theorem_24_1_noAtomAtMedian {Ω B : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {X : Ω → B}
    (hatom : ∀ᵐ x ∂P.map X,
      (condDistrib Y X P x) {lowerQuantile (condDistrib Y X P x) (1 / 2)} = 0) :
    ∀ᵐ x ∂P.map X,
      cdf (condDistrib Y X P x) (lowerQuantile (condDistrib Y X P x) (1 / 2)) = 1 / 2 ∧
      (∫ y, Real.sign (y - lowerQuantile (condDistrib Y X P x) (1 / 2))
        ∂condDistrib Y X P x) = 0 := by
  filter_upwards [hatom] with x hx
  obtain ⟨h1, h2⟩ := lowerQuantile_masses_of_noAtom (condDistrib Y X P x)
    (by norm_num) (by norm_num) hx
  refine ⟨?_, ?_⟩
  · rw [cdf_eq_real, measureReal_def]
    exact h2
  · rw [sign_integral_eq_of_noAtom _ _ hx, h1]
    norm_num

private theorem condDistrib_function_of_condition_and_noise
    {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → A} {U : Ω → ℝ}
    (hZ : Measurable Z) (hU : Measurable U) {f : A × ℝ → ℝ} (hf : Measurable f) :
    ∀ᵐ z ∂P.map Z, condDistrib (fun ω => f (Z ω, U ω)) Z P z =
      (condDistrib U Z P z).map (fun u => f (z, u)) := by
  let κ := condDistrib U Z P
  let η : Kernel A ℝ := (Kernel.id ×ₖ κ).map f
  have hη (z : A) : η z = (κ z).map (fun u => f (z, u)) := by
    change (Kernel.id ×ₖ κ).map f z = _
    rw [Kernel.map_apply _ hf, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
      Measure.map_map hf measurable_prodMk_left]
    rfl
  have hjoint : P.map (fun ω => (Z ω, f (Z ω, U ω))) = (P.map Z) ⊗ₘ η := by
    have hpair : Measurable (fun z : A × ℝ => (z.1, f z)) := measurable_fst.prodMk hf
    have hu : Measurable (fun ω => (Z ω, U ω)) := hZ.prodMk hU
    have hrewrite : P.map (fun ω => (Z ω, f (Z ω, U ω))) =
        ((P.map Z) ⊗ₘ κ).map (fun z : A × ℝ => (z.1, f z)) := by
      rw [compProd_map_condDistrib hZ.aemeasurable hU.aemeasurable,
        Measure.map_map hpair hu]
      rfl
    rw [hrewrite]
    ext s hs
    rw [Measure.map_apply hpair hs, Measure.compProd_apply (hpair hs), Measure.compProd_apply hs]
    congr 1
    funext z
    have hfz : Measurable (fun u => f (z, u)) := hf.comp measurable_prodMk_left
    rw [hη, Measure.map_apply hfz (measurable_prodMk_left hs)]
    rfl
  have ha := condDistrib_ae_eq_of_measure_eq_compProd hZ.aemeasurable
    (hf.comp (hZ.prodMk hU)).aemeasurable hjoint
  filter_upwards [ha] with z hz
  exact hz.trans (hη z)

private theorem ae_both_treatment_values
    {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → A} {D : Ω → Bool}
    (hX : Measurable X) (hD : Measurable D)
    (hoverlap : ∀ᵐ x ∂P.map X, ∀ d : Bool, condDistrib D X P x {d} ≠ 0)
    {p : A × Bool → Prop} (hp : ∀ᵐ z ∂P.map (fun ω => (X ω, D ω)), p z) :
    ∀ᵐ x ∂P.map X, ∀ d, p (x, d) := by
  rw [← compProd_map_condDistrib hX.aemeasurable hD.aemeasurable] at hp
  filter_upwards [hoverlap, Measure.ae_ae_of_ae_compProd hp] with x hx₁ hx₂ d
  exact (ae_iff_of_countable.1 hx₂) d (hx₁ d)

/-- ECON Assumption 24.1. Monotone baseline response and treatment effect under
conditional independence, with positive probability for each treatment value. -/
structure Assumption24_1 {Ω A : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace A] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → A) (D : Ω → Bool) (U : Ω → ℝ) (h : Bool → A → ℝ → ℝ) : Prop where
  measurableCovariates : Measurable X
  measurableTreatment : Measurable D
  measurableNoise : Measurable U
  measurableResponse : Measurable (fun z : (A × Bool) × ℝ => h z.1.2 z.1.1 z.2)
  monotoneBaseline : ∀ x, Monotone (h false x)
  monotoneEffect : ∀ x, Monotone (fun u => h true x u - h false x u)
  conditionallyIndependent : D ⟂ᵢ[X, measurableCovariates; P] U
  overlap : ∀ᵐ x ∂P.map X, ∀ d : Bool, condDistrib D X P x {d} ≠ 0

/-- ECON Theorem 24.5. The difference of observed conditional quantiles across treatment
values identifies the conditional quantile of the causal effect. -/
theorem theorem_24_5 {Ω A : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace A] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → A} {D : Ω → Bool} {U : Ω → ℝ} {h : Bool → A → ℝ → ℝ}
    (a : Assumption24_1 P X D U h) {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1) :
    let Y := fun ω => h (D ω) (X ω) (U ω)
    let C := fun ω => h true (X ω) (U ω) - h false (X ω) (U ω)
    ∀ᵐ x ∂P.map X,
      lowerQuantile (condDistrib Y (fun ω => (X ω, D ω)) P (x, true)) τ -
        lowerQuantile (condDistrib Y (fun ω => (X ω, D ω)) P (x, false)) τ =
        lowerQuantile (condDistrib C X P x) τ := by
  let Z := fun ω => (X ω, D ω)
  let Y := fun ω => h (D ω) (X ω) (U ω)
  let C := fun ω => h true (X ω) (U ω) - h false (X ω) (U ω)
  let c := fun z : A × ℝ => h true z.1 z.2 - h false z.1 z.2
  change ∀ᵐ x ∂P.map X, lowerQuantile (condDistrib Y Z P (x, true)) τ -
    lowerQuantile (condDistrib Y Z P (x, false)) τ = lowerQuantile (condDistrib C X P x) τ
  have hZ : Measurable Z := a.measurableCovariates.prodMk a.measurableTreatment
  have hc (d : Bool) : Measurable (fun z : A × ℝ => h d z.1 z.2) :=
    a.measurableResponse.comp
      ((measurable_fst.prodMk (measurable_const (a := d))).prodMk measurable_snd)
  have hC : Measurable c := (hc true).sub (hc false)
  have hY := condDistrib_function_of_condition_and_noise (P := P) hZ a.measurableNoise
    a.measurableResponse
  have hU := (condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight a.measurableNoise
    a.measurableTreatment a.measurableCovariates).1 a.conditionallyIndependent
  have hY' := ae_both_treatment_values a.measurableCovariates a.measurableTreatment a.overlap hY
  have hU' := ae_both_treatment_values a.measurableCovariates a.measurableTreatment a.overlap hU
  have hC' := condDistrib_function_of_condition_and_noise (P := P) a.measurableCovariates
    a.measurableNoise hC
  filter_upwards [hY', hU', hC'] with x hxY hxU hxC
  have hY1 := hxY true
  have hY0 := hxY false
  have hU1 := hxU true
  have hU0 := hxU false
  change condDistrib Y Z P (x, true) = (condDistrib U Z P (x, true)).map (h true x) at hY1
  change condDistrib Y Z P (x, false) = (condDistrib U Z P (x, false)).map (h false x) at hY0
  change condDistrib U Z P (x, true) = condDistrib U X P x at hU1
  change condDistrib U Z P (x, false) = condDistrib U X P x at hU0
  change condDistrib C X P x = (condDistrib U X P x).map (fun u => h true x u - h false x u) at hxC
  rw [hY1, hY0, hU1, hU0, hxC]
  have hsum : h true x = (h false x) + (fun u => h true x u - h false x u) := by
    ext u
    simp only [Pi.add_apply]
    ring
  have hmono₁ : Monotone (h true x) := by
    rw [hsum]
    exact (a.monotoneBaseline x).add (a.monotoneEffect x)
  let ν := condDistrib U X P x
  let q := lowerQuantile ν τ
  rw [lowerQuantile_map_monotone _ hτ₀ hτ₁ hmono₁,
    lowerQuantile_map_monotone _ hτ₀ hτ₁ (a.monotoneBaseline x),
    lowerQuantile_map_monotone _ hτ₀ hτ₁ (a.monotoneEffect x)]
  split_ifs
  · rfl
  · have ht := (hmono₁.tendsto_leftLim q).sub ((a.monotoneBaseline x).tendsto_leftLim q)
    exact (leftLim_eq_of_tendsto ht).symm

/-- ECON Result (24.7 simplified asymptotic covariance matrices). A conditional
density of the residual at zero weights the regressor second-moment matrix. -/
def quantileHessian {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (X : Ω → Fin n → ℝ) (f : (Fin n → ℝ) → ℝ → ℝ≥0∞) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => ∫ ω, X ω i * X ω j * (f (X ω) 0).toReal ∂P

/-- ECON Result (24.7 simplified asymptotic covariance matrices). The quantile score
is weighted by the regressors in the covariance of the estimating equation. -/
def quantileOmega {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (X : Ω → Fin n → ℝ) (e : Ω → ℝ) (τ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => ∫ ω, X ω i * X ω j * (τ - if e ω < 0 then 1 else 0) ^ 2 ∂P

/-- ECON Result (24.7 simplified asymptotic covariance matrices). Under correct
specification the conditional squared quantile score simplifies to the Bernoulli
variance. A constant conditional density at zero further simplifies the sandwich. -/
theorem result_24_7_simplified_asymptotic_covariance_matrices
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {X : Ω → Fin n → ℝ} {e : Ω → ℝ}
    (hX : Measurable X) (he : Measurable e) (hX₂ : ∀ j, MemLp (fun ω => X ω j) 2 P)
    {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (f : (Fin n → ℝ) → ℝ → ℝ≥0∞)
    (hDensity : ∀ᵐ x ∂P.map X, condDistrib e X P x = volume.withDensity (f x))
    (hModel : ∀ᵐ x ∂P.map X, lowerQuantile (condDistrib e X P x) τ = 0) :
    let Q : Matrix (Fin n) (Fin n) ℝ := fun i j => ∫ ω, X ω i * X ω j ∂P
    let Qτ := quantileHessian P X f
    let Ωτ := quantileOmega P X e τ
    Ωτ = (τ * (1 - τ)) • Q ∧
    Qτ⁻¹ * Ωτ * Qτ⁻¹ = (τ * (1 - τ)) • (Qτ⁻¹ * Q * Qτ⁻¹) ∧
    (∀ c : ℝ, 0 < c → (∀ᵐ x ∂P.map X, (f x 0).toReal = c) → Q.PosDef →
      Qτ⁻¹ * Ωτ * Qτ⁻¹ = (τ * (1 - τ) * c⁻¹ ^ 2) • Q⁻¹) := by
  classical
  let Q : Matrix (Fin n) (Fin n) ℝ := fun i j => ∫ ω, X ω i * X ω j ∂P
  let Qτ := quantileHessian P X f
  let Ωτ := quantileOmega P X e τ
  let I : Ω → ℝ := (e ⁻¹' Iio 0).indicator 1
  have htrim : IsFiniteMeasure (P.trim hX.comap_le) := isFiniteMeasure_trim _
  have hI (ω : Ω) : I ω = (if e ω < 0 then 1 else 0) := by
    classical
    simp [I, indicator_apply]
  have hmass : ∀ᵐ x ∂P.map X, ((condDistrib e X P x) (Iio 0)).toReal = τ := by
    filter_upwards [hDensity, hModel] with x hd hm
    let μ := condDistrib e X P x
    have ha : μ {0} = 0 := by
      change (condDistrib e X P x) {0} = 0
      rw [hd, withDensity_apply _ (measurableSet_singleton (0 : ℝ))]
      simp
    have hh := cdf_lowerQuantile_of_noAtom μ hτ₀ hτ₁ (by simpa only [μ, hm] using ha)
    change cdf (condDistrib e X P x) (lowerQuantile (condDistrib e X P x) τ) = τ at hh
    rw [hm, cdf_eq_real, measureReal_def] at hh
    exact (openRay_eq_closedRay_of_noAtom μ 0 ha).trans hh
  have hmean : P[I | MeasurableSpace.comap X inferInstance] =ᵐ[P] (fun _ => τ) := by
    have hcond := condDistrib_ae_eq_condExp (μ := P) hX he (measurableSet_Iio (a := (0 : ℝ)))
    exact hcond.symm.trans (ae_of_ae_map hX.aemeasurable hmass)
  have hΩ : Ωτ = (τ * (1 - τ)) • Q := by
    ext i j
    let V : Ω → ℝ := fun ω => X ω i * X ω j
    have hV : Integrable V P := (hX₂ i).integrable_mul (hX₂ j)
    have hIint : Integrable I P := (integrable_const (1 : ℝ)).indicator (he measurableSet_Iio)
    have hVI : Integrable (V * I) P := by
      refine (hV.indicator (he (measurableSet_Iio (a := (0 : ℝ))))).congr (Eventually.of_forall fun ω => ?_)
      change (e ⁻¹' Iio 0).indicator V ω = V ω * I ω
      by_cases h : e ω < 0 <;> simp [I, h]
    have hVm : StronglyMeasurable[MeasurableSpace.comap X inferInstance] V :=
      ((show Measurable (fun x : Fin n → ℝ => x i * x j) by fun_prop).comp
        (Measurable.of_comap_le le_rfl)).stronglyMeasurable
    have hVI_mean : (∫ ω, (V * I) ω ∂P) = (∫ ω, V ω ∂P) * τ := by
      rw [← integral_condExp hX.comap_le]
      calc
        (∫ ω, P[V * I | MeasurableSpace.comap X inferInstance] ω ∂P) = ∫ ω, (V * P[I | MeasurableSpace.comap X inferInstance]) ω ∂P :=
          integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hVm hVI hIint)
        _ = ∫ ω, V ω * τ ∂P := integral_congr_ae (by
          filter_upwards [hmean] with ω hω
          simp only [Pi.mul_apply, hω])
        _ = _ := integral_mul_const _ _
    have halg (ω : Ω) :
        V ω * (τ - if e ω < 0 then 1 else 0) ^ 2 =
          V ω * τ ^ 2 + (V * I) ω * (1 - 2 * τ) := by
      rw [Pi.mul_apply, hI]
      split_ifs <;> ring
    change (∫ ω, V ω * (τ - if e ω < 0 then 1 else 0) ^ 2 ∂P) =
      τ * (1 - τ) * (∫ ω, V ω ∂P)
    simp_rw [halg]
    rw [integral_add (hV.mul_const _) (hVI.mul_const _), integral_mul_const, integral_mul_const,
      hVI_mean]
    ring
  change Ωτ = _ ∧ Qτ⁻¹ * Ωτ * Qτ⁻¹ = _ ∧ _
  refine ⟨hΩ, ?_, ?_⟩
  · rw [hΩ, Matrix.mul_smul, Matrix.smul_mul]
  · intro c hc hconst hQ
    have hQC : Qτ = c • Q := by
      ext i j
      change (∫ ω, X ω i * X ω j * (f (X ω) 0).toReal ∂P) =
        c * (∫ ω, X ω i * X ω j ∂P)
      rw [integral_congr_ae (show (fun ω => X ω i * X ω j * (f (X ω) 0).toReal)
          =ᵐ[P] (fun ω => X ω i * X ω j * c) from by
        filter_upwards [ae_of_ae_map hX.aemeasurable hconst] with ω hω
        rw [hω]), integral_mul_const, mul_comm]
    have hdet := (Matrix.isUnit_iff_isUnit_det Q).1 hQ.isUnit
    let cUnit : ℝˣ := Units.mk0 c hc.ne'
    have hinv : (c • Q)⁻¹ = c⁻¹ • Q⁻¹ := Matrix.inv_smul' Q cUnit hdet
    change Qτ⁻¹ * Ωτ * Qτ⁻¹ = (τ * (1 - τ) * c⁻¹ ^ 2) • Q⁻¹
    rw [hΩ, hQC, hinv]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.nonsing_inv_mul Q hdet,
      Matrix.one_mul, smul_smul]
    congr 1
    ring

end

end Hansen_METRICS.Ch24

