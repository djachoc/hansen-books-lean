import Hansen_PSE.Ch04.JointAndConditional
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.CondVar
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
PSE Chapter 4, Part 2: Independence, Covariance, Iterated Expectations, and Moment Inequalities
(Sections 4.11-4.13, 4.15-4.17).
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Hansen_PSE.Ch04

/-! ### Supporting Definitions: Def 4.11 CDF Bridge and Def 4.13 Correlation -/

/-- PSE Theorem 4.7.
Definition 4.11 bridge: two real random variables `X` and `Y` on a probability space `(Ω, P)` are
statistically independent (`IndepFun X Y P`) if and only if their joint CDF `jointCDF X Y P x y`
factors into `P.real (X ⁻¹' Iic x) * P.real (Y ⁻¹' Iic y)` for all `(x, y) ∈ ℝ²`. -/
theorem indepFun_iff_jointCDF_eq_mul {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) :
    IndepFun X Y P ↔
      ∀ x y : ℝ, jointCDF X Y P x y = P.real (X ⁻¹' Iic x) * P.real (Y ⁻¹' Iic y) := by
  constructor
  · intro h x y
    simp only [jointCDF, measureReal_def,
      h.measure_inter_preimage_eq_mul (Iic x) (Iic y) measurableSet_Iic measurableSet_Iic,
      ENNReal.toReal_mul]
  · intro h
    let p1 : Set (Set Ω) := range (fun x : ℝ => X ⁻¹' Iic x)
    let p2 : Set (Set Ω) := range (fun y : ℝ => Y ⁻¹' Iic y)
    have hborel : (inferInstance : MeasurableSpace ℝ) = MeasurableSpace.generateFrom (range Iic) := by
      rw [BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_Iic]
    have hcomap1 : MeasurableSpace.comap X inferInstance = MeasurableSpace.generateFrom p1 := by
      rw [hborel, MeasurableSpace.comap_generateFrom]
      congr 1
      ext s
      simp [p1]
    have hcomap2 : MeasurableSpace.comap Y inferInstance = MeasurableSpace.generateFrom p2 := by
      rw [hborel, MeasurableSpace.comap_generateFrom]
      congr 1
      ext s
      simp [p2]
    have hp1 : IsPiSystem p1 := by
      rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩ _
      exact ⟨min x₁ x₂, by rw [← preimage_inter, Iic_inter_Iic]⟩
    have hp2 : IsPiSystem p2 := by
      rintro _ ⟨y₁, rfl⟩ _ ⟨y₂, rfl⟩ _
      exact ⟨min y₁ y₂, by rw [← preimage_inter, Iic_inter_Iic]⟩
    have hyp : IndepSets p1 p2 P := by
      rw [IndepSets_iff]
      rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
      have hreal := h x y
      rw [jointCDF] at hreal
      have h1 : P (X ⁻¹' Iic x ∩ Y ⁻¹' Iic y) = ENNReal.ofReal (P.real (X ⁻¹' Iic x ∩ Y ⁻¹' Iic y)) :=
        (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
      have h2 : P (X ⁻¹' Iic x) = ENNReal.ofReal (P.real (X ⁻¹' Iic x)) :=
        (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
      have h3 : P (Y ⁻¹' Iic y) = ENNReal.ofReal (P.real (Y ⁻¹' Iic y)) :=
        (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
      rw [h1, h2, h3, hreal, ENNReal.ofReal_mul measureReal_nonneg]
    exact IndepSets.indep hX.comap_le hY.comap_le hp1 hp2 hcomap1 hcomap2 hyp

/-- PSE Theorem 4.7.
Definition 4.11 bridge expressed using `ProbabilityTheory.cdf` on the marginal laws `P.map X` and
`P.map Y`. -/
theorem indepFun_iff_jointCDF_eq_cdf_mul {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) :
    IndepFun X Y P ↔
      ∀ x y : ℝ, jointCDF X Y P x y = cdf (P.map X) x * cdf (P.map Y) y := by
  have : IsProbabilityMeasure (P.map X) :=
    ⟨by rw [Measure.map_apply hX MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (P.map Y) :=
    ⟨by rw [Measure.map_apply hY MeasurableSet.univ, preimage_univ, measure_univ]⟩
  rw [indepFun_iff_jointCDF_eq_mul P hX hY]
  refine forall₂_congr fun x y => ?_
  rw [cdf_eq_real (P.map X) x, cdf_eq_real (P.map Y) y]
  simp only [measureReal_def, Measure.map_apply hX measurableSet_Iic,
    Measure.map_apply hY measurableSet_Iic]

/-- PSE Theorem 4.12.
Pearson correlation coefficient (Definition 4.13):
`corr(X, Y) = cov(X, Y) / √(Var[X] * Var[Y])`. -/
def corr {Ω : Type*} [MeasurableSpace Ω] (X Y : Ω → ℝ) (P : Measure Ω) : ℝ :=
  cov[X, Y; P] / Real.sqrt (Var[X; P] * Var[Y; P])

/-- PSE Theorem 4.12.
Symmetry of correlation: `corr X Y P = corr Y X P`. -/
theorem corr_comm {Ω : Type*} [MeasurableSpace Ω] (X Y : Ω → ℝ) (P : Measure Ω) :
    corr X Y P = corr Y X P := by
  simp only [corr, covariance_comm X Y, mul_comm Var[X; P] Var[Y; P]]

/-! ### Sections 4.11-4.17: Expectations, MGFs, Covariance, LIE, Conditional Variance, Hölder, Minkowski -/

/-- PSE Theorem 4.5.
If `X` and `Y` are independent and `g, h : ℝ → ℝ` are Borel measurable with `g ∘ X` and `h ∘ Y`
integrable, then `𝔼[g(X) * h(Y)] = 𝔼[g(X)] * 𝔼[h(Y)]`. -/
theorem theorem_4_5 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hXY : IndepFun X Y P) (hX : Measurable X) (hY : Measurable Y)
    {g h : ℝ → ℝ} (hg : Measurable g) (hh : Measurable h)
    (_hgX : Integrable (g ∘ X) P) (_hhY : Integrable (h ∘ Y) P) :
    (∫ ω, g (X ω) * h (Y ω) ∂P) = (∫ ω, g (X ω) ∂P) * (∫ ω, h (Y ω) ∂P) :=
  hXY.integral_fun_comp_mul_comp hX.aemeasurable hY.aemeasurable
    hg.aestronglyMeasurable hh.aestronglyMeasurable

/-- PSE Theorem 4.6.
If `X` and `Y` are independent and `exp (t * X)` and `exp (t * Y)` are integrable under `P`,
then `mgf (X + Y) P t = mgf X P t * mgf Y P t`. -/
theorem theorem_4_6 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hXY : IndepFun X Y P) {t : ℝ}
    (htX : Integrable (fun ω => Real.exp (t * X ω)) P)
    (htY : Integrable (fun ω => Real.exp (t * Y ω)) P) :
    mgf (X + Y) P t = mgf X P t * mgf Y P t :=
  hXY.mgf_add htX.aestronglyMeasurable htY.aestronglyMeasurable

/-- PSE Theorem 4.6.
Unrestricted-`t` version using Mathlib's `mgf` convention (`0` outside the integrability domain):
for measurable independent `X` and `Y`, `mgf (X + Y) P t = mgf X P t * mgf Y P t` for all `t : ℝ`. -/
theorem theorem_4_6_all_t {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hXY : IndepFun X Y P) (hX : Measurable X) (hY : Measurable Y) (t : ℝ) :
    mgf (X + Y) P t = mgf X P t * mgf Y P t :=
  hXY.mgf_add' hX.aestronglyMeasurable hY.aestronglyMeasurable

/-- PSE Theorem 4.7.
If `X` and `Y` are independent and `g, h : ℝ → ℝ` are Borel measurable, then `g ∘ X` and `h ∘ Y`
are independent. -/
theorem theorem_4_7 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {X Y : Ω → ℝ} (hXY : IndepFun X Y P) {g h : ℝ → ℝ} (hg : Measurable g) (hh : Measurable h) :
    IndepFun (g ∘ X) (h ∘ Y) P :=
  hXY.comp hg hh

/-- PSE Theorem 4.8.
Independent square-integrable random variables have zero covariance (`cov[X, Y; P] = 0`). -/
theorem theorem_4_8 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hXY : IndepFun X Y P) (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    cov[X, Y; P] = 0 :=
  hXY.covariance_eq_zero hX hY

/-- PSE Theorem 4.8.
Independent integrable random variables have zero covariance (finite first absolute
moments suffice): the centred product is integrable and `cov[X, Y; P] = 0`. -/
theorem theorem_4_8_integrable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hXY : IndepFun X Y P)
    (hX : Integrable X P) (hY : Integrable Y P) :
    Integrable (fun ω => (X ω - P[X]) * (Y ω - P[Y])) P ∧ cov[X, Y; P] = 0 := by
  have hc : IndepFun (fun ω => X ω - P[X]) (fun ω => Y ω - P[Y]) P :=
    hXY.comp (measurable_id.sub_const _) (measurable_id.sub_const _)
  have hXc : Integrable (fun ω => X ω - P[X]) P := hX.sub (integrable_const _)
  have hYc : Integrable (fun ω => Y ω - P[Y]) P := hY.sub (integrable_const _)
  have h0 : ∫ ω, (X ω - P[X]) ∂P = 0 := by
    rw [integral_sub hX (integrable_const _)]
    simp
  refine ⟨hc.integrable_mul hXc hYc, ?_⟩
  rw [covariance]
  exact (hc.integral_fun_mul_eq_mul_integral hXc.aestronglyMeasurable
    hYc.aestronglyMeasurable).trans (by rw [h0, zero_mul])

/-- PSE Theorem 4.9.
Variance of a sum: for square-integrable `X` and `Y`,
`Var[X + Y; P] = Var[X; P] + 2 * cov[X, Y; P] + Var[Y; P]`. -/
theorem theorem_4_9 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    Var[X + Y; P] = Var[X; P] + 2 * cov[X, Y; P] + Var[Y; P] :=
  variance_add hX hY

/-- PSE Theorem 4.10.
Variance of a sum of uncorrelated square-integrable random variables:
if `cov[X, Y; P] = 0`, then `Var[X + Y; P] = Var[X; P] + Var[Y; P]`. -/
theorem theorem_4_10 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hcov : cov[X, Y; P] = 0) :
    Var[X + Y; P] = Var[X; P] + Var[Y; P] := by
  rw [variance_add hX hY, hcov]
  ring

/-- PSE Theorem 4.10.
Converse: for square-integrable `X` and `Y`,
`Var[X + Y; P] = Var[X; P] + Var[Y; P]` if and only if `cov[X, Y; P] = 0`. -/
theorem theorem_4_10_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    Var[X + Y; P] = Var[X; P] + Var[Y; P] ↔ cov[X, Y; P] = 0 := by
  rw [variance_add hX hY]
  constructor <;> intro h <;> linarith

/-- PSE Theorem 4.11.
Cauchy-Schwarz inequality in `ℝ≥0∞` (holding for arbitrary measurable random variables without
moment finiteness hypotheses):
`∫⁻ ω, ‖X ω‖ₑ * ‖Y ω‖ₑ ∂P ≤ (∫⁻ ω, ‖X ω‖ₑ ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) * (∫⁻ ω, ‖Y ω‖ₑ ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ)`. -/
theorem theorem_4_11 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    (∫⁻ ω, ‖X ω‖ₑ * ‖Y ω‖ₑ ∂P) ≤
      (∫⁻ ω, ‖X ω‖ₑ ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) *
        (∫⁻ ω, ‖Y ω‖ₑ ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) :=
  ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two hX.enorm hY.enorm

/-- PSE Theorem 4.11.
Real Bochner Cauchy-Schwarz inequality for square-integrable random variables:
`∫ ω, |X ω * Y ω| ∂P ≤ √((∫ ω, X ω ^ 2 ∂P) * (∫ ω, Y ω ^ 2 ∂P))`. -/
theorem theorem_4_11_real {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    (∫ ω, |X ω * Y ω| ∂P) ≤ Real.sqrt ((∫ ω, X ω ^ 2 ∂P) * (∫ ω, Y ω ^ 2 ∂P)) := by
  have htwo : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hX' : MemLp X (ENNReal.ofReal 2) P := htwo.symm ▸ hX
  have hY' : MemLp Y (ENNReal.ofReal 2) P := htwo.symm ▸ hY
  have hcs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hX' hY'
  have hlhs : (∫ ω, |X ω * Y ω| ∂P) = ∫ ω, ‖X ω‖ * ‖Y ω‖ ∂P := by
    congr 1 with ω
    rw [abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  have hsqX : (∫ ω, ‖X ω‖ ^ (2 : ℝ) ∂P) = ∫ ω, X ω ^ 2 ∂P := by
    congr 1 with ω
    rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]
  have hsqY : (∫ ω, ‖Y ω‖ ^ (2 : ℝ) ∂P) = ∫ ω, Y ω ^ 2 ∂P := by
    congr 1 with ω
    rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]
  have hX_nn : 0 ≤ ∫ ω, X ω ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  rw [hlhs]
  rw [hsqX, hsqY, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hX_nn] at hcs
  exact hcs

/-- PSE Theorem 4.12.
Covariance inequality (`abs_covariance_le_sqrt`): for square-integrable random variables on a
probability space, `|cov[X, Y; P]| ≤ √(Var[X; P] * Var[Y; P])`. -/
theorem abs_covariance_le_sqrt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    |cov[X, Y; P]| ≤ Real.sqrt (Var[X; P] * Var[Y; P]) := by
  let Xc : Ω → ℝ := fun ω => X ω - P[X]
  let Yc : Ω → ℝ := fun ω => Y ω - P[Y]
  have hXc : MemLp Xc 2 P := hX.sub (memLp_const P[X])
  have hYc : MemLp Yc 2 P := hY.sub (memLp_const P[Y])
  have h1 : |cov[X, Y; P]| ≤ ∫ ω, |Xc ω * Yc ω| ∂P := by
    rw [covariance]
    exact abs_integral_le_integral_abs
  have h2 : (∫ ω, |Xc ω * Yc ω| ∂P) ≤ Real.sqrt ((∫ ω, Xc ω ^ 2 ∂P) * (∫ ω, Yc ω ^ 2 ∂P)) :=
    theorem_4_11_real P hXc hYc
  rw [← variance_eq_integral hX.aemeasurable, ← variance_eq_integral hY.aemeasurable] at h2
  exact h1.trans h2

/-- PSE Theorem 4.12.
Covariance and correlation inequalities: for square-integrable `X` and `Y`,
`|cov[X, Y; P]| ≤ √(Var[X; P] * Var[Y; P])` and `|corr X Y P| ≤ 1` (the correlation bound holds
unconditionally under `x / 0 = 0`). -/
theorem theorem_4_12 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    |cov[X, Y; P]| ≤ Real.sqrt (Var[X; P] * Var[Y; P]) ∧
      |corr X Y P| ≤ 1 := by
  have hcov := abs_covariance_le_sqrt P hX hY
  refine ⟨hcov, ?_⟩
  rw [corr]
  set s : ℝ := Real.sqrt (Var[X; P] * Var[Y; P])
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  rcases eq_or_lt_of_le hs_nn with h0 | hs_pos
  · rw [← h0, div_zero, abs_zero]
    exact zero_le_one
  · rw [abs_div, abs_of_pos hs_pos]
    exact (div_le_one hs_pos).mpr hcov

/-- PSE Theorem 4.13.
Law of Iterated Expectations: if `X : Ω → β` is measurable and `Y : Ω → ℝ` is integrable, then
`𝔼[𝔼[Y | X]] = 𝔼[Y]`. -/
theorem theorem_4_13 {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → β} (hX : Measurable X)
    {Y : Ω → ℝ} (_hY : Integrable Y P) :
    (∫ ω, (P[Y | MeasurableSpace.comap X inferInstance]) ω ∂P) = ∫ ω, Y ω ∂P :=
  integral_condExp hX.comap_le

/-- PSE Result (4.16 conditional variance in terms of conditional moments).
Random-variable form: if `X` is measurable and `Y` is square-integrable (`MemLp Y 2 P`), then
`Var[Y; P | σ(X)] =ᵐ[P] P[Y ^ 2 | σ(X)] - P[Y | σ(X)] ^ 2`. -/
theorem result_4_16_conditional_variance_terms {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → β} (hX : Measurable X) {Y : Ω → ℝ} (hY : MemLp Y 2 P) :
    Var[Y; P | MeasurableSpace.comap X inferInstance] =ᵐ[P]
      P[Y ^ 2 | MeasurableSpace.comap X inferInstance] -
        P[Y | MeasurableSpace.comap X inferInstance] ^ 2 :=
  condVar_ae_eq_condExp_sq_sub_sq_condExp hX.comap_le hY

/-- PSE Result (4.16 conditional variance in terms of conditional moments).
Pointwise conditional-law form: for any conditional probability measure `ν` on `ℝ` with finite
second moment (`MemLp id 2 ν`), `Var[id; ν] = (∫ y, y ^ 2 ∂ν) - (∫ y, y ∂ν) ^ 2`. -/
theorem result_4_16_conditional_variance_terms_pointwise (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hν : MemLp id 2 ν) :
    Var[id; ν] = (∫ y, y ^ 2 ∂ν) - (∫ y, y ∂ν) ^ 2 := by
  simpa [Pi.pow_apply] using variance_eq_sub hν

/-- PSE Theorem 4.14.
Variance decomposition (Law of Total Variance): if `X` is measurable and `Y` is square-integrable,
then `P[Var[Y; P | σ(X)]] + Var[P[Y | σ(X)]; P] = Var[Y; P]`. -/
theorem theorem_4_14 {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → β} (hX : Measurable X)
    {Y : Ω → ℝ} (hY : MemLp Y 2 P) :
    P[Var[Y; P | MeasurableSpace.comap X inferInstance]] +
      Var[P[Y | MeasurableSpace.comap X inferInstance]; P] = Var[Y; P] :=
  integral_condVar_add_variance_condExp hX.comap_le hY

/-- PSE Theorem 4.15.
Hölder's inequality in `ℝ≥0∞`: for conjugate exponents `p.HolderConjugate q` (`1 < p, q < ∞`),
`∫⁻ ω, ‖X ω‖ₑ * ‖Y ω‖ₑ ∂P ≤ (∫⁻ ω, ‖X ω‖ₑ ^ p ∂P) ^ (1 / p) * (∫⁻ ω, ‖Y ω‖ₑ ^ q ∂P) ^ (1 / q)`. -/
theorem theorem_4_15 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {p q : ℝ} (hpq : p.HolderConjugate q) {X Y : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    (∫⁻ ω, ‖X ω‖ₑ * ‖Y ω‖ₑ ∂P) ≤
      (∫⁻ ω, ‖X ω‖ₑ ^ p ∂P) ^ (1 / p) * (∫⁻ ω, ‖Y ω‖ₑ ^ q ∂P) ^ (1 / q) :=
  ENNReal.lintegral_mul_le_Lp_mul_Lq P hpq hX.enorm hY.enorm

/-- PSE Theorem 4.15.
Real Bochner Hölder's inequality for `X ∈ L^p(P)` and `Y ∈ L^q(P)` with `p.HolderConjugate q`:
`∫ ω, |X ω * Y ω| ∂P ≤ (∫ ω, |X ω| ^ p ∂P) ^ (1 / p) * (∫ ω, |Y ω| ^ q ∂P) ^ (1 / q)`. -/
theorem theorem_4_15_real {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {p q : ℝ} (hpq : p.HolderConjugate q) {X Y : Ω → ℝ}
    (hX : MemLp X (ENNReal.ofReal p) P) (hY : MemLp Y (ENNReal.ofReal q) P) :
    (∫ ω, |X ω * Y ω| ∂P) ≤
      (∫ ω, |X ω| ^ p ∂P) ^ (1 / p) * (∫ ω, |Y ω| ^ q ∂P) ^ (1 / q) := by
  simpa only [abs_mul, Real.norm_eq_abs] using integral_mul_norm_le_Lp_mul_Lq hpq hX hY

/-- PSE Theorem 4.15.
Boundary case `p = 1`, `q = ∞`: `∫⁻ ‖X‖ₑ ‖Y‖ₑ ≤ (∫⁻ ‖X‖ₑ) * ‖Y‖_{L^∞(P)}`, where
`eLpNormEssSup Y P` is the essential supremum of `|Y|`. -/
theorem theorem_4_15_one_top {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {X Y : Ω → ℝ} (hX : AEMeasurable X P) :
    (∫⁻ ω, ‖X ω‖ₑ * ‖Y ω‖ₑ ∂P) ≤ (∫⁻ ω, ‖X ω‖ₑ ∂P) * eLpNormEssSup Y P := by
  calc (∫⁻ ω, ‖X ω‖ₑ * ‖Y ω‖ₑ ∂P)
      ≤ ∫⁻ ω, ‖X ω‖ₑ * eLpNormEssSup Y P ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_le_eLpNormEssSup (f := Y) (μ := P)] with ω hω
        gcongr
    _ = (∫⁻ ω, ‖X ω‖ₑ ∂P) * eLpNormEssSup Y P := lintegral_mul_const'' _ hX.enorm

/-- PSE Theorem 4.16.
Minkowski's inequality (`eLpNorm` form): for `1 ≤ p`,
`eLpNorm (X + Y) p P ≤ eLpNorm X p P + eLpNorm Y p P`. -/
theorem theorem_4_16 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y : Ω → ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (X + Y) p P ≤ eLpNorm X p P + eLpNorm Y p P :=
  eLpNorm_add_le hp

/-- PSE Theorem 4.16.
Minkowski's inequality unfolded to `ℝ≥0∞` moment integrals for real `1 ≤ p`:
`(∫⁻ ω, ‖(X + Y) ω‖ₑ ^ p ∂P) ^ (1 / p) ≤ (∫⁻ ω, ‖X ω‖ₑ ^ p ∂P) ^ (1 / p) + (∫⁻ ω, ‖Y ω‖ₑ ^ p ∂P) ^ (1 / p)`. -/
theorem theorem_4_16_lintegral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {X Y : Ω → ℝ} (hX : AEStronglyMeasurable X P) (hY : AEStronglyMeasurable Y P)
    {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ ω, ‖(X + Y) ω‖ₑ ^ p ∂P) ^ (1 / p) ≤
      (∫⁻ ω, ‖X ω‖ₑ ^ p ∂P) ^ (1 / p) + (∫⁻ ω, ‖Y ω‖ₑ ^ p ∂P) ^ (1 / p) :=
  eLpNorm'_add_le hX hY hp

end Hansen_PSE.Ch04
