import Mathlib.Probability.CDF
import Mathlib.Probability.Density
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
PSE Chapter 4, Part 1: Joint, Marginal, and Conditional Distributions (Sections 4.1-4.11, 4.14).
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Hansen_PSE.Ch04

/-! ### Supporting Definitions for Joint, Marginal, and Conditional Distributions -/

/-- PSE Result (4.3 joint distribution bounds and monotonicity).
Bivariate joint cumulative distribution function (Definition 4.2):
`F(x, y) = P[X ≤ x, Y ≤ y] = P.real (X ⁻¹' Iic x ∩ Y ⁻¹' Iic y)`. -/
def jointCDF {Ω : Type*} [MeasurableSpace Ω] (X Y : Ω → ℝ) (P : Measure Ω) (x y : ℝ) : ℝ :=
  P.real (X ⁻¹' Iic x ∩ Y ⁻¹' Iic y)

/-- PSE Result (4.3 joint distribution bounds and monotonicity).
Multivariate joint cumulative distribution function (Definition 4.17) for a random vector
`X : Ω → EuclideanSpace ℝ (Fin m)` evaluated at `x : EuclideanSpace ℝ (Fin m)` under the
componentwise product order `∀ i, X ω i ≤ x i`. -/
def jointCDFVec {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin m)) (P : Measure Ω) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  P.real ((WithLp.ofLp ∘ X) ⁻¹' Iic (WithLp.ofLp x))

/-- PSE Result (4.3 joint distribution bounds and monotonicity).
Representation of `jointCDF` via the pushforward law `P.map (fun ω => (X ω, Y ω))` on `Iic (x, y)`. -/
theorem jointCDF_eq_map_Iic {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (P : Measure Ω) (x y : ℝ) :
    jointCDF X Y P x y = (P.map (fun ω => (X ω, Y ω))).real (Iic (x, y)) := by
  rw [jointCDF, measureReal_def, measureReal_def,
    Measure.map_apply (hX.prodMk hY) measurableSet_Iic, ← Iic_prod_Iic, mk_preimage_prod]

/-- PSE Result (4.7 expectation using the marginal density).
Marginal density of `X` obtained by integrating out `y` from the joint density of `(X, Y)`
(Definition 4.5): `f_X(x) = ∫⁻ y, pdf (X, Y) P (volume.prod volume) (x, y)`. -/
def marginalPDFX {Ω : Type*} [MeasurableSpace Ω] (X Y : Ω → ℝ) (P : Measure Ω) (x : ℝ) : ℝ≥0∞ :=
  ∫⁻ y, pdf (fun ω => (X ω, Y ω)) P (volume.prod volume) (x, y)

/-- PSE Result (4.7 expectation using the marginal density).
Marginal density of `Y` obtained by integrating out `x` from the joint density of `(X, Y)`
(Definition 4.5): `f_Y(y) = ∫⁻ x, pdf (X, Y) P (volume.prod volume) (x, y)`. -/
def marginalPDFY {Ω : Type*} [MeasurableSpace Ω] (X Y : Ω → ℝ) (P : Measure Ω) (y : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, pdf (fun ω => (X ω, Y ω)) P (volume.prod volume) (x, y)

/-- PSE Result (4.7 expectation using the marginal density).
Borel measurability of `marginalPDFX`. -/
@[fun_prop]
theorem measurable_marginalPDFX {Ω : Type*} [MeasurableSpace Ω] (X Y : Ω → ℝ) (P : Measure Ω) :
    Measurable (marginalPDFX X Y P) :=
  (measurable_pdf (fun ω => (X ω, Y ω)) P (volume.prod volume)).lintegral_prod_right'

/-- PSE Result (4.7 expectation using the marginal density).
Borel measurability of `marginalPDFY`. -/
@[fun_prop]
theorem measurable_marginalPDFY {Ω : Type*} [MeasurableSpace Ω] (X Y : Ω → ℝ) (P : Measure Ω) :
    Measurable (marginalPDFY X Y P) :=
  (measurable_pdf (fun ω => (X ω, Y ω)) P (volume.prod volume)).lintegral_prod_left'

/-- PSE Result (4.7 expectation using the marginal density).
When `(X, Y)` has a joint Lebesgue density, the marginal law `P.map X` has density
`marginalPDFX X Y P` with respect to `volume`. -/
theorem map_X_eq_withDensity_marginalPDFX {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} [HasPDF (fun ω => (X ω, Y ω)) P (volume.prod volume)] :
    P.map X = volume.withDensity (marginalPDFX X Y P) := by
  have hXY : AEMeasurable (fun ω => (X ω, Y ω)) P :=
    HasPDF.aemeasurable (fun ω => (X ω, Y ω)) P (volume.prod volume)
  have hfst : P.map X = (P.map (fun ω => (X ω, Y ω))).map Prod.fst := by
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hXY]
    rfl
  ext s hs
  rw [hfst, Measure.map_apply measurable_fst hs,
    map_eq_setLIntegral_pdf (fun ω => (X ω, Y ω)) P (volume.prod volume) (measurable_fst hs),
    withDensity_apply _ hs]
  have hpre : Prod.fst ⁻¹' s = s ×ˢ (univ : Set ℝ) := by ext ⟨x, y⟩; simp
  rw [hpre, ← Measure.prod_restrict, lintegral_prod]
  · simp [marginalPDFX]
  · exact (measurable_pdf (fun ω => (X ω, Y ω)) P (volume.prod volume)).aemeasurable

/-- PSE Result (4.7 expectation using the marginal density).
When `(X, Y)` has a joint Lebesgue density, the marginal law `P.map Y` has density
`marginalPDFY X Y P` with respect to `volume`. -/
theorem map_Y_eq_withDensity_marginalPDFY {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} [HasPDF (fun ω => (X ω, Y ω)) P (volume.prod volume)] :
    P.map Y = volume.withDensity (marginalPDFY X Y P) := by
  have hXY : AEMeasurable (fun ω => (X ω, Y ω)) P :=
    HasPDF.aemeasurable (fun ω => (X ω, Y ω)) P (volume.prod volume)
  have hsnd : P.map Y = (P.map (fun ω => (X ω, Y ω))).map Prod.snd := by
    rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hXY]
    rfl
  ext s hs
  rw [hsnd, Measure.map_apply measurable_snd hs,
    map_eq_setLIntegral_pdf (fun ω => (X ω, Y ω)) P (volume.prod volume) (measurable_snd hs),
    withDensity_apply _ hs]
  have hpre : Prod.snd ⁻¹' s = (univ : Set ℝ) ×ˢ s := by ext ⟨x, y⟩; simp
  rw [hpre, ← Measure.prod_restrict, lintegral_prod_symm]
  · simp [marginalPDFY]
  · exact (measurable_pdf (fun ω => (X ω, Y ω)) P (volume.prod volume)).aemeasurable

/-- PSE Result (4.7 expectation using the marginal density).
When `(X, Y)` has a joint Lebesgue density under an `SFinite` measure `P`, `X` has a univariate
Lebesgue density and `pdf X P volume =ᵐ[volume] marginalPDFX X Y P`. -/
theorem pdf_X_ae_eq_marginalPDFX {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P]
    {X Y : Ω → ℝ} [HasPDF (fun ω => (X ω, Y ω)) P (volume.prod volume)] :
    HasPDF X P volume ∧ pdf X P volume =ᵐ[volume] marginalPDFX X Y P := by
  have hX_pdf : HasPDF X P volume :=
    pdf.quasiMeasurePreserving_hasPDF' (μ := volume.prod volume) (ν := volume)
      (fun ω => (X ω, Y ω)) Measure.quasiMeasurePreserving_fst
  refine ⟨hX_pdf, ?_⟩
  exact (pdf.eq_of_map_eq_withDensity' (marginalPDFX X Y P)
    (measurable_marginalPDFX X Y P).aemeasurable).mp (map_X_eq_withDensity_marginalPDFX (Y := Y))

/-- PSE Result (4.7 expectation using the marginal density).
When `(X, Y)` has a joint Lebesgue density under an `SFinite` measure `P`, `Y` has a univariate
Lebesgue density and `pdf Y P volume =ᵐ[volume] marginalPDFY X Y P`. -/
theorem pdf_Y_ae_eq_marginalPDFY {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P]
    {X Y : Ω → ℝ} [HasPDF (fun ω => (X ω, Y ω)) P (volume.prod volume)] :
    HasPDF Y P volume ∧ pdf Y P volume =ᵐ[volume] marginalPDFY X Y P := by
  have hY_pdf : HasPDF Y P volume :=
    pdf.quasiMeasurePreserving_hasPDF' (μ := volume.prod volume) (ν := volume)
      (fun ω => (X ω, Y ω)) Measure.quasiMeasurePreserving_snd
  refine ⟨hY_pdf, ?_⟩
  exact (pdf.eq_of_map_eq_withDensity' (marginalPDFY X Y P)
    (measurable_marginalPDFY X Y P).aemeasurable).mp (map_Y_eq_withDensity_marginalPDFY (X := X))

/-- PSE Theorem 4.3.
Conditional density of `Y` given `X = x` (Definition 4.9):
`f_{Y | X}(y | x) = pdf (X, Y) (x, y) / f_X(x)`. -/
def condPDFYGivenX {Ω : Type*} [MeasurableSpace Ω] (X Y : Ω → ℝ) (P : Measure Ω) (y x : ℝ) :
    ℝ≥0∞ :=
  pdf (fun ω => (X ω, Y ω)) P (volume.prod volume) (x, y) / marginalPDFX X Y P x

/-- PSE Theorem 4.3.
Conditional density of `X` given `Y = y` (Definition 4.9):
`f_{X | Y}(x | y) = pdf (X, Y) (x, y) / f_Y(y)`. -/
def condPDFXGivenY {Ω : Type*} [MeasurableSpace Ω] (X Y : Ω → ℝ) (P : Measure Ω) (x y : ℝ) :
    ℝ≥0∞ :=
  pdf (fun ω => (X ω, Y ω)) P (volume.prod volume) (x, y) / marginalPDFY X Y P y

/-- PSE Theorem 4.3.
Sanity check for `condPDFYGivenX`: whenever `0 < marginalPDFX X Y P x < ∞`, the slice
`y ↦ condPDFYGivenX X Y P y x` integrates to `1` over `ℝ`. -/
theorem lintegral_condPDFYGivenX_eq_one {Ω : Type*} [MeasurableSpace Ω] (X Y : Ω → ℝ)
    (P : Measure Ω) {x : ℝ} (h0 : 0 < marginalPDFX X Y P x) (htop : marginalPDFX X Y P x < ∞) :
    ∫⁻ y, condPDFYGivenX X Y P y x = 1 := by
  have hslice : Measurable (fun y => pdf (fun ω => (X ω, Y ω)) P (volume.prod volume) (x, y)) :=
    (measurable_pdf (fun ω => (X ω, Y ω)) P (volume.prod volume)).comp
      (measurable_const.prodMk measurable_id)
  simp only [condPDFYGivenX, div_eq_mul_inv]
  rw [lintegral_mul_const _ hslice]
  exact ENNReal.mul_inv_cancel h0.ne' htop.ne

/-- PSE Theorem 4.1.
Symmetric shrinking-interval conditional CDF limit predicate (Definition 4.10):
`lim_{ε ↓ 0} P[Y ≤ y, x - ε ≤ X ≤ x + ε] / P[x - ε ≤ X ≤ x + ε] = L`. -/
def TendstoCondCDFYGivenX {Ω : Type*} [MeasurableSpace Ω] (X Y : Ω → ℝ) (P : Measure Ω)
    (y x L : ℝ) : Prop :=
  Tendsto
    (fun ε : ℝ =>
      P.real (Y ⁻¹' Iic y ∩ X ⁻¹' Icc (x - ε) (x + ε)) /
        P.real (X ⁻¹' Icc (x - ε) (x + ε)))
    (𝓝[>] 0) (𝓝 L)

/-! ### Sections 4.3-4.7: Joint Distributions, Joint Densities, and Marginal Expectations -/

/-- PSE Result (4.3 joint distribution bounds and monotonicity).
Part 1: `0 ≤ F(x, y) ≤ 1` for every `(x, y) ∈ ℝ²`. -/
theorem result_4_3_joint_distribution_bounds_part1 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X Y : Ω → ℝ) (x y : ℝ) :
    0 ≤ jointCDF X Y P x y ∧ jointCDF X Y P x y ≤ 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

/-- PSE Result (4.3 joint distribution bounds and monotonicity).
Part 2: `F(x, y)` is weakly increasing in `x`. -/
theorem result_4_3_joint_distribution_bounds_part2 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X Y : Ω → ℝ) {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂) (y : ℝ) :
    jointCDF X Y P x₁ y ≤ jointCDF X Y P x₂ y :=
  measureReal_mono (inter_subset_inter_left _ (preimage_mono (Iic_subset_Iic.mpr hx)))

/-- PSE Result (4.3 joint distribution bounds and monotonicity).
Part 3: `F(x, y)` is weakly increasing in `y`. -/
theorem result_4_3_joint_distribution_bounds_part3 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X Y : Ω → ℝ) (x : ℝ) {y₁ y₂ : ℝ} (hy : y₁ ≤ y₂) :
    jointCDF X Y P x y₁ ≤ jointCDF X Y P x y₂ :=
  measureReal_mono (inter_subset_inter_right _ (preimage_mono (Iic_subset_Iic.mpr hy)))

/-- PSE Result (4.3 joint distribution bounds and monotonicity).
Joint CDF bounds `0 ≤ F(x, y) ≤ 1` and monotonicity in each coordinate. -/
theorem result_4_3_joint_distribution_bounds {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X Y : Ω → ℝ) :
    (∀ x y : ℝ, 0 ≤ jointCDF X Y P x y ∧ jointCDF X Y P x y ≤ 1) ∧
    (∀ x₁ x₂ y : ℝ, x₁ ≤ x₂ → jointCDF X Y P x₁ y ≤ jointCDF X Y P x₂ y) ∧
    (∀ x y₁ y₂ : ℝ, y₁ ≤ y₂ → jointCDF X Y P x y₁ ≤ jointCDF X Y P x y₂) :=
  ⟨result_4_3_joint_distribution_bounds_part1 P X Y,
   fun _ _ y hx => result_4_3_joint_distribution_bounds_part2 P X Y hx y,
   fun x _ _ hy => result_4_3_joint_distribution_bounds_part3 P X Y x hy⟩

private lemma preimage_Ioc_eq_sdiff {Ω : Type*} (X : Ω → ℝ) (a b : ℝ) :
    X ⁻¹' Ioc a b = X ⁻¹' Iic b \ X ⁻¹' Iic a := by
  ext ω
  simp only [mem_preimage, mem_Ioc, Set.mem_sdiff, mem_Iic, not_le]
  exact and_comm

private lemma Icc_eq_singleton_union_Ioc {a b : ℝ} (hab : a ≤ b) :
    Icc a b = {a} ∪ Ioc a b := by
  ext u
  simp only [mem_Icc, mem_union, mem_singleton_iff, mem_Ioc]
  constructor
  · rintro ⟨h1, h2⟩
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr ⟨hlt, h2⟩
  · rintro (rfl | ⟨h1, h2⟩)
    · exact ⟨le_rfl, hab⟩
    · exact ⟨h1.le, h2⟩

/-- PSE Result (4.3 rectangle probability from the joint distribution).
For `a ≤ b` and `c ≤ d`, `P[a < X ≤ b, c < Y ≤ d] = F(b, d) - F(b, c) - F(a, d) + F(a, c)`. -/
theorem result_4_3_rectangle_probability_joint {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    P.real (X ⁻¹' Ioc a b ∩ Y ⁻¹' Ioc c d) =
      jointCDF X Y P b d - jointCDF X Y P b c - jointCDF X Y P a d + jointCDF X Y P a c := by
  have hsub_x : X ⁻¹' Iic a ⊆ X ⁻¹' Iic b := preimage_mono (Iic_subset_Iic.mpr hab)
  have hsub_y : Y ⁻¹' Iic c ⊆ Y ⁻¹' Iic d := preimage_mono (Iic_subset_Iic.mpr hcd)
  have h1 : X ⁻¹' Ioc a b ∩ Y ⁻¹' Ioc c d =
      (X ⁻¹' Ioc a b ∩ Y ⁻¹' Iic d) \ (X ⁻¹' Ioc a b ∩ Y ⁻¹' Iic c) := by
    rw [preimage_Ioc_eq_sdiff Y c d]
    ext ω
    simp only [mem_inter_iff, Set.mem_sdiff]
    tauto
  have h1_sub : X ⁻¹' Ioc a b ∩ Y ⁻¹' Iic c ⊆ X ⁻¹' Ioc a b ∩ Y ⁻¹' Iic d :=
    inter_subset_inter_right _ hsub_y
  have h2_d : X ⁻¹' Ioc a b ∩ Y ⁻¹' Iic d =
      (X ⁻¹' Iic b ∩ Y ⁻¹' Iic d) \ (X ⁻¹' Iic a ∩ Y ⁻¹' Iic d) := by
    rw [preimage_Ioc_eq_sdiff X a b]
    ext ω
    simp only [mem_inter_iff, Set.mem_sdiff]
    tauto
  have h2_c : X ⁻¹' Ioc a b ∩ Y ⁻¹' Iic c =
      (X ⁻¹' Iic b ∩ Y ⁻¹' Iic c) \ (X ⁻¹' Iic a ∩ Y ⁻¹' Iic c) := by
    rw [preimage_Ioc_eq_sdiff X a b]
    ext ω
    simp only [mem_inter_iff, Set.mem_sdiff]
    tauto
  rw [h1, measureReal_sdiff h1_sub ((hX measurableSet_Ioc).inter (hY measurableSet_Iic)),
    h2_d, measureReal_sdiff (inter_subset_inter_left _ hsub_x)
      ((hX measurableSet_Iic).inter (hY measurableSet_Iic)),
    h2_c, measureReal_sdiff (inter_subset_inter_left _ hsub_x)
      ((hX measurableSet_Iic).inter (hY measurableSet_Iic))]
  simp only [jointCDF]
  ring

/-- PSE Result (4.5 properties of joint densities).
A joint density of `(X, Y)` on `ℝ × ℝ` is nonnegative and integrates to `1` over `ℝ²`. -/
theorem result_4_5_properties_joint_densities {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    [HasPDF (fun ω => (X ω, Y ω)) P (volume.prod volume)] :
    (∀ z : ℝ × ℝ, 0 ≤ pdf (fun ω => (X ω, Y ω)) P (volume.prod volume) z) ∧
      ∫⁻ z, pdf (fun ω => (X ω, Y ω)) P (volume.prod volume) z ∂(volume.prod volume) = 1 := by
  refine ⟨fun _ => zero_le, ?_⟩
  rw [pdf.lintegral_eq_measure_univ, measure_univ]

/-- PSE Result (4.5 probabilities from the joint density).
For every Borel region `A ⊆ ℝ²`, the probability `P.map (X, Y) A` equals the Lebesgue integral
of the joint density over `A`. -/
theorem result_4_5_probabilities_joint_density {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {X Y : Ω → ℝ} [HasPDF (fun ω => (X ω, Y ω)) P (volume.prod volume)]
    {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    P.map (fun ω => (X ω, Y ω)) A =
      ∫⁻ z in A, pdf (fun ω => (X ω, Y ω)) P (volume.prod volume) z ∂(volume.prod volume) :=
  map_eq_setLIntegral_pdf (fun ω => (X ω, Y ω)) P (volume.prod volume) hA

/-- PSE Result (4.5 probabilities from the joint density).
Closed-rectangle corollary: `P[a ≤ X ≤ b, c ≤ Y ≤ d]` equals the iterated integral
`∫⁻ y in Icc c d, ∫⁻ x in Icc a b, pdf (X, Y) (x, y) dx dy`. -/
theorem result_4_5_probabilities_joint_density_Icc {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {X Y : Ω → ℝ} [HasPDF (fun ω => (X ω, Y ω)) P (volume.prod volume)]
    (a b c d : ℝ) :
    P (X ⁻¹' Icc a b ∩ Y ⁻¹' Icc c d) =
      ∫⁻ y in Icc c d, ∫⁻ x in Icc a b,
        pdf (fun ω => (X ω, Y ω)) P (volume.prod volume) (x, y) := by
  have hXY : AEMeasurable (fun ω => (X ω, Y ω)) P :=
    HasPDF.aemeasurable (fun ω => (X ω, Y ω)) P (volume.prod volume)
  have hrect : X ⁻¹' Icc a b ∩ Y ⁻¹' Icc c d =
      (fun ω => (X ω, Y ω)) ⁻¹' (Icc a b ×ˢ Icc c d) := rfl
  rw [hrect, ← Measure.map_apply_of_aemeasurable hXY (measurableSet_Icc.prod measurableSet_Icc),
    result_4_5_probabilities_joint_density P (measurableSet_Icc.prod measurableSet_Icc),
    ← Measure.prod_restrict, lintegral_prod_symm]
  exact (measurable_pdf (fun ω => (X ω, Y ω)) P (volume.prod volume)).aemeasurable

/-- PSE Result (4.7 expectation using the marginal density).
If `(X, Y)` has a joint Lebesgue density and `g : ℝ → ℝ` is Borel measurable with `g ∘ X`
integrable, then `𝔼[g(X)] = ∫ x, g x * (marginalPDFX X Y P x).toReal`. -/
theorem result_4_7_expectation_using_marginal_density {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    [HasPDF (fun ω => (X ω, Y ω)) P (volume.prod volume)]
    {g : ℝ → ℝ} (hg : Measurable g) (_hint : Integrable (g ∘ X) P) :
    (∫ ω, g (X ω) ∂P) = ∫ x, g x * (marginalPDFX X Y P x).toReal := by
  obtain ⟨hX_pdf, h_ae⟩ := pdf_X_ae_eq_marginalPDFX (P := P) (X := X) (Y := Y)
  have : HasPDF X P volume := hX_pdf
  rw [← pdf.integral_pdf_smul (X := X) (μ := volume) hg.aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [h_ae] with x hx
  simp [hx, mul_comm]

/-! ### Sections 4.9-4.11 & 4.14: Conditional CDF, Independence via Densities, Bayes, and Conditional Mean -/

private lemma tendsto_symm_diff_quotient {f : ℝ → ℝ} {x f' : ℝ} (hf : HasDerivAt f f' x) :
    Tendsto (fun ε : ℝ => (f (x + ε) - f (x - ε)) / (2 * ε)) (𝓝[>] 0) (𝓝 f') := by
  have h_right : Tendsto (fun ε : ℝ => ε⁻¹ * (f (x + ε) - f x)) (𝓝[>] 0) (𝓝 f') := by
    simpa [smul_eq_mul] using hf.tendsto_slope_zero_right
  have h_neg : Tendsto (fun ε : ℝ => -ε) (𝓝[>] 0) (𝓝[<] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun ε : ℝ => -ε) := continuous_neg
      simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact neg_lt_zero.mpr hε
  have h_left : Tendsto (fun ε : ℝ => (-ε)⁻¹ * (f (x - ε) - f x)) (𝓝[>] 0) (𝓝 f') := by
    have h0 : Tendsto (fun t : ℝ => t⁻¹ * (f (x + t) - f x)) (𝓝[<] 0) (𝓝 f') := by
      simpa [smul_eq_mul] using hf.tendsto_slope_zero_left
    have hcomp := h0.comp h_neg
    refine hcomp.congr fun ε => ?_
    simp [sub_eq_add_neg]
  have h_avg : Tendsto
      (fun ε : ℝ => 2⁻¹ * (ε⁻¹ * (f (x + ε) - f x) + (-ε)⁻¹ * (f (x - ε) - f x)))
      (𝓝[>] 0) (𝓝 (2⁻¹ * (f' + f'))) :=
    (h_right.add h_left).const_mul 2⁻¹
  rw [show (2⁻¹ * (f' + f') : ℝ) = f' by ring] at h_avg
  refine h_avg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hne : ε ≠ 0 := hε.ne'
  field_simp [hne]
  ring

private lemma tendsto_left_jump_div_zero {F : ℝ → ℝ} {x fx : ℝ} (hF : HasDerivAt F fx x) :
    Tendsto (fun ε : ℝ => (F (x - ε) - F (x - ε - ε ^ 2)) / (2 * ε)) (𝓝[>] 0) (𝓝 0) := by
  have hslope : Tendsto (fun t : ℝ => t⁻¹ * (F (x + t) - F x)) (𝓝[<] 0) (𝓝 fx) := by
    simpa [smul_eq_mul] using hF.tendsto_slope_zero_left
  have h_t1 : Tendsto (fun ε : ℝ => -ε) (𝓝[>] 0) (𝓝[<] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun ε : ℝ => -ε) := continuous_neg
      simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact neg_lt_zero.mpr hε
  have h_t2 : Tendsto (fun ε : ℝ => -(ε + ε ^ 2)) (𝓝[>] 0) (𝓝[<] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun ε : ℝ => -(ε + ε ^ 2)) := by fun_prop
      simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      change -(ε + ε ^ 2) < 0
      nlinarith
  have hs1 : Tendsto (fun ε : ℝ => (-ε)⁻¹ * (F (x - ε) - F x)) (𝓝[>] 0) (𝓝 fx) := by
    refine (hslope.comp h_t1).congr fun ε => ?_
    simp [sub_eq_add_neg]
  have hs2 : Tendsto (fun ε : ℝ => (-(ε + ε ^ 2))⁻¹ * (F (x - ε - ε ^ 2) - F x)) (𝓝[>] 0) (𝓝 fx) := by
    refine (hslope.comp h_t2).congr fun ε => ?_
    dsimp only [Function.comp_apply]
    have harg : x + -(ε + ε ^ 2) = x - ε - ε ^ 2 := by ring
    rw [harg]
  have h1e : Tendsto (fun ε : ℝ => 1 + ε) (𝓝[>] 0) (𝓝 (1 + 0)) :=
    (tendsto_const_nhds.add tendsto_id).mono_left nhdsWithin_le_nhds
  have hcomb : Tendsto
      (fun ε : ℝ =>
        2⁻¹ * (-((-ε)⁻¹ * (F (x - ε) - F x)) +
          (1 + ε) * ((-(ε + ε ^ 2))⁻¹ * (F (x - ε - ε ^ 2) - F x))))
      (𝓝[>] 0) (𝓝 (2⁻¹ * (-fx + (1 + 0) * fx))) :=
    (hs1.neg.add (h1e.mul hs2)).const_mul 2⁻¹
  rw [show (2⁻¹ * (-fx + (1 + 0) * fx) : ℝ) = 0 by ring] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hne1 : ε ≠ 0 := hε.ne'
  have hne2 : ε + ε ^ 2 ≠ 0 := by positivity
  field_simp [hne1, hne2]
  ring

/-- PSE Theorem 4.1.
If `u ↦ F(u, y)` has derivative `D` at `x` and `F_X(u) = P.real (X ⁻¹' Iic u)` has derivative
`fx > 0` at `x`, then the symmetric shrinking-interval conditional distribution ratio
`P[Y ≤ y | x - ε ≤ X ≤ x + ε]` (with closed intervals `Icc`) tends to `D / fx` as `ε ↓ 0`. -/
theorem theorem_4_1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    {x y D fx : ℝ} (hDF : HasDerivAt (fun u => jointCDF X Y P u y) D x)
    (hDFX : HasDerivAt (fun u => P.real (X ⁻¹' Iic u)) fx x) (hfx : 0 < fx) :
    TendstoCondCDFYGivenX X Y P y x (D / fx) := by
  have h_atom_X : Tendsto (fun ε : ℝ => P.real (X ⁻¹' {x - ε}) / (2 * ε)) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_left_jump_div_zero hDFX) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      positivity
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hsub : X ⁻¹' {x - ε} ⊆ X ⁻¹' Iic (x - ε) \ X ⁻¹' Iic (x - ε - ε ^ 2) := by
        intro ω hω
        have hXω : X ω = x - ε := mem_singleton_iff.mp hω
        refine ⟨?_, ?_⟩
        · simp [hXω]
        · simp only [mem_preimage, mem_Iic, hXω]
          intro hle
          nlinarith
      have hle_iic : X ⁻¹' Iic (x - ε - ε ^ 2) ⊆ X ⁻¹' Iic (x - ε) :=
        preimage_mono (Iic_subset_Iic.mpr (by nlinarith))
      calc P.real (X ⁻¹' {x - ε})
        _ ≤ P.real (X ⁻¹' Iic (x - ε) \ X ⁻¹' Iic (x - ε - ε ^ 2)) := measureReal_mono hsub
        _ = P.real (X ⁻¹' Iic (x - ε)) - P.real (X ⁻¹' Iic (x - ε - ε ^ 2)) :=
          measureReal_sdiff hle_iic (hX measurableSet_Iic)
  have h_atom_XY : Tendsto
      (fun ε : ℝ => P.real (Y ⁻¹' Iic y ∩ X ⁻¹' {x - ε}) / (2 * ε)) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_atom_X ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      positivity
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact div_le_div_of_nonneg_right (measureReal_mono inter_subset_right) (by positivity)
  have h_num : Tendsto
      (fun ε : ℝ => P.real (Y ⁻¹' Iic y ∩ X ⁻¹' Icc (x - ε) (x + ε)) / (2 * ε))
      (𝓝[>] 0) (𝓝 D) := by
    have hsum := h_atom_XY.add (tendsto_symm_diff_quotient hDF)
    rw [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hIcc : Icc (x - ε) (x + ε) = {x - ε} ∪ Ioc (x - ε) (x + ε) :=
      Icc_eq_singleton_union_Ioc (by linarith)
    have hdisj : Disjoint (Y ⁻¹' Iic y ∩ X ⁻¹' {x - ε})
        (Y ⁻¹' Iic y ∩ X ⁻¹' Ioc (x - ε) (x + ε)) := by
      refine disjoint_left.mpr fun ω h1 h2 => ?_
      have hx1 : X ω = x - ε := mem_singleton_iff.mp h1.2
      linarith [h2.2.1, hx1]
    have hIoc_eq : Y ⁻¹' Iic y ∩ X ⁻¹' Ioc (x - ε) (x + ε) =
        (X ⁻¹' Iic (x + ε) ∩ Y ⁻¹' Iic y) \ (X ⁻¹' Iic (x - ε) ∩ Y ⁻¹' Iic y) := by
      rw [preimage_Ioc_eq_sdiff X (x - ε) (x + ε)]
      ext ω
      simp only [mem_inter_iff, Set.mem_sdiff]
      tauto
    have hsub : X ⁻¹' Iic (x - ε) ∩ Y ⁻¹' Iic y ⊆ X ⁻¹' Iic (x + ε) ∩ Y ⁻¹' Iic y :=
      inter_subset_inter_left _ (preimage_mono (Iic_subset_Iic.mpr (by linarith)))
    rw [hIcc, preimage_union, inter_union_distrib_left,
      measureReal_union hdisj ((hY measurableSet_Iic).inter (hX measurableSet_Ioc)),
      hIoc_eq, measureReal_sdiff hsub ((hX measurableSet_Iic).inter (hY measurableSet_Iic)),
      add_div]
    rfl
  have h_den : Tendsto
      (fun ε : ℝ => P.real (X ⁻¹' Icc (x - ε) (x + ε)) / (2 * ε))
      (𝓝[>] 0) (𝓝 fx) := by
    have hsum := h_atom_X.add (tendsto_symm_diff_quotient hDFX)
    rw [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hIcc : Icc (x - ε) (x + ε) = {x - ε} ∪ Ioc (x - ε) (x + ε) :=
      Icc_eq_singleton_union_Ioc (by linarith)
    have hdisj : Disjoint (X ⁻¹' {x - ε}) (X ⁻¹' Ioc (x - ε) (x + ε)) := by
      refine disjoint_left.mpr fun ω h1 h2 => ?_
      have hx1 : X ω = x - ε := mem_singleton_iff.mp h1
      linarith [h2.1, hx1]
    have hsub : X ⁻¹' Iic (x - ε) ⊆ X ⁻¹' Iic (x + ε) :=
      preimage_mono (Iic_subset_Iic.mpr (by linarith))
    rw [hIcc, preimage_union, measureReal_union hdisj (hX measurableSet_Ioc),
      preimage_Ioc_eq_sdiff X (x - ε) (x + ε),
      measureReal_sdiff hsub (hX measurableSet_Iic), add_div]
  have h_div := h_num.div h_den hfx.ne'
  refine h_div.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have h2ε : (2 * ε : ℝ) ≠ 0 := by positivity
  exact div_div_div_cancel_right₀ h2ε _ _

/-- PSE Theorem 4.2.
Discrete case: if `X : Ω → α` and `Y : Ω → β` take values in countable measurable-singleton
spaces, then `IndepFun X Y P` holds if and only if `P[X = x, Y = y] = P[X = x] * P[Y = y]`
for all `x` and `y`. -/
theorem theorem_4_2_discrete_iff {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [Countable β] [MeasurableSingletonClass β]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β}
    (hX : Measurable X) (hY : Measurable Y) :
    IndepFun X Y P ↔
      ∀ (x : α) (y : β),
        P (X ⁻¹' {x} ∩ Y ⁻¹' {y}) = P (X ⁻¹' {x}) * P (Y ⁻¹' {y}) := by
  constructor
  · intro h x y
    exact h.measure_inter_preimage_eq_mul {x} {y}
      (measurableSet_singleton x) (measurableSet_singleton y)
  · intro h
    rw [indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable]
    refine Measure.ext_of_singleton fun ⟨x, y⟩ => ?_
    have hpair : ({(x, y)} : Set (α × β)) = {x} ×ˢ {y} := by ext ⟨u, v⟩; simp
    rw [hpair, Measure.map_apply (hX.prodMk hY)
      ((measurableSet_singleton x).prod (measurableSet_singleton y)),
      Measure.prod_prod, Measure.map_apply hX (measurableSet_singleton x),
      Measure.map_apply hY (measurableSet_singleton y), mk_preimage_prod, h x y]

/-- PSE Theorem 4.2.
Density case (`↔` form): when `(X, Y)` has a joint Lebesgue density on `ℝ × ℝ`, `X` and `Y`
are independent if and only if `pdf (X, Y)` equals `marginalPDFX X Y P x * marginalPDFY X Y P y`
almost everywhere with respect to `volume.prod volume`. -/
theorem theorem_4_2_density_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    [HasPDF (fun ω => (X ω, Y ω)) P (volume.prod volume)] :
    IndepFun X Y P ↔
      pdf (fun ω => (X ω, Y ω)) P (volume.prod volume) =ᵐ[volume.prod volume]
        fun z => marginalPDFX X Y P z.1 * marginalPDFY X Y P z.2 := by
  obtain ⟨_, hX_ae⟩ := pdf_X_ae_eq_marginalPDFX (P := P) (X := X) (Y := Y)
  obtain ⟨_, hY_ae⟩ := pdf_Y_ae_eq_marginalPDFY (P := P) (X := X) (Y := Y)
  rw [pdf.indepFun_iff_pdf_prod_eq_pdf_mul_pdf (μ := volume) (ν := volume)]
  have hprod_ae :
      (fun z : ℝ × ℝ => pdf X P volume z.1 * pdf Y P volume z.2) =ᵐ[volume.prod volume]
        fun z : ℝ × ℝ => marginalPDFX X Y P z.1 * marginalPDFY X Y P z.2 := by
    have h1 : ∀ᵐ z : ℝ × ℝ ∂(volume.prod volume), pdf X P volume z.1 = marginalPDFX X Y P z.1 :=
      Measure.QuasiMeasurePreserving.ae_eq_comp Measure.quasiMeasurePreserving_fst hX_ae
    have h2 : ∀ᵐ z : ℝ × ℝ ∂(volume.prod volume), pdf Y P volume z.2 = marginalPDFY X Y P z.2 :=
      Measure.QuasiMeasurePreserving.ae_eq_comp Measure.quasiMeasurePreserving_snd hY_ae
    filter_upwards [h1, h2] with z hz1 hz2
    rw [hz1, hz2]
  exact ⟨fun h => h.trans hprod_ae, fun h => h.trans hprod_ae.symm⟩

/-- PSE Theorem 4.2.
Combined discrete mass-factorization and continuous density-factorization criteria for
statistical independence. -/
theorem theorem_4_2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] :
    (∀ {α β : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
       [MeasurableSpace β] [Countable β] [MeasurableSingletonClass β]
       {X : Ω → α} {Y : Ω → β},
       Measurable X → Measurable Y →
       (∀ (x : α) (y : β), P (X ⁻¹' {x} ∩ Y ⁻¹' {y}) = P (X ⁻¹' {x}) * P (Y ⁻¹' {y})) →
       IndepFun X Y P) ∧
    (∀ {X Y : Ω → ℝ} [HasPDF (fun ω => (X ω, Y ω)) P (volume.prod volume)],
       (pdf (fun ω => (X ω, Y ω)) P (volume.prod volume) =ᵐ[volume.prod volume]
         fun z => marginalPDFX X Y P z.1 * marginalPDFY X Y P z.2) →
       IndepFun X Y P) :=
  ⟨fun hX hY h => (theorem_4_2_discrete_iff P hX hY).mpr h,
   fun h => (theorem_4_2_density_iff P).mpr h⟩

/-- PSE Theorem 4.2.
Discrete case for real-valued random variables: if `X` and `Y` are concentrated on
countable sets `SX` and `SY`, then `X` and `Y` are independent if and only if
`P[X = x, Y = y] = P[X = x] * P[Y = y]` for all real `x` and `y`. -/
theorem theorem_4_2_discrete_real_iff {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) {SX SY : Set ℝ}
    (hSX : SX.Countable) (hSY : SY.Countable)
    (hXS : P (X ⁻¹' SXᶜ) = 0) (hYS : P (Y ⁻¹' SYᶜ) = 0) :
    IndepFun X Y P ↔
      ∀ x y : ℝ, P (X ⁻¹' {x} ∩ Y ⁻¹' {y}) = P (X ⁻¹' {x}) * P (Y ⁻¹' {y}) := by
  constructor
  · intro h x y
    exact h.measure_inter_preimage_eq_mul {x} {y}
      (measurableSet_singleton x) (measurableSet_singleton y)
  · intro h
    rw [indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable]
    set T : Set (ℝ × ℝ) := SX ×ˢ SY with hT_def
    have hT_count : T.Countable := hSX.prod hSY
    have hTc_sub : Tᶜ ⊆ (SXᶜ ×ˢ (univ : Set ℝ)) ∪ ((univ : Set ℝ) ×ˢ SYᶜ) := by
      rintro ⟨x, y⟩ hz
      simp only [T, mem_compl_iff, mem_prod, not_and_or] at hz
      rcases hz with hx | hy
      · exact Or.inl ⟨hx, mem_univ _⟩
      · exact Or.inr ⟨mem_univ _, hy⟩
    have hμT : P.map (fun ω => (X ω, Y ω)) Tᶜ = 0 := by
      refine measure_mono_null hTc_sub (measure_union_null ?_ ?_)
      · rw [Measure.map_apply (hX.prodMk hY) (hSX.measurableSet.compl.prod MeasurableSet.univ)]
        exact measure_mono_null (fun ω hω => (mem_prod.mp hω).1) hXS
      · rw [Measure.map_apply (hX.prodMk hY) (MeasurableSet.univ.prod hSY.measurableSet.compl)]
        exact measure_mono_null (fun ω hω => (mem_prod.mp hω).2) hYS
    have hνT : ((P.map X).prod (P.map Y)) Tᶜ = 0 := by
      refine measure_mono_null hTc_sub (measure_union_null ?_ ?_)
      · rw [Measure.prod_prod, Measure.map_apply hX hSX.measurableSet.compl, hXS, zero_mul]
      · rw [Measure.prod_prod, Measure.map_apply hY hSY.measurableSet.compl, hYS, mul_zero]
    have hsingle : ∀ z : ℝ × ℝ,
        P.map (fun ω => (X ω, Y ω)) {z} = ((P.map X).prod (P.map Y)) {z} := by
      rintro ⟨x, y⟩
      have hpair : ({(x, y)} : Set (ℝ × ℝ)) = {x} ×ˢ {y} := by ext ⟨u, v⟩; simp
      rw [hpair, Measure.map_apply (hX.prodMk hY)
        ((measurableSet_singleton x).prod (measurableSet_singleton y)),
        Measure.prod_prod, Measure.map_apply hX (measurableSet_singleton x),
        Measure.map_apply hY (measurableSet_singleton y), mk_preimage_prod, h x y]
    have key : ∀ μ : Measure (ℝ × ℝ), μ Tᶜ = 0 → ∀ A : Set (ℝ × ℝ),
        μ A = ∑' z : ↥(A ∩ T), μ {(z : ℝ × ℝ)} := by
      intro μ hμ A
      rw [← measure_inter_conull hμ]
      have hsum := tsum_measure_preimage_singleton (μ := μ) (s := A ∩ T)
        (hT_count.mono inter_subset_right) (f := id)
        (fun y _ => measurable_id (measurableSet_singleton y))
      simp only [Set.preimage_id] at hsum
      exact hsum.symm
    ext A _
    rw [key _ hμT A, key _ hνT A]
    exact tsum_congr fun z => hsingle z

/-- PSE Theorem 4.3.
Pointwise product-density version: for the product joint density `f(x, y) = f_X(x) * f_Y(y)`
built from normalized marginal densities (`∫⁻ f_X = 1` and `∫⁻ f_Y = 1`), the conditional
density `(f_X x * f_Y y) / (∫⁻ v, f_X x * f_Y v)` equals `f_Y y` whenever `0 < f_X x < ∞`, and
symmetrically equals `f_X x` whenever `0 < f_Y y < ∞`. -/
theorem theorem_4_3_product {fX fY : ℝ → ℝ≥0∞} (hfX_meas : Measurable fX)
    (hfY_meas : Measurable fY) (hfX_int : ∫⁻ x, fX x = 1) (hfY_int : ∫⁻ y, fY y = 1) :
    (∀ x y : ℝ, 0 < fX x → fX x < ∞ →
      (fX x * fY y) / (∫⁻ v, fX x * fY v) = fY y) ∧
    (∀ x y : ℝ, 0 < fY y → fY y < ∞ →
      (fX x * fY y) / (∫⁻ u, fX u * fY y) = fX x) := by
  refine ⟨fun x y hx0 hxtop => ?_, fun x y hy0 hytop => ?_⟩
  · rw [lintegral_const_mul _ hfY_meas, hfY_int, mul_one, mul_comm,
      ENNReal.mul_div_cancel_right hx0.ne' hxtop.ne]
  · rw [lintegral_mul_const _ hfX_meas, hfX_int, one_mul,
      ENNReal.mul_div_cancel_right hy0.ne' hytop.ne]

/-- PSE Theorem 4.3.
General version for arbitrary Radon-Nikodym representatives: if `X` and `Y` are independent and
have univariate densities on `ℝ`, then `(X, Y)` has a joint density and
`condPDFYGivenX X Y P y x = pdf Y P volume y` for `(P.map X)`-a.e. `x` and `volume`-a.e. `y`
(and symmetrically for `X | Y`). -/
theorem theorem_4_3 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hXY : IndepFun X Y P) [HasPDF X P volume] [HasPDF Y P volume] :
    HasPDF (fun ω => (X ω, Y ω)) P (volume.prod volume) ∧
      (∀ᵐ x ∂P.map X, ∀ᵐ y ∂volume, condPDFYGivenX X Y P y x = pdf Y P volume y) ∧
      (∀ᵐ y ∂P.map Y, ∀ᵐ x ∂volume, condPDFXGivenY X Y P x y = pdf X P volume x) := by
  have hX_aem : AEMeasurable X P := HasPDF.aemeasurable X P volume
  have hY_aem : AEMeasurable Y P := HasPDF.aemeasurable Y P volume
  have hprod_map : P.map (fun ω => (X ω, Y ω)) =
      (volume.prod volume).withDensity (fun z => pdf X P volume z.1 * pdf Y P volume z.2) := by
    rw [hXY.map_prod_eq_prod_map_map hX_aem hY_aem]
    refine Measure.prod_eq fun s t hs ht => ?_
    rw [withDensity_apply _ (hs.prod ht), ← Measure.prod_restrict,
      lintegral_prod_mul (measurable_pdf X P volume).aemeasurable
        (measurable_pdf Y P volume).aemeasurable,
      map_eq_setLIntegral_pdf X P volume hs, map_eq_setLIntegral_pdf Y P volume ht]
  have hXY_pdf : HasPDF (fun ω => (X ω, Y ω)) P (volume.prod volume) :=
    hasPDF_of_map_eq_withDensity (hX_aem.prodMk hY_aem) _
      (((measurable_pdf X P volume).comp measurable_fst).mul
        ((measurable_pdf Y P volume).comp measurable_snd)).aemeasurable hprod_map
  refine ⟨hXY_pdf, ?_, ?_⟩
  · obtain ⟨_, hX_marg⟩ := pdf_X_ae_eq_marginalPDFX (P := P) (X := X) (Y := Y)
    have hjoint_ae : pdf (fun ω => (X ω, Y ω)) P (volume.prod volume) =ᵐ[volume.prod volume]
        fun z => marginalPDFX X Y P z.1 * pdf Y P volume z.2 := by
      have h1 := (pdf.indepFun_iff_pdf_prod_eq_pdf_mul_pdf (μ := volume) (ν := volume)).mp hXY
      have h2 : ∀ᵐ z : ℝ × ℝ ∂(volume.prod volume),
          pdf X P volume z.1 = marginalPDFX X Y P z.1 :=
        Measure.QuasiMeasurePreserving.ae_eq_comp Measure.quasiMeasurePreserving_fst hX_marg
      filter_upwards [h1, h2] with z hz1 hz2
      rw [hz1, hz2]
    have hslice : ∀ᵐ x ∂volume, ∀ᵐ y ∂volume,
        pdf (fun ω => (X ω, Y ω)) P (volume.prod volume) (x, y) =
          marginalPDFX X Y P x * pdf Y P volume y :=
      Measure.ae_ae_of_ae_prod hjoint_ae
    have hslice_mapX : ∀ᵐ x ∂P.map X, ∀ᵐ y ∂volume,
        pdf (fun ω => (X ω, Y ω)) P (volume.prod volume) (x, y) =
          marginalPDFX X Y P x * pdf Y P volume y :=
      HasPDF.absolutelyContinuous hslice
    have hpos_mapX : ∀ᵐ x ∂P.map X, 0 < marginalPDFX X Y P x := by
      rw [ae_iff, map_X_eq_withDensity_marginalPDFX (Y := Y)]
      have hm : MeasurableSet {x : ℝ | ¬0 < marginalPDFX X Y P x} :=
        (measurableSet_lt measurable_const (measurable_marginalPDFX X Y P)).compl
      rw [withDensity_apply _ hm]
      refine (setLIntegral_eq_zero_iff hm (measurable_marginalPDFX X Y P)).mpr ?_
      exact Eventually.of_forall fun x hx => nonpos_iff_eq_zero.mp (not_lt.mp hx)
    have htop_vol : ∀ᵐ x ∂volume, marginalPDFX X Y P x < ∞ := by
      refine ae_lt_top (measurable_marginalPDFX X Y P) ?_
      have h := (result_4_5_properties_joint_densities P (X := X) (Y := Y)).2
      rw [lintegral_prod _ (measurable_pdf _ P _).aemeasurable] at h
      dsimp only [marginalPDFX]
      rw [h]
      exact ENNReal.one_ne_top
    filter_upwards [hslice_mapX, hpos_mapX, HasPDF.absolutelyContinuous htop_vol]
      with x hy hx0 hxtop
    filter_upwards [hy] with y hy_eq
    rw [condPDFYGivenX, hy_eq, mul_comm, ENNReal.mul_div_cancel_right hx0.ne' hxtop.ne]
  · obtain ⟨_, hY_marg⟩ := pdf_Y_ae_eq_marginalPDFY (P := P) (X := X) (Y := Y)
    have hjoint_ae : pdf (fun ω => (X ω, Y ω)) P (volume.prod volume) =ᵐ[volume.prod volume]
        fun z => pdf X P volume z.1 * marginalPDFY X Y P z.2 := by
      have h1 := (pdf.indepFun_iff_pdf_prod_eq_pdf_mul_pdf (μ := volume) (ν := volume)).mp hXY
      have h2 : ∀ᵐ z : ℝ × ℝ ∂(volume.prod volume),
          pdf Y P volume z.2 = marginalPDFY X Y P z.2 :=
        Measure.QuasiMeasurePreserving.ae_eq_comp Measure.quasiMeasurePreserving_snd hY_marg
      filter_upwards [h1, h2] with z hz1 hz2
      rw [hz1, hz2]
    have hswap : ∀ᵐ z : ℝ × ℝ ∂(volume.prod volume),
        pdf (fun ω => (X ω, Y ω)) P (volume.prod volume) (z.2, z.1) =
          pdf X P volume z.2 * marginalPDFY X Y P z.1 :=
      Measure.QuasiMeasurePreserving.ae_eq_comp Measure.measurePreserving_swap.quasiMeasurePreserving
        hjoint_ae
    have hslice : ∀ᵐ y ∂volume, ∀ᵐ x ∂volume,
        pdf (fun ω => (X ω, Y ω)) P (volume.prod volume) (x, y) =
          pdf X P volume x * marginalPDFY X Y P y :=
      Measure.ae_ae_of_ae_prod hswap
    have hpos_mapY : ∀ᵐ y ∂P.map Y, 0 < marginalPDFY X Y P y := by
      rw [ae_iff, map_Y_eq_withDensity_marginalPDFY (X := X)]
      have hm : MeasurableSet {y : ℝ | ¬0 < marginalPDFY X Y P y} :=
        (measurableSet_lt measurable_const (measurable_marginalPDFY X Y P)).compl
      rw [withDensity_apply _ hm]
      refine (setLIntegral_eq_zero_iff hm (measurable_marginalPDFY X Y P)).mpr ?_
      exact Eventually.of_forall fun y hy => nonpos_iff_eq_zero.mp (not_lt.mp hy)
    have htop_vol : ∀ᵐ y ∂volume, marginalPDFY X Y P y < ∞ := by
      refine ae_lt_top (measurable_marginalPDFY X Y P) ?_
      have h := (result_4_5_properties_joint_densities P (X := X) (Y := Y)).2
      rw [lintegral_prod_symm _ (measurable_pdf _ P _).aemeasurable] at h
      dsimp only [marginalPDFY]
      rw [h]
      exact ENNReal.one_ne_top
    filter_upwards [HasPDF.absolutelyContinuous hslice, hpos_mapY,
      HasPDF.absolutelyContinuous htop_vol] with y hx hy0 hytop
    filter_upwards [hx] with x hx_eq
    rw [condPDFXGivenY, hx_eq, ENNReal.mul_div_cancel_right hy0.ne' hytop.ne]

/-- PSE Theorem 4.4.
Bayes' theorem for densities (Part 1, algebraic identity): whenever `0 < f_X(x) < ∞` and
`0 < f_Y(y) < ∞`, `f_{Y | X}(y | x) = f_{X | Y}(x | y) * f_Y(y) / f_X(x)`. -/
theorem theorem_4_4_part1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X Y : Ω → ℝ)
    {x y : ℝ} (_hx0 : 0 < marginalPDFX X Y P x) (_hxtop : marginalPDFX X Y P x < ∞)
    (hy0 : 0 < marginalPDFY X Y P y) (hytop : marginalPDFY X Y P y < ∞) :
    condPDFYGivenX X Y P y x =
      condPDFXGivenY X Y P x y * marginalPDFY X Y P y / marginalPDFX X Y P x := by
  rw [condPDFYGivenX, condPDFXGivenY, ENNReal.div_mul_cancel hy0.ne' hytop.ne]

/-- PSE Theorem 4.4.
Bayes' theorem for densities (Part 2, integral denominator): when `(X, Y)` has a joint Lebesgue
density under a finite measure `P`, for Lebesgue-almost every `x : ℝ`,
`marginalPDFX X Y P x = ∫⁻ y, condPDFXGivenY X Y P x y * marginalPDFY X Y P y`. -/
theorem theorem_4_4_part2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {X Y : Ω → ℝ} [HasPDF (fun ω => (X ω, Y ω)) P (volume.prod volume)] :
    ∀ᵐ x ∂volume,
      marginalPDFX X Y P x =
        ∫⁻ y, condPDFXGivenY X Y P x y * marginalPDFY X Y P y := by
  let f := pdf (fun ω => (X ω, Y ω)) P (volume.prod volume)
  let N₀ : Set ℝ := {y : ℝ | marginalPDFY X Y P y = 0}
  have hN₀_meas : MeasurableSet N₀ :=
    measurableSet_eq_fun (measurable_marginalPDFY X Y P) measurable_const
  have hf_meas : Measurable f := measurable_pdf _ P _
  have h_swap : ∫⁻ x, ∫⁻ y in N₀, f (x, y) = ∫⁻ y in N₀, ∫⁻ x, f (x, y) := by
    rw [lintegral_lintegral_swap]
    exact hf_meas.aemeasurable
  have h_zero_int : ∫⁻ x, ∫⁻ y in N₀, f (x, y) = 0 := by
    rw [h_swap]
    refine (setLIntegral_eq_zero_iff hN₀_meas (measurable_marginalPDFY X Y P)).mpr ?_
    exact Eventually.of_forall fun y hy => hy
  have hx_ae_zero : ∀ᵐ x ∂volume, ∫⁻ y in N₀, f (x, y) = 0 :=
    (lintegral_eq_zero_iff (hf_meas.lintegral_prod_right')).mp h_zero_int
  have hy_lt_top : ∀ᵐ y ∂volume, marginalPDFY X Y P y < ∞ := by
    refine ae_lt_top (measurable_marginalPDFY X Y P) ?_
    have htot : ∫⁻ z, f z ∂(volume.prod volume) = P univ := pdf.lintegral_eq_measure_univ
    rw [lintegral_prod_symm _ hf_meas.aemeasurable] at htot
    dsimp only [marginalPDFY, f] at htot ⊢
    rw [htot]
    exact measure_ne_top P univ
  filter_upwards [hx_ae_zero] with x hx0
  have hy_N₀ : ∀ᵐ y ∂volume, y ∈ N₀ → f (x, y) = 0 := by
    have hfx_meas : Measurable (fun y => f (x, y)) :=
      hf_meas.comp (measurable_const.prodMk measurable_id)
    exact (ae_restrict_iff' hN₀_meas).mp ((lintegral_eq_zero_iff hfx_meas).mp hx0)
  rw [marginalPDFX]
  refine lintegral_congr_ae ?_
  filter_upwards [hy_lt_top, hy_N₀] with y hytop hy0
  by_cases h0 : marginalPDFY X Y P y = 0
  · have hfx0 : f (x, y) = 0 := hy0 h0
    simp [condPDFXGivenY, f, h0, hfx0]
  · exact (ENNReal.div_mul_cancel h0 hytop.ne).symm

/-- PSE Theorem 4.4.
Bayes' theorem for densities combining the pointwise algebraic identity and the almost-everywhere
integral-denominator identity. -/
theorem theorem_4_4 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} [HasPDF (fun ω => (X ω, Y ω)) P (volume.prod volume)] :
    (∀ x y : ℝ, 0 < marginalPDFX X Y P x → marginalPDFX X Y P x < ∞ →
      0 < marginalPDFY X Y P y → marginalPDFY X Y P y < ∞ →
      condPDFYGivenX X Y P y x =
        condPDFXGivenY X Y P x y * marginalPDFY X Y P y / marginalPDFX X Y P x) ∧
    (∀ᵐ x ∂volume, ∀ y : ℝ, 0 < marginalPDFY X Y P y → marginalPDFY X Y P y < ∞ →
      condPDFYGivenX X Y P y x =
        (condPDFXGivenY X Y P x y * marginalPDFY X Y P y) /
          (∫⁻ y', condPDFXGivenY X Y P x y' * marginalPDFY X Y P y')) := by
  refine ⟨fun x y hx0 hxtop hy0 hytop => theorem_4_4_part1 P X Y hx0 hxtop hy0 hytop, ?_⟩
  filter_upwards [theorem_4_4_part2 P (X := X) (Y := Y)] with x hx y hy0 hytop
  rw [← hx, condPDFYGivenX, condPDFXGivenY, ENNReal.div_mul_cancel hy0.ne' hytop.ne]

/-- PSE Result (4.14 conditional mean from the joint density).
Regular conditional distribution bridge: when `(X, Y)` has a joint Lebesgue density and `X, Y`
are measurable, for `(P.map X)`-almost every `x`, `condDistrib Y X P x` has Lebesgue density
`y ↦ condPDFYGivenX X Y P y x`. -/
theorem condDistrib_ae_eq_withDensity_condPDFYGivenX {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y)
    [HasPDF (fun ω => (X ω, Y ω)) P (volume.prod volume)] :
    ∀ᵐ x ∂P.map X,
      condDistrib Y X P x = volume.withDensity (fun y => condPDFYGivenX X Y P y x) := by
  let S : Set ℝ := {x : ℝ | 0 < marginalPDFX X Y P x ∧ marginalPDFX X Y P x < ∞}
  have hS_meas : MeasurableSet S :=
    (measurableSet_lt measurable_const (measurable_marginalPDFX X Y P)).inter
      (measurableSet_lt (measurable_marginalPDFX X Y P) measurable_const)
  let g : ℝ → ℝ → ℝ≥0∞ := fun x y =>
    if x ∈ S then condPDFYGivenX X Y P y x else (Icc (0 : ℝ) 1).indicator 1 y
  have hg_meas : Measurable (Function.uncurry g) := by
    have hcond_meas : Measurable (fun p : ℝ × ℝ => condPDFYGivenX X Y P p.2 p.1) :=
      ((measurable_pdf (fun ω => (X ω, Y ω)) P (volume.prod volume)).comp
        (measurable_fst.prodMk measurable_snd)).div
        ((measurable_marginalPDFX X Y P).comp measurable_fst)
    have href_meas : Measurable (fun p : ℝ × ℝ => (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) p.2) :=
      (measurable_const.indicator measurableSet_Icc).comp measurable_snd
    exact Measurable.ite (measurable_fst hS_meas) hcond_meas href_meas
  let κ : Kernel ℝ ℝ := Kernel.withDensity (Kernel.const ℝ volume) g
  have hκ_apply : ∀ x : ℝ, κ x = volume.withDensity (g x) := fun x => by
    rw [Kernel.withDensity_apply _ hg_meas, Kernel.const_apply]
  have hκ_prob : ∀ x : ℝ, κ x univ = 1 := by
    intro x
    rw [hκ_apply x, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    by_cases hxS : x ∈ S
    · have hg_eq : g x = fun y => condPDFYGivenX X Y P y x :=
        funext fun _ => ite_eq_left_iff.mpr fun h => (h hxS).elim
      rw [hg_eq]
      exact lintegral_condPDFYGivenX_eq_one X Y P hxS.1 hxS.2
    · have hg_eq : g x = (Icc (0 : ℝ) 1).indicator 1 :=
        funext fun _ => ite_eq_right_iff.mpr fun h => (hxS h).elim
      rw [hg_eq, lintegral_indicator measurableSet_Icc]
      simp only [Pi.one_apply, setLIntegral_one, Real.volume_Icc]
      norm_num
  have : IsMarkovKernel κ := ⟨fun x => ⟨hκ_prob x⟩⟩
  have htop_vol : ∀ᵐ x ∂volume, marginalPDFX X Y P x < ∞ := by
    refine ae_lt_top (measurable_marginalPDFX X Y P) ?_
    have h := (result_4_5_properties_joint_densities P (X := X) (Y := Y)).2
    rw [lintegral_prod _ (measurable_pdf _ P _).aemeasurable] at h
    dsimp only [marginalPDFX]
    rw [h]
    exact ENNReal.one_ne_top
  have hS_ae_mapX : ∀ᵐ x ∂P.map X, x ∈ S := by
    have hpos : ∀ᵐ x ∂P.map X, 0 < marginalPDFX X Y P x := by
      rw [ae_iff, map_X_eq_withDensity_marginalPDFX (Y := Y)]
      have hm : MeasurableSet {x : ℝ | ¬0 < marginalPDFX X Y P x} :=
        (measurableSet_lt measurable_const (measurable_marginalPDFX X Y P)).compl
      rw [withDensity_apply _ hm]
      refine (setLIntegral_eq_zero_iff hm (measurable_marginalPDFX X Y P)).mpr ?_
      exact Eventually.of_forall fun x hx => nonpos_iff_eq_zero.mp (not_lt.mp hx)
    obtain ⟨hX_pdf, _⟩ := pdf_X_ae_eq_marginalPDFX (P := P) (X := X) (Y := Y)
    filter_upwards [hpos, hX_pdf.absolutelyContinuous htop_vol] with x hx0 hxtop
    exact ⟨hx0, hxtop⟩
  have hcomp : P.map (fun ω => (X ω, Y ω)) = P.map X ⊗ₘ κ := by
    ext s hs
    rw [Measure.compProd_apply hs,
      map_eq_setLIntegral_pdf (fun ω => (X ω, Y ω)) P (volume.prod volume) hs,
      ← lintegral_indicator hs,
      lintegral_prod _ ((measurable_pdf _ P _).indicator hs).aemeasurable,
      map_X_eq_withDensity_marginalPDFX (Y := Y),
      lintegral_withDensity_eq_lintegral_mul _ (measurable_marginalPDFX X Y P)
        (Kernel.measurable_kernel_prodMk_left hs)]
    refine lintegral_congr_ae ?_
    filter_upwards [htop_vol] with x hxtop
    have hs_x : MeasurableSet (Prod.mk x ⁻¹' s) := measurable_prodMk_left hs
    have hind_x : ∫⁻ y, s.indicator (pdf (fun ω => (X ω, Y ω)) P (volume.prod volume)) (x, y) =
        ∫⁻ y in Prod.mk x ⁻¹' s, pdf (fun ω => (X ω, Y ω)) P (volume.prod volume) (x, y) := by
      rw [← lintegral_indicator hs_x]
      rfl
    rw [hind_x, Pi.mul_apply, hκ_apply x, withDensity_apply _ hs_x]
    by_cases hx0 : 0 < marginalPDFX X Y P x
    · have hxS : x ∈ S := ⟨hx0, hxtop⟩
      have hg_eq : g x = fun y => condPDFYGivenX X Y P y x :=
        funext fun _ => ite_eq_left_iff.mpr fun h => (h hxS).elim
      rw [hg_eq]
      have hslice_m : Measurable (fun y => condPDFYGivenX X Y P y x) :=
        ((measurable_pdf _ P _).comp (measurable_const.prodMk measurable_id)).div_const _
      rw [← lintegral_const_mul _ hslice_m]
      refine setLIntegral_congr_fun hs_x fun y _ => ?_
      rw [condPDFYGivenX, mul_comm, ENNReal.div_mul_cancel hx0.ne' hxtop.ne]
    · have hx_eq0 : marginalPDFX X Y P x = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hx0)
      have hle : ∫⁻ y in Prod.mk x ⁻¹' s,
          pdf (fun ω => (X ω, Y ω)) P (volume.prod volume) (x, y) ≤
          marginalPDFX X Y P x := setLIntegral_le_lintegral _ _
      rw [hx_eq0, zero_mul] at *
      exact nonpos_iff_eq_zero.mp hle
  have hcd := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hX hY hcomp
  filter_upwards [hcd, hS_ae_mapX] with x hx_eq hxS
  rw [hx_eq, hκ_apply x]
  refine withDensity_congr_ae (Eventually.of_forall fun _ => ?_)
  exact ite_eq_left_iff.mpr fun h => (h hxS).elim

/-- PSE Result (4.14 conditional mean from the joint density).
Pointwise ratio formula (with the printed argument-order slip corrected to `f(x, y)`):
whenever `0 < marginalPDFX X Y P x < ∞` and `y ↦ y * (pdf (X, Y) (x, y)).toReal` is integrable,
`∫ y, y * (condPDFYGivenX X Y P y x).toReal = (∫ y, y * (pdf (X, Y) (x, y)).toReal) / (∫ y, (pdf (X, Y) (x, y)).toReal)`. -/
theorem result_4_14_conditional_mean_joint_density {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {X Y : Ω → ℝ} {x : ℝ}
    (_hx0 : 0 < marginalPDFX X Y P x) (hxtop : marginalPDFX X Y P x < ∞)
    (_hint : Integrable
      (fun y => y * (pdf (fun ω => (X ω, Y ω)) P (volume.prod volume) (x, y)).toReal) volume) :
    (∫ y, y * (condPDFYGivenX X Y P y x).toReal) =
      (∫ y, y * (pdf (fun ω => (X ω, Y ω)) P (volume.prod volume) (x, y)).toReal) /
        (∫ y, (pdf (fun ω => (X ω, Y ω)) P (volume.prod volume) (x, y)).toReal) := by
  have hslice_meas :
      Measurable (fun y => pdf (fun ω => (X ω, Y ω)) P (volume.prod volume) (x, y)) :=
    (measurable_pdf (fun ω => (X ω, Y ω)) P (volume.prod volume)).comp
      (measurable_const.prodMk measurable_id)
  have hslice_lt_top :
      ∀ᵐ y ∂volume, pdf (fun ω => (X ω, Y ω)) P (volume.prod volume) (x, y) < ∞ :=
    ae_lt_top hslice_meas hxtop.ne
  have hdenom :
      ∫ y, (pdf (fun ω => (X ω, Y ω)) P (volume.prod volume) (x, y)).toReal =
        (marginalPDFX X Y P x).toReal :=
    integral_toReal hslice_meas.aemeasurable hslice_lt_top
  rw [hdenom]
  calc (∫ y, y * (condPDFYGivenX X Y P y x).toReal)
    _ = ∫ y, (y * (pdf (fun ω => (X ω, Y ω)) P (volume.prod volume) (x, y)).toReal) /
          (marginalPDFX X Y P x).toReal := by
      congr 1 with y
      rw [condPDFYGivenX, ENNReal.toReal_div, mul_div_assoc]
    _ = (∫ y, y * (pdf (fun ω => (X ω, Y ω)) P (volume.prod volume) (x, y)).toReal) /
          (marginalPDFX X Y P x).toReal := integral_div _ _

/-- PSE Result (4.14 conditional mean from the joint density).
Measure-theoretic link to `MeasureTheory.condExp`: when `(X, Y)` has a joint Lebesgue density and
`Y` is integrable, `P[Y | σ(X)]` agrees `P`-almost everywhere with the conditional density integral
`(∫ y, y * f(X ω, y) dy) / (∫ y, f(X ω, y) dy)`. -/
theorem result_4_14_condExp_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hY_int : Integrable Y P)
    [HasPDF (fun ω => (X ω, Y ω)) P (volume.prod volume)] :
    P[Y | MeasurableSpace.comap X inferInstance] =ᵐ[P]
      fun ω =>
        (∫ y, y * (pdf (fun ω' => (X ω', Y ω')) P (volume.prod volume) (X ω, y)).toReal) /
          (∫ y, (pdf (fun ω' => (X ω', Y ω')) P (volume.prod volume) (X ω, y)).toReal) := by
  have hce := condExp_ae_eq_integral_condDistrib' hX hY_int
  have hcd_map := condDistrib_ae_eq_withDensity_condPDFYGivenX P hX hY
  have hpos_map : ∀ᵐ x ∂P.map X, 0 < marginalPDFX X Y P x ∧ marginalPDFX X Y P x < ∞ := by
    have hpos : ∀ᵐ x ∂P.map X, 0 < marginalPDFX X Y P x := by
      rw [ae_iff, map_X_eq_withDensity_marginalPDFX (Y := Y)]
      have hm : MeasurableSet {x : ℝ | ¬0 < marginalPDFX X Y P x} :=
        (measurableSet_lt measurable_const (measurable_marginalPDFX X Y P)).compl
      rw [withDensity_apply _ hm]
      refine (setLIntegral_eq_zero_iff hm (measurable_marginalPDFX X Y P)).mpr ?_
      exact Eventually.of_forall fun x hx => nonpos_iff_eq_zero.mp (not_lt.mp hx)
    have htop_vol : ∀ᵐ x ∂volume, marginalPDFX X Y P x < ∞ := by
      refine ae_lt_top (measurable_marginalPDFX X Y P) ?_
      have h := (result_4_5_properties_joint_densities P (X := X) (Y := Y)).2
      rw [lintegral_prod _ (measurable_pdf _ P _).aemeasurable] at h
      dsimp only [marginalPDFX]
      rw [h]
      exact ENNReal.one_ne_top
    obtain ⟨hX_pdf, _⟩ := pdf_X_ae_eq_marginalPDFX (P := P) (X := X) (Y := Y)
    filter_upwards [hpos, hX_pdf.absolutelyContinuous htop_vol] with x hx0 hxtop
    exact ⟨hx0, hxtop⟩
  have hall_map : ∀ᵐ x ∂P.map X,
      (∫ y, y ∂condDistrib Y X P x) =
        (∫ y, y * (pdf (fun ω' => (X ω', Y ω')) P (volume.prod volume) (x, y)).toReal) /
          (∫ y, (pdf (fun ω' => (X ω', Y ω')) P (volume.prod volume) (x, y)).toReal) := by
    filter_upwards [hcd_map, hpos_map] with x hx_cd hx_pos
    rw [hx_cd]
    have hc_meas : Measurable (fun y => condPDFYGivenX X Y P y x) :=
      ((measurable_pdf _ P _).comp (measurable_const.prodMk measurable_id)).div_const _
    have hc_lt_top : ∀ᵐ y ∂volume, condPDFYGivenX X Y P y x < ∞ := by
      refine ae_lt_top hc_meas ?_
      rw [lintegral_condPDFYGivenX_eq_one X Y P hx_pos.1 hx_pos.2]
      exact ENNReal.one_ne_top
    rw [integral_withDensity_eq_integral_toReal_smul hc_meas hc_lt_top]
    have hslice_meas :
        Measurable (fun y => pdf (fun ω' => (X ω', Y ω')) P (volume.prod volume) (x, y)) :=
      (measurable_pdf (fun ω' => (X ω', Y ω')) P (volume.prod volume)).comp
        (measurable_const.prodMk measurable_id)
    have hslice_lt_top :
        ∀ᵐ y ∂volume, pdf (fun ω' => (X ω', Y ω')) P (volume.prod volume) (x, y) < ∞ :=
      ae_lt_top hslice_meas hx_pos.2.ne
    rw [integral_toReal hslice_meas.aemeasurable hslice_lt_top]
    calc (∫ y, (condPDFYGivenX X Y P y x).toReal • y)
      _ = ∫ y, (y * (pdf (fun ω' => (X ω', Y ω')) P (volume.prod volume) (x, y)).toReal) /
            (marginalPDFX X Y P x).toReal := by
        congr 1 with y
        rw [smul_eq_mul, mul_comm, condPDFYGivenX, ENNReal.toReal_div, mul_div_assoc]
      _ = (∫ y, y * (pdf (fun ω' => (X ω', Y ω')) P (volume.prod volume) (x, y)).toReal) /
            (marginalPDFX X Y P x).toReal := integral_div _ _
  exact hce.trans (ae_of_ae_map hX.aemeasurable hall_map)

end Hansen_PSE.Ch04
