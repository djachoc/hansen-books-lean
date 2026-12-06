import Hansen_PSE.Common.StudentT
import Hansen_PSE.Common.FisherF
import Hansen_PSE.Common.NoncentralChiSq
import Mathlib.Probability.Distributions.Cauchy
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
PSE Chapter 5, Part 3: Quadratic Forms and Ratios (Section 5.9).

Formalizes PSE Theorems 5.18 (`theorem_5_18`), 5.19 (`theorem_5_19`), 5.20 (`theorem_5_20`),
5.21 (`theorem_5_21`), 5.22 (`theorem_5_22`), 5.23 (`theorem_5_23`), and 5.24 (`theorem_5_24`).
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Real
open Hansen_PSE.Common
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Hansen_PSE.Ch05

/-! ### Section 5.9: Chi-Square, t, F, and Cauchy Distributions -/

/-- PSE Theorem 5.18.
If `Z_1, ..., Z_r` (`0 < r`) are mutually independent `N(0, 1)` random variables on `(Ω, P)`,
then `∑ i, (Z i)^2 ~ χ²_r` (`chiSquared r`). -/
theorem theorem_5_18 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {r : ℕ} (hr : 0 < r) {Z : Fin r → Ω → ℝ}
    (hindep : iIndepFun Z P)
    (hlaw : ∀ i : Fin r, HasLaw (Z i) (gaussianReal 0 1) P) :
    HasLaw (fun ω => ∑ i : Fin r, (Z i ω) ^ 2) (Hansen_PSE.Common.chiSquared r) P := by
  let Z' : Fin r → Ω → ℝ := fun i => (hlaw i).aemeasurable.mk (Z i)
  have hZ'_meas : ∀ i, Measurable (Z' i) := fun i => (hlaw i).aemeasurable.measurable_mk
  have hZ'_ae : ∀ i, Z i =ᵐ[P] Z' i := fun i => (hlaw i).aemeasurable.ae_eq_mk
  have hZ'_indep : iIndepFun Z' P := hindep.congr hZ'_ae
  have hZ'_map : ∀ i, P.map (Z' i) = gaussianReal 0 1 := fun i => by
    rw [← Measure.map_congr (hZ'_ae i), (hlaw i).map_eq]
  have hsum_ae : (fun ω => ∑ i : Fin r, (Z i ω) ^ 2) =ᵐ[P]
      fun ω => ∑ i : Fin r, (Z' i ω) ^ 2 := by
    have hall : ∀ᵐ ω ∂P, ∀ i : Fin r, Z i ω = Z' i ω := ae_all_iff.mpr hZ'_ae
    filter_upwards [hall] with ω hω
    exact Finset.sum_congr rfl fun i _ => by rw [hω i]
  have hsum'_meas : Measurable (fun ω => ∑ i : Fin r, (Z' i ω) ^ 2) :=
    Finset.measurable_sum _ fun i _ => (hZ'_meas i).pow_const 2
  refine ⟨hsum'_meas.aemeasurable.congr hsum_ae.symm, ?_⟩
  rw [Measure.map_congr hsum_ae]
  exact StatLean.MultipleTesting.map_sum_sq_eq_chiSquared hr P Z' hZ'_meas hZ'_map hZ'_indep

/-- PSE Theorem 5.18.
Multivariate standard normal vector form: if `0 < r` and `Z ~ N(0, I_r)`
(`multivariateGaussian 0 1`), then `‖Z‖^2 ~ χ²_r`. -/
theorem theorem_5_18_multivariate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r : ℕ} (hr : 0 < r) {Z : Ω → EuclideanSpace ℝ (Fin r)}
    (hZ : HasLaw Z (multivariateGaussian 0 1) P) :
    HasLaw (fun ω => ‖Z ω‖ ^ 2) (Hansen_PSE.Common.chiSquared r) P := by
  have hmap : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin r)) 1).map (fun z => ‖z‖ ^ 2) =
      Hansen_PSE.Common.chiSquared r := by
    have h0 := StatLean.HypothesisTesting.map_normSq_multivariateGaussian_of_norm_eq r 0
      (v := 0) (by simp)
    rwa [StatLean.HypothesisTesting.noncentralChiSquared_zero hr] at h0
  exact HasLaw.comp ⟨(continuous_norm.pow 2).measurable.aemeasurable, hmap⟩ hZ

/-- PSE Theorem 5.19.
If `0 < r` and `A : Matrix (Fin r) (Fin r) ℝ` is positive definite, then for `X ~ N(0, A)`
the quadratic form `X' A⁻¹ X = ⟪X, A⁻¹ X⟫` has law `χ²_r` (`chiSquared r`). -/
theorem theorem_5_19 {r : ℕ} (hr : 0 < r) {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.PosDef) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin r)) A).map
        (fun z => ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ z⟫) =
      Hansen_PSE.Common.chiSquared r :=
  StatLean.HypothesisTesting.multivariateGaussian_map_inner_inv_eq_chiSquared hr hA

/-- PSE Theorem 5.19.
Random-vector `HasLaw` form of Theorem 5.19: `HasLaw X (multivariateGaussian 0 A) P` with `0 < r`
and `A.PosDef` implies `HasLaw (fun ω => ⟪X ω, A⁻¹ (X ω)⟫) (chiSquared r) P`. -/
theorem theorem_5_19_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r : ℕ} (hr : 0 < r) {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.PosDef)
    {X : Ω → EuclideanSpace ℝ (Fin r)}
    (hX : HasLaw X (multivariateGaussian 0 A) P) :
    HasLaw (fun ω => ⟪X ω, Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ (X ω)⟫)
      (Hansen_PSE.Common.chiSquared r) P := by
  change HasLaw ((fun z => ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ z⟫) ∘ X)
    (Hansen_PSE.Common.chiSquared r) P
  exact HasLaw.comp ⟨by fun_prop, theorem_5_19 hr hA⟩ hX

/-- PSE Theorem 5.20.
If `0 < r`, `Z ~ N(0, 1)` and `Q ~ χ²_r` (`chiSqReal r`) are independent under `P`, then
`Z / √(Q / r) ~ studentT r`. -/
theorem theorem_5_20 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z Q : Ω → ℝ} {r : ℝ} (hr : 0 < r)
    (hZQ : IndepFun Z Q P)
    (hZ : HasLaw Z (gaussianReal 0 1) P)
    (hQ : HasLaw Q (chiSqReal r) P) :
    HasLaw (fun ω => Z ω / Real.sqrt (Q ω / r)) (studentT r) P :=
  hasLaw_studentT_of_stdNormal_chiSq hr hZQ hZ hQ

/-- PSE Theorem 5.20.
Integer degrees-of-freedom specialization of Theorem 5.20 using `chiSquared r` (`r : ℕ`, `0 < r`). -/
theorem theorem_5_20_nat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z Q : Ω → ℝ} {r : ℕ} (hr : 0 < r)
    (hZQ : IndepFun Z Q P)
    (hZ : HasLaw Z (gaussianReal 0 1) P)
    (hQ : HasLaw Q (Hansen_PSE.Common.chiSquared r) P) :
    HasLaw (fun ω => Z ω / Real.sqrt (Q ω / (r : ℝ))) (studentT (r : ℝ)) P :=
  hasLaw_studentT_of_stdNormal_chiSq (by exact_mod_cast hr) hZQ hZ hQ

/-- PSE Theorem 5.21.
If `0 < m`, `0 < r`, and `Qm ~ χ²_m` (`chiSqReal m`) and `Qr ~ χ²_r` (`chiSqReal r`) are
independent under `P`, then `(Qm / m) / (Qr / r) ~ fisherF m r`. -/
theorem theorem_5_21 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Qm Qr : Ω → ℝ} {m r : ℝ} (hm : 0 < m) (hr : 0 < r)
    (hInd : IndepFun Qm Qr P)
    (hQm : HasLaw Qm (chiSqReal m) P)
    (hQr : HasLaw Qr (chiSqReal r) P) :
    HasLaw (fun ω => (Qm ω / m) / (Qr ω / r)) (fisherF m r) P :=
  hasLaw_fisherF_of_chiSq hm hr hInd hQm hQr

/-- PSE Theorem 5.21.
Integer degrees-of-freedom specialization of Theorem 5.21 using `chiSquared m` and `chiSquared r`. -/
theorem theorem_5_21_nat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Qm Qr : Ω → ℝ} {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (hInd : IndepFun Qm Qr P)
    (hQm : HasLaw Qm (Hansen_PSE.Common.chiSquared m) P)
    (hQr : HasLaw Qr (Hansen_PSE.Common.chiSquared r) P) :
    HasLaw (fun ω => (Qm ω / (m : ℝ)) / (Qr ω / (r : ℝ))) (fisherF (m : ℝ) (r : ℝ)) P :=
  hasLaw_fisherF_of_chiSq (by exact_mod_cast hm) (by exact_mod_cast hr) hInd hQm hQr

/-- PSE Theorem 5.22.
Part (a): for `X ~ N(μ, I_r)`, `‖X‖^2` has law `noncentralChiSquared r (‖μ‖₊ ^ 2)`. -/
theorem theorem_5_22_part_a (r : ℕ) (μ : EuclideanSpace ℝ (Fin r)) :
    (multivariateGaussian μ 1).map (fun z => ‖z‖ ^ 2) =
      StatLean.HypothesisTesting.noncentralChiSquared r (‖μ‖₊ ^ 2) := by
  refine StatLean.HypothesisTesting.map_normSq_multivariateGaussian_of_norm_eq r (‖μ‖₊ ^ 2) ?_
  rw [NNReal.coe_pow, coe_nnnorm, Real.sqrt_sq (norm_nonneg μ)]

/-- PSE Theorem 5.22.
Part (b): for `0 < r` and `l : ℝ≥0`, `noncentralChiSquared r l` equals the `Poisson(l / 2)`
mixture of `chiSquared (r + 2 * i)` (equation (3.4)), with MGF
`(1 - 2 * t) ^ (-r / 2) * exp(l * t / (1 - 2 * t))` on `t < 1 / 2`. -/
theorem theorem_5_22_part_b {r : ℕ} (hr : 0 < r) (l : ℝ≥0) :
    StatLean.HypothesisTesting.noncentralChiSquared r l =
        (poissonMeasure (l / 2)).bind
          (fun i : ℕ => Hansen_PSE.Common.chiSquared (r + 2 * i)) ∧
      ∀ t : ℝ, t < 1 / 2 →
        mgf id (StatLean.HypothesisTesting.noncentralChiSquared r l) t =
          (1 - 2 * t) ^ (-(r : ℝ) / 2) * Real.exp ((l : ℝ) * t / (1 - 2 * t)) :=
  ⟨noncentralChiSquared_eq_poisson_bind_chiSquared hr l,
    fun _ ht => (integrable_and_mgf_noncentralChiSquared hr l ht).2⟩

/-- PSE Theorem 5.22.
Noncentral chi-square representation for `X ~ N(μ, I_r)` (`0 < r`):
(a) `‖X‖^2 ~ noncentralChiSquared r (‖μ‖₊ ^ 2)`,
(b) `noncentralChiSquared r (‖μ‖₊ ^ 2)` equals the `Poisson(‖μ‖^2 / 2)` mixture of
    `chiSquared (r + 2 * i)` with sign-corrected MGF
    `(1 - 2 * t) ^ (-r / 2) * exp(‖μ‖^2 * t / (1 - 2 * t))` for `t < 1 / 2`. -/
theorem theorem_5_22 {r : ℕ} (hr : 0 < r) (μ : EuclideanSpace ℝ (Fin r)) :
    (multivariateGaussian μ 1).map (fun z => ‖z‖ ^ 2) =
        StatLean.HypothesisTesting.noncentralChiSquared r (‖μ‖₊ ^ 2) ∧
      StatLean.HypothesisTesting.noncentralChiSquared r (‖μ‖₊ ^ 2) =
        (poissonMeasure (‖μ‖₊ ^ 2 / 2)).bind
          (fun i : ℕ => Hansen_PSE.Common.chiSquared (r + 2 * i)) ∧
      ∀ t : ℝ, t < 1 / 2 →
        mgf id (StatLean.HypothesisTesting.noncentralChiSquared r (‖μ‖₊ ^ 2)) t =
          (1 - 2 * t) ^ (-(r : ℝ) / 2) * Real.exp (‖μ‖ ^ 2 * t / (1 - 2 * t)) := by
  refine ⟨theorem_5_22_part_a r μ,
    noncentralChiSquared_eq_poisson_bind_chiSquared hr (‖μ‖₊ ^ 2), fun t ht => ?_⟩
  have hmgf := (integrable_and_mgf_noncentralChiSquared hr (‖μ‖₊ ^ 2) ht).2
  simpa [NNReal.coe_pow, coe_nnnorm] using hmgf

/-- PSE Theorem 5.22.
Density form of the conclusion ("(3.4) is the density of `Q`"): for `X ~ N(μ, I_r)` with `0 < r`,
the law of `‖X‖^2` is `volume.withDensity` of the series density `ncChiSqPDFReal r (‖μ‖₊ ^ 2)`. -/
theorem theorem_5_22_density {r : ℕ} (hr : 0 < r) (μ : EuclideanSpace ℝ (Fin r)) :
    (multivariateGaussian μ 1).map (fun z => ‖z‖ ^ 2) =
      volume.withDensity (fun x => ENNReal.ofReal (ncChiSqPDFReal r (‖μ‖₊ ^ 2) x)) := by
  rw [theorem_5_22_part_a r μ, (theorem_5_22_part_b hr (‖μ‖₊ ^ 2)).1,
    ← ncChiSqReal_eq_withDensity (r := (r : ℝ)) (by exact_mod_cast hr)]
  unfold ncChiSqReal chiSquared
  congr 1
  funext i
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]

/-- PSE Theorem 5.23.
If `0 < r`, `A : Matrix (Fin r) (Fin r) ℝ` is positive definite, and
`X ~ N(μ, A)` (`multivariateGaussian μ A`), then `⟪X, A⁻¹ X⟫` has law
`noncentralChiSquared r (⟪μ, A⁻¹ μ⟫).toNNReal`. -/
theorem theorem_5_23 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r : ℕ} (_hr : 0 < r) {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.PosDef)
    (μ : EuclideanSpace ℝ (Fin r)) {X : Ω → EuclideanSpace ℝ (Fin r)}
    (hX : HasLaw X (multivariateGaussian μ A) P) :
    HasLaw (fun ω => ⟪X ω, Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ (X ω)⟫)
      (StatLean.HypothesisTesting.noncentralChiSquared r
        (⟪μ, Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ μ⟫).toNNReal) P := by
  change HasLaw ((fun z => ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ z⟫) ∘ X) _ P
  exact HasLaw.comp
    ⟨by fun_prop,
      StatLean.HypothesisTesting.multivariateGaussian_map_inner_inv_eq_noncentralChiSquared hA μ⟩
    hX

private lemma cauchy_inner_integral (x : ℝ) :
    (∫⁻ z : ℝ,
      ENNReal.ofReal
        (gaussianPDFReal 0 1 z * (|z| * gaussianPDFReal 0 1 (z * x)))) =
      cauchyPDF 0 1 x := by
  set a : ℝ := (1 + x ^ 2) / 2
  have ha : 0 < a := by positivity
  let h : ℝ → ℝ := fun u => (2 * Real.pi)⁻¹ * u * Real.exp (-a * u ^ 2)
  let F : ℝ → ℝ := fun u => -(2 * Real.pi * (1 + x ^ 2))⁻¹ * Real.exp (-a * u ^ 2)
  have hpt : ∀ z : ℝ,
      gaussianPDFReal 0 1 z * (|z| * gaussianPDFReal 0 1 (z * x)) = h |z| := by
    intro z
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, h, a]
    have hsq_pi : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ = (2 * Real.pi)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    have hexp : Real.exp (-z ^ 2 / 2) * Real.exp (-(z * x) ^ 2 / 2) =
        Real.exp (-((1 + x ^ 2) / 2) * |z| ^ 2) := by
      rw [← Real.exp_add, sq_abs]
      congr 1; ring
    calc
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2) *
          (|z| * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z * x) ^ 2 / 2)))
        = ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) * |z| *
            (Real.exp (-z ^ 2 / 2) * Real.exp (-(z * x) ^ 2 / 2)) := by ring
      _ = (2 * Real.pi)⁻¹ * |z| * Real.exp (-((1 + x ^ 2) / 2) * |z| ^ 2) := by
          rw [hsq_pi, hexp]
  have hderiv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt F (h u) u := by
    intro u _
    have hd1 : HasDerivAt (fun v : ℝ => -a * v ^ 2) (-a * (2 * u)) u := by
      simpa using (hasDerivAt_pow 2 u).const_mul (-a)
    have hd2 := hd1.exp.const_mul (-(2 * Real.pi * (1 + x ^ 2))⁻¹)
    refine hd2.congr_deriv ?_
    simp only [h, a]
    have hden : 1 + x ^ 2 ≠ 0 := (by positivity : 0 < 1 + x ^ 2).ne'
    field_simp [Real.pi_ne_zero, hden]
  have hpos : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ h u := by
    intro u hu
    rw [mem_Ioi] at hu
    dsimp only [h]
    positivity
  have htend : Tendsto F atTop (𝓝 0) := by
    have hsq_top : Tendsto (fun u : ℝ => u ^ 2) atTop atTop := by
      simp
    have hlin_bot : Tendsto (fun u : ℝ => -a * u ^ 2) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha) hsq_top
    have hexp0 : Tendsto (fun u : ℝ => Real.exp (-a * u ^ 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hlin_bot
    have hmul := hexp0.const_mul (-(2 * Real.pi * (1 + x ^ 2))⁻¹)
    simpa [F, mul_zero] using hmul
  have hIoi : ∫ u in Ioi (0 : ℝ), h u = (2 * Real.pi * (1 + x ^ 2))⁻¹ := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos htend]
    simp [F]
  have habs_int_val : ∫ z : ℝ, h |z| = cauchyPDFReal 0 1 x := by
    rw [integral_comp_abs, hIoi, cauchyPDFReal_def]
    simp only [NNReal.coe_one, sub_zero, one_pow]
    have hden : 1 + x ^ 2 ≠ 0 := (by positivity : 0 < 1 + x ^ 2).ne'
    have hden' : x ^ 2 + 1 ≠ 0 := (by positivity : 0 < x ^ 2 + 1).ne'
    field_simp [Real.pi_ne_zero, hden, hden']
    ring
  have hint_abs : Integrable (fun z : ℝ => h |z|) volume := by
    refine Integrable.of_integral_ne_zero ?_
    rw [habs_int_val]
    exact (cauchyPDF_pos 0 one_ne_zero x).ne'
  have hnn : ∀ z : ℝ, 0 ≤ h |z| := fun z => by
    dsimp only [h]
    positivity
  simp_rw [hpt]
  rw [← ofReal_integral_eq_lintegral_ofReal hint_abs (ae_of_all _ hnn), habs_int_val, cauchyPDF_def]

/-- PSE Theorem 5.24.
If `Z₁` and `Z₂` are independent standard normal random variables (`N(0, 1)`) under `P`,
then their ratio `Z₁ / Z₂` has the standard Cauchy distribution `cauchyMeasure 0 1`. -/
theorem theorem_5_24 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z₁ Z₂ : Ω → ℝ}
    (hInd : IndepFun Z₁ Z₂ P)
    (hZ₁ : HasLaw Z₁ (gaussianReal 0 1) P)
    (hZ₂ : HasLaw Z₂ (gaussianReal 0 1) P) :
    HasLaw (fun ω => Z₁ ω / Z₂ ω) (cauchyMeasure 0 1) P := by
  have : IsProbabilityMeasure (P.map Z₁) := by rw [hZ₁.map_eq]; infer_instance
  have : IsProbabilityMeasure P := P.isProbabilityMeasure_of_map hZ₁.aemeasurable
  let g : ℝ × ℝ → ℝ := fun p => p.2 / p.1
  have hg : Measurable g := measurable_snd.div measurable_fst
  have hcomp_aem : AEMeasurable (fun ω => Z₁ ω / Z₂ ω) P :=
    hg.comp_aemeasurable (hZ₂.aemeasurable.prodMk hZ₁.aemeasurable)
  refine ⟨hcomp_aem, ?_⟩
  have hprod : P.map (fun ω => (Z₂ ω, Z₁ ω)) = (gaussianReal 0 1).prod (gaussianReal 0 1) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hZ₂.aemeasurable hZ₁.aemeasurable).mp hInd.symm,
      hZ₂.map_eq, hZ₁.map_eq]
  have hmap : P.map (fun ω => Z₁ ω / Z₂ ω) =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).map g := by
    change P.map (g ∘ fun ω => (Z₂ ω, Z₁ ω)) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hg.aemeasurable
      (hZ₂.aemeasurable.prodMk hZ₁.aemeasurable), hprod]
  rw [hmap]
  ext B hB
  rw [Measure.map_apply hg hB, Measure.prod_apply (hg hB),
    cauchyMeasure_of_scale_ne_zero 0 one_ne_zero, withDensity_apply _ hB]
  have h_meas_slice : Measurable (fun z : ℝ => (gaussianReal 0 1) (Prod.mk z ⁻¹' (g ⁻¹' B))) :=
    measurable_measure_prodMk_left (hg hB)
  have hlhs_wd :
      (∫⁻ z, (gaussianReal 0 1) (Prod.mk z ⁻¹' (g ⁻¹' B)) ∂gaussianReal 0 1) =
        ∫⁻ z, (gaussianPDF 0 1 * fun z => (gaussianReal 0 1) (Prod.mk z ⁻¹' (g ⁻¹' B))) z := by
    have hwd := lintegral_withDensity_eq_lintegral_mul volume (measurable_gaussianPDF 0 1) h_meas_slice
    rwa [← gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0)] at hwd
  rw [hlhs_wd]
  have hne0 : ∀ᵐ z : ℝ ∂volume, z ≠ 0 := by
    rw [ae_iff]
    simp
  have hslice_ae :
      (fun z : ℝ => (gaussianPDF 0 1 * fun z => (gaussianReal 0 1) (Prod.mk z ⁻¹' (g ⁻¹' B))) z)
        =ᵐ[volume]
      fun z : ℝ => ∫⁻ x in B,
        ENNReal.ofReal (gaussianPDFReal 0 1 z * (|z| * gaussianPDFReal 0 1 (z * x))) := by
    filter_upwards [hne0] with z hz_ne
    simp only [Pi.mul_apply]
    have hz_inv : z⁻¹ ≠ 0 := inv_ne_zero hz_ne
    have hpre : Prod.mk z ⁻¹' (g ⁻¹' B) = (fun u : ℝ => z⁻¹ * u) ⁻¹' B := by
      ext u
      simp [g, div_eq_inv_mul]
    have hvar_ne : (NNReal.mk (z⁻¹ ^ 2) (sq_nonneg _) * (1 : ℝ≥0)) ≠ 0 := by
      rw [mul_one, ne_eq, ← NNReal.coe_inj]
      simp [hz_ne]
    rw [hpre, ← Measure.map_apply (measurable_const_mul z⁻¹) hB,
      gaussianReal_map_const_mul z⁻¹, mul_zero,
      gaussianReal_apply 0 hvar_ne B, ← lintegral_const_mul _ (measurable_gaussianPDF _ _)]
    refine setLIntegral_congr_fun hB fun x _ => ?_
    rw [gaussianPDF, gaussianPDF, mul_one,
      ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 z)]
    congr 2
    have hinv := gaussianPDFReal_inv_mul (μ := 0) (v := 1) hz_inv x
    simp only [inv_inv, mul_zero, abs_inv, mul_one] at hinv
    rw [hinv, mul_inv_cancel_left₀ (abs_ne_zero.mpr hz_ne)]
  rw [lintegral_congr_ae hslice_ae, lintegral_lintegral_swap]
  · refine setLIntegral_congr_fun hB fun x _ => cauchy_inner_integral x
  · refine Measurable.aemeasurable (Measurable.ennreal_ofReal ?_)
    have hm1 : Measurable fun p : ℝ × ℝ => gaussianPDFReal 0 1 p.1 :=
      (measurable_gaussianPDFReal 0 1).comp measurable_fst
    have hm2 : Measurable fun p : ℝ × ℝ => |p.1| := measurable_fst.abs
    have hm3 : Measurable fun p : ℝ × ℝ => gaussianPDFReal 0 1 (p.1 * p.2) :=
      (measurable_gaussianPDFReal 0 1).comp (measurable_fst.mul measurable_snd)
    exact hm1.mul (hm2.mul hm3)

end Hansen_PSE.Ch05
