import StatLean.NonparametricStatistics.KernelDensity.Defs
import StatLean.NonparametricStatistics.KernelDensity.LawTransfer
import StatLean.NonparametricStatistics.KernelDensity.Variance
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Probability.IdentDistrib
import Mathlib.Topology.MetricSpace.Bounded

/-!
PSE Chapter 17, Part 1: Kernel Basics, Pointwise Bias, and Pointwise Variance (Sections 17.3-17.5).

Formalizes Definitions 17.1-17.2, Condition 17.16, and the first six results and theorems of
Chapter 17 of Hansen (2022):
- `IsSecondOrderKernel`, `IsNormalizedSecondOrderKernel`, `kernelRoughness`, `rectangularKernel`,
- `IsSecondOrderKernel.isKernelOfOrder_one`, `tendsto_abs_pow_mul_cobounded_of_bounded_support`,
- `result_17_3_histogram_at_bin_midpoints`,
- `result_17_3_rescaling_kernels_observations`,
- `result_17_3_kernel_estimator_integrates_one`,
- `result_17_4_expected_kernel_density_estimate`,
- `theorem_17_1` (`theorem_17_1_part1` and `theorem_17_1_part2`),
- `theorem_17_2` (`theorem_17_2_part1` and `theorem_17_2_part2`).
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Real Asymptotics Bornology
open StatLean.NonparametricStatistics
open scoped ENNReal NNReal Topology Nat

namespace Hansen_PSE.Ch17

/-- PSE Result (17.3 kernel estimator integrates to one).
Second-order kernel function (PSE Definition 17.1): measurable, nonnegative, bounded above by
`Kbar`, symmetric (`K (-u) = K u`), integrable with unit integral (`∫ K = 1`), and possessing
finite absolute integer moments `∫ |u|^r * K u < ∞` for all `r : ℕ`. -/
structure IsSecondOrderKernel (K : ℝ → ℝ) (Kbar : ℝ) : Prop where
  measurable : Measurable K
  nonneg : ∀ u, 0 ≤ K u
  le_bound : ∀ u, K u ≤ Kbar
  symm : ∀ u, K (-u) = K u
  integrable : Integrable K
  integral_eq_one : ∫ u, K u = 1
  integrable_abs_pow_mul : ∀ r : ℕ, Integrable (fun u => |u| ^ r * K u)

/-- PSE Theorem 17.1.
Normalized second-order kernel function (PSE Definition 17.1 and Definition 17.2): a second-order
kernel whose second moment equals one (`∫ u^2 * K u = 1`). -/
structure IsNormalizedSecondOrderKernel (K : ℝ → ℝ) (Kbar : ℝ) : Prop extends
    IsSecondOrderKernel K Kbar where
  second_moment_eq_one : ∫ u, u ^ 2 * K u = 1

/-- PSE Theorem 17.2.
Roughness `R_K = ∫ (K u)^2 du` of a kernel function `K` (PSE equation (17.8)). -/
def kernelRoughness (K : ℝ → ℝ) : ℝ :=
  ∫ u, (K u) ^ 2

/-- PSE Result (17.3 histogram at bin midpoints).
Normalized rectangular kernel `K(u) = (2√3)⁻¹ 1{|u| < √3}` from Table 17.1. -/
def rectangularKernel (u : ℝ) : ℝ :=
  if |u| < Real.sqrt 3 then (2 * Real.sqrt 3)⁻¹ else 0

/-- PSE Theorem 17.2.
Nonnegativity of kernel roughness `0 ≤ R_K`. -/
theorem kernelRoughness_nonneg (K : ℝ → ℝ) : 0 ≤ kernelRoughness K :=
  integral_nonneg fun u => sq_nonneg (K u)

/-- PSE Theorem 17.2.
Any second-order kernel has a strictly positive upper bound `0 < Kbar`. -/
theorem IsSecondOrderKernel.Kbar_pos {K : ℝ → ℝ} {Kbar : ℝ} (hK : IsSecondOrderKernel K Kbar) :
    0 < Kbar := by
  by_contra hle
  have hKbar0 : Kbar ≤ 0 := not_lt.mp hle
  have hzero : ∀ u, K u = 0 := fun u => le_antisymm ((hK.le_bound u).trans hKbar0) (hK.nonneg u)
  have hint0 : ∫ u, K u = 0 := by simp [hzero]
  linarith [hK.integral_eq_one]

/-- PSE Theorem 17.2.
Square-integrability of any second-order kernel (`Integrable (fun u => (K u)^2)`). -/
theorem IsSecondOrderKernel.integrable_sq {K : ℝ → ℝ} {Kbar : ℝ} (hK : IsSecondOrderKernel K Kbar) :
    Integrable (fun u => (K u) ^ 2) := by
  have hmeas : AEStronglyMeasurable (fun u => K u) volume := hK.measurable.aestronglyMeasurable
  have hbdd : ∀ᵐ u ∂volume, ‖K u‖ ≤ Kbar :=
    ae_of_all _ fun u => by rw [Real.norm_eq_abs, abs_of_nonneg (hK.nonneg u)]; exact hK.le_bound u
  simpa [sq] using hK.integrable.bdd_mul (c := Kbar) hmeas hbdd

/-- PSE Theorem 17.3.
Strict positivity of kernel roughness `0 < R_K` for any second-order kernel. -/
theorem IsSecondOrderKernel.kernelRoughness_pos {K : ℝ → ℝ} {Kbar : ℝ}
    (hK : IsSecondOrderKernel K Kbar) :
    0 < kernelRoughness K := by
  by_contra hle
  have h0 : ∫ u, (K u) ^ 2 = 0 :=
    le_antisymm (not_lt.mp hle) (integral_nonneg fun u => sq_nonneg (K u))
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun u => sq_nonneg (K u)) hK.integrable_sq).mp h0
  have hK0 : K =ᵐ[volume] 0 := hae.mono fun u hu => sq_eq_zero_iff.mp hu
  have hint0 : ∫ u, K u = 0 := by
    rw [integral_congr_ae hK0]
    simp
  linarith [hK.integral_eq_one]

/-- PSE Theorem 17.1.
Integrability of integer moments `u ↦ u^r * K u` for a second-order kernel. -/
theorem IsSecondOrderKernel.integrable_pow_mul {K : ℝ → ℝ} {Kbar : ℝ}
    (hK : IsSecondOrderKernel K Kbar) (r : ℕ) :
    Integrable (fun u => u ^ r * K u) := by
  refine (hK.integrable_abs_pow_mul r).mono'
    (((measurable_id.pow_const r).mul hK.measurable).aestronglyMeasurable)
    (ae_of_all _ fun u => ?_)
  simp [abs_of_nonneg (hK.nonneg u)]

/-- PSE Result (17.4 expected kernel density estimate).
Vanishing first moment `∫ u * K u du = 0` of a symmetric second-order kernel. -/
theorem IsSecondOrderKernel.integral_id_mul_eq_zero {K : ℝ → ℝ} {Kbar : ℝ}
    (hK : IsSecondOrderKernel K Kbar) :
    ∫ u, u * K u = 0 := by
  have hcomp : ∫ u, ((-1 : ℝ) * u) * K ((-1 : ℝ) * u) =
      |(-1 : ℝ)⁻¹| • ∫ u, u * K u :=
    Measure.integral_comp_mul_left (fun u => u * K u) (-1 : ℝ)
  have hsym : (fun u => ((-1 : ℝ) * u) * K ((-1 : ℝ) * u)) = fun u => -(u * K u) := by
    ext u
    have hneg : (-1 : ℝ) * u = -u := by ring
    rw [hneg, hK.symm u]
    ring
  rw [hsym, integral_neg] at hcomp
  norm_num at hcomp
  linarith

/-- PSE Theorem 17.1.
Every second-order kernel (`IsSecondOrderKernel K Kbar`) is a StatLean kernel of order `1`
(`IsKernelOfOrder K 1`). -/
theorem IsSecondOrderKernel.isKernelOfOrder_one {K : ℝ → ℝ} {Kbar : ℝ}
    (hK : IsSecondOrderKernel K Kbar) :
    IsKernelOfOrder K 1 where
  integrable_pow j _hj := hK.integrable_pow_mul j
  integral_eq_one := hK.integral_eq_one
  moment_eq_zero j hj1 hjl := by
    have hj : j = 1 := le_antisymm hjl hj1
    subst hj
    simpa using hK.integral_id_mul_eq_zero

/-- PSE Theorem 17.1.
Under bounded kernel support (`Condition 17.16`: `∃ a, ∀ u, a < |u| → K u = 0`), `|u|^k * K u`
tends to `0` along `cobounded ℝ` for every `k : ℕ`. -/
theorem tendsto_abs_pow_mul_cobounded_of_bounded_support {K : ℝ → ℝ}
    (hbdd : ∃ a : ℝ, ∀ u, a < |u| → K u = 0) (k : ℕ) :
    Tendsto (fun u => |u| ^ k * K u) (cobounded ℝ) (𝓝 0) := by
  obtain ⟨a, ha⟩ := hbdd
  refine tendsto_const_nhds.congr' ?_
  have hcb : (Metric.closedBall (0 : ℝ) (max a 1))ᶜ ∈ cobounded ℝ :=
    (Metric.hasBasis_cobounded_compl_closedBall (0 : ℝ)).mem_iff.mpr
      ⟨max a 1, trivial, Subset.rfl⟩
  filter_upwards [hcb] with u hu
  have hnot : ¬ |u| ≤ max a 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hu
  have hau : a < |u| := lt_of_le_of_lt (le_max_left a 1) (not_le.mp hnot)
  simp [ha u hau]

/-! ### Section 17.3: Histogram Midpoints, Rescaling, and Unit Integral -/

/-- PSE Result (17.3 histogram at bin midpoints).
For the normalized rectangular kernel `K(u) = (2√3)⁻¹ 1{|u| < √3}`, bin width `w > 0`, and
matching bandwidth `h = w / (2√3)`, `kdeData xdat K h xj` equals the open-bin midpoint histogram
height `#{i : |xdat i - xj| < w / 2} / (n * w)`, and coincides with the half-open bin histogram
height `#{i : xj - w / 2 ≤ xdat i < xj + w / 2} / (n * w)` whenever no observation lies on the left
endpoint `xj - w / 2`. -/
theorem result_17_3_histogram_at_bin_midpoints {n : ℕ} (hn : 0 < n) (xdat : Fin n → ℝ)
    {w : ℝ} (hw : 0 < w) (xj : ℝ) :
    kdeData xdat rectangularKernel (w / (2 * Real.sqrt 3)) xj =
      ((Finset.univ.filter (fun i : Fin n => |xdat i - xj| < w / 2)).card : ℝ) /
        ((n : ℝ) * w) ∧
    ((∀ i : Fin n, xdat i ≠ xj - w / 2) →
      kdeData xdat rectangularKernel (w / (2 * Real.sqrt 3)) xj =
        ((Finset.univ.filter (fun i : Fin n =>
            xj - w / 2 ≤ xdat i ∧ xdat i < xj + w / 2)).card : ℝ) / ((n : ℝ) * w)) := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hh : 0 < w / (2 * Real.sqrt 3) := div_pos hw (by positivity)
  have h1 : kdeData xdat rectangularKernel (w / (2 * Real.sqrt 3)) xj =
      ((Finset.univ.filter (fun i : Fin n => |xdat i - xj| < w / 2)).card : ℝ) /
        ((n : ℝ) * w) := by
    unfold kdeData rectangularKernel
    have hcond : ∀ i : Fin n,
        (|(xdat i - xj) / (w / (2 * Real.sqrt 3))| < Real.sqrt 3) ↔
          |xdat i - xj| < w / 2 := by
      intro i
      rw [abs_div, abs_of_pos hh, div_lt_iff₀ hh]
      have heq : Real.sqrt 3 * (w / (2 * Real.sqrt 3)) = w / 2 := by
        field_simp [hs3.ne']
      rw [heq]
    simp_rw [hcond]
    have hsum : (∑ i : Fin n, if |xdat i - xj| < w / 2 then (2 * Real.sqrt 3)⁻¹ else 0) =
        (2 * Real.sqrt 3)⁻¹ *
          ((Finset.univ.filter (fun i : Fin n => |xdat i - xj| < w / 2)).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hsum]
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp [hn', hw.ne', hs3.ne']
  refine ⟨h1, fun hno => ?_⟩
  rw [h1]
  have hfin : Finset.univ.filter (fun i : Fin n => |xdat i - xj| < w / 2) =
      Finset.univ.filter (fun i : Fin n => xj - w / 2 ≤ xdat i ∧ xdat i < xj + w / 2) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, abs_lt]
    constructor
    · rintro ⟨hl, hr⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hl, hr⟩
      have hstrict : xj - w / 2 < xdat i := lt_of_le_of_ne hl (hno i).symm
      exact ⟨by linarith, by linarith⟩
  rw [hfin]

/-- PSE Result (17.3 rescaling kernels and observations).
Invariance of the kernel density estimator to (a) joint kernel-bandwidth rescaling by `b > 0`,
(b) observation-bandwidth rescaling by `c > 0`, together with (c) the density transformation law
`c * X ~ densityMeasure (fun y => f (y / c) / c)`. -/
theorem result_17_3_rescaling_kernels_observations {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (xdat : Fin n → ℝ) (K : ℝ → ℝ) (h x y : ℝ)
    {b : ℝ} (hb : 0 < b) {c : ℝ} (hc : 0 < c)
    {X : Ω → ℝ} {f : ℝ → ℝ} (hf : Measurable f)
    (hX : HasLaw X (densityMeasure f) P) :
    kdeData xdat (fun u => K (u / b) / b) (h / b) x = kdeData xdat K h x ∧
      kdeData (c • xdat) K (c * h) y = kdeData xdat K h (y / c) / c ∧
      HasLaw (fun ω => c * X ω) (densityMeasure (fun z => f (z / c) / c)) P := by
  refine ⟨?_, ?_, ?_⟩
  · unfold kdeData
    by_cases hh0 : h = 0
    · simp [hh0]
    · by_cases hn0 : n = 0
      · simp [hn0]
      · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
        have harg : ∀ i : Fin n, ((xdat i - x) / (h / b)) / b = (xdat i - x) / h := fun i => by
          field_simp [hb.ne', hh0]
        simp_rw [harg, div_eq_mul_inv (K _), ← Finset.sum_mul]
        field_simp [hb.ne', hh0, hn']
  · unfold kdeData
    by_cases hh0 : h = 0
    · simp [hh0]
    · by_cases hn0 : n = 0
      · simp [hn0]
      · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
        have harg : ∀ i : Fin n, ((c • xdat) i - y) / (c * h) = (xdat i - y / c) / h := fun i => by
          simp only [Pi.smul_apply, smul_eq_mul]
          field_simp [hc.ne', hh0]
        simp_rw [harg]
        field_simp [hc.ne', hh0, hn']
  · refine ⟨(measurable_const_mul c).comp_aemeasurable hX.aemeasurable, ?_⟩
    have hmap : P.map (fun ω => c * X ω) = (densityMeasure f).map (fun z => c * z) := by
      rw [← hX.map_eq, AEMeasurable.map_map_of_aemeasurable
        (measurable_const_mul c).aemeasurable hX.aemeasurable]
      rfl
    rw [hmap]
    ext s hs
    rw [Measure.map_apply (measurable_const_mul c) hs, densityMeasure, densityMeasure,
      withDensity_apply _ (measurable_const_mul c hs), withDensity_apply _ hs,
      ← lintegral_indicator (measurable_const_mul c hs), ← lintegral_indicator hs]
    have hhaar : (volume : Measure ℝ).map (fun z => c * z) = ENNReal.ofReal c⁻¹ • volume := by
      simpa [abs_of_pos (inv_pos.mpr hc)] using
        (Measure.map_addHaar_smul (μ := (volume : Measure ℝ)) hc.ne')
    let g : ℝ → ℝ≥0∞ := s.indicator (fun z => ENNReal.ofReal (f (z / c) / c))
    have hg_meas : Measurable g :=
      ((hf.comp (measurable_id.div_const c)).div_const c).ennreal_ofReal.indicator hs
    have hcomp : ∀ x : ℝ,
        ((fun z => c * z) ⁻¹' s).indicator (fun x => ENNReal.ofReal (f x)) x =
          ENNReal.ofReal c * g (c * x) := by
      intro x
      by_cases hx : c * x ∈ s
      · have hx' : x ∈ (fun z => c * z) ⁻¹' s := hx
        simp only [g, Set.indicator_of_mem hx', Set.indicator_of_mem hx,
          mul_div_cancel_left₀ x hc.ne']
        rw [← ENNReal.ofReal_mul hc.le, mul_div_cancel₀ _ hc.ne']
      · have hx' : x ∉ (fun z => c * z) ⁻¹' s := hx
        simp [g, Set.indicator_of_notMem hx', Set.indicator_of_notMem hx]
    simp_rw [hcomp]
    have hcmul : ∫⁻ a, ENNReal.ofReal c * g (c * a) =
        ENNReal.ofReal c * ∫⁻ a, g (c * a) :=
      lintegral_const_mul (ENNReal.ofReal c) (hg_meas.comp (measurable_const_mul c))
    have hlin_map : ∫⁻ z, g z ∂((volume : Measure ℝ).map (fun x => c * x)) =
        ∫⁻ x, g (c * x) :=
      lintegral_map hg_meas (measurable_const_mul c)
    rw [hcmul, ← hlin_map, hhaar, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
      ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul]

/-- PSE Result (17.3 kernel estimator integrates to one).
For `0 < n`, `0 < h`, and `Integrable K` with `∫ K = 1`, `kdeData xdat K h` is integrable and
integrates to `1`, and if `0 ≤ K` everywhere then `0 ≤ kdeData xdat K h` everywhere. -/
theorem result_17_3_kernel_estimator_integrates_one {n : ℕ} (hn : 0 < n) (xdat : Fin n → ℝ)
    {K : ℝ → ℝ} {h : ℝ} (hh : 0 < h) (hK_int : Integrable K) (hK_one : ∫ u, K u = 1) :
    Integrable (kdeData xdat K h) ∧
      (∫ x, kdeData xdat K h x = 1) ∧
      ((∀ u, 0 ≤ K u) → ∀ x, 0 ≤ kdeData xdat K h x) := by
  have hterm_int : ∀ i : Fin n, Integrable (fun x => K ((xdat i - x) / h)) := by
    intro i
    have hdiv : Integrable (fun y => K (y / h)) :=
      (integrable_comp_mul_right_iff K (inv_ne_zero hh.ne')).mpr hK_int
    have hneg : Integrable (fun y => K (((-1 : ℝ) * y) / h)) :=
      (integrable_comp_mul_left_iff (fun y => K (y / h)) (by norm_num : (-1 : ℝ) ≠ 0)).mpr hdiv
    have hsub := hneg.comp_add_left (-xdat i)
    refine hsub.congr (ae_of_all _ fun x => ?_)
    dsimp
    congr 1
    ring
  have hkde_int : Integrable (kdeData xdat K h) := by
    unfold kdeData
    exact (integrable_finsetSum Finset.univ fun i _ => hterm_int i).const_mul ((n : ℝ) * h)⁻¹
  have hterm_val : ∀ i : Fin n, ∫ x, K ((xdat i - x) / h) = h := by
    intro i
    have h1 : ∫ x, K ((xdat i - x) / h) = ∫ y, K (((-1 : ℝ) * y) / h) := by
      have htr := integral_add_left_eq_self (μ := volume)
        (fun y => K (((-1 : ℝ) * y) / h)) (-xdat i)
      refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans htr
      congr 1
      ring
    have hneg : ∫ y, K (((-1 : ℝ) * y) / h) = ∫ y, K (y / h) := by
      have hc := Measure.integral_comp_mul_left (fun y => K (y / h)) (-1 : ℝ)
      norm_num [smul_eq_mul] at hc ⊢
      exact hc
    rw [h1, hneg, Measure.integral_comp_div K h, smul_eq_mul, abs_of_pos hh, hK_one, mul_one]
  refine ⟨hkde_int, ?_, fun hK0 x => ?_⟩
  · unfold kdeData
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ => hterm_int i]
    simp_rw [hterm_val, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp [hn', hh.ne']
  · unfold kdeData
    exact mul_nonneg (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg n) hh.le))
      (Finset.sum_nonneg fun i _ => hK0 _)

/-! ### Sections 17.4-17.5: Exact Expectation, Bias Expansion, and Variance Expansion -/

private lemma integrable_density_of_integral_eq_one {f : ℝ → ℝ} (_hf0 : ∀ z, 0 ≤ f z)
    (hf1 : ∫ z, f z = 1) : Integrable f := by
  by_contra hni
  rw [integral_undef hni] at hf1
  exact zero_ne_one hf1

private lemma integrable_bdd_mul_density_shift {G f : ℝ → ℝ} {M h : ℝ}
    (hG : Measurable G) (hG0 : ∀ u, 0 ≤ G u) (hGbdd : ∀ u, G u ≤ M)
    (hf0 : ∀ z, 0 ≤ f z) (hf1 : ∫ z, f z = 1) (hh : 0 < h) (x : ℝ) :
    Integrable (fun u => G u * f (x + u * h)) := by
  have hf_int : Integrable f := integrable_density_of_integral_eq_one hf0 hf1
  have hshift : Integrable (fun y => f (x + y)) := hf_int.comp_add_left x
  have hscale : Integrable (fun u => f (x + u * h)) :=
    (integrable_comp_mul_right_iff (fun y => f (x + y)) hh.ne').mpr hshift
  refine hscale.bdd_mul (c := M) hG.aestronglyMeasurable (ae_of_all _ fun u => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hG0 u)]
  exact hGbdd u

/-- PSE Result (17.4 expected kernel density estimate).
Integrability of `u ↦ K u * f (x + u * h)` for any second-order kernel `K` and density `f`. -/
theorem integrable_kernel_mul_density_shift {K f : ℝ → ℝ} {Kbar h : ℝ}
    (hK : IsSecondOrderKernel K Kbar) (hf0 : ∀ z, 0 ≤ f z)
    (hf1 : ∫ z, f z = 1) (hh : 0 < h) (x : ℝ) :
    Integrable (fun u => K u * f (x + u * h)) :=
  integrable_bdd_mul_density_shift hK.measurable hK.nonneg hK.le_bound hf0 hf1 hh x

/-- PSE Theorem 17.1.
Compact-support continuity localization: if `G ≥ 0` is measurable, bounded by `M`, integrable, and
supported in `[-a, a]`, and `f` is a density continuous at `x`, then
`∫ u, G u * f (x + u * h) → f x * ∫ u, G u` as `h → 0⁺`. -/
theorem tendsto_integral_bdd_compact_mul_density {G f : ℝ → ℝ} {M : ℝ}
    (hG : Measurable G) (hG0 : ∀ u, 0 ≤ G u) (hGbdd : ∀ u, G u ≤ M) (hG_int : Integrable G)
    (hbdd : ∃ a : ℝ, ∀ u, a < |u| → G u = 0)
    (hf0 : ∀ z, 0 ≤ f z) (hf1 : ∫ z, f z = 1)
    {x : ℝ} (hcont : ContinuousAt f x) :
    Tendsto (fun h => ∫ u, G u * f (x + u * h)) (𝓝[>] 0) (𝓝 (f x * ∫ u, G u)) := by
  obtain ⟨a₀, ha₀⟩ := hbdd
  set a : ℝ := max a₀ 1
  have ha_pos : 0 < a := lt_of_lt_of_le one_pos (le_max_right a₀ 1)
  have ha : ∀ u, a < |u| → G u = 0 := fun u hu => ha₀ u (lt_of_le_of_lt (le_max_left a₀ 1) hu)
  set I_G : ℝ := ∫ u, G u
  have hIG_nn : 0 ≤ I_G := integral_nonneg hG0
  rw [Metric.tendsto_nhds]
  intro ε hε
  set η : ℝ := ε / (2 * (I_G + 1))
  have hη_pos : 0 < η := div_pos hε (by positivity)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont η hη_pos
  filter_upwards [Ioo_mem_nhdsGT (div_pos hδ_pos ha_pos)] with h ⟨hh_pos, hh_lt⟩
  have hint := integrable_bdd_mul_density_shift hG hG0 hGbdd hf0 hf1 hh_pos x
  rw [Real.dist_eq]
  have hsub : (∫ u, G u * f (x + u * h)) - f x * I_G = ∫ u, G u * (f (x + u * h) - f x) := by
    have hrhs : f x * I_G = ∫ u, G u * f x := by rw [integral_mul_const, mul_comm]
    conv_lhs => rw [hrhs, ← integral_sub hint (hG_int.mul_const (f x))]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    ring
  rw [hsub]
  have hint_norm : Integrable (fun u => ‖G u * (f (x + u * h) - f x)‖) := by
    refine (hint.sub (hG_int.mul_const (f x))).norm.congr (ae_of_all _ fun u => ?_)
    dsimp; congr 1; ring
  have hpt : ∀ u : ℝ, ‖G u * (f (x + u * h) - f x)‖ ≤ η * G u := by
    intro u
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hG0 u)]
    by_cases hau : |u| ≤ a
    · have hdist : dist (x + u * h) x < δ := by
        rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hh_pos]
        calc |u| * h ≤ a * h := mul_le_mul_of_nonneg_right hau hh_pos.le
          _ < a * (δ / a) := mul_lt_mul_of_pos_left hh_lt ha_pos
          _ = δ := mul_div_cancel₀ δ ha_pos.ne'
      have hfx : |f (x + u * h) - f x| ≤ η := (Real.dist_eq _ _ ▸ hδ hdist).le
      nlinarith [hG0 u]
    · have hgt : a < |u| := not_le.mp hau
      simp [ha u hgt]
  calc |∫ u, G u * (f (x + u * h) - f x)|
      = ‖∫ u, G u * (f (x + u * h) - f x)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ u, ‖G u * (f (x + u * h) - f x)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u, η * G u := integral_mono hint_norm (hG_int.const_mul η) hpt
    _ = η * I_G := integral_const_mul η G
    _ ≤ η * (I_G + 1) := mul_le_mul_of_nonneg_left (by linarith) hη_pos.le
    _ = ε / 2 := by
        dsimp [η]
        have hpos : I_G + 1 ≠ 0 := by positivity
        field_simp [hpos]
    _ < ε := half_lt_self hε

/-- PSE Result (17.4 expected kernel density estimate).
(1) Convolution identity (17.3): `kdeMeanAt P X K h x = ∫ u, K u * f (x + u * h)`.
(2) Local unbiasedness: if `K` has support in `[-a, a]` and `f` is affine on `[x - a * h, x + a * h]`,
then `kdeBiasAt P X K h f x = 0`. -/
theorem result_17_4_expected_kernel_density_estimate {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → ℝ} {f K : ℝ → ℝ} {Kbar h : ℝ} (hh : 0 < h)
    (hs : IsIIDSample P X (densityMeasure f))
    (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z) (hf1 : ∫ z, f z = 1)
    (hK : IsSecondOrderKernel K Kbar) (x : ℝ) :
    kdeMeanAt P X K h x = ∫ u, K u * f (x + u * h) ∧
    (∀ (a α β : ℝ), 0 ≤ a → (∀ u, a < |u| → K u = 0) →
      (∀ v ∈ Icc (x - a * h) (x + a * h), f v = α + β * v) →
        kdeBiasAt P X K h f x = 0) := by
  have hint := integrable_kernel_mul_density_shift hK hf0 hf1 hh x
  have hmean := kdeMeanAt_eq_integral_kernel hn hh hs hf hf0 hK.measurable hint
  refine ⟨hmean, fun a α β ha hsupp haff => ?_⟩
  unfold kdeBiasAt
  rw [hmean]
  have hfx : f x = α + β * x := by
    apply haff x
    constructor <;> nlinarith [mul_nonneg ha hh.le]
  have hdiff : (fun u => K u * (f (x + u * h) - f x)) = fun u => (β * h) * (u * K u) := by
    ext u
    by_cases hau : |u| ≤ a
    · rw [abs_le] at hau
      have hmem : x + u * h ∈ Icc (x - a * h) (x + a * h) := by
        constructor <;> nlinarith [hau.1, hau.2, hh.le]
      rw [haff _ hmem, hfx]
      ring
    · have hgt : a < |u| := not_le.mp hau
      simp [hsupp u hgt]
  have hcalc : (∫ u, K u * f (x + u * h)) - f x = ∫ u, K u * (f (x + u * h) - f x) := by
    have hfx1 : f x = ∫ u, f x * K u := by rw [integral_const_mul, hK.integral_eq_one, mul_one]
    conv_lhs => rw [hfx1, ← integral_sub hint (hK.integrable.const_mul (f x))]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    ring
  rw [hcalc, hdiff, integral_const_mul, hK.integral_id_mul_eq_zero, mul_zero]

/-- PSE Theorem 17.1.
Part 1 (equation (17.4)): pointwise asymptotic unbiasedness `kdeMeanAt P X K h x → f x` as
`h → 0⁺` when `f` is continuous at `x` and `K` has bounded support (`Condition 17.16`). -/
theorem theorem_17_1_part1 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → ℝ} {f K : ℝ → ℝ} {Kbar : ℝ}
    (hs : IsIIDSample P X (densityMeasure f))
    (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z) (hf1 : ∫ z, f z = 1)
    (hK : IsSecondOrderKernel K Kbar) (hbdd : ∃ a : ℝ, ∀ u, a < |u| → K u = 0)
    {x : ℝ} (hcont : ContinuousAt f x) :
    Tendsto (fun h => kdeMeanAt P X K h x) (𝓝[>] 0) (𝓝 (f x)) := by
  have hlim := tendsto_integral_bdd_compact_mul_density
    hK.measurable hK.nonneg hK.le_bound hK.integrable hbdd hf0 hf1 hcont
  rw [hK.integral_eq_one, mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh_pos : 0 < h)
  exact (kdeMeanAt_eq_integral_kernel hn hh_pos hs hf hf0 hK.measurable
    (integrable_kernel_mul_density_shift hK hf0 hf1 hh_pos x)).symm

/-- PSE Theorem 17.1.
Part 2 (equation (17.5)): second-order bias expansion
`kdeMeanAt P X K h x - f x - deriv^[2] f x * h^2 / 2 = o(h^2)` as `h → 0⁺` when `f` is `C²` on
`(x - δ, x + δ)`, `K` is a normalized second-order kernel (`∫ u^2 * K u = 1`), and `K` has
bounded support (`Condition 17.16`). -/
theorem theorem_17_1_part2 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → ℝ} {f K : ℝ → ℝ} {Kbar : ℝ}
    (hs : IsIIDSample P X (densityMeasure f))
    (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z) (hf1 : ∫ z, f z = 1)
    (hK : IsSecondOrderKernel K Kbar) (hK_norm : ∫ u, u ^ 2 * K u = 1)
    (hbdd : ∃ a : ℝ, ∀ u, a < |u| → K u = 0)
    {x δ : ℝ} (hδ : 0 < δ) (hf2 : ContDiffOn ℝ 2 f (Ioo (x - δ) (x + δ))) :
    (fun h => kdeMeanAt P X K h x - f x - deriv^[2] f x * h ^ 2 / 2) =o[𝓝[>] 0]
      (fun h => h ^ 2) := by
  obtain ⟨a₀, ha₀⟩ := hbdd
  set a : ℝ := max a₀ 1
  have ha_pos : 0 < a := lt_of_lt_of_le one_pos (le_max_right a₀ 1)
  have ha : ∀ u, a < |u| → K u = 0 := fun u hu => ha₀ u (lt_of_le_of_lt (le_max_left a₀ 1) hu)
  let s : Set ℝ := Ioo (x - δ) (x + δ)
  have hxs : x ∈ s := ⟨by linarith, by linarith⟩
  have hs_nhds : s ∈ 𝓝 x := isOpen_Ioo.mem_nhds hxs
  have htay_o : (fun y => f y - taylorWithinEval f 2 s x y) =o[𝓝 x] (fun y => (y - x) ^ 2) := by
    have h := taylor_isLittleO (convex_Ioo (x - δ) (x + δ)) hxs hf2
    rwa [nhdsWithin_eq_nhds.mpr hs_nhds] at h
  have htay_eval : ∀ y : ℝ,
      taylorWithinEval f 2 s x y =
        f x + deriv f x * (y - x) + deriv^[2] f x * (y - x) ^ 2 / 2 := by
    intro y
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval]
    have hf1_on : ContDiffOn ℝ 1 f s := hf2.of_le (by norm_num)
    have hd1 : iteratedDerivWithin 1 f s x = deriv f x := by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ioo _ _)
        (hf1_on.contDiffAt hs_nhds) hxs, iteratedDeriv_one]
    have hd2 : iteratedDerivWithin 2 f s x = deriv^[2] f x := by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ioo _ _)
        (hf2.contDiffAt hs_nhds) hxs, iteratedDeriv_eq_iterate]
    rw [hd1, hd2]
    simp only [Nat.factorial, Nat.cast_zero, Nat.cast_one, smul_eq_mul]
    ring
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have ho_c := htay_o.def hc
  rw [Metric.eventually_nhds_iff] at ho_c
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := ho_c
  filter_upwards [Ioo_mem_nhdsGT (div_pos hδ₁_pos ha_pos)] with h ⟨hh_pos, hh_lt⟩
  have hint_kf := integrable_kernel_mul_density_shift hK hf0 hf1 hh_pos x
  have hmean := kdeMeanAt_eq_integral_kernel hn hh_pos hs hf hf0 hK.measurable hint_kf
  rw [hmean]
  let rem : ℝ → ℝ := fun u =>
    K u * (f (x + u * h) - (f x + deriv f x * (u * h) + deriv^[2] f x * (u * h) ^ 2 / 2))
  have hi1 : Integrable (fun u => K u * f (x + u * h) - f x * K u) :=
    hint_kf.sub (hK.integrable.const_mul (f x))
  have hi2 : Integrable (fun u => (deriv f x * h) * (u * K u)) :=
    ((hK.integrable_pow_mul 1).congr (ae_of_all _ fun u => by simp)).const_mul _
  have hi3 : Integrable (fun u => (deriv^[2] f x * h ^ 2 / 2) * (u ^ 2 * K u)) :=
    (hK.integrable_pow_mul 2).const_mul _
  have hrew : rem = fun u => (K u * f (x + u * h) - f x * K u -
      (deriv f x * h) * (u * K u)) - (deriv^[2] f x * h ^ 2 / 2) * (u ^ 2 * K u) := by
    ext u; dsimp [rem]; ring
  have hint_rem : Integrable rem := by
    rw [hrew]
    exact (hi1.sub hi2).sub hi3
  have hident : (∫ u, K u * f (x + u * h)) - f x - deriv^[2] f x * h ^ 2 / 2 = ∫ u, rem u := by
    have hs1 : ∫ u, rem u =
        (∫ u, (K u * f (x + u * h) - f x * K u - (deriv f x * h) * (u * K u))) -
          ∫ u, (deriv^[2] f x * h ^ 2 / 2) * (u ^ 2 * K u) := by
      rw [hrew]
      exact integral_sub (hi1.sub hi2) hi3
    have hs2 : ∫ u, (K u * f (x + u * h) - f x * K u - (deriv f x * h) * (u * K u)) =
        (∫ u, (K u * f (x + u * h) - f x * K u)) - ∫ u, (deriv f x * h) * (u * K u) :=
      integral_sub hi1 hi2
    rw [hs1, hs2, integral_sub hint_kf (hK.integrable.const_mul (f x)),
      integral_const_mul, integral_const_mul, integral_const_mul,
      hK.integral_eq_one, hK.integral_id_mul_eq_zero, hK_norm]
    ring
  rw [hident]
  have hpt : ∀ u : ℝ, ‖rem u‖ ≤ (c * h ^ 2) * (u ^ 2 * K u) := by
    intro u
    rw [Real.norm_eq_abs]
    change |K u * (f (x + u * h) - (f x + deriv f x * (u * h) + deriv^[2] f x * (u * h) ^ 2 / 2))|
      ≤ (c * h ^ 2) * (u ^ 2 * K u)
    rw [abs_mul, abs_of_nonneg (hK.nonneg u)]
    by_cases hau : |u| ≤ a
    · have hdist : dist (x + u * h) x < δ₁ := by
        rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hh_pos]
        calc |u| * h ≤ a * h := mul_le_mul_of_nonneg_right hau hh_pos.le
          _ < a * (δ₁ / a) := mul_lt_mul_of_pos_left hh_lt ha_pos
          _ = δ₁ := mul_div_cancel₀ δ₁ ha_pos.ne'
      have hb := hδ₁ hdist
      rw [htay_eval (x + u * h)] at hb
      simp only [add_sub_cancel_left, Real.norm_eq_abs] at hb
      rw [abs_of_nonneg (sq_nonneg (u * h))] at hb
      have hb' : |f (x + u * h) - (f x + deriv f x * (u * h) + deriv^[2] f x * (u * h) ^ 2 / 2)|
          ≤ c * (u ^ 2 * h ^ 2) := by
        calc |f (x + u * h) - (f x + deriv f x * (u * h) + deriv^[2] f x * (u * h) ^ 2 / 2)|
            ≤ c * (u * h) ^ 2 := hb
          _ = c * (u ^ 2 * h ^ 2) := by ring
      nlinarith [hK.nonneg u]
    · have hgt : a < |u| := not_le.mp hau
      simp [ha u hgt]
  calc ‖∫ u, rem u‖
      ≤ ∫ u, ‖rem u‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u, (c * h ^ 2) * (u ^ 2 * K u) :=
        integral_mono hint_rem.norm ((hK.integrable_pow_mul 2).const_mul (c * h ^ 2)) hpt
    _ = (c * h ^ 2) * ∫ u, u ^ 2 * K u := integral_const_mul _ _
    _ = c * ‖h ^ 2‖ := by
        rw [hK_norm, mul_one, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h)]

/-- PSE Theorem 17.1.
Pointwise asymptotic unbiasedness (17.4) and second-order smoothing bias expansion (17.5) of the
kernel density estimator under bounded kernel support (`Condition 17.16`). -/
theorem theorem_17_1 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → ℝ} {f K : ℝ → ℝ} {Kbar : ℝ}
    (hs : IsIIDSample P X (densityMeasure f))
    (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z) (hf1 : ∫ z, f z = 1)
    (hK : IsSecondOrderKernel K Kbar) (hbdd : ∃ a : ℝ, ∀ u, a < |u| → K u = 0) (x : ℝ) :
    (ContinuousAt f x → Tendsto (fun h => kdeMeanAt P X K h x) (𝓝[>] 0) (𝓝 (f x))) ∧
    (∀ δ : ℝ, 0 < δ → ContDiffOn ℝ 2 f (Ioo (x - δ) (x + δ)) →
      ∫ u, u ^ 2 * K u = 1 →
      (fun h => kdeMeanAt P X K h x - f x - deriv^[2] f x * h ^ 2 / 2) =o[𝓝[>] 0]
        (fun h => h ^ 2)) :=
  ⟨theorem_17_1_part1 hn hs hf hf0 hf1 hK hbdd,
    fun _ hδ hf2 hK_norm => theorem_17_1_part2 hn hs hf hf0 hf1 hK hK_norm hbdd hδ hf2⟩

/-! ### Section 17.5: Exact Pointwise Variance and Leading Variance Term (Theorem 17.2) -/

/-- PSE Theorem 17.2.
`L²(P)` membership of a bounded kernel summand `ω ↦ K ((Z ω - x) / h)` on a probability space. -/
theorem memLp_two_kernel_summand {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hZ : Measurable Z) {K : ℝ → ℝ} {Kbar : ℝ}
    (hK : IsSecondOrderKernel K Kbar) (h x : ℝ) :
    MemLp (fun ω => K ((Z ω - x) / h)) 2 P := by
  refine MemLp.of_bound
    ((hK.measurable.comp ((hZ.sub_const x).div_const h)).aestronglyMeasurable) Kbar
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hK.nonneg _)]
  exact hK.le_bound _

/-- PSE Theorem 17.2.
`L²(P)` membership of `ω ↦ kde X K h ω x` for any second-order kernel without boundedness of `f`. -/
theorem memLp_two_kde {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {X : Fin n → Ω → ℝ} (hX : ∀ i, Measurable (X i)) {K : ℝ → ℝ} {Kbar : ℝ}
    (hK : IsSecondOrderKernel K Kbar) (h x : ℝ) :
    MemLp (fun ω => kde X K h ω x) 2 P := by
  unfold kde kdeData
  have hsum : MemLp (fun ω => ∑ i : Fin n, K ((X i ω - x) / h)) 2 P := by
    rw [show (fun ω => ∑ i : Fin n, K ((X i ω - x) / h)) =
        ∑ i : Fin n, fun ω => K ((X i ω - x) / h) from by ext ω; simp]
    exact memLp_finsetSum' Finset.univ fun i _ => memLp_two_kernel_summand (hX i) hK h x
  exact hsum.const_mul ((n : ℝ) * h)⁻¹

/-- PSE Theorem 17.2.
Part 1 (equation (17.6)): exact finite-sample pointwise variance
`Var[f̂(x)] = (n * h^2)⁻¹ * Var[K((X_0 - x) / h)]`. -/
theorem theorem_17_2_part1 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    {f K : ℝ → ℝ} {Kbar h : ℝ} (hh : 0 < h)
    (hs : IsIIDSample P X (densityMeasure f))
    (hK : IsSecondOrderKernel K Kbar) (x : ℝ) :
    variance (fun ω => kde X K h ω x) P =
      ((n : ℝ) * h ^ 2)⁻¹ * variance (fun ω => K ((X ⟨0, hn⟩ ω - x) / h)) P := by
  let Y : Fin n → Ω → ℝ := fun i ω => K ((X i ω - x) / h)
  have hY_mem : ∀ i ∈ (Finset.univ : Finset (Fin n)), MemLp (Y i) 2 P :=
    fun i _ => memLp_two_kernel_summand (hX i) hK h x
  have hpair : Set.Pairwise (↑(Finset.univ : Finset (Fin n))) fun i j => Y i ⟂ᵢ[P] Y j := by
    intro i _ j _ hij
    exact (hs.indep.indepFun hij).comp
      (hK.measurable.comp ((measurable_id.sub_const x).div_const h))
      (hK.measurable.comp ((measurable_id.sub_const x).div_const h))
  have hvar_eq : ∀ i : Fin n, variance (Y i) P = variance (Y ⟨0, hn⟩) P := by
    intro i
    have hid : IdentDistrib (X i) (X ⟨0, hn⟩) P P :=
      ⟨(hX i).aemeasurable, (hX ⟨0, hn⟩).aemeasurable, by rw [(hs.law i).map_eq, (hs.law ⟨0, hn⟩).map_eq]⟩
    exact (hid.comp (hK.measurable.comp ((measurable_id.sub_const x).div_const h))).variance_eq
  have hkde_eq : (fun ω => kde X K h ω x) = fun ω => ((n : ℝ) * h)⁻¹ * (∑ i : Fin n, Y i) ω := by
    ext ω; simp [kde, kdeData, Y]
  rw [hkde_eq, variance_const_mul, IndepFun.variance_sum hY_mem hpair]
  simp_rw [hvar_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  dsimp [Y]
  field_simp [hn', hh.ne']

/-- PSE Theorem 17.2.
Population single-observation scaled variance limit:
`h⁻¹ * Var_{Z ~ densityMeasure f}[K((Z - x) / h)] → f x * kernelRoughness K` as `h → 0⁺`. -/
theorem tendsto_inv_mul_variance_kernel_densityMeasure {f K : ℝ → ℝ} {Kbar : ℝ}
    (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z) (hf1 : ∫ z, f z = 1)
    (hK : IsSecondOrderKernel K Kbar) (hbdd : ∃ a : ℝ, ∀ u, a < |u| → K u = 0)
    {x : ℝ} (hcont : ContinuousAt f x) :
    Tendsto (fun h => h⁻¹ * variance (fun z => K ((z - x) / h)) (densityMeasure f))
      (𝓝[>] 0) (𝓝 (f x * kernelRoughness K)) := by
  have : IsProbabilityMeasure (densityMeasure f) :=
    isProbabilityMeasure_densityMeasure hf hf0 hf1
  obtain ⟨a₀, ha₀⟩ := hbdd
  have hbdd_sq : ∃ a : ℝ, ∀ u, a < |u| → (K u) ^ 2 = 0 :=
    ⟨a₀, fun u hu => by simp [ha₀ u hu]⟩
  have hK2_le : ∀ u, (K u) ^ 2 ≤ Kbar ^ 2 := fun u => by
    nlinarith [hK.nonneg u, hK.le_bound u, hK.Kbar_pos]
  have hlim_sq := tendsto_integral_bdd_compact_mul_density
    (hK.measurable.pow_const 2) (fun u => sq_nonneg (K u)) hK2_le hK.integrable_sq
    hbdd_sq hf0 hf1 hcont
  have hlim_mean := tendsto_integral_bdd_compact_mul_density
    hK.measurable hK.nonneg hK.le_bound hK.integrable ⟨a₀, ha₀⟩ hf0 hf1 hcont
  rw [hK.integral_eq_one, mul_one] at hlim_mean
  have hlim_sub : Tendsto
      (fun h => (∫ u, (K u) ^ 2 * f (x + u * h)) - h * (∫ u, K u * f (x + u * h)) ^ 2)
      (𝓝[>] 0) (𝓝 (f x * kernelRoughness K)) := by
    have h0 : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa [kernelRoughness] using hlim_sq.sub (h0.mul (hlim_mean.pow 2))
  refine hlim_sub.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh_pos : 0 < h)
  have hZ_law : HasLaw (id : ℝ → ℝ) (densityMeasure f) (densityMeasure f) :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have hmem : MemLp (fun z => K ((z - x) / h)) 2 (densityMeasure f) :=
    memLp_two_kernel_summand measurable_id hK h x
  rw [variance_eq_sub hmem]
  have hscale_shift : ∀ G : ℝ → ℝ, (∫ z, G z) = h * ∫ u, G (x + u * h) := by
    intro G
    rw [Measure.integral_comp_mul_right (fun y => G (x + y)) h,
      integral_add_left_eq_self G x, smul_eq_mul, abs_of_pos (inv_pos.mpr hh_pos),
      ← mul_assoc, mul_inv_cancel₀ hh_pos.ne', one_mul]
  have hint1 := integrable_bdd_mul_density_shift hK.measurable hK.nonneg hK.le_bound hf0 hf1 hh_pos x
  have hint1_z : Integrable (fun z => K ((z - x) / h) * f z) := by
    have h1 := (integrable_comp_mul_right_iff
      (fun y => K (((x + y) - x) / h) * f (x + y)) hh_pos.ne').mp
      (hint1.congr (ae_of_all _ fun u => by simp [mul_div_cancel_right₀ _ hh_pos.ne']))
    exact ((measurePreserving_add_left volume x).integrable_comp_emb
      (measurableEmbedding_addLeft x)).mp h1
  have hint2 := integrable_bdd_mul_density_shift (hK.measurable.pow_const 2)
    (fun u => sq_nonneg _) hK2_le hf0 hf1 hh_pos x
  have hint2_z : Integrable (fun z => (K ((z - x) / h)) ^ 2 * f z) := by
    have h1 := (integrable_comp_mul_right_iff
      (fun y => (K (((x + y) - x) / h)) ^ 2 * f (x + y)) hh_pos.ne').mp
      (hint2.congr (ae_of_all _ fun u => by simp [mul_div_cancel_right₀ _ hh_pos.ne']))
    exact ((measurePreserving_add_left volume x).integrable_comp_emb
      (measurableEmbedding_addLeft x)).mp h1
  have hm1 : ∫ z, K ((z - x) / h) ∂(densityMeasure f) = h * ∫ u, K u * f (x + u * h) := by
    have htr := integral_comp_law_densityMeasure (g := fun z => K ((z - x) / h))
      hZ_law hf hf0 (hK.measurable.comp ((measurable_id.sub_const x).div_const h)) hint1_z
    dsimp only [id_eq] at htr
    rw [htr, hscale_shift (fun z => K ((z - x) / h) * f z)]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp [mul_div_cancel_right₀ _ hh_pos.ne']
  have hm2 : ∫ z, ((fun z => K ((z - x) / h)) ^ 2) z ∂(densityMeasure f) =
      h * ∫ u, (K u) ^ 2 * f (x + u * h) := by
    have htr := integral_comp_law_densityMeasure (g := fun z => (K ((z - x) / h)) ^ 2)
      hZ_law hf hf0 ((hK.measurable.comp ((measurable_id.sub_const x).div_const h)).pow_const 2)
      hint2_z
    dsimp only [Pi.pow_apply, id_eq] at htr ⊢
    rw [htr, hscale_shift (fun z => (K ((z - x) / h)) ^ 2 * f z)]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp [mul_div_cancel_right₀ _ hh_pos.ne']
  rw [hm1, hm2]
  set I1 := ∫ u, K u * f (x + u * h)
  set I2 := ∫ u, (K u) ^ 2 * f (x + u * h)
  have hne : h ≠ 0 := hh_pos.ne'
  field_simp [hne]

/-- PSE Theorem 17.2.
Part 2 (equation (17.7)): along any sequence of nonempty i.i.d. samples `X k : Fin (m k) → Ω k → ℝ`
and positive bandwidths `h k → 0⁺`, `(m k) * h k * Var[kde (X k) K (h k) · x] → f x * R_K`. -/
theorem theorem_17_2_part2 {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)]
    {m : ι → ℕ} {X : ∀ k, Fin (m k) → Ω k → ℝ}
    {f K : ℝ → ℝ} {Kbar : ℝ} {h : ι → ℝ}
    (hm : ∀ᶠ k in l, 0 < m k)
    (hX : ∀ᶠ k in l, ∀ i, Measurable (X k i))
    (hs : ∀ᶠ k in l, IsIIDSample (P k) (X k) (densityMeasure f))
    (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z) (hf1 : ∫ z, f z = 1)
    (hK : IsSecondOrderKernel K Kbar) (hbdd : ∃ a : ℝ, ∀ u, a < |u| → K u = 0)
    {x : ℝ} (hcont : ContinuousAt f x)
    (hh_pos : ∀ᶠ k in l, 0 < h k) (hh_zero : Tendsto h l (𝓝 0)) :
    Tendsto (fun k => (m k : ℝ) * h k * variance (fun ω => kde (X k) K (h k) ω x) (P k))
      l (𝓝 (f x * kernelRoughness K)) := by
  have : IsProbabilityMeasure (densityMeasure f) :=
    isProbabilityMeasure_densityMeasure hf hf0 hf1
  have hnhds : Tendsto h l (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hh_zero, hh_pos⟩
  have hpop := (tendsto_inv_mul_variance_kernel_densityMeasure hf hf0 hf1 hK hbdd hcont).comp hnhds
  refine hpop.congr' ?_
  filter_upwards [hm, hX, hs, hh_pos] with k hmk hXk hsk hhk
  dsimp only [Function.comp_apply]
  rw [theorem_17_2_part1 hmk hXk hhk hsk hK x]
  have hid : IdentDistrib (X k ⟨0, hmk⟩) (id : ℝ → ℝ) (P k) (densityMeasure f) :=
    ⟨(hXk ⟨0, hmk⟩).aemeasurable, measurable_id.aemeasurable,
      by rw [(hsk.law ⟨0, hmk⟩).map_eq, Measure.map_id]⟩
  have hveq : variance (fun ω => K ((X k ⟨0, hmk⟩ ω - x) / h k)) (P k) =
      variance (fun z => K ((z - x) / h k)) (densityMeasure f) :=
    (hid.comp (hK.measurable.comp ((measurable_id.sub_const x).div_const (h k)))).variance_eq
  rw [← hveq]
  have hm' : (m k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmk.ne'
  field_simp [hm', hhk.ne']

/-- PSE Theorem 17.2.
Exact finite-sample pointwise variance (17.6) and scaled asymptotic variance limit (17.7) of the
kernel density estimator. -/
theorem theorem_17_2 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    {f K : ℝ → ℝ} {Kbar : ℝ}
    (hs : IsIIDSample P X (densityMeasure f))
    (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z) (hf1 : ∫ z, f z = 1)
    (hK : IsSecondOrderKernel K Kbar) (hbdd : ∃ a : ℝ, ∀ u, a < |u| → K u = 0) (x : ℝ) :
    (∀ h : ℝ, 0 < h →
      variance (fun ω => kde X K h ω x) P =
        ((n : ℝ) * h ^ 2)⁻¹ * variance (fun ω => K ((X ⟨0, hn⟩ ω - x) / h)) P) ∧
    (ContinuousAt f x →
      Tendsto (fun h => (n : ℝ) * h * variance (fun ω => kde X K h ω x) P)
        (𝓝[>] 0) (𝓝 (f x * kernelRoughness K))) := by
  refine ⟨fun h hh => theorem_17_2_part1 hn hX hh hs hK x, fun hcont => ?_⟩
  exact theorem_17_2_part2 (ι := ℝ) (l := 𝓝[>] 0) (Ω := fun _ => Ω) (P := fun _ => P)
    (m := fun _ => n) (X := fun _ => X) (h := id)
    (Eventually.of_forall fun _ => hn) (Eventually.of_forall fun _ => hX)
    (Eventually.of_forall fun _ => hs) hf hf0 hf1 hK hbdd hcont
    self_mem_nhdsWithin (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)

/-- PSE Theorem 17.2.
Part 1 (equation (17.6)) under pairwise independence and identical marginal laws only:
`Var[f̂(x)] = (n * h^2)⁻¹ * Var[K((X_0 - x) / h)]`. -/
theorem theorem_17_2_part1_pairwise {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    {f K : ℝ → ℝ} {Kbar h : ℝ} (hh : 0 < h)
    (hpair : Pairwise fun i j => IndepFun (X i) (X j) P)
    (hlaw : ∀ i, HasLaw (X i) (densityMeasure f) P)
    (hK : IsSecondOrderKernel K Kbar) (x : ℝ) :
    variance (fun ω => kde X K h ω x) P =
      ((n : ℝ) * h ^ 2)⁻¹ * variance (fun ω => K ((X ⟨0, hn⟩ ω - x) / h)) P := by
  let Y : Fin n → Ω → ℝ := fun i ω => K ((X i ω - x) / h)
  have hY_mem : ∀ i ∈ (Finset.univ : Finset (Fin n)), MemLp (Y i) 2 P :=
    fun i _ => memLp_two_kernel_summand (hX i) hK h x
  have hpair' : Set.Pairwise (↑(Finset.univ : Finset (Fin n))) fun i j => Y i ⟂ᵢ[P] Y j := by
    intro i _ j _ hij
    exact (hpair hij).comp
      (hK.measurable.comp ((measurable_id.sub_const x).div_const h))
      (hK.measurable.comp ((measurable_id.sub_const x).div_const h))
  have hvar_eq : ∀ i : Fin n, variance (Y i) P = variance (Y ⟨0, hn⟩) P := by
    intro i
    have hid : IdentDistrib (X i) (X ⟨0, hn⟩) P P :=
      ⟨(hX i).aemeasurable, (hX ⟨0, hn⟩).aemeasurable,
        by rw [(hlaw i).map_eq, (hlaw ⟨0, hn⟩).map_eq]⟩
    exact (hid.comp (hK.measurable.comp ((measurable_id.sub_const x).div_const h))).variance_eq
  have hkde_eq : (fun ω => kde X K h ω x) =
      fun ω => ((n : ℝ) * h)⁻¹ * (∑ i : Fin n, Y i) ω := by
    ext ω; simp [kde, kdeData, Y]
  rw [hkde_eq, variance_const_mul, IndepFun.variance_sum hY_mem hpair']
  simp_rw [hvar_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  dsimp [Y]
  field_simp [hn', hh.ne']

/-- PSE Result (17.4 expected kernel density estimate).
Mean of the estimator from the marginal laws alone (no independence): if every `X i` has law
`densityMeasure f`, then `kdeMeanAt P X K h x = h⁻¹ * ∫ K((z - x) / h) d(densityMeasure f)`. -/
theorem result_17_4_expected_kernel_density_estimate_kdeMeanAt_of_hasLaw {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → ℝ} {f K : ℝ → ℝ} {Kbar h : ℝ} (hh : 0 < h)
    (hlaw : ∀ i, HasLaw (X i) (densityMeasure f) P)
    (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z) (hf1 : ∫ z, f z = 1)
    (hK : IsSecondOrderKernel K Kbar) (x : ℝ) :
    kdeMeanAt P X K h x = h⁻¹ * ∫ z, K ((z - x) / h) ∂(densityMeasure f) := by
  have : IsProbabilityMeasure (densityMeasure f) :=
    isProbabilityMeasure_densityMeasure hf hf0 hf1
  have hg_meas : Measurable (fun z => K ((z - x) / h)) :=
    hK.measurable.comp ((measurable_id.sub_const x).div_const h)
  have hmemQ : MemLp (fun z => K ((z - x) / h)) 2 (densityMeasure f) :=
    memLp_two_kernel_summand measurable_id hK h x
  have hgQ : Integrable (fun z => K ((z - x) / h)) (densityMeasure f) :=
    hmemQ.integrable (by norm_num)
  have hintP : ∀ i, Integrable (fun ω => K ((X i ω - x) / h)) P :=
    fun i => (hlaw i).integrable_comp hgQ
  have hper : ∀ i, ∫ ω, K ((X i ω - x) / h) ∂P =
      ∫ z, K ((z - x) / h) ∂(densityMeasure f) :=
    fun i => (hlaw i).integral_comp hg_meas.aestronglyMeasurable
  have hmean : kdeMeanAt P X K h x =
      ((n : ℝ) * h)⁻¹ * ∑ i : Fin n, ∫ ω, K ((X i ω - x) / h) ∂P := by
    unfold kdeMeanAt kde kdeData
    rw [integral_const_mul, integral_finsetSum _ (fun i _ => hintP i)]
  rw [hmean]
  simp_rw [hper]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hn', hh.ne']

/-- PSE Result (17.4 expected kernel density estimate).
Version needing only a common marginal density (mutual independence is not
needed): (1) `kdeMeanAt P X K h x = ∫ u, K u * f (x + u * h)` and (2) local unbiasedness. -/
theorem result_17_4_expected_kernel_density_estimate_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → ℝ} {f K : ℝ → ℝ} {Kbar h : ℝ} (hh : 0 < h)
    (hlaw : ∀ i, HasLaw (X i) (densityMeasure f) P)
    (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z) (hf1 : ∫ z, f z = 1)
    (hK : IsSecondOrderKernel K Kbar) (x : ℝ) :
    kdeMeanAt P X K h x = ∫ u, K u * f (x + u * h) ∧
    (∀ (a α β : ℝ), 0 ≤ a → (∀ u, a < |u| → K u = 0) →
      (∀ v ∈ Icc (x - a * h) (x + a * h), f v = α + β * v) →
        kdeBiasAt P X K h f x = 0) := by
  have : IsProbabilityMeasure (densityMeasure f) :=
    isProbabilityMeasure_densityMeasure hf hf0 hf1
  have hs1 : IsIIDSample (densityMeasure f) (fun _ : Fin 1 => (id : ℝ → ℝ))
      (densityMeasure f) :=
    ⟨by
      rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
      intro S sets _hsets
      rcases Finset.eq_empty_or_nonempty S with rfl | ⟨i0, hi0⟩
      · simp
      · have hS : S = {0} := by
          ext j; constructor
          · intro _; simp [Fin.eq_zero j]
          · intro hj; rw [Finset.mem_singleton.mp hj, ← Fin.eq_zero i0]; exact hi0
        subst hS
        simp,
     fun _ => ⟨measurable_id.aemeasurable, Measure.map_id⟩⟩
  have hcan := result_17_4_expected_kernel_density_estimate (by omega : 0 < 1) hh hs1
    hf hf0 hf1 hK x
  have heq : kdeMeanAt P X K h x =
      kdeMeanAt (densityMeasure f) (fun _ : Fin 1 => (id : ℝ → ℝ)) K h x := by
    rw [result_17_4_expected_kernel_density_estimate_kdeMeanAt_of_hasLaw hn hh hlaw
        hf hf0 hf1 hK x,
      result_17_4_expected_kernel_density_estimate_kdeMeanAt_of_hasLaw (by omega : 0 < 1) hh
        (fun _ => ⟨measurable_id.aemeasurable, Measure.map_id⟩) hf hf0 hf1 hK x]
  refine ⟨heq.trans hcan.1, fun a α β ha hsupp haff => ?_⟩
  have hb := hcan.2 a α β ha hsupp haff
  unfold kdeBiasAt at hb ⊢
  rw [heq]
  exact hb

/-- PSE Theorem 17.1.
Version needing only a common marginal density `f` for the observations (no independence):
(17.4) and the `o(h^2)` expansion (17.5) under `Condition 17.16`. -/
theorem theorem_17_1_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → ℝ} {f K : ℝ → ℝ} {Kbar : ℝ}
    (hlaw : ∀ i, HasLaw (X i) (densityMeasure f) P)
    (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z) (hf1 : ∫ z, f z = 1)
    (hK : IsSecondOrderKernel K Kbar) (hbdd : ∃ a : ℝ, ∀ u, a < |u| → K u = 0) (x : ℝ) :
    (ContinuousAt f x → Tendsto (fun h => kdeMeanAt P X K h x) (𝓝[>] 0) (𝓝 (f x))) ∧
    (∀ δ : ℝ, 0 < δ → ContDiffOn ℝ 2 f (Ioo (x - δ) (x + δ)) →
      ∫ u, u ^ 2 * K u = 1 →
      (fun h => kdeMeanAt P X K h x - f x - deriv^[2] f x * h ^ 2 / 2) =o[𝓝[>] 0]
        (fun h => h ^ 2)) := by
  have : IsProbabilityMeasure (densityMeasure f) :=
    isProbabilityMeasure_densityMeasure hf hf0 hf1
  have hs1 : IsIIDSample (densityMeasure f) (fun _ : Fin 1 => (id : ℝ → ℝ))
      (densityMeasure f) :=
    ⟨by
      rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
      intro S sets _hsets
      rcases Finset.eq_empty_or_nonempty S with rfl | ⟨i0, hi0⟩
      · simp
      · have hS : S = {0} := by
          ext j; constructor
          · intro _; simp [Fin.eq_zero j]
          · intro hj; rw [Finset.mem_singleton.mp hj, ← Fin.eq_zero i0]; exact hi0
        subst hS
        simp,
     fun _ => ⟨measurable_id.aemeasurable, Measure.map_id⟩⟩
  have hcan := theorem_17_1 (by omega : 0 < 1) hs1 hf hf0 hf1 hK hbdd x
  have hev : (fun h => kdeMeanAt (densityMeasure f) (fun _ : Fin 1 => (id : ℝ → ℝ)) K h x)
      =ᶠ[𝓝[>] 0] (fun h => kdeMeanAt P X K h x) := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    rw [(result_17_4_expected_kernel_density_estimate_of_hasLaw hn hh hlaw
        hf hf0 hf1 hK x).1,
      (result_17_4_expected_kernel_density_estimate (by omega : 0 < 1) hh hs1
        hf hf0 hf1 hK x).1]
  refine ⟨fun hc => (hcan.1 hc).congr' hev, fun δ hδ hf2 hK2 => ?_⟩
  refine (hcan.2 δ hδ hf2 hK2).congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [hev] with h hh
  simp only [hh]

/-- PSE Theorem 17.1.
Helper for the bounded-density (Gaussian-kernel) versions: for a density `f` with `∫ f = 1` and
`h > 0`, the rescaled shift `u ↦ f (x + u * h)` is integrable. -/
theorem ch17_6_integrable_density_shift {f : ℝ → ℝ} (hf1 : ∫ z, f z = 1) {h : ℝ} (hh : 0 < h)
    (x : ℝ) : Integrable (fun u => f (x + u * h)) := by
  have hf_int : Integrable f := by
    by_contra hni
    rw [integral_undef hni] at hf1
    exact zero_ne_one hf1
  exact (integrable_comp_mul_right_iff (fun y => f (x + y)) hh.ne').mpr (hf_int.comp_add_left x)

/-- PSE Theorem 17.2.
Helper for the bounded-density (Gaussian-kernel) versions: if `G` is measurable with
`0 ≤ G ≤ M` and `∫ f = 1`, then `u ↦ G u * f (x + u * h)` is integrable for every `h > 0`. -/
theorem ch17_6_integrable_bdd_mul_density_shift {G f : ℝ → ℝ} {M h : ℝ}
    (hG : Measurable G) (hG0 : ∀ u, 0 ≤ G u) (hGbdd : ∀ u, G u ≤ M)
    (hf1 : ∫ z, f z = 1) (hh : 0 < h) (x : ℝ) :
    Integrable (fun u => G u * f (x + u * h)) := by
  refine (ch17_6_integrable_density_shift hf1 hh x).bdd_mul (c := M) hG.aestronglyMeasurable
    (ae_of_all _ fun u => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hG0 u)]
  exact hGbdd u

/-- PSE Theorem 17.1.
Dominated-convergence twin of `tendsto_integral_bdd_compact_mul_density` with the bounded-support
hypothesis replaced by a bounded density (`f ≤ M`, that is, `‖f‖_∞ < ∞`, in place of
`Condition 17.16`): for integrable `G ≥ 0` (e.g. `G = φ` or `φ²`),
`∫ u, G u * f (x + u * h) → f x * ∫ u, G u` as `h → 0⁺` when `f` is continuous at `x`. -/
theorem tendsto_integral_bdd_compact_mul_density_of_bounded_density {G f : ℝ → ℝ} {M : ℝ}
    (hG0 : ∀ u, 0 ≤ G u) (hG_int : Integrable G)
    (hf0 : ∀ z, 0 ≤ f z) (hf1 : ∫ z, f z = 1) (hfb : ∀ z, f z ≤ M)
    {x : ℝ} (hcont : ContinuousAt f x) :
    Tendsto (fun h => ∫ u, G u * f (x + u * h)) (𝓝[>] 0) (𝓝 (f x * ∫ u, G u)) := by
  have hlim : Tendsto (fun h => ∫ u, G u * f (x + u * h)) (𝓝[>] 0) (𝓝 (∫ u, G u * f x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u => M * G u) ?_ ?_
      (hG_int.const_mul M) ?_
    · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      exact hG_int.aestronglyMeasurable.mul
        (ch17_6_integrable_density_shift hf1 hh x).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      refine ae_of_all _ fun u => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hG0 u) (hf0 _))]
      calc G u * f (x + u * h) ≤ G u * M := mul_le_mul_of_nonneg_left (hfb _) (hG0 u)
        _ = M * G u := mul_comm _ _
    · refine ae_of_all _ fun u => ?_
      have h1 : Tendsto (fun h : ℝ => x + u * h) (𝓝[>] 0) (𝓝 x) := by
        have h2 : Tendsto (fun h : ℝ => x + u * h) (𝓝 0) (𝓝 (x + u * 0)) :=
          (continuous_const.add (continuous_const.mul continuous_id)).tendsto 0
        rw [mul_zero, add_zero] at h2
        exact h2.mono_left nhdsWithin_le_nhds
      exact (hcont.tendsto.comp h1).const_mul (G u)
  rwa [integral_mul_const, mul_comm (∫ u, G u) (f x)] at hlim

/-- PSE Theorem 17.1.
Part 1 (equation (17.4)) for kernels without bounded support (e.g. the Gaussian kernel `φ`):
`Condition 17.16` is replaced by a bounded density `f ≤ M`. Then `kdeMeanAt P X K h x → f x`
as `h → 0⁺` whenever `f` is continuous at `x`. -/
theorem theorem_17_1_part1_of_bounded_density {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → ℝ} {f K : ℝ → ℝ} {Kbar M : ℝ}
    (hs : IsIIDSample P X (densityMeasure f))
    (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z) (hf1 : ∫ z, f z = 1) (hfb : ∀ z, f z ≤ M)
    (hK : IsSecondOrderKernel K Kbar)
    {x : ℝ} (hcont : ContinuousAt f x) :
    Tendsto (fun h => kdeMeanAt P X K h x) (𝓝[>] 0) (𝓝 (f x)) := by
  have hlim := tendsto_integral_bdd_compact_mul_density_of_bounded_density
    hK.nonneg hK.integrable hf0 hf1 hfb hcont
  rw [hK.integral_eq_one, mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh_pos : 0 < h)
  exact (kdeMeanAt_eq_integral_kernel hn hh_pos hs hf hf0 hK.measurable
    (integrable_kernel_mul_density_shift hK hf0 hf1 hh_pos x)).symm

/-- PSE Theorem 17.1.
Part 2 (equation (17.5)) for kernels without bounded support (e.g. the Gaussian kernel `φ`):
`Condition 17.16` is replaced by a bounded density `f ≤ M`. The Taylor remainder is bounded by
`C (u h)^2` globally (locally by Taylor, on `|u h| ≥ δ₁` by `‖f‖_∞` and the polynomial terms), so
dominated convergence with dominating function `C u^2 K(u)` gives the `o(h^2)` expansion. -/
theorem theorem_17_1_part2_of_bounded_density {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → ℝ} {f K : ℝ → ℝ} {Kbar M : ℝ}
    (hs : IsIIDSample P X (densityMeasure f))
    (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z) (hf1 : ∫ z, f z = 1) (hfb : ∀ z, f z ≤ M)
    (hK : IsSecondOrderKernel K Kbar) (hK_norm : ∫ u, u ^ 2 * K u = 1)
    {x δ : ℝ} (hδ : 0 < δ) (hf2 : ContDiffOn ℝ 2 f (Ioo (x - δ) (x + δ))) :
    (fun h => kdeMeanAt P X K h x - f x - deriv^[2] f x * h ^ 2 / 2) =o[𝓝[>] 0]
      (fun h => h ^ 2) := by
  let s : Set ℝ := Ioo (x - δ) (x + δ)
  have hxs : x ∈ s := ⟨by linarith, by linarith⟩
  have hs_nhds : s ∈ 𝓝 x := isOpen_Ioo.mem_nhds hxs
  have htay_o : (fun y => f y - taylorWithinEval f 2 s x y) =o[𝓝 x] (fun y => (y - x) ^ 2) := by
    have h := taylor_isLittleO (convex_Ioo (x - δ) (x + δ)) hxs hf2
    rwa [nhdsWithin_eq_nhds.mpr hs_nhds] at h
  have htay_eval : ∀ y : ℝ,
      taylorWithinEval f 2 s x y =
        f x + deriv f x * (y - x) + deriv^[2] f x * (y - x) ^ 2 / 2 := by
    intro y
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval]
    have hf1_on : ContDiffOn ℝ 1 f s := hf2.of_le (by norm_num)
    have hd1 : iteratedDerivWithin 1 f s x = deriv f x := by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ioo _ _)
        (hf1_on.contDiffAt hs_nhds) hxs, iteratedDeriv_one]
    have hd2 : iteratedDerivWithin 2 f s x = deriv^[2] f x := by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ioo _ _)
        (hf2.contDiffAt hs_nhds) hxs, iteratedDeriv_eq_iterate]
    rw [hd1, hd2]
    simp only [Nat.factorial, Nat.cast_zero, Nat.cast_one, smul_eq_mul]
    ring
  set d1 : ℝ := deriv f x with hd1
  set d2 : ℝ := deriv^[2] f x with hd2
  -- the Taylor remainder in the increment `t = y - x`
  let R : ℝ → ℝ := fun t => f (x + t) - (f x + d1 * t + d2 * t ^ 2 / 2)
  have hR_o : R =o[𝓝 0] (fun t => t ^ 2) := by
    have hshift : Tendsto (fun t : ℝ => x + t) (𝓝 0) (𝓝 x) := by
      have h2 : Tendsto (fun t : ℝ => x + t) (𝓝 0) (𝓝 (x + 0)) :=
        (continuous_const.add continuous_id).tendsto 0
      rwa [add_zero] at h2
    refine (htay_o.comp_tendsto hshift).congr (fun t => ?_) (fun t => ?_)
    · simp only [Function.comp_apply, R, htay_eval, add_sub_cancel_left]
    · simp only [Function.comp_apply, add_sub_cancel_left]
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp (hR_o.def one_pos)
  have hM0 : 0 ≤ M := (hf0 x).trans (hfb x)
  set D : ℝ := (M + |f x|) / δ₁ ^ 2 + |d1| / δ₁ + |d2| / 2 with hD_def
  have hD : 0 ≤ D := by positivity
  set C : ℝ := 1 + D with hC_def
  -- global quadratic bound on the remainder
  have hR_glob : ∀ t, |R t| ≤ C * t ^ 2 := by
    intro t
    by_cases ht : |t| < δ₁
    · have hb := hδ₁ (show dist t 0 < δ₁ by rwa [Real.dist_eq, sub_zero])
      rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg (sq_nonneg t)] at hb
      nlinarith [sq_nonneg t]
    · have ht' : δ₁ ≤ |t| := not_lt.mp ht
      have ht2 : δ₁ ^ 2 ≤ t ^ 2 := by
        rw [← sq_abs t]; exact pow_le_pow_left₀ hδ₁_pos.le ht' 2
      have hRt : |R t| ≤ M + |f x| + |d1| * |t| + |d2| * t ^ 2 / 2 := by
        have e1 : |d1 * t| = |d1| * |t| := abs_mul _ _
        have e2 : |d2 * t ^ 2| = |d2| * t ^ 2 := by rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
        have a1 := neg_abs_le (d1 * t)
        have a2 := le_abs_self (d1 * t)
        have a3 := neg_abs_le (d2 * t ^ 2)
        have a4 := le_abs_self (d2 * t ^ 2)
        have a5 := neg_abs_le (f x)
        have a6 := le_abs_self (f x)
        have b1 := hf0 (x + t)
        have b2 := hfb (x + t)
        rw [abs_le]
        constructor <;> simp only [R] <;> linarith
      have hc1 : M + |f x| ≤ (M + |f x|) / δ₁ ^ 2 * t ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left ht2 (by positivity)
      have hc2 : |d1| * |t| ≤ |d1| / δ₁ * t ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ₁_pos, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg d1)
        rw [← sq_abs t, sq]
        exact mul_le_mul_of_nonneg_left ht' (abs_nonneg t)
      have hc3 : |d2| * t ^ 2 / 2 = |d2| / 2 * t ^ 2 := by ring
      have hsum : M + |f x| + |d1| * |t| + |d2| * t ^ 2 / 2 ≤ D * t ^ 2 := by
        rw [hD_def]; nlinarith
      have hCD : D * t ^ 2 ≤ C * t ^ 2 := by
        rw [hC_def]; nlinarith [sq_nonneg t]
      linarith
  have hKm : Measurable K := hK.measurable
  -- exact identity for the bias remainder
  have hident : ∀ h : ℝ, 0 < h →
      kdeMeanAt P X K h x - f x - d2 * h ^ 2 / 2 = ∫ u, K u * R (u * h) := by
    intro h hh_pos
    have hint_kf := integrable_kernel_mul_density_shift hK hf0 hf1 hh_pos x
    rw [kdeMeanAt_eq_integral_kernel hn hh_pos hs hf hf0 hK.measurable hint_kf]
    have hi1 : Integrable (fun u => K u * f (x + u * h) - f x * K u) :=
      hint_kf.sub (hK.integrable.const_mul (f x))
    have hi2 : Integrable (fun u => (d1 * h) * (u * K u)) :=
      ((hK.integrable_pow_mul 1).congr (ae_of_all _ fun u => by simp)).const_mul _
    have hi3 : Integrable (fun u => (d2 * h ^ 2 / 2) * (u ^ 2 * K u)) :=
      (hK.integrable_pow_mul 2).const_mul _
    have hrew : (fun u => K u * R (u * h)) = fun u => (K u * f (x + u * h) - f x * K u -
        (d1 * h) * (u * K u)) - (d2 * h ^ 2 / 2) * (u ^ 2 * K u) := by
      ext u; simp only [R]; ring
    have e1 : ∫ u, (K u * f (x + u * h) - f x * K u - (d1 * h) * (u * K u)) -
        (d2 * h ^ 2 / 2) * (u ^ 2 * K u) =
        (∫ u, (K u * f (x + u * h) - f x * K u - (d1 * h) * (u * K u))) -
          ∫ u, (d2 * h ^ 2 / 2) * (u ^ 2 * K u) := integral_sub (hi1.sub hi2) hi3
    have e2 : ∫ u, (K u * f (x + u * h) - f x * K u - (d1 * h) * (u * K u)) =
        (∫ u, (K u * f (x + u * h) - f x * K u)) - ∫ u, (d1 * h) * (u * K u) :=
      integral_sub hi1 hi2
    rw [hrew, e1, e2, integral_sub hint_kf (hK.integrable.const_mul (f x)),
      integral_const_mul, integral_const_mul, integral_const_mul,
      hK.integral_eq_one, hK.integral_id_mul_eq_zero, hK_norm]
    ring
  -- dominated convergence for `∫ K u * R (u h) / h^2`
  have hdct : Tendsto (fun h => ∫ u, K u * (R (u * h) / h ^ 2)) (𝓝[>] 0)
      (𝓝 (∫ _u : ℝ, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u => C * (u ^ 2 * K u)) ?_ ?_
      ((hK.integrable_pow_mul 2).const_mul C) ?_
    · refine Eventually.of_forall fun h => ?_
      have hmeas : Measurable (fun u => K u * (R (u * h) / h ^ 2)) := by
        simp only [R]
        fun_prop
      exact hmeas.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      refine ae_of_all _ fun u => ?_
      have hh2 : 0 < h ^ 2 := pow_pos hh 2
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.nonneg u), abs_div, abs_of_pos hh2]
      have hdiv : |R (u * h)| / h ^ 2 ≤ C * u ^ 2 := by
        rw [div_le_iff₀ hh2]
        calc |R (u * h)| ≤ C * (u * h) ^ 2 := hR_glob (u * h)
          _ = C * u ^ 2 * h ^ 2 := by ring
      calc K u * (|R (u * h)| / h ^ 2) ≤ K u * (C * u ^ 2) :=
            mul_le_mul_of_nonneg_left hdiv (hK.nonneg u)
        _ = C * (u ^ 2 * K u) := by ring
    · refine ae_of_all _ fun u => ?_
      have hu : Tendsto (fun h : ℝ => u * h) (𝓝[>] 0) (𝓝 0) := by
        have h2 : Tendsto (fun h : ℝ => u * h) (𝓝 0) (𝓝 (u * 0)) :=
          (continuous_const.mul continuous_id).tendsto 0
        rw [mul_zero] at h2
        exact h2.mono_left nhdsWithin_le_nhds
      have h1 := hR_o.comp_tendsto hu
      have h2 : ((fun t : ℝ => t ^ 2) ∘ fun h : ℝ => u * h) =O[𝓝[>] 0] (fun h : ℝ => h ^ 2) := by
        refine (isBigO_const_mul_self (u ^ 2) (fun h : ℝ => h ^ 2) _).congr_left (fun h => ?_)
        simp only [Function.comp_apply]
        ring
      have h3 := (h1.trans_isBigO h2).tendsto_div_nhds_zero
      have h4 := h3.const_mul (K u)
      rw [mul_zero] at h4
      exact h4
  rw [integral_zero] at hdct
  refine (isLittleO_iff_tendsto' ?_).mpr ?_
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h) hzero
    exact absurd hzero (pow_ne_zero 2 hh.ne')
  · refine hdct.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    rw [hident h hh, ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp only
    ring

/-- PSE Theorem 17.1.
Version of `theorem_17_1` for kernels without bounded support (e.g. the Gaussian kernel):
`Condition 17.16` is replaced by a bounded density `f ≤ M`, giving (17.4) and the `o(h^2)`
expansion (17.5). -/
theorem theorem_17_1_of_bounded_density {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → ℝ} {f K : ℝ → ℝ} {Kbar M : ℝ}
    (hs : IsIIDSample P X (densityMeasure f))
    (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z) (hf1 : ∫ z, f z = 1) (hfb : ∀ z, f z ≤ M)
    (hK : IsSecondOrderKernel K Kbar) (x : ℝ) :
    (ContinuousAt f x → Tendsto (fun h => kdeMeanAt P X K h x) (𝓝[>] 0) (𝓝 (f x))) ∧
    (∀ δ : ℝ, 0 < δ → ContDiffOn ℝ 2 f (Ioo (x - δ) (x + δ)) →
      ∫ u, u ^ 2 * K u = 1 →
      (fun h => kdeMeanAt P X K h x - f x - deriv^[2] f x * h ^ 2 / 2) =o[𝓝[>] 0]
        (fun h => h ^ 2)) :=
  ⟨fun hcont => theorem_17_1_part1_of_bounded_density hn hs hf hf0 hf1 hfb hK hcont,
    fun _ hδ hf2 hK_norm =>
      theorem_17_1_part2_of_bounded_density hn hs hf hf0 hf1 hfb hK hK_norm hδ hf2⟩

/-- PSE Theorem 17.2.
Version of `tendsto_inv_mul_variance_kernel_densityMeasure` for kernels without bounded support
(e.g. the Gaussian kernel): `Condition 17.16` is replaced by a bounded density `f ≤ M`, and
`h⁻¹ * Var_{Z ~ densityMeasure f}[K((Z - x) / h)] → f x * kernelRoughness K` as `h → 0⁺`. -/
theorem tendsto_inv_mul_variance_kernel_densityMeasure_of_bounded_density {f K : ℝ → ℝ}
    {Kbar M : ℝ}
    (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z) (hf1 : ∫ z, f z = 1) (hfb : ∀ z, f z ≤ M)
    (hK : IsSecondOrderKernel K Kbar)
    {x : ℝ} (hcont : ContinuousAt f x) :
    Tendsto (fun h => h⁻¹ * variance (fun z => K ((z - x) / h)) (densityMeasure f))
      (𝓝[>] 0) (𝓝 (f x * kernelRoughness K)) := by
  have : IsProbabilityMeasure (densityMeasure f) :=
    isProbabilityMeasure_densityMeasure hf hf0 hf1
  have hK2_le : ∀ u, (K u) ^ 2 ≤ Kbar ^ 2 := fun u => by
    nlinarith [hK.nonneg u, hK.le_bound u, hK.Kbar_pos]
  have hlim_sq := tendsto_integral_bdd_compact_mul_density_of_bounded_density
    (fun u => sq_nonneg (K u)) hK.integrable_sq hf0 hf1 hfb hcont
  have hlim_mean := tendsto_integral_bdd_compact_mul_density_of_bounded_density
    hK.nonneg hK.integrable hf0 hf1 hfb hcont
  rw [hK.integral_eq_one, mul_one] at hlim_mean
  have hlim_sub : Tendsto
      (fun h => (∫ u, (K u) ^ 2 * f (x + u * h)) - h * (∫ u, K u * f (x + u * h)) ^ 2)
      (𝓝[>] 0) (𝓝 (f x * kernelRoughness K)) := by
    have h0 : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa [kernelRoughness] using hlim_sq.sub (h0.mul (hlim_mean.pow 2))
  refine hlim_sub.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh_pos : 0 < h)
  have hZ_law : HasLaw (id : ℝ → ℝ) (densityMeasure f) (densityMeasure f) :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have hmem : MemLp (fun z => K ((z - x) / h)) 2 (densityMeasure f) :=
    memLp_two_kernel_summand measurable_id hK h x
  rw [variance_eq_sub hmem]
  have hscale_shift : ∀ G : ℝ → ℝ, (∫ z, G z) = h * ∫ u, G (x + u * h) := by
    intro G
    rw [Measure.integral_comp_mul_right (fun y => G (x + y)) h,
      integral_add_left_eq_self G x, smul_eq_mul, abs_of_pos (inv_pos.mpr hh_pos),
      ← mul_assoc, mul_inv_cancel₀ hh_pos.ne', one_mul]
  have hint1 := ch17_6_integrable_bdd_mul_density_shift hK.measurable hK.nonneg hK.le_bound hf1
    hh_pos x
  have hint1_z : Integrable (fun z => K ((z - x) / h) * f z) := by
    have h1 := (integrable_comp_mul_right_iff
      (fun y => K (((x + y) - x) / h) * f (x + y)) hh_pos.ne').mp
      (hint1.congr (ae_of_all _ fun u => by simp [mul_div_cancel_right₀ _ hh_pos.ne']))
    exact ((measurePreserving_add_left volume x).integrable_comp_emb
      (measurableEmbedding_addLeft x)).mp h1
  have hint2 := ch17_6_integrable_bdd_mul_density_shift (hK.measurable.pow_const 2)
    (fun u => sq_nonneg _) hK2_le hf1 hh_pos x
  have hint2_z : Integrable (fun z => (K ((z - x) / h)) ^ 2 * f z) := by
    have h1 := (integrable_comp_mul_right_iff
      (fun y => (K (((x + y) - x) / h)) ^ 2 * f (x + y)) hh_pos.ne').mp
      (hint2.congr (ae_of_all _ fun u => by simp [mul_div_cancel_right₀ _ hh_pos.ne']))
    exact ((measurePreserving_add_left volume x).integrable_comp_emb
      (measurableEmbedding_addLeft x)).mp h1
  have hm1 : ∫ z, K ((z - x) / h) ∂(densityMeasure f) = h * ∫ u, K u * f (x + u * h) := by
    have htr := integral_comp_law_densityMeasure (g := fun z => K ((z - x) / h))
      hZ_law hf hf0 (hK.measurable.comp ((measurable_id.sub_const x).div_const h)) hint1_z
    dsimp only [id_eq] at htr
    rw [htr, hscale_shift (fun z => K ((z - x) / h) * f z)]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp [mul_div_cancel_right₀ _ hh_pos.ne']
  have hm2 : ∫ z, ((fun z => K ((z - x) / h)) ^ 2) z ∂(densityMeasure f) =
      h * ∫ u, (K u) ^ 2 * f (x + u * h) := by
    have htr := integral_comp_law_densityMeasure (g := fun z => (K ((z - x) / h)) ^ 2)
      hZ_law hf hf0 ((hK.measurable.comp ((measurable_id.sub_const x).div_const h)).pow_const 2)
      hint2_z
    dsimp only [Pi.pow_apply, id_eq] at htr ⊢
    rw [htr, hscale_shift (fun z => (K ((z - x) / h)) ^ 2 * f z)]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp [mul_div_cancel_right₀ _ hh_pos.ne']
  rw [hm1, hm2]
  set I1 := ∫ u, K u * f (x + u * h)
  set I2 := ∫ u, (K u) ^ 2 * f (x + u * h)
  have hne : h ≠ 0 := hh_pos.ne'
  field_simp [hne]

/-- PSE Theorem 17.2.
Part 2 (equation (17.7)) for kernels without bounded support (e.g. the Gaussian kernel):
`Condition 17.16` is replaced by a bounded density `f ≤ M`. Along nonempty i.i.d. samples and
bandwidths `h k → 0⁺`, `(m k) * h k * Var[kde (X k) K (h k) · x] → f x * R_K`. -/
theorem theorem_17_2_part2_of_bounded_density {ι : Type*} {l : Filter ι} {Ω : ι → Type*}
    [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)]
    {m : ι → ℕ} {X : ∀ k, Fin (m k) → Ω k → ℝ}
    {f K : ℝ → ℝ} {Kbar M : ℝ} {h : ι → ℝ}
    (hm : ∀ᶠ k in l, 0 < m k)
    (hX : ∀ᶠ k in l, ∀ i, Measurable (X k i))
    (hs : ∀ᶠ k in l, IsIIDSample (P k) (X k) (densityMeasure f))
    (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z) (hf1 : ∫ z, f z = 1) (hfb : ∀ z, f z ≤ M)
    (hK : IsSecondOrderKernel K Kbar)
    {x : ℝ} (hcont : ContinuousAt f x)
    (hh_pos : ∀ᶠ k in l, 0 < h k) (hh_zero : Tendsto h l (𝓝 0)) :
    Tendsto (fun k => (m k : ℝ) * h k * variance (fun ω => kde (X k) K (h k) ω x) (P k))
      l (𝓝 (f x * kernelRoughness K)) := by
  have : IsProbabilityMeasure (densityMeasure f) :=
    isProbabilityMeasure_densityMeasure hf hf0 hf1
  have hnhds : Tendsto h l (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hh_zero, hh_pos⟩
  have hpop := (tendsto_inv_mul_variance_kernel_densityMeasure_of_bounded_density hf hf0 hf1 hfb
    hK hcont).comp hnhds
  refine hpop.congr' ?_
  filter_upwards [hm, hX, hs, hh_pos] with k hmk hXk hsk hhk
  dsimp only [Function.comp_apply]
  rw [theorem_17_2_part1 hmk hXk hhk hsk hK x]
  have hid : IdentDistrib (X k ⟨0, hmk⟩) (id : ℝ → ℝ) (P k) (densityMeasure f) :=
    ⟨(hXk ⟨0, hmk⟩).aemeasurable, measurable_id.aemeasurable,
      by rw [(hsk.law ⟨0, hmk⟩).map_eq, Measure.map_id]⟩
  have hveq : variance (fun ω => K ((X k ⟨0, hmk⟩ ω - x) / h k)) (P k) =
      variance (fun z => K ((z - x) / h k)) (densityMeasure f) :=
    (hid.comp (hK.measurable.comp ((measurable_id.sub_const x).div_const (h k)))).variance_eq
  rw [← hveq]
  have hm' : (m k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmk.ne'
  field_simp [hm', hhk.ne']

/-- PSE Theorem 17.2.
Version of `theorem_17_2` for kernels without bounded support (e.g. the Gaussian kernel):
`Condition 17.16` is replaced by a bounded density `f ≤ M`. It gives the exact finite-sample
variance (17.6) and the scaled variance limit (17.7). -/
theorem theorem_17_2_of_bounded_density {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    {f K : ℝ → ℝ} {Kbar M : ℝ}
    (hs : IsIIDSample P X (densityMeasure f))
    (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z) (hf1 : ∫ z, f z = 1) (hfb : ∀ z, f z ≤ M)
    (hK : IsSecondOrderKernel K Kbar) (x : ℝ) :
    (∀ h : ℝ, 0 < h →
      variance (fun ω => kde X K h ω x) P =
        ((n : ℝ) * h ^ 2)⁻¹ * variance (fun ω => K ((X ⟨0, hn⟩ ω - x) / h)) P) ∧
    (ContinuousAt f x →
      Tendsto (fun h => (n : ℝ) * h * variance (fun ω => kde X K h ω x) P)
        (𝓝[>] 0) (𝓝 (f x * kernelRoughness K))) := by
  refine ⟨fun h hh => theorem_17_2_part1 hn hX hh hs hK x, fun hcont => ?_⟩
  exact theorem_17_2_part2_of_bounded_density (ι := ℝ) (l := 𝓝[>] 0) (Ω := fun _ => Ω)
    (P := fun _ => P)
    (m := fun _ => n) (X := fun _ => X) (h := id)
    (Eventually.of_forall fun _ => hn) (Eventually.of_forall fun _ => hX)
    (Eventually.of_forall fun _ => hs) hf hf0 hf1 hfb hK hcont
    self_mem_nhdsWithin (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)

end Hansen_PSE.Ch17
