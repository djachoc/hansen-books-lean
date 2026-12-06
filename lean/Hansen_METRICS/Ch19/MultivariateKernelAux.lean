import Hansen_METRICS.Ch19.MultivariateKernelLaws
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Topology.Instances.Matrix

/-! Taylor bounds, coordinate expansions, product-kernel polynomial moments and
convergence-in-probability algebra for the multivariate kernel regression limit. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set AsymptoticStatistics
open scoped Topology ENNReal

namespace Hansen_METRICS.Ch19

/-! ### Local Taylor bounds -/

/-- ECON Proposition 19.1. Second-order Taylor bound at an interior point of a `C²` region. -/
theorem taylor_two_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : E → ℝ}
    {N : Set E} (hN : IsOpen N) {x : E} (hx : x ∈ N) (hm : ContDiffOn ℝ 2 m N)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ w : E, ‖w‖ < δ →
      |m (x + w) - m x - fderiv ℝ m x w - fderiv ℝ (fderiv ℝ m) x w w / 2| ≤ ε * ‖w‖ ^ 2 := by
  have hxN : N ∈ 𝓝 x := hN.mem_nhds hx
  have hc : ContDiffAt ℝ 2 m x := hm.contDiffAt hxN
  have hd1 : ContDiffAt ℝ 1 (fderiv ℝ m) x := hc.fderiv_right (by norm_num)
  have hd2 : HasFDerivAt (fderiv ℝ m) (fderiv ℝ (fderiv ℝ m) x) x :=
    (hd1.differentiableAt one_ne_zero).hasFDerivAt
  have hlo := hd2.isLittleO.def hε
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.mp hlo
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.mem_nhds_iff.mp hxN
  have hdiff : ∀ y ∈ Metric.ball x δ₂, HasFDerivAt m (fderiv ℝ m y) y := fun y hy =>
    (((hm.differentiableOn (by norm_num)) y (hball₂ hy)).differentiableAt
      (hN.mem_nhds (hball₂ hy))).hasFDerivAt
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun w hw => ?_⟩
  set L2 := fderiv ℝ (fderiv ℝ m) x
  let ψ : ℝ → ℝ := fun t => m (x + t • w) - t * fderiv ℝ m x w - t ^ 2 / 2 * L2 w w
  let ψ' : ℝ → ℝ := fun t => fderiv ℝ m (x + t • w) w - fderiv ℝ m x w - t * L2 w w
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, dist (x + t • w) x < min δ₁ δ₂ := by
    intro t ht
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    calc t * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
      _ = ‖w‖ := one_mul _
      _ < _ := hw
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt ψ (ψ' t) (Icc 0 1) t := by
    intro t ht
    have hy : x + t • w ∈ Metric.ball x δ₂ := lt_of_lt_of_le (hseg t ht) (min_le_right _ _)
    have h1 : HasDerivAt (fun s : ℝ => x + s • w) w t := by
      simpa using ((hasDerivAt_id t).smul_const w).const_add x
    have h2 : HasDerivAt (fun s => m (x + s • w)) (fderiv ℝ m (x + t • w) w) t :=
      (hdiff _ hy).comp_hasDerivAt t h1
    have h3 : HasDerivAt (fun s : ℝ => s * fderiv ℝ m x w) (fderiv ℝ m x w) t := by
      simpa using (hasDerivAt_id t).mul_const (fderiv ℝ m x w)
    have h4 : HasDerivAt (fun s : ℝ => s ^ 2 / 2 * L2 w w) (t * L2 w w) t := by
      have := ((hasDerivAt_pow 2 t).div_const 2).mul_const (L2 w w)
      convert this using 1
      push_cast
      ring
    exact ((h2.sub h3).sub h4).hasDerivWithinAt
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1, ‖ψ' t‖ ≤ ε * ‖w‖ ^ 2 := by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
    have hy1 : dist (x + t • w) x < δ₁ := lt_of_lt_of_le (hseg t ht') (min_le_left _ _)
    have hb := hball₁ hy1
    rw [add_sub_cancel_left] at hb
    have heq : ψ' t = (fderiv ℝ m (x + t • w) - fderiv ℝ m x - L2 (t • w)) w := by
      rw [map_smul]
      simp [ψ']
    rw [heq]
    have htw : ‖t • w‖ ≤ ‖w‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le
    calc _ ≤ ‖fderiv ℝ m (x + t • w) - fderiv ℝ m x - L2 (t • w)‖ * ‖w‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ε * ‖t • w‖ * ‖w‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)
      _ ≤ ε * ‖w‖ * ‖w‖ := by gcongr
      _ = ε * ‖w‖ ^ 2 := by ring
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound 1 (by simp)
  have hval : ψ 1 - ψ 0 = m (x + w) - m x - fderiv ℝ m x w - L2 w w / 2 := by
    simp only [ψ, one_smul, zero_smul, add_zero, one_pow, zero_mul, zero_pow two_ne_zero,
      zero_div, one_mul]
    ring
  rw [hval, Real.norm_eq_abs, sub_zero, mul_one] at hmvt
  exact hmvt

/-- ECON Proposition 19.1. First-order Taylor bound at a point of differentiability. -/
theorem taylor_one_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → ℝ}
    {x : E} (hg : DifferentiableAt ℝ g x) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ w : E, ‖w‖ < δ → |g (x + w) - g x - fderiv ℝ g x w| ≤ ε * ‖w‖ := by
  have hlo := hg.hasFDerivAt.isLittleO.def hε
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hlo
  refine ⟨δ, hδ, fun w hw => ?_⟩
  have hd : dist (x + w) x < δ := by rwa [dist_eq_norm, add_sub_cancel_left]
  have := hball hd
  rwa [add_sub_cancel_left, Real.norm_eq_abs] at this

/-! ### Coordinate expansions -/

theorem mvPoint_eq_add {d : ℕ} (h : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) (u : Fin d → ℝ) :
    mvPoint h x u = x + WithLp.toLp 2 (fun j => h j * u j) := by
  ext j
  simp [mvPoint_apply]

theorem norm_toLp_sq_le {d : ℕ} (h : Fin d → ℝ) {u : Fin d → ℝ} {r : ℝ} (hu : ∀ j, |u j| ≤ r) :
    ‖(WithLp.toLp 2 (fun j => h j * u j) : EuclideanSpace ℝ (Fin d))‖ ^ 2 ≤
      r ^ 2 * ∑ j, h j ^ 2 := by
  have := dist_mvPoint_sq_le h 0 hu
  simpa [mvPoint_eq_add, dist_eq_norm] using this

/-- ECON Proposition 19.1. A continuous linear functional in Euclidean coordinates. -/
theorem clm_euclid_apply {d : ℕ} (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    L w = ∑ j, w j * L (EuclideanSpace.basisFun (Fin d) ℝ j) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr w]
  simp [map_sum, map_smul]

/-- ECON Proposition 19.1. A continuous bilinear form in Euclidean coordinates. -/
theorem clm₂_euclid_apply {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    L w w = ∑ j, ∑ l, (w j * w l) * L (EuclideanSpace.basisFun (Fin d) ℝ j)
      (EuclideanSpace.basisFun (Fin d) ℝ l) := by
  rw [clm_euclid_apply (L w) w]
  have hcol (l : Fin d) : L w (EuclideanSpace.basisFun (Fin d) ℝ l) =
      ∑ j, w j * L (EuclideanSpace.basisFun (Fin d) ℝ j) (EuclideanSpace.basisFun (Fin d) ℝ l) :=
    clm_euclid_apply (L.flip (EuclideanSpace.basisFun (Fin d) ℝ l)) w
  simp_rw [hcol, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-! ### Product-kernel polynomial moments -/

theorem kernel19_cap_nonneg {K : ℝ → ℝ} {r B : ℝ} (hK : Kernel19 K r B) : 0 ≤ B :=
  (hK.nonnegative 0).trans (hK.bounded 0)

/-- ECON Proposition 19.1. The product kernel times a function bounded on the box is
integrable. -/
theorem integrable_piKernel_mul {d : ℕ} {K : ℝ → ℝ} {r B : ℝ} (hK : Kernel19 K r B)
    {g : (Fin d → ℝ) → ℝ} (hg : Measurable g) {C : ℝ}
    (hgb : ∀ u, (∀ j, |u j| ≤ r) → |g u| ≤ C) :
    Integrable (fun u => piKernel K u * g u) := by
  have hB := kernel19_cap_nonneg hK
  refine integrable_box (r := r) (B := B ^ d * max C 0) ((piKernel_measurable hK).mul hg)
    (fun u hu => by simp [piKernel_box hK u hu]) (fun u => ?_)
  by_cases hu : ∃ j, r < |u j|
  · rw [piKernel_box hK u hu, zero_mul, norm_zero]
    exact mul_nonneg (pow_nonneg hB _) (le_max_right _ _)
  · push Not at hu
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (piKernel_nonneg hK u), Real.norm_eq_abs]
    exact mul_le_mul (piKernel_le hK u) ((hgb u hu).trans (le_max_left _ _)) (abs_nonneg _)
      (pow_nonneg hB _)

theorem piKernel_linear {d : ℕ} {K : ℝ → ℝ} {r B : ℝ} (hK : Kernel19 K r B) (c : Fin d → ℝ) :
    (∫ u : Fin d → ℝ, piKernel K u * ∑ j, c j * u j) = 0 := by
  have hi (j : Fin d) : Integrable (fun u : Fin d → ℝ => piKernel K u * (c j * u j)) := by
    refine integrable_piKernel_mul hK ((measurable_pi_apply j).const_mul _) (C := |c j| * r)
      (fun u hu => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hu j) (abs_nonneg _)
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ fun j _ => hi j]
  refine Finset.sum_eq_zero fun j _ => ?_
  simp_rw [mul_left_comm (piKernel K _) (c j)]
  rw [integral_const_mul, piKernel_first hK, mul_zero]

theorem piKernel_quadratic {d : ℕ} {K : ℝ → ℝ} {r B : ℝ} (hK : Kernel19 K r B)
    (c : Fin d → Fin d → ℝ) :
    (∫ u : Fin d → ℝ, piKernel K u * ∑ j, ∑ l, c j l * (u j * u l)) = ∑ j, c j j := by
  classical
  have hi (j l : Fin d) :
      Integrable (fun u : Fin d → ℝ => piKernel K u * (c j l * (u j * u l))) := by
    refine integrable_piKernel_mul hK (((measurable_pi_apply j).mul
      (measurable_pi_apply l)).const_mul _) (C := |c j l| * (r * r)) (fun u hu => ?_)
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hu j) (hu l) (abs_nonneg _)
      ((abs_nonneg _).trans (hu j))) (abs_nonneg _)
  have hi' (j : Fin d) : Integrable (fun u : Fin d → ℝ =>
      ∑ l, piKernel K u * (c j l * (u j * u l))) :=
    integrable_finsetSum _ fun l _ => hi j l
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ fun j _ => hi' j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun l _ => hi j l]
  simp_rw [mul_left_comm (piKernel K _) (c j _)]
  simp_rw [integral_const_mul, piKernel_second hK]
  simp

/-- ECON Proposition 19.1. Comparison of two product-kernel integrals by a uniform bound on
the box. -/
theorem piKernel_integral_sub_le {d : ℕ} {K : ℝ → ℝ} {r B : ℝ} (hK : Kernel19 K r B)
    {a c : (Fin d → ℝ) → ℝ} (ha : Integrable (fun u => piKernel K u * a u))
    (hc : Integrable (fun u => piKernel K u * c u)) {η : ℝ}
    (hη : ∀ u, (∀ j, |u j| ≤ r) → |a u - c u| ≤ η) :
    |(∫ u, piKernel K u * a u) - ∫ u, piKernel K u * c u| ≤ η := by
  have hKi : Integrable (fun u : Fin d → ℝ => piKernel K u) :=
    integrable_box (piKernel_measurable hK) (piKernel_box hK) (fun u => by
      rw [Real.norm_eq_abs, abs_of_nonneg (piKernel_nonneg hK u)]; exact piKernel_le hK u)
  rw [← integral_sub ha hc]
  have hle := norm_integral_le_of_norm_le (hKi.mul_const η) (Eventually.of_forall fun u => by
    show ‖piKernel K u * a u - piKernel K u * c u‖ ≤ piKernel K u * η
    by_cases hu : ∃ j, r < |u j|
    · simp [piKernel_box hK u hu]
    · push Not at hu
      rw [← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_nonneg (piKernel_nonneg hK u),
        Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hη u hu) (piKernel_nonneg hK u))
  rw [integral_mul_const, piKernel_mass hK, one_mul, Real.norm_eq_abs] at hle
  exact hle

/-! ### Convergence in probability algebra -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem inMeasure_zero_iff [IsProbabilityMeasure P] {U : ℕ → Ω → ℝ} :
    TendstoInProbZero (fun _ => P) U ↔ TendstoInMeasure P U atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm, TendstoInProbZero]
  simp only [sub_zero]

theorem inMeasure_add {U V : ℕ → Ω → ℝ} {u v : ℝ}
    (hU : TendstoInMeasure P U atTop (fun _ => u)) (hV : TendstoInMeasure P V atTop (fun _ => v)) :
    TendstoInMeasure P (fun n ω => U n ω + V n ω) atTop (fun _ => u + v) := by
  have hp := tendstoInMeasure_pair (E := ℝ) (F := ℝ) hU hV
  have hc : ContinuousAt (fun z : ℝ × ℝ => z.1 + z.2) (u, v) :=
    continuousAt_fst.add continuousAt_snd
  have hr := tendstoInMeasure_continuousAt (E := ℝ × ℝ) (F := ℝ) hp hc
  simpa only using hr

theorem inMeasure_sub {U V : ℕ → Ω → ℝ} {u v : ℝ}
    (hU : TendstoInMeasure P U atTop (fun _ => u)) (hV : TendstoInMeasure P V atTop (fun _ => v)) :
    TendstoInMeasure P (fun n ω => U n ω - V n ω) atTop (fun _ => u - v) := by
  have hp := tendstoInMeasure_pair (E := ℝ) (F := ℝ) hU hV
  have hc : ContinuousAt (fun z : ℝ × ℝ => z.1 - z.2) (u, v) :=
    continuousAt_fst.sub continuousAt_snd
  have hr := tendstoInMeasure_continuousAt (E := ℝ × ℝ) (F := ℝ) hp hc
  simpa only using hr

theorem inMeasure_mul {U V : ℕ → Ω → ℝ} {u v : ℝ}
    (hU : TendstoInMeasure P U atTop (fun _ => u)) (hV : TendstoInMeasure P V atTop (fun _ => v)) :
    TendstoInMeasure P (fun n ω => U n ω * V n ω) atTop (fun _ => u * v) := by
  have hp := tendstoInMeasure_pair (E := ℝ) (F := ℝ) hU hV
  have hc : ContinuousAt (fun z : ℝ × ℝ => z.1 * z.2) (u, v) :=
    continuousAt_fst.mul continuousAt_snd
  have hr := tendstoInMeasure_continuousAt (E := ℝ × ℝ) (F := ℝ) hp hc
  simpa only using hr

theorem inMeasure_div {U V : ℕ → Ω → ℝ} {u v : ℝ} (hv : v ≠ 0)
    (hU : TendstoInMeasure P U atTop (fun _ => u)) (hV : TendstoInMeasure P V atTop (fun _ => v)) :
    TendstoInMeasure P (fun n ω => U n ω / V n ω) atTop (fun _ => u / v) := by
  have hp := tendstoInMeasure_pair (E := ℝ) (F := ℝ) hU hV
  have hc : ContinuousAt (fun z : ℝ × ℝ => z.1 / z.2) (u, v) :=
    continuousAt_fst.div continuousAt_snd hv
  have hr := tendstoInMeasure_continuousAt (E := ℝ × ℝ) (F := ℝ) hp hc
  simpa only using hr

theorem inMeasure_const [IsFiniteMeasure P] {c : ℕ → ℝ} {a : ℝ} (hc : Tendsto c atTop (𝓝 a)) :
    TendstoInMeasure P (fun n (_ : Ω) => c n) atTop (fun _ => a) :=
  tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
    (Eventually.of_forall fun _ => hc)

theorem inMeasure_congr {U V : ℕ → Ω → ℝ} {u : ℝ} (hU : TendstoInMeasure P U atTop (fun _ => u))
    (h : ∀ᶠ n in atTop, ∀ ω, U n ω = V n ω) : TendstoInMeasure P V atTop (fun _ => u) := by
  rw [tendstoInMeasure_iff_dist] at hU ⊢
  intro ε hε
  refine (hU ε hε).congr' ?_
  filter_upwards [h] with n hn
  simp only [hn]

theorem isBoundedInProb_of_tendstoInDistribution [IsProbabilityMeasure P] {U : ℕ → Ω → ℝ}
    {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (hU : TendstoInDistribution U atTop (id : ℝ → ℝ) (fun _ => P) Q)
    (hUm : ∀ n, Measurable (U n)) : IsBoundedInProb (fun _ => P) U := by
  apply isBoundedInProb_of_weakConverges hUm (ν := Q)
  intro g
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hU.tendsto) g
  change Tendsto (fun n => ∫ ω, g ω ∂P.map (U n)) atTop (𝓝 (∫ ω, g ω ∂Q.map id)) at h
  rwa [Measure.map_id] at h

theorem inMeasure_tight_mul [IsProbabilityMeasure P] {T V : ℕ → Ω → ℝ}
    (hT : IsBoundedInProb (fun _ => P) T) (hV : TendstoInMeasure P V atTop (fun _ => 0)) :
    TendstoInMeasure P (fun n ω => T n ω * V n ω) atTop (fun _ => 0) :=
  inMeasure_zero_iff.mp (tendstoInProbZero_of_isBoundedInProb_mul hT (inMeasure_zero_iff.mpr hV))

theorem inMeasure_bounded_mul {V : ℕ → Ω → ℝ} {c : ℕ → ℝ} {C : ℝ}
    (hV : TendstoInMeasure P V atTop (fun _ => 0)) (hc : ∀ᶠ n in atTop, |c n| ≤ C) :
    TendstoInMeasure P (fun n ω => c n * V n ω) atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_dist] at hV ⊢
  intro ε hε
  have hC1 : 0 < |C| + 1 := by positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hV (ε / (|C| + 1)) (by positivity)) (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hc] with n hn
  refine measure_mono fun ω hω => ?_
  simp only [mem_ofPred_eq, Real.dist_eq, sub_zero] at hω ⊢
  rw [abs_mul] at hω
  rw [div_le_iff₀ hC1]
  calc ε ≤ |c n| * |V n ω| := hω
    _ ≤ (|C| + 1) * |V n ω| :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (abs_nonneg _)
    _ = |V n ω| * (|C| + 1) := mul_comm _ _

/-- ECON Proposition 19.1. Two sequences agree off an event whose probability vanishes. -/
theorem inMeasure_of_eq_off {T U V : ℕ → Ω → ℝ} {t c : ℝ}
    (hT : TendstoInMeasure P T atTop (fun _ => t)) (ht : t ≠ 0)
    (hV : TendstoInMeasure P V atTop (fun _ => c))
    (hEq : ∀ᶠ n in atTop, ∀ ω, T n ω ≠ 0 → U n ω = V n ω) :
    TendstoInMeasure P U atTop (fun _ => c) := by
  rw [tendstoInMeasure_iff_dist] at hT hV ⊢
  intro ε hε
  have hlim := (hV ε hε).add (hT |t| (abs_pos.2 ht))
  rw [zero_add] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hEq] with n hn
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  by_cases h0 : T n ω = 0
  · right
    simp [h0, Real.dist_eq]
  · left
    simp only [mem_ofPred_eq] at hω ⊢
    rwa [← hn ω h0]

theorem inMeasure_pi {ι F : Type*} [Fintype ι] [PseudoMetricSpace F]
    {U : ℕ → Ω → ι → F} {u : ι → F}
    (hU : ∀ i, TendstoInMeasure P (fun n ω => U n ω i) atTop (fun _ => u i)) :
    TendstoInMeasure P U atTop (fun _ => u) := by
  have hU' := fun i => tendstoInMeasure_iff_dist.mp (hU i)
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have hlim : Tendsto (fun n => ∑ i, P {ω | ε ≤ dist (U n ω i) (u i)}) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun i _ => hU' i ε hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) (fun n => ?_)
  refine (measure_mono ?_).trans (measure_iUnion_fintype_le _ _)
  intro ω hω
  simp only [mem_ofPred_eq, mem_iUnion] at hω ⊢
  by_contra hno
  push Not at hno
  exact not_lt_of_ge hω ((dist_pi_lt_iff hε).2 hno)

theorem inMeasure_sum {ι : Type*} [Fintype ι] {U : ι → ℕ → Ω → ℝ} {u : ι → ℝ}
    (hU : ∀ i, TendstoInMeasure P (U i) atTop (fun _ => u i)) :
    TendstoInMeasure P (fun n ω => ∑ i, U i n ω) atTop (fun _ => ∑ i, u i) := by
  have hp := inMeasure_pi (U := fun n ω i => U i n ω) hU
  have hc : ContinuousAt (fun v : ι → ℝ => ∑ i, v i) u :=
    (continuous_finsetSum _ fun i _ => continuous_apply i).continuousAt
  exact tendstoInMeasure_continuousAt (E := ι → ℝ) (F := ℝ) hp hc

/-- ECON Proposition 19.1. Entrywise convergence of random matrices gives convergence of
the entries of their inverses at an invertible limit. -/
theorem inMeasure_matrix_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : ℕ → Ω → Matrix ι ι ℝ} {G₀ : Matrix ι ι ℝ} (hdet : G₀.det ≠ 0)
    (hG : ∀ k l, TendstoInMeasure P (fun n ω => G n ω k l) atTop (fun _ => G₀ k l)) (k l : ι) :
    TendstoInMeasure P (fun n ω => (G n ω)⁻¹ k l) atTop (fun _ => G₀⁻¹ k l) := by
  have hp : TendstoInMeasure P (fun n ω => Matrix.of.symm (G n ω)) atTop
      (fun _ => Matrix.of.symm G₀) :=
    inMeasure_pi fun a => inMeasure_pi fun b => by simpa using hG a b
  have hinv : ContinuousAt (Ring.inverse : ℝ → ℝ) G₀.det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hdet
  have hof : Continuous (fun M : ι → ι → ℝ => Matrix.of M) :=
    continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)
  have h2 : Continuous (fun M : Matrix ι ι ℝ => M k l) :=
    (continuous_apply l).comp (continuous_apply k)
  have hc : ContinuousAt (fun M : ι → ι → ℝ => (Matrix.of M)⁻¹ k l) (Matrix.of.symm G₀) := by
    have h1 : ContinuousAt (fun M : Matrix ι ι ℝ => M⁻¹ k l) (Matrix.of (Matrix.of.symm G₀)) := by
      rw [Equiv.apply_symm_apply]
      exact h2.continuousAt.comp (continuousAt_matrix_inv G₀ hinv)
    exact h1.comp hof.continuousAt
  have hr := tendstoInMeasure_continuousAt (E := ι → ι → ℝ) (F := ℝ) hp hc
  simpa only [Equiv.apply_symm_apply] using hr

theorem inMeasure_matrix_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : ℕ → Ω → Matrix ι ι ℝ} {G₀ : Matrix ι ι ℝ}
    (hG : ∀ k l, TendstoInMeasure P (fun n ω => G n ω k l) atTop (fun _ => G₀ k l)) :
    TendstoInMeasure P (fun n ω => (G n ω).det) atTop (fun _ => G₀.det) := by
  have hp : TendstoInMeasure P (fun n ω => Matrix.of.symm (G n ω)) atTop
      (fun _ => Matrix.of.symm G₀) :=
    inMeasure_pi fun a => inMeasure_pi fun b => by simpa using hG a b
  have hof : Continuous (fun M : ι → ι → ℝ => Matrix.of M) :=
    continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)
  have hc : ContinuousAt (fun M : ι → ι → ℝ => (Matrix.of M).det) (Matrix.of.symm G₀) :=
    (continuous_id.matrix_det.comp hof).continuousAt
  have hr := tendstoInMeasure_continuousAt (E := ι → ι → ℝ) (F := ℝ) hp hc
  simpa only [Equiv.apply_symm_apply] using hr

/-- ECON Proposition 19.1. A sequence that is `o(s_n)` is negligible after scaling by a
factor with `A_n s_n` bounded. -/
theorem tendsto_scaled_small {a A s : ℕ → ℝ} {C : ℝ} (hA : ∀ n, 0 ≤ A n)
    (hAs : ∀ᶠ n in atTop, A n * s n ≤ C)
    (ha : ∀ ε > 0, ∀ᶠ n in atTop, |a n| ≤ ε * s n) :
    Tendsto (fun n => A n * a n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hC1 : 0 < |C| + 1 := by positivity
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((ha (δ / (2 * (|C| + 1))) (by positivity)).and hAs)
  refine ⟨N₁, fun n hn => ?_⟩
  obtain ⟨h1, h2⟩ := hN₁ n hn
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (hA n)]
  have hs : 0 ≤ s n := by
    by_contra hneg
    push Not at hneg
    have : |a n| < 0 := by
      calc |a n| ≤ δ / (2 * (|C| + 1)) * s n := h1
        _ < 0 := mul_neg_of_pos_of_neg (by positivity) hneg
    exact absurd this (not_lt.mpr (abs_nonneg _))
  calc A n * |a n| ≤ A n * (δ / (2 * (|C| + 1)) * s n) := mul_le_mul_of_nonneg_left h1 (hA n)
    _ = δ / (2 * (|C| + 1)) * (A n * s n) := by ring
    _ ≤ δ / (2 * (|C| + 1)) * (|C| + 1) :=
      mul_le_mul_of_nonneg_left (h2.trans (by linarith [le_abs_self C])) (by positivity)
    _ = δ / 2 := by field_simp
    _ < δ := by linarith

end Hansen_METRICS.Ch19
