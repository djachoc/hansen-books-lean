import Hansen_METRICS.Ch19.ProductKernelMoments
import Hansen_METRICS.Ch19.KernelWeakLaw

/-! Change of variables, integrability and limits for anisotropic product kernels on
Euclidean regressors. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace Hansen_METRICS.Ch19

/-- ECON Proposition 19.1. Coordinatewise scaled offset of a design point from the
evaluation point. -/
def mvOffset {d : ℕ} (h : Fin d → ℝ) (x v : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ :=
  fun j => (v j - x j) / h j

/-- ECON Proposition 19.1. The design point at a coordinatewise scaled offset. -/
def mvPoint {d : ℕ} (h : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) (u : Fin d → ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j => x j + h j * u j)

/-- ECON Proposition 19.1. The unscaled product kernel on plain coordinates. -/
def piKernel {d : ℕ} (K : ℝ → ℝ) (u : Fin d → ℝ) : ℝ := ∏ j, K (u j)

/-- ECON Proposition 19.1. A weight vanishes off the coordinate box of half-width `r`. -/
def BoxSupported {d : ℕ} (r : ℝ) (Φ : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ u, (∃ j, r < |u j|) → Φ u = 0

theorem mvPoint_apply {d : ℕ} (h : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) (u : Fin d → ℝ)
    (j : Fin d) : mvPoint h x u j = x j + h j * u j := rfl

theorem mvOffset_mvPoint {d : ℕ} {h : Fin d → ℝ} (hh : ∀ j, h j ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) (u : Fin d → ℝ) : mvOffset h x (mvPoint h x u) = u := by
  funext j
  simp only [mvOffset, mvPoint_apply]
  field_simp [hh j]
  ring

theorem mvPoint_mvOffset {d : ℕ} {h : Fin d → ℝ} (hh : ∀ j, h j ≠ 0)
    (x v : EuclideanSpace ℝ (Fin d)) : mvPoint h x (mvOffset h x v) = v := by
  ext j
  simp only [mvOffset, mvPoint_apply]
  field_simp [hh j]
  ring

theorem measurable_mvOffset {d : ℕ} (h : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (mvOffset h x) := by
  apply Measurable.of_eval
  intro j
  have hj : Measurable (fun v : EuclideanSpace ℝ (Fin d) => v j) :=
    (PiLp.continuous_apply 2 _ j).measurable
  exact (hj.sub_const _).div_const _

theorem measurable_mvPoint {d : ℕ} (h : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (mvPoint h x) := by
  have hc : Continuous (mvPoint h x) := by
    apply (PiLp.continuous_toLp 2 _).comp
    exact continuous_pi fun j => continuous_const.add (continuous_const.mul (continuous_apply j))
  exact hc.measurable

theorem dist_mvPoint_sq {d : ℕ} (h : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (u : Fin d → ℝ) : dist (mvPoint h x u) x ^ 2 = ∑ j, (h j * u j) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.dist_eq, mvPoint_apply, sq_abs]
  ring

theorem dist_mvPoint_sq_le {d : ℕ} (h : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d))
    {u : Fin d → ℝ} {r : ℝ} (hu : ∀ j, |u j| ≤ r) :
    dist (mvPoint h x u) x ^ 2 ≤ r ^ 2 * ∑ j, h j ^ 2 := by
  rw [dist_mvPoint_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_pow, mul_comm (r ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [← sq_abs (u j)]
  exact pow_le_pow_left₀ (abs_nonneg _) (hu j) 2

theorem tendsto_mvPoint {d : ℕ} {h : ℕ → Fin d → ℝ} (h0 : ∀ j, Tendsto (fun n => h n j) atTop (𝓝 0))
    (x : EuclideanSpace ℝ (Fin d)) (u : Fin d → ℝ) :
    Tendsto (fun n => mvPoint (h n) x u) atTop (𝓝 x) := by
  have hT : Tendsto (fun n => (fun j => x j + h n j * u j)) atTop (𝓝 (fun j => x j)) := by
    rw [tendsto_pi_nhds]
    intro j
    simpa using tendsto_const_nhds.add ((h0 j).mul_const (u j))
  exact ((PiLp.continuous_toLp 2 _).tendsto _).comp hT

/-- ECON Proposition 19.1. The squared bandwidth sum tends to zero. -/
theorem tendsto_bandwidth_sq_sum {d : ℕ} {h : ℕ → Fin d → ℝ}
    (h0 : ∀ j, Tendsto (fun n => h n j) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ j, h n j ^ 2) atTop (𝓝 0) := by
  have := tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun j _ => (h0 j).pow 2
  simpa using this

/-- ECON Proposition 19.1. Box points are uniformly close to the evaluation point for small bandwidths. -/
theorem eventually_box_close {d : ℕ} {h : ℕ → Fin d → ℝ}
    (h0 : ∀ j, Tendsto (fun n => h n j) atTop (𝓝 0)) (x : EuclideanSpace ℝ (Fin d))
    (r : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ u : Fin d → ℝ, (∀ j, |u j| ≤ r) → dist (mvPoint (h n) x u) x < δ := by
  have hs := tendsto_bandwidth_sq_sum h0
  have hlim : Tendsto (fun n => r ^ 2 * ∑ j, h n j ^ 2) atTop (𝓝 0) := by
    simpa using hs.const_mul (r ^ 2)
  filter_upwards [hlim.eventually (gt_mem_nhds (pow_pos hδ 2))] with n hn u hu
  have h1 := (dist_mvPoint_sq_le (h n) x hu).trans_lt hn
  exact lt_of_pow_lt_pow_left₀ 2 hδ.le h1

theorem eventually_box_mem {d : ℕ} {h : ℕ → Fin d → ℝ}
    (h0 : ∀ j, Tendsto (fun n => h n j) atTop (𝓝 0)) {x : EuclideanSpace ℝ (Fin d)}
    {N : Set (EuclideanSpace ℝ (Fin d))} (hN : N ∈ 𝓝 x) (r : ℝ) :
    ∀ᶠ n in atTop, ∀ u : Fin d → ℝ, (∀ j, |u j| ≤ r) → mvPoint (h n) x u ∈ N := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hN
  filter_upwards [eventually_box_close h0 x r hδ] with n hn u hu
  exact hball (hn u hu)

theorem not_box_of_ne {d : ℕ} {r : ℝ} {Φ : (Fin d → ℝ) → ℝ} (hs : BoxSupported r Φ)
    {u : Fin d → ℝ} (hu : Φ u ≠ 0) : ∀ j, |u j| ≤ r := by
  intro j
  by_contra hj
  exact hu (hs u ⟨j, lt_of_not_ge hj⟩)

/-- ECON Proposition 19.1. A bounded measurable box-supported weight is integrable. -/
theorem integrable_box {d : ℕ} {r B : ℝ} {Φ : (Fin d → ℝ) → ℝ} (hΦ : Measurable Φ)
    (hs : BoxSupported r Φ) (hb : ∀ u, ‖Φ u‖ ≤ B) : Integrable Φ := by
  let S : Set (Fin d → ℝ) := Set.pi univ fun _ => Icc (-r) r
  have hS : MeasurableSet S := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hfin : volume S < ⊤ := (isCompact_univ_pi fun _ => isCompact_Icc).measure_lt_top
  have hcut : S.indicator Φ = Φ := by
    funext u
    by_cases hu : u ∈ S
    · simp [hu]
    · have : ∃ j, r < |u j| := by
        by_contra hno
        push Not at hno
        exact hu (fun j _ => abs_le.mp (hno j))
      simp [hu, hs u this]
  have hB : Integrable (S.indicator (fun _ : Fin d → ℝ => B)) :=
    (integrable_indicator_iff hS).mpr (integrableOn_const hfin.ne)
  apply hB.mono' hΦ.aestronglyMeasurable
  rw [← hcut]
  refine Eventually.of_forall fun u => ?_
  by_cases hu : u ∈ S
  · simpa [hu, Real.norm_eq_abs] using hb u
  · simp [hu]

/-- ECON Proposition 19.1. The design expectation of a box-supported weight in scaled coordinates, when the box
image lies in the set on which the design law has the density. -/
theorem mv_mean_with_density {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin d)} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {N : Set (EuclideanSpace ℝ (Fin d))} (hX : Measurable X) (hf : Measurable f)
    (hf0 : ∀ v, 0 ≤ f v)
    (hD : (P.map X).restrict N = (volume.withDensity (fun v => ENNReal.ofReal (f v))).restrict N)
    {Φ : (Fin d → ℝ) → ℝ} (hΦ : Measurable Φ) {h : Fin d → ℝ} (hh : ∀ j, 0 < h j)
    {x : EuclideanSpace ℝ (Fin d)} (hsupp : ∀ u, Φ u ≠ 0 → mvPoint h x u ∈ N) :
    (∫ ω, Φ (mvOffset h x (X ω)) ∂P) = (∏ j, h j) * ∫ u, Φ u * f (mvPoint h x u) := by
  have hh' : ∀ j, h j ≠ 0 := fun j => (hh j).ne'
  let A := fun v => Φ (mvOffset h x v)
  have hA : Measurable A := hΦ.comp (measurable_mvOffset h x)
  have hAN : ∀ v, v ∉ N → A v = 0 := by
    intro v hv
    by_contra hne
    apply hv
    have := hsupp _ hne
    rwa [mvPoint_mvOffset hh'] at this
  let μ := volume.withDensity (fun v : EuclideanSpace ℝ (Fin d) => ENNReal.ofReal (f v))
  have h1 : (∫ ω, A (X ω) ∂P) = ∫ v, A v ∂μ := by
    rw [← integral_map hX.aemeasurable hA.aestronglyMeasurable,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hAN, hD,
      setIntegral_eq_integral_of_forall_compl_eq_zero hAN]
  have h2 : (∫ v, A v ∂μ) = ∫ v, f v * A v := by
    rw [integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) A]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [ENNReal.toReal_ofReal (hf0 v), smul_eq_mul]
  let G : (Fin d → ℝ) → ℝ := fun z => f (WithLp.toLp 2 z) * A (WithLp.toLp 2 z)
  have hG : Measurable G := by
    have ht : Measurable (fun z : Fin d → ℝ => (WithLp.toLp 2 z : EuclideanSpace ℝ (Fin d))) :=
      (PiLp.continuous_toLp 2 _).measurable
    exact (hf.comp ht).mul (hA.comp ht)
  have h3 : (∫ v, f v * A v) = ∫ z, G z := by
    have hm := (PiLp.volume_preserving_ofLp (Fin d)).integral_comp'
      (f := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm) G
    simpa [G] using hm
  have h4 := productKernel_changeOfVariables hh (fun j => x j) hG
  have hpos : 0 < ∏ j, h j := Finset.prod_pos fun j _ => hh j
  have h5 : (∫ z, G z) = (∏ j, h j) * ∫ u : Fin d → ℝ, G (fun j => x j + h j * u j) := by
    rw [h4, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
  have h6 : (fun u : Fin d → ℝ => G (fun j => x j + h j * u j)) =
      fun u : Fin d → ℝ => Φ u * f (mvPoint h x u) := by
    funext u
    change f (mvPoint h x u) * Φ (mvOffset h x (mvPoint h x u)) = _
    rw [mvOffset_mvPoint hh', mul_comm]
  change (∫ ω, A (X ω) ∂P) = _
  rw [h1, h2, h3, h5, h6]

/-- ECON Proposition 19.1. Dominated convergence for a box-supported weight against a function continuous at the
evaluation point. -/
theorem mv_shift_integral_limit {d : ℕ} {r : ℝ} {Φ : (Fin d → ℝ) → ℝ}
    (hΦi : Integrable Φ) (hs : BoxSupported r Φ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g) {x : EuclideanSpace ℝ (Fin d)}
    (hgc : ContinuousAt g x) {h : ℕ → Fin d → ℝ}
    (h0 : ∀ j, Tendsto (fun n => h n j) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ u, Φ u * g (mvPoint (h n) x u)) atTop (𝓝 ((∫ u, Φ u) * g x)) := by
  rw [← integral_mul_const]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun u => ‖Φ u‖ * (|g x| + 1)) (Eventually.of_forall fun n =>
      (hΦi.aestronglyMeasurable.mul (hg.comp (measurable_mvPoint (h n) x)).aestronglyMeasurable))
    ?_ (hΦi.norm.mul_const _) ?_
  · obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp hgc 1 zero_lt_one
    filter_upwards [eventually_box_close h0 x r hδ] with n hn
    refine Eventually.of_forall fun u => ?_
    by_cases hu : Φ u = 0
    · simp [hu]
    have hv := hnear (hn u (not_box_of_ne hs hu))
    rw [Real.dist_eq] at hv
    have htriangle := abs_sub_abs_le_abs_sub (g (mvPoint (h n) x u)) (g x)
    rw [norm_mul, Real.norm_eq_abs (g _)]
    exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
  · refine Eventually.of_forall fun u => ?_
    exact tendsto_const_nhds.mul ((hgc.tendsto).comp (tendsto_mvPoint h0 x u))

/-- ECON Proposition 19.1. Fubini factors plain-coordinate product-kernel monomial moments. -/
theorem piKernel_monomial {d : ℕ} (K : ℝ → ℝ) (a : Fin d → ℕ) (q : ℕ) :
    (∫ u : Fin d → ℝ, (piKernel K u) ^ q * ∏ j, (u j) ^ a j) =
      ∏ j, ∫ v : ℝ, (K v) ^ q * v ^ a j := by
  calc
    _ = ∫ u : Fin d → ℝ, ∏ j, (K (u j)) ^ q * (u j) ^ a j := by
      congr 1
      funext u
      simp only [piKernel, Finset.prod_pow, Finset.prod_mul_distrib]
    _ = _ := integral_fintype_prod_volume_eq_prod (fun (j : Fin d) (v : ℝ) => K v ^ q * v ^ a j)

theorem piKernel_mass {d : ℕ} {K : ℝ → ℝ} {r B : ℝ} (hK : Kernel19 K r B) :
    (∫ u : Fin d → ℝ, piKernel K u) = 1 := by
  simpa [hK.mass] using piKernel_monomial (d := d) K (fun _ => 0) 1

theorem piKernel_first {d : ℕ} {K : ℝ → ℝ} {r B : ℝ} (hK : Kernel19 K r B) (j : Fin d) :
    (∫ u : Fin d → ℝ, piKernel K u * u j) = 0 := by
  classical
  let a : Fin d → ℕ := fun i => if i = j then 1 else 0
  have hmono (u : Fin d → ℝ) : ∏ i, u i ^ a i = u j := by
    rw [Finset.prod_eq_single j]
    · simp [a]
    · intro i _ hij
      simp [a, hij]
    · simp
  simpa only [pow_one, hmono] using (piKernel_monomial K a 1).trans
    (Finset.prod_eq_zero (Finset.mem_univ j) (by simpa [a] using kernel_first_moment hK))

theorem piKernel_second {d : ℕ} {K : ℝ → ℝ} {r B : ℝ} (hK : Kernel19 K r B) (j l : Fin d) :
    (∫ u : Fin d → ℝ, piKernel K u * (u j * u l)) = if j = l then 1 else 0 := by
  classical
  let a (j i : Fin d) : ℕ := if i = j then 1 else 0
  have hmono (j : Fin d) (u : Fin d → ℝ) : ∏ i, u i ^ a j i = u j := by
    rw [Finset.prod_eq_single j]
    · simp [a]
    · intro i _ hij
      simp [a, hij]
    · simp
  have h := piKernel_monomial K (fun i => a j i + a l i) 1
  simp_rw [pow_one, pow_add, Finset.prod_mul_distrib, hmono] at h
  rw [h]
  by_cases hjl : j = l
  · subst l
    simp only [ite_true]
    apply Finset.prod_eq_one
    intro i _
    by_cases hij : i = j
    · subst i
      simpa [a, mul_comm, sq] using hK.second_moment
    · simp [a, hij, hK.mass]
  · simp only [hjl, ite_false]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simpa [a, hjl] using kernel_first_moment hK)

theorem piKernel_roughness {d : ℕ} (K : ℝ → ℝ) :
    (∫ u : Fin d → ℝ, (piKernel K u) ^ 2) = (kernelRoughness K) ^ d := by
  simpa [kernelRoughness] using piKernel_monomial (d := d) K (fun _ => 0) 2

theorem piKernel_nonneg {d : ℕ} {K : ℝ → ℝ} {r B : ℝ} (hK : Kernel19 K r B) (u : Fin d → ℝ) :
    0 ≤ piKernel K u := Finset.prod_nonneg fun _ _ => hK.nonnegative _

theorem piKernel_le {d : ℕ} {K : ℝ → ℝ} {r B : ℝ} (hK : Kernel19 K r B) (u : Fin d → ℝ) :
    piKernel K u ≤ B ^ d := by
  have := Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => hK.nonnegative _)
    (fun j _ => hK.bounded (u j))
  simpa [piKernel] using this

theorem piKernel_measurable {d : ℕ} {K : ℝ → ℝ} {r B : ℝ} (hK : Kernel19 K r B) :
    Measurable (piKernel (d := d) K) := by
  unfold piKernel
  exact Finset.measurable_prod _ fun j _ => hK.measurable.comp (measurable_pi_apply j)

theorem piKernel_box {d : ℕ} {K : ℝ → ℝ} {r B : ℝ} (hK : Kernel19 K r B) :
    BoxSupported r (piKernel (d := d) K) := by
  rintro u ⟨j, hj⟩
  exact Finset.prod_eq_zero (Finset.mem_univ j) (hK.support _ hj)

theorem productKernel19_eq {d : ℕ} (K : ℝ → ℝ) (h : Fin d → ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    productKernel19 K h (fun j => x j) (fun j => v j) = piKernel K (mvOffset h x v) / ∏ j, h j := by
  simp only [productKernel19, piKernel, mvOffset, Finset.prod_div_distrib]

end Hansen_METRICS.Ch19
