import Hansen_PSE.Ch15.PositivePartDominance
import Mathlib.Probability.CDF

/-!
PSE Chapter 15, Part 5: Exact Risk of the Positive-Part James-Stein Estimator.

Formalizes Section 15.7 (Theorem 15.7) of Hansen (2022):
- `multivariateGaussian_quadForm_eq_zero`: level spheres `{Q(x) = a}` are `N`-null,
- `theorem_15_7_part_a`: equation (15.11) for `risk(jsPlus)` via `theorem_15_4_lipschitz`,
- `theorem_15_7_part_b`: closed-form CDF and convergent Poisson-mixture series expression via
  `result_15_9_noncentral_chi_square_density` and `result_15_9_inverse_central_chi_square_moment`,
- `theorem_15_7`: conjunction of parts (a) and (b).
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Real Matrix
open Hansen_PSE.Common
open scoped ENNReal NNReal Topology Nat RealInnerProductSpace MatrixOrder

namespace Hansen_PSE.Ch15

/-! ### Theorem 15.7 (Exact Positive-Part James-Stein Risk) -/

/-- PSE Theorem 15.7.
Any level sphere `{x | quadForm V x = a}` has measure zero under `multivariateGaussian θ V`
when `1 ≤ K` and `V.PosDef`. -/
theorem multivariateGaussian_quadForm_eq_zero {K : ℕ} (hK : 1 ≤ K)
    {V : Matrix (Fin K) (Fin K) ℝ} (hV : V.PosDef) (θ : EuclideanSpace ℝ (Fin K)) (a : ℝ) :
    (multivariateGaussian θ V) {x | quadForm V x = a} = 0 := by
  set lam := noncentrality V θ
  have hlam : 0 ≤ lam := noncentrality_nonneg hV θ
  have hQ_meas : Measurable (quadForm V) := by
    unfold quadForm
    exact Continuous.measurable (continuous_id.inner (Matrix.toEuclideanCLM (𝕜 := ℝ) V⁻¹).continuous)
  have hmap : (multivariateGaussian θ V).map (quadForm V) =
      StatLean.HypothesisTesting.noncentralChiSquared K lam.toNNReal :=
    StatLean.HypothesisTesting.multivariateGaussian_map_inner_inv_eq_noncentralChiSquared hV θ
  have hpre : {x : EuclideanSpace ℝ (Fin K) | quadForm V x = a} = quadForm V ⁻¹' {a} := rfl
  rw [hpre, ← Measure.map_apply hQ_meas (measurableSet_singleton a),
    hmap, noncentralChiSquared_eq_withDensity_ncChiSqDensity hK hlam]
  exact withDensity_absolutelyContinuous volume _ (measure_singleton a)

/-- PSE Theorem 15.7.
Part (a) (equation (15.11)): exact integral formula for the positive-part James-Stein risk
without CDFs:
`risk(jsPlus) = risk(js) - ∫_{Q(x) < K - 2} (2 K - Q(x) - (K - 2)² / Q(x)) dN`. -/
theorem theorem_15_7_part_a {K : ℕ} (hK : 3 ≤ K) {V : Matrix (Fin K) (Fin K) ℝ} (hV : V.PosDef)
    (θ : EuclideanSpace ℝ (Fin K)) :
    let N := multivariateGaussian θ V
    (∫ x, wloss V θ (jsPlus V x) ∂N) =
      (∫ x, wloss V θ (js V x) ∂N) -
        ∫ x, {x | quadForm V x < (K : ℝ) - 2}.indicator
          (fun x => 2 * (K : ℝ) - quadForm V x - ((K : ℝ) - 2) ^ 2 / quadForm V x) x ∂N := by
  intro N
  set c : ℝ := (K : ℝ) - 2
  have hc : 0 < c := by
    have : (3 : ℝ) ≤ K := by exact_mod_cast hK
    dsimp only [c]; linarith
  let Vinv := Matrix.toEuclideanCLM (𝕜 := ℝ) V⁻¹
  have hVinv_mat_sa : IsSelfAdjoint V⁻¹ := hV.inv.isHermitian
  set_option backward.isDefEq.respectTransparency false in
  have hVinv_sa : IsSelfAdjoint Vinv := hVinv_mat_sa.map (Matrix.toEuclideanCLM (𝕜 := ℝ))
  have hsymm : ∀ u v : EuclideanSpace ℝ (Fin K), ⟪u, Vinv v⟫ = ⟪v, Vinv u⟫ := fun u v => by
    have h := ContinuousLinearMap.adjoint_inner_left Vinv u v
    rw [hVinv_sa.adjoint_eq] at h
    rw [← h, real_inner_comm]
  obtain ⟨L_cap, hLip_cap⟩ := exists_lipschitzWith_gCap hV hc
  obtain ⟨hint_stein_cap, hstein_cap⟩ := theorem_15_4_lipschitz hV θ hLip_cap
  have hzero_ae : ∀ᵐ x ∂N, x ≠ 0 := by
    rw [ae_iff]
    simpa using multivariateGaussian_singleton_zero (by omega : 1 ≤ K) hV θ
  have hsphere_ae : ∀ᵐ x ∂N, quadForm V x ≠ c := by
    rw [ae_iff]
    have heq : {x : EuclideanSpace ℝ (Fin K) | ¬ quadForm V x ≠ c} = {x | quadForm V x = c} := by
      ext x; simp
    rw [heq]
    exact multivariateGaussian_quadForm_eq_zero (by omega : 1 ≤ K) hV θ c
  have hQ_cont : Continuous (quadForm V) := continuous_id.inner Vinv.continuous
  have htr_ae :
      (fun x : EuclideanSpace ℝ (Fin K) =>
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin K)) (fderiv ℝ (gCap V c) x).toLinearMap) =ᵐ[N]
      fun x => if quadForm V x < c then (K : ℝ) else c ^ 2 / quadForm V x := by
    filter_upwards [hsphere_ae] with x hx_ne
    rcases lt_or_gt_of_ne hx_ne with hlt | hgt
    · rw [ite_eq_left hlt]
      have hopen_in : IsOpen {y : EuclideanSpace ℝ (Fin K) | quadForm V y < c} :=
        isOpen_lt hQ_cont continuous_const
      have hev : gCap V c =ᶠ[𝓝 x] (id : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)) := by
        filter_upwards [hopen_in.mem_nhds hlt] with y hy
        unfold gCap
        exact ite_eq_left hy.le
      rw [hev.fderiv_eq, fderiv_id, trace_clm_eq_sum_apply]
      have h1 : ∀ k : Fin K,
          ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin K))) (EuclideanSpace.single k 1)) k = 1 :=
        fun k => by simp
      simp_rw [h1]
      simp
    · rw [ite_eq_right (not_lt.mpr hgt.le)]
      have hopen_out : IsOpen {y : EuclideanSpace ℝ (Fin K) | c < quadForm V y} :=
        isOpen_lt continuous_const hQ_cont
      have hqx_pos : 0 < quadForm V x := lt_trans hc hgt
      have hqx_ne : quadForm V x + 0 ≠ 0 := by rw [add_zero]; exact hqx_pos.ne'
      obtain ⟨hfd0, htr0⟩ := hasFDerivAt_and_trace_inv_quadForm_add_smul hV hqx_ne
      have hfd_c : HasFDerivAt
          (fun y : EuclideanSpace ℝ (Fin K) => c • ((quadForm V y + 0)⁻¹ • y))
          (c • ((quadForm V x + 0)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin K)) -
            (2 / (quadForm V x + 0) ^ 2) • (innerSL ℝ (Vinv x)).smulRight x)) x :=
        hfd0.const_smul c
      have hev : gCap V c =ᶠ[𝓝 x]
          fun y : EuclideanSpace ℝ (Fin K) => c • ((quadForm V y + 0)⁻¹ • y) := by
        filter_upwards [hopen_out.mem_nhds hgt] with y hy
        unfold gCap
        rw [ite_eq_right (not_le.mpr hy), add_zero, smul_smul, div_eq_mul_inv]
      have hfd_gCap : HasFDerivAt (gCap V c) _ x := hfd_c.congr_of_eventuallyEq hev
      rw [hfd_gCap.fderiv, ContinuousLinearMap.toLinearMap_smul, LinearMap.map_smul, htr0, add_zero,
        smul_eq_mul]
      have hd : c = (K : ℝ) - 2 := rfl
      have hq_ne : quadForm V x ≠ 0 := hqx_pos.ne'
      rw [hd]
      field_simp [hq_ne]
  obtain ⟨hint_invQ, _, _, _⟩ := integrable_and_hasSum_invQuadMoment hK hV θ
  have hA_id : Assumption15_1 N θ V id :=
    Assumption15_1.of_hasLaw_multivariateGaussian hV ⟨aemeasurable_id, Measure.map_id⟩
  have hint_wloss_x : Integrable (fun x => wloss V θ x) N :=
    (result_15_2_weighted_bias_variance hV θ hA_id.memLp).1
  have hmse_id : ∫ x, wloss V θ x ∂N = (K : ℝ) := theorem_15_1 hA_id
  have hwloss_expand : ∀ x : EuclideanSpace ℝ (Fin K),
      wloss V θ (jsPlus V x) =
        wloss V θ x - 2 * ⟪gCap V c x, Vinv (x - θ)⟫ + quadForm V (gCap V c x) := by
    intro x
    rw [jsPlus_eq_sub_gCap hV hK x]
    have hsub : x - gCap V c x - θ = (x - θ) - gCap V c x := by abel
    unfold wloss
    rw [hsub]
    unfold quadForm
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hsymm (x - θ) (gCap V c x)]
    ring
  have hQ_gCap_le : ∀ x : EuclideanSpace ℝ (Fin K), 0 ≤ quadForm V (gCap V c x) ∧
      quadForm V (gCap V c x) ≤ c := by
    intro x
    refine ⟨quadForm_nonneg hV _, ?_⟩
    unfold gCap
    by_cases hle : quadForm V x ≤ c
    · rw [ite_eq_left hle]; exact hle
    · rw [ite_eq_right hle, quadForm_smul]
      have hgt : c < quadForm V x := not_le.mp hle
      have hqx : 0 < quadForm V x := lt_trans hc hgt
      have hval : (c / quadForm V x) ^ 2 * quadForm V x = c * (c / quadForm V x) := by
        field_simp [hqx.ne']
      rw [hval]
      exact mul_le_of_le_one_right hc.le ((div_le_one hqx).mpr hgt.le)
  have hint_Q_gCap : Integrable (fun x => quadForm V (gCap V c x)) N := by
    have hcont : Continuous (fun x => quadForm V (gCap V c x)) :=
      hLip_cap.continuous.inner (Vinv.continuous.comp hLip_cap.continuous)
    refine (integrable_const c).mono' hcont.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hQ_gCap_le x).1]
    exact (hQ_gCap_le x).2
  have hint_diff1 : Integrable (fun x => wloss V θ x - 2 * ⟪gCap V c x, Vinv (x - θ)⟫) N :=
    hint_wloss_x.sub (hint_stein_cap.const_mul 2)
  have hlhs_eval : (∫ x, wloss V θ (jsPlus V x) ∂N) =
      (K : ℝ) - 2 * (∫ x, (if quadForm V x < c then (K : ℝ) else c ^ 2 / quadForm V x) ∂N) +
        (∫ x, quadForm V (gCap V c x) ∂N) := by
    have hexp_fn : (fun x => wloss V θ (jsPlus V x)) =
        fun x => (wloss V θ x - 2 * ⟪gCap V c x, Vinv (x - θ)⟫) + quadForm V (gCap V c x) :=
      funext hwloss_expand
    rw [hexp_fn, integral_add hint_diff1 hint_Q_gCap,
      integral_sub hint_wloss_x (hint_stein_cap.const_mul 2),
      integral_const_mul, hmse_id, hstein_cap, integral_congr_ae htr_ae]
  let S_lt : Set (EuclideanSpace ℝ (Fin K)) := {x | quadForm V x < c}
  have hS_lt_meas : MeasurableSet S_lt := (isOpen_lt hQ_cont continuous_const).measurableSet
  have hint_tr_rhs : Integrable
      (fun x : EuclideanSpace ℝ (Fin K) => if quadForm V x < c then (K : ℝ) else c ^ 2 / quadForm V x) N := by
    have hm : Measurable
        (fun x : EuclideanSpace ℝ (Fin K) => if quadForm V x < c then (K : ℝ) else c ^ 2 / quadForm V x) :=
      Measurable.ite hS_lt_meas measurable_const (measurable_const.div hQ_cont.measurable)
    have hdom : Integrable (fun x => (K : ℝ) + c ^ 2 * (quadForm V x)⁻¹) N :=
      (integrable_const (K : ℝ)).fun_add (hint_invQ.const_mul (c ^ 2))
    refine hdom.mono' hm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    by_cases hlt : quadForm V x < c
    · rw [ite_eq_left hlt, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg K)]
      have hnn : 0 ≤ c ^ 2 * (quadForm V x)⁻¹ :=
        mul_nonneg (sq_nonneg c) (inv_nonneg.mpr (quadForm_nonneg hV x))
      linarith
    · rw [ite_eq_right hlt, Real.norm_eq_abs, div_eq_mul_inv,
        abs_of_nonneg (mul_nonneg (sq_nonneg c) (inv_nonneg.mpr (quadForm_nonneg hV x)))]
      linarith [Nat.cast_nonneg (α := ℝ) K]
  let indFn : EuclideanSpace ℝ (Fin K) → ℝ :=
    S_lt.indicator (fun x => 2 * (K : ℝ) - quadForm V x - c ^ 2 / quadForm V x)
  have hint_indFn : Integrable indFn N := by
    have hm : Measurable indFn :=
      Measurable.indicator
        ((measurable_const.sub hQ_cont.measurable).sub (measurable_const.div hQ_cont.measurable))
        hS_lt_meas
    have hdom : Integrable (fun x => (2 * (K : ℝ) + c) + c ^ 2 * (quadForm V x)⁻¹) N :=
      (integrable_const (2 * (K : ℝ) + c)).fun_add (hint_invQ.const_mul (c ^ 2))
    refine hdom.mono' hm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    dsimp only [indFn]
    by_cases hx : x ∈ S_lt
    · rw [indicator_of_mem hx, Real.norm_eq_abs, div_eq_mul_inv]
      have hqx_nn : 0 ≤ quadForm V x := quadForm_nonneg hV x
      have hqx_lt : quadForm V x < c := hx
      have hmul_nn : 0 ≤ c ^ 2 * (quadForm V x)⁻¹ :=
        mul_nonneg (sq_nonneg c) (inv_nonneg.mpr hqx_nn)
      have hKr : (0 : ℝ) ≤ K := Nat.cast_nonneg K
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [indicator_of_notMem hx, norm_zero]
      have hnn : 0 ≤ c ^ 2 * (quadForm V x)⁻¹ :=
        mul_nonneg (sq_nonneg c) (inv_nonneg.mpr (quadForm_nonneg hV x))
      linarith [Nat.cast_nonneg (α := ℝ) K]
  have hcomb_ae :
      (fun x => -2 * (if quadForm V x < c then (K : ℝ) else c ^ 2 / quadForm V x) +
        quadForm V (gCap V c x)) =ᵐ[N]
      fun x => -(c ^ 2) * (quadForm V x)⁻¹ - indFn x := by
    filter_upwards [hzero_ae, hsphere_ae] with x hx0 hxc
    have hqx : 0 < quadForm V x := quadForm_pos hV hx0
    rcases lt_or_gt_of_ne hxc with hlt | hgt
    · have hxS : x ∈ S_lt := hlt
      dsimp only [indFn]
      rw [ite_eq_left hlt, indicator_of_mem hxS]
      unfold gCap
      rw [ite_eq_left hlt.le, div_eq_mul_inv]
      ring
    · have hxS : x ∉ S_lt := not_lt.mpr hgt.le
      dsimp only [indFn]
      rw [ite_eq_right (not_lt.mpr hgt.le), indicator_of_notMem hxS, sub_zero]
      unfold gCap
      rw [ite_eq_right (not_le.mpr hgt), quadForm_smul]
      field_simp [hqx.ne']
      ring
  have hint_comb_lhs :
      (∫ x, (-2 * (if quadForm V x < c then (K : ℝ) else c ^ 2 / quadForm V x) +
        quadForm V (gCap V c x)) ∂N) =
      -2 * (∫ x, (if quadForm V x < c then (K : ℝ) else c ^ 2 / quadForm V x) ∂N) +
        (∫ x, quadForm V (gCap V c x) ∂N) := by
    rw [integral_add (hint_tr_rhs.const_mul (-2)) hint_Q_gCap, integral_const_mul]
  have hint_comb_rhs :
      (∫ x, (-(c ^ 2) * (quadForm V x)⁻¹ - indFn x) ∂N) =
      -(c ^ 2 * invQuadMoment V θ) - ∫ x, indFn x ∂N := by
    rw [integral_sub (hint_invQ.const_mul (-(c ^ 2))) hint_indFn, integral_const_mul, neg_mul]
    rfl
  have hjs_val : (∫ x, wloss V θ (js V x) ∂N) = (K : ℝ) - c ^ 2 * invQuadMoment V θ :=
    (theorem_15_3 hK hV θ c).2.2.2.2
  have heq_comb := (integral_congr_ae hcomb_ae)
  rw [hint_comb_lhs, hint_comb_rhs] at heq_comb
  linarith [hlhs_eval, heq_comb, hjs_val]

private lemma measurable_ncChiSqDensity {r : ℕ} (hr : 1 ≤ r) {lam : ℝ} (hlam : 0 ≤ lam) :
    Measurable (ncChiSqDensity r lam) := by
  refine measurable_of_tendsto_metrizable
    (f := fun n x => ∑ i ∈ Finset.range n,
      poissonWeight lam i * gammaPDFReal (((r : ℝ) + 2 * (i : ℝ)) / 2) (1 / 2) x)
    (fun n => Finset.measurable_sum _ fun i _ =>
      measurable_const.mul (measurable_gammaPDFReal _ _)) ?_
  rw [tendsto_pi_nhds]
  intro x
  exact (summable_ncChiSqDensity hr hlam x).hasSum.tendsto_sum_nat

private lemma cdf_noncentralChiSquared_eq_integral_Ioc {r : ℕ} (hr : 1 ≤ r)
    {lam : ℝ} (hlam : 0 ≤ lam) {c : ℝ} (hc : 0 ≤ c) :
    IntegrableOn (ncChiSqDensity r lam) (Ioc 0 c) volume ∧
      ProbabilityTheory.cdf (StatLean.HypothesisTesting.noncentralChiSquared r lam.toNNReal) c =
        ∫ q in Ioc 0 c, ncChiSqDensity r lam q ∂volume := by
  let ν := StatLean.HypothesisTesting.noncentralChiSquared r lam.toNNReal
  have hr0 : 0 < r := by omega
  have hnn : ∀ q : ℝ, 0 ≤ ncChiSqDensity r lam q := fun q =>
    tsum_nonneg fun i => mul_nonneg (poissonWeight_nonneg hlam i)
      (gammaPDFReal_nonneg (by positivity) (by norm_num) q)
  have hm_dens : Measurable (ncChiSqDensity r lam) := measurable_ncChiSqDensity hr hlam
  have hwd := noncentralChiSquared_eq_withDensity_ncChiSqDensity hr hlam
  have hIic0 : ν (Iic 0) = 0 := by
    dsimp only [ν]
    rw [noncentralChiSquared_eq_poisson_bind_chiSquared hr0 lam.toNNReal,
      Measure.bind_apply measurableSet_Iic Measurable.of_discrete.aemeasurable]
    have h0 : ∀ i : ℕ, StatLean.MultipleTesting.chiSquared (r + 2 * i) (Iic 0) = 0 :=
      fun i => chiSqReal_Iic_zero (by exact_mod_cast (by omega : 0 < r + 2 * i))
    simp_rw [h0]
    exact lintegral_zero
  have hIic_eq : ν (Iic c) = ν (Ioc 0 c) := by
    rw [← Iic_union_Ioc_eq_Iic hc,
      measure_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc, hIic0, zero_add]
  have hlint_lt : (∫⁻ q in Ioc 0 c, ‖ncChiSqDensity r lam q‖ₑ) < ⊤ := by
    have hen : (∫⁻ q in Ioc 0 c, ‖ncChiSqDensity r lam q‖ₑ) =
        ∫⁻ q in Ioc 0 c, ENNReal.ofReal (ncChiSqDensity r lam q) :=
      setLIntegral_congr_fun measurableSet_Ioc fun q _ => Real.enorm_eq_ofReal (hnn q)
    rw [hen, ← withDensity_apply _ measurableSet_Ioc, ← hwd]
    exact measure_lt_top ν (Ioc 0 c)
  have hint : IntegrableOn (ncChiSqDensity r lam) (Ioc 0 c) volume :=
    ⟨hm_dens.aestronglyMeasurable, hlint_lt⟩
  refine ⟨hint, ?_⟩
  rw [ProbabilityTheory.cdf_eq_real, Measure.real, hIic_eq]
  dsimp only [ν]
  rw [hwd, withDensity_apply _ measurableSet_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn),
    ENNReal.toReal_ofReal (integral_nonneg hnn)]

private lemma cdf_chiSquared_eq_integral_Ioc {m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc : 0 ≤ c) :
    IntegrableOn (gammaPDFReal ((m : ℝ) / 2) (1 / 2)) (Ioc 0 c) volume ∧
      ProbabilityTheory.cdf (StatLean.MultipleTesting.chiSquared m) c =
        ∫ q in Ioc 0 c, gammaPDFReal ((m : ℝ) / 2) (1 / 2) q ∂volume := by
  let μ := StatLean.MultipleTesting.chiSquared m
  have hm_pos : (0 : ℝ) < (m : ℝ) / 2 := by positivity
  have h12 : (0 : ℝ) < 1 / 2 := by norm_num
  have hprob : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (Hansen_PSE.Common.chiSquared m)
    have : NeZero m := ⟨by omega⟩
    infer_instance
  have hnn : ∀ q : ℝ, 0 ≤ gammaPDFReal ((m : ℝ) / 2) (1 / 2) q :=
    fun q => gammaPDFReal_nonneg hm_pos h12 q
  have hIic0 : μ (Iic 0) = 0 := chiSqReal_Iic_zero (by exact_mod_cast (by omega : 0 < m))
  have hIic_eq : μ (Iic c) = μ (Ioc 0 c) := by
    rw [← Iic_union_Ioc_eq_Iic hc,
      measure_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc, hIic0, zero_add]
  have hwd : μ = volume.withDensity (fun q => ENNReal.ofReal (gammaPDFReal ((m : ℝ) / 2) (1 / 2) q)) :=
    rfl
  have hlint_lt : (∫⁻ q in Ioc 0 c, ‖gammaPDFReal ((m : ℝ) / 2) (1 / 2) q‖ₑ) < ⊤ := by
    have hen : (∫⁻ q in Ioc 0 c, ‖gammaPDFReal ((m : ℝ) / 2) (1 / 2) q‖ₑ) =
        ∫⁻ q in Ioc 0 c, ENNReal.ofReal (gammaPDFReal ((m : ℝ) / 2) (1 / 2) q) :=
      setLIntegral_congr_fun measurableSet_Ioc fun q _ => Real.enorm_eq_ofReal (hnn q)
    rw [hen, ← withDensity_apply _ measurableSet_Ioc, ← hwd]
    exact measure_lt_top μ (Ioc 0 c)
  have hint : IntegrableOn (gammaPDFReal ((m : ℝ) / 2) (1 / 2)) (Ioc 0 c) volume :=
    ⟨(measurable_gammaPDFReal _ _).aestronglyMeasurable, hlint_lt⟩
  refine ⟨hint, ?_⟩
  rw [ProbabilityTheory.cdf_eq_real, Measure.real, hIic_eq, hwd,
    withDensity_apply _ measurableSet_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn),
    ENNReal.toReal_ofReal (integral_nonneg hnn)]

/-- PSE Theorem 15.7.
Part (b): closed-form CDF and convergent Poisson-mixture series expression for the positive-part
James-Stein risk when `3 ≤ K` and `V.PosDef`. -/
theorem theorem_15_7_part_b {K : ℕ} (hK : 3 ≤ K) {V : Matrix (Fin K) (Fin K) ℝ} (hV : V.PosDef)
    (θ : EuclideanSpace ℝ (Fin K)) :
    let N := multivariateGaussian θ V
    let lam := noncentrality V θ
    let c := (K : ℝ) - 2
    ∃ S : ℝ,
      HasSum
        (fun i : ℕ =>
          poissonWeight lam i *
            ProbabilityTheory.cdf (StatLean.MultipleTesting.chiSquared (K + 2 * i - 2)) c /
            ((K : ℝ) + 2 * (i : ℝ) - 2)) S ∧
      (∫ x, wloss V θ (jsPlus V x) ∂N) =
        (∫ x, wloss V θ (js V x) ∂N) -
          2 * (K : ℝ) *
            ProbabilityTheory.cdf (StatLean.HypothesisTesting.noncentralChiSquared K lam.toNNReal) c +
          (K : ℝ) *
            ProbabilityTheory.cdf
              (StatLean.HypothesisTesting.noncentralChiSquared (K + 2) lam.toNNReal) c +
          lam *
            ProbabilityTheory.cdf
              (StatLean.HypothesisTesting.noncentralChiSquared (K + 4) lam.toNNReal) c +
          c ^ 2 * S := by
  intro N lam c
  have hc : 0 < c := by
    have : (3 : ℝ) ≤ K := by exact_mod_cast hK
    dsimp only [c]; linarith
  have hlam : 0 ≤ lam := noncentrality_nonneg hV θ
  have hK1 : 1 ≤ K := by omega
  have hK0 : 0 < K := by omega
  let Vinv := Matrix.toEuclideanCLM (𝕜 := ℝ) V⁻¹
  have hQ_cont : Continuous (quadForm V) := continuous_id.inner Vinv.continuous
  have hQ_meas : Measurable (quadForm V) := hQ_cont.measurable
  have hmap : N.map (quadForm V) =
      StatLean.HypothesisTesting.noncentralChiSquared K lam.toNNReal :=
    StatLean.HypothesisTesting.multivariateGaussian_map_inner_inv_eq_noncentralChiSquared hV θ
  let νK := StatLean.HypothesisTesting.noncentralChiSquared K lam.toNNReal
  have hJ_sum := theorem_15_5 hK hV θ
  let termS : ℕ → ℝ := fun i =>
    poissonWeight lam i *
      ProbabilityTheory.cdf (StatLean.MultipleTesting.chiSquared (K + 2 * i - 2)) c /
      ((K : ℝ) + 2 * (i : ℝ) - 2)
  have htermS_nn : ∀ i : ℕ, 0 ≤ termS i := fun i => by
    dsimp only [termS]
    have hden : 0 < (K : ℝ) + 2 * (i : ℝ) - 2 := by
      have : (3 : ℝ) ≤ K := by exact_mod_cast hK
      linarith [Nat.cast_nonneg (α := ℝ) i]
    exact div_nonneg
      (mul_nonneg (poissonWeight_nonneg hlam i) (ProbabilityTheory.cdf_nonneg _ c)) hden.le
  have htermS_le : ∀ i : ℕ, termS i ≤ poissonWeight lam i / ((K : ℝ) + 2 * (i : ℝ) - 2) := fun i => by
    dsimp only [termS]
    have hden : 0 < (K : ℝ) + 2 * (i : ℝ) - 2 := by
      have : (3 : ℝ) ≤ K := by exact_mod_cast hK
      linarith [Nat.cast_nonneg (α := ℝ) i]
    refine div_le_div_of_nonneg_right ?_ hden.le
    calc
      poissonWeight lam i *
          ProbabilityTheory.cdf (StatLean.MultipleTesting.chiSquared (K + 2 * i - 2)) c
        ≤ poissonWeight lam i * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (poissonWeight_nonneg hlam i)
          have hprob : IsProbabilityMeasure (StatLean.MultipleTesting.chiSquared (K + 2 * i - 2)) := by
            change IsProbabilityMeasure (Hansen_PSE.Common.chiSquared (K + 2 * i - 2))
            have : NeZero (K + 2 * i - 2) := ⟨by omega⟩
            infer_instance
          exact ProbabilityTheory.cdf_le_one _ c
      _ = poissonWeight lam i := mul_one _
  have hsummable_S : Summable termS :=
    Summable.of_nonneg_of_le htermS_nn htermS_le hJ_sum.summable
  set S : ℝ := ∑' i : ℕ, termS i
  refine ⟨S, hsummable_S.hasSum, ?_⟩
  rw [theorem_15_7_part_a hK hV θ]
  have hzero_ae : ∀ᵐ x ∂N, x ≠ 0 := by
    rw [ae_iff]
    simpa using multivariateGaussian_singleton_zero hK1 hV θ
  have hsphere_ae : ∀ᵐ x ∂N, quadForm V x ≠ c := by
    rw [ae_iff]
    have heq : {x : EuclideanSpace ℝ (Fin K) | ¬ quadForm V x ≠ c} = {x | quadForm V x = c} := by
      ext x; simp
    rw [heq]
    exact multivariateGaussian_quadForm_eq_zero hK1 hV θ c
  let E_ioc : Set (EuclideanSpace ℝ (Fin K)) := quadForm V ⁻¹' Ioc 0 c
  have hE_meas : MeasurableSet E_ioc := measurableSet_Ioc.preimage hQ_meas
  have hind_ae :
      ({x : EuclideanSpace ℝ (Fin K) | quadForm V x < c}.indicator
        (fun x => 2 * (K : ℝ) - quadForm V x - c ^ 2 / quadForm V x)) =ᵐ[N]
      fun x =>
        (E_ioc.indicator (fun _ => 2 * (K : ℝ)) x -
          E_ioc.indicator (fun x => quadForm V x) x) -
          c ^ 2 * E_ioc.indicator (fun x => (quadForm V x)⁻¹) x := by
    filter_upwards [hzero_ae, hsphere_ae] with x hx0 hxc
    have hqx : 0 < quadForm V x := quadForm_pos hV hx0
    rcases lt_or_gt_of_ne hxc with hlt | hgt
    · have hxL : x ∈ {y : EuclideanSpace ℝ (Fin K) | quadForm V y < c} := hlt
      have hxE : x ∈ E_ioc := ⟨hqx, hlt.le⟩
      rw [indicator_of_mem hxL, indicator_of_mem hxE, indicator_of_mem hxE, indicator_of_mem hxE,
        div_eq_mul_inv]
    · have hxL : x ∉ {y : EuclideanSpace ℝ (Fin K) | quadForm V y < c} := not_lt.mpr hgt.le
      have hxE : x ∉ E_ioc := fun h => (not_le.mpr hgt) h.2
      rw [indicator_of_notMem hxL, indicator_of_notMem hxE, indicator_of_notMem hxE,
        indicator_of_notMem hxE]
      ring
  have hint_p1 : Integrable (E_ioc.indicator (fun _ : EuclideanSpace ℝ (Fin K) => 2 * (K : ℝ))) N :=
    (integrable_const (2 * (K : ℝ))).indicator hE_meas
  have hval_p1 :
      (∫ x, E_ioc.indicator (fun _ => 2 * (K : ℝ)) x ∂N) =
        2 * (K : ℝ) * ProbabilityTheory.cdf νK c := by
    have hcomp : E_ioc.indicator (fun _ : EuclideanSpace ℝ (Fin K) => 2 * (K : ℝ)) =
        fun x => (Ioc 0 c).indicator (fun _ : ℝ => 2 * (K : ℝ)) (quadForm V x) := by
      funext x
      by_cases hx : x ∈ E_ioc
      · have hq : quadForm V x ∈ Ioc 0 c := hx
        simp [hx, hq]
      · have hq : quadForm V x ∉ Ioc 0 c := hx
        simp [hx, hq]
    rw [hcomp, ← integral_map hQ_meas.aemeasurable
      ((measurable_const.indicator measurableSet_Ioc).aestronglyMeasurable), hmap,
      integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_comm]
    obtain ⟨_, _⟩ := cdf_noncentralChiSquared_eq_integral_Ioc hK1 hlam hc.le
    rw [ProbabilityTheory.cdf_eq_real νK c]
    have hIic0 : νK (Iic 0) = 0 := by
      dsimp only [νK]
      rw [noncentralChiSquared_eq_poisson_bind_chiSquared hK0 lam.toNNReal,
        Measure.bind_apply measurableSet_Iic Measurable.of_discrete.aemeasurable]
      have h0 : ∀ i : ℕ, StatLean.MultipleTesting.chiSquared (K + 2 * i) (Iic 0) = 0 :=
        fun i => chiSqReal_Iic_zero (by exact_mod_cast (by omega : 0 < K + 2 * i))
      simp_rw [h0]; exact lintegral_zero
    have hreal_eq : νK.real (Ioc 0 c) = νK.real (Iic c) := by
      simp only [Measure.real, ← Iic_union_Ioc_eq_Iic hc.le,
        measure_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc, hIic0, zero_add]
    rw [hreal_eq]
  have hint_p2 : Integrable (E_ioc.indicator (quadForm V)) N := by
    refine (integrable_const c).mono' (hQ_meas.indicator hE_meas).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ E_ioc
    · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_of_pos hx.1]; exact hx.2
    · rw [indicator_of_notMem hx, norm_zero]; exact hc.le
  have hval_p2 :
      (∫ x, E_ioc.indicator (quadForm V) x ∂N) =
        (K : ℝ) *
          ProbabilityTheory.cdf
            (StatLean.HypothesisTesting.noncentralChiSquared (K + 2) lam.toNNReal) c +
        lam *
          ProbabilityTheory.cdf
            (StatLean.HypothesisTesting.noncentralChiSquared (K + 4) lam.toNNReal) c := by
    have hcomp : E_ioc.indicator (quadForm V) =
        fun x => (Ioc 0 c).indicator id (quadForm V x) := by
      funext x
      by_cases hx : x ∈ E_ioc
      · have hq : quadForm V x ∈ Ioc 0 c := hx
        simp [hx, hq]
      · have hq : quadForm V x ∉ Ioc 0 c := hx
        simp [hx, hq]
    have hwdK := noncentralChiSquared_eq_withDensity_ncChiSqDensity hK1 hlam
    have hgK_meas : Measurable (fun q => ENNReal.ofReal (ncChiSqDensity K lam q)) :=
      (measurable_ncChiSqDensity hK1 hlam).ennreal_ofReal
    have hgK_lt : ∀ᵐ q ∂(volume : Measure ℝ), ENNReal.ofReal (ncChiSqDensity K lam q) < ⊤ :=
      ae_of_all _ fun _ => ENNReal.ofReal_lt_top
    rw [hcomp, ← integral_map hQ_meas.aemeasurable
      ((measurable_id.indicator measurableSet_Ioc).aestronglyMeasurable), hmap,
      hwdK, integral_withDensity_eq_integral_toReal_smul hgK_meas hgK_lt]
    have hind_pull :
        (fun q : ℝ => (ENNReal.ofReal (ncChiSqDensity K lam q)).toReal • (Ioc 0 c).indicator id q) =
          (Ioc 0 c).indicator (fun q => (ENNReal.ofReal (ncChiSqDensity K lam q)).toReal • id q) := by
      funext q
      by_cases hq : q ∈ Ioc 0 c <;> simp [hq]
    rw [hind_pull, integral_indicator measurableSet_Ioc]
    obtain ⟨hint_K2, hcdf_K2⟩ :=
      cdf_noncentralChiSquared_eq_integral_Ioc (r := K + 2) (by omega) hlam hc.le
    obtain ⟨hint_K4, hcdf_K4⟩ :=
      cdf_noncentralChiSquared_eq_integral_Ioc (r := K + 4) (by omega) hlam hc.le
    have hcongr_rec :
        EqOn (fun q : ℝ => (ENNReal.ofReal (ncChiSqDensity K lam q)).toReal • id q)
          (fun q : ℝ => (K : ℝ) * ncChiSqDensity (K + 2) lam q +
            lam * ncChiSqDensity (K + 4) lam q) (Ioc 0 c) := by
      intro q hq
      have hq_pos : 0 < q := hq.1
      have hnnK : 0 ≤ ncChiSqDensity K lam q :=
        tsum_nonneg fun i => mul_nonneg (poissonWeight_nonneg hlam i)
          (gammaPDFReal_nonneg (by positivity) (by norm_num) q)
      dsimp only [id_eq]
      rw [ENNReal.toReal_ofReal hnnK, smul_eq_mul,
        (result_15_9_noncentral_chi_square_density hK1 hlam hq_pos).2]
      field_simp [hq_pos.ne']
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr_rec,
      integral_add (hint_K2.const_mul (K : ℝ)) (hint_K4.const_mul lam),
      integral_const_mul, integral_const_mul, ← hcdf_K2, ← hcdf_K4]
  obtain ⟨hint_invQ, _, _, _⟩ := integrable_and_hasSum_invQuadMoment hK hV θ
  have hint_p3 : Integrable (E_ioc.indicator (fun x => (quadForm V x)⁻¹)) N :=
    hint_invQ.indicator hE_meas
  have hval_p3 : (∫ x, E_ioc.indicator (fun x => (quadForm V x)⁻¹) x ∂N) = S := by
    have hnn_p3 : ∀ x, 0 ≤ E_ioc.indicator (fun x => (quadForm V x)⁻¹) x := fun x =>
      indicator_nonneg (fun y _ => inv_nonneg.mpr (quadForm_nonneg hV y)) x
    have hlint_eq :
        ∫⁻ x, ENNReal.ofReal (E_ioc.indicator (fun x => (quadForm V x)⁻¹) x) ∂N =
          ENNReal.ofReal S := by
      have hcomp_enn :
          (fun x => ENNReal.ofReal (E_ioc.indicator (fun x => (quadForm V x)⁻¹) x)) =
            fun x => (Ioc 0 c).indicator (fun q : ℝ => ENNReal.ofReal q⁻¹) (quadForm V x) := by
        funext x
        by_cases hx : x ∈ E_ioc
        · have hq : quadForm V x ∈ Ioc 0 c := hx
          simp [hx, hq]
        · have hq : quadForm V x ∉ Ioc 0 c := hx
          simp [hx, hq]
      have hm_inv_ind : Measurable ((Ioc 0 c).indicator (fun q : ℝ => ENNReal.ofReal q⁻¹)) :=
        Measurable.indicator (by fun_prop) measurableSet_Ioc
      rw [hcomp_enn,
        ← lintegral_map (f := (Ioc 0 c).indicator (fun q : ℝ => ENNReal.ofReal q⁻¹))
          hm_inv_ind hQ_meas,
        hmap, noncentralChiSquared_eq_poisson_bind_chiSquared hK0 lam.toNNReal,
        Measure.lintegral_bind Measurable.of_discrete.aemeasurable hm_inv_ind.aemeasurable]
      have hinner_i : ∀ i : ℕ,
          (∫⁻ q : ℝ, (Ioc 0 c).indicator (fun q => ENNReal.ofReal q⁻¹) q
            ∂(StatLean.MultipleTesting.chiSquared (K + 2 * i))) =
          ENNReal.ofReal
            (ProbabilityTheory.cdf (StatLean.MultipleTesting.chiSquared (K + 2 * i - 2)) c /
              ((K : ℝ) + 2 * (i : ℝ) - 2)) := by
        intro i
        rw [lintegral_indicator measurableSet_Ioc]
        have hm_ge1 : 1 ≤ K + 2 * i - 2 := by omega
        obtain ⟨hint_m, hcdf_m⟩ := cdf_chiSquared_eq_integral_Ioc hm_ge1 hc.le
        have hwd_chi : StatLean.MultipleTesting.chiSquared (K + 2 * i) =
            volume.withDensity (fun q =>
              ENNReal.ofReal (gammaPDFReal (((K + 2 * i : ℕ) : ℝ) / 2) (1 / 2) q)) := rfl
        have hm_inv : Measurable (fun q : ℝ => ENNReal.ofReal q⁻¹) := by fun_prop
        rw [hwd_chi, setLIntegral_withDensity_eq_setLIntegral_mul _
          (measurable_gammaPDFReal _ _).ennreal_ofReal hm_inv measurableSet_Ioc]
        have hcast_m : ((K + 2 * i - 2 : ℕ) : ℝ) = (K : ℝ) + 2 * (i : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega : 2 ≤ K + 2 * i)]
          push_cast; ring
        have hcast_r : ((K + 2 * i : ℕ) : ℝ) = (K : ℝ) + 2 * (i : ℝ) := by push_cast; ring
        have hr_gt2 : 2 < ((K + 2 * i : ℕ) : ℝ) := by
          have : (3 : ℝ) ≤ K := by exact_mod_cast hK
          rw [hcast_r]; linarith [Nat.cast_nonneg (α := ℝ) i]
        have hcongr_q :
            EqOn (((fun q : ℝ =>
                ENNReal.ofReal (gammaPDFReal (((K + 2 * i : ℕ) : ℝ) / 2) (1 / 2) q)) *
                  fun q : ℝ => ENNReal.ofReal q⁻¹))
              (fun q : ℝ =>
                ENNReal.ofReal (((K : ℝ) + 2 * (i : ℝ) - 2)⁻¹) *
                  ENNReal.ofReal (gammaPDFReal (((K + 2 * i - 2 : ℕ) : ℝ) / 2) (1 / 2) q))
              (Ioc 0 c) := by
          intro q hq
          dsimp only [Pi.mul_apply]
          have hq_pos : 0 < q := hq.1
          have hnn1 : 0 ≤ gammaPDFReal (((K + 2 * i : ℕ) : ℝ) / 2) (1 / 2) q :=
            gammaPDFReal_nonneg (by positivity) (by norm_num) q
          have hden_pos : 0 < (K : ℝ) + 2 * (i : ℝ) - 2 := by linarith [hcast_r]
          rw [← ENNReal.ofReal_mul hnn1, ← ENNReal.ofReal_mul (inv_nonneg.mpr hden_pos.le)]
          congr 1
          rw [mul_comm, gammaPDFReal_chiSq_inv_mul hr_gt2 hq_pos, hcast_m, hcast_r]
        rw [setLIntegral_congr_fun measurableSet_Ioc hcongr_q,
          lintegral_const_mul _ (measurable_gammaPDFReal _ _).ennreal_ofReal,
          ← ofReal_integral_eq_lintegral_ofReal hint_m
            (ae_of_all _ fun q => gammaPDFReal_nonneg (by positivity) (by norm_num) q),
          ← hcdf_m]
        have hden_pos : 0 < (K : ℝ) + 2 * (i : ℝ) - 2 := by linarith [hcast_r]
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hden_pos.le), inv_mul_eq_div]
      simp_rw [hinner_i]
      rw [poissonMeasure, lintegral_sum_measure]
      have hpo : (fun i : ℕ =>
          ∫⁻ a,
            ENNReal.ofReal
              (ProbabilityTheory.cdf (StatLean.MultipleTesting.chiSquared (K + 2 * a - 2)) c /
                ((K : ℝ) + 2 * (a : ℝ) - 2))
            ∂(ENNReal.ofReal (Real.exp (-(lam.toNNReal / 2 : ℝ≥0)) *
              (lam.toNNReal / 2 : ℝ≥0) ^ i / (i ! : ℝ)) • Measure.dirac i)) =
          fun i : ℕ => ENNReal.ofReal (termS i) := by
        ext i
        rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        simp only [termS, poissonWeight, NNReal.coe_div, NNReal.coe_ofNat,
          Real.coe_toNNReal _ hlam, neg_div, mul_div_assoc]
      rw [hpo, ← ENNReal.ofReal_tsum_of_nonneg htermS_nn hsummable_S]
    have h1 := ofReal_integral_eq_lintegral_ofReal hint_p3 (ae_of_all _ hnn_p3)
    rw [hlint_eq] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnn_p3) (tsum_nonneg htermS_nn)).mp h1
  have hint_sub12 : Integrable
      (fun x => E_ioc.indicator (fun _ => 2 * (K : ℝ)) x - E_ioc.indicator (quadForm V) x) N :=
    hint_p1.sub hint_p2
  rw [integral_congr_ae hind_ae, integral_sub hint_sub12 (hint_p3.const_mul (c ^ 2)),
    integral_sub hint_p1 hint_p2, integral_const_mul, hval_p1, hval_p2, hval_p3]
  dsimp only [νK]
  ring

/-- PSE Theorem 15.7.
Exact risk of the positive-part James-Stein estimator (`3 ≤ K`, `V.PosDef`):
(a) equation (15.11) expressing `risk(jsPlus)` in terms of `risk(js)` and the truncated integral
      over `{x | Q(x) < K - 2}`.
(b) closed-form expression in terms of noncentral chi-square CDFs `F_K`, `F_{K+2}`, `F_{K+4}`
      and the convergent Poisson-weighted central chi-square CDF series `S`. -/
theorem theorem_15_7 {K : ℕ} (hK : 3 ≤ K) {V : Matrix (Fin K) (Fin K) ℝ} (hV : V.PosDef)
    (θ : EuclideanSpace ℝ (Fin K)) :
    let N := multivariateGaussian θ V
    let lam := noncentrality V θ
    let c := (K : ℝ) - 2
    ((∫ x, wloss V θ (jsPlus V x) ∂N) =
      (∫ x, wloss V θ (js V x) ∂N) -
        ∫ x, {x | quadForm V x < c}.indicator
          (fun x => 2 * (K : ℝ) - quadForm V x - c ^ 2 / quadForm V x) x ∂N) ∧
    (∃ S : ℝ,
      HasSum
        (fun i : ℕ =>
          poissonWeight lam i *
            ProbabilityTheory.cdf (StatLean.MultipleTesting.chiSquared (K + 2 * i - 2)) c /
            ((K : ℝ) + 2 * (i : ℝ) - 2)) S ∧
      (∫ x, wloss V θ (jsPlus V x) ∂N) =
        (∫ x, wloss V θ (js V x) ∂N) -
          2 * (K : ℝ) *
            ProbabilityTheory.cdf (StatLean.HypothesisTesting.noncentralChiSquared K lam.toNNReal) c +
          (K : ℝ) *
            ProbabilityTheory.cdf
              (StatLean.HypothesisTesting.noncentralChiSquared (K + 2) lam.toNNReal) c +
          lam *
            ProbabilityTheory.cdf
              (StatLean.HypothesisTesting.noncentralChiSquared (K + 4) lam.toNNReal) c +
          c ^ 2 * S) :=
  ⟨theorem_15_7_part_a hK hV θ, theorem_15_7_part_b hK hV θ⟩

end Hansen_PSE.Ch15
