import Hansen_PSE.Ch17.PilotBandwidthOffDiag
import StatLean.NonparametricStatistics.ForMathlib.TranslationL2
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Asymptotics.Defs

/-!
PSE Chapter 17, Part 4b: Asymptotic Bias Expansion and MSE-Optimal Pilot Bandwidth.
(Section 17.10)

Formalizes `result_17_10_mse_optimal_pilot_bandwidth`:
1. The `b → 0⁺` asymptotic expectation expansion of `derivRoughnessEst X m b` for any density
   `f ∈ C^(m+1)(ℝ)` with `f^{(k)} ∈ L²(ℝ)` (`k ≤ m + 1`), via polarization of the `L²`
   autocorrelation, difference-quotient Jensen bounds on `[0, 1]`, `L²` translation continuity,
   and Dominated Convergence.
2. Strict positivity and uniqueness of the Jones-Sheather (1991) pilot bandwidth `pilotBandwidth`
   solving the leading bias-cancellation equation (PSE equation (17.19)).
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Real Asymptotics
open StatLean.NonparametricStatistics Hansen_PSE.Ch05
open scoped ENNReal NNReal Topology Nat

namespace Hansen_PSE.Ch17

private lemma sq_setIntegral_Icc_zero_one_le {h : ℝ → ℝ} (hh : Continuous h) :
    (∫ τ in Icc (0 : ℝ) 1, h τ) ^ 2 ≤ ∫ τ in Icc (0 : ℝ) 1, (h τ) ^ 2 := by
  set c := ∫ τ in Icc (0 : ℝ) 1, h τ
  let μI := (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)
  have hi1 : Integrable h μI := hh.continuousOn.integrableOn_compact isCompact_Icc
  have hi2 : Integrable (fun τ => (h τ) ^ 2) μI :=
    (hh.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have hic : Integrable (fun _ : ℝ => c ^ 2) μI :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  have hnn : 0 ≤ ∫ τ, (h τ - c) ^ 2 ∂μI :=
    integral_nonneg fun τ => sq_nonneg _
  have hs1 : ∫ τ, (h τ - c) ^ 2 ∂μI =
      (∫ τ, ((h τ) ^ 2 - 2 * c * h τ) ∂μI) + ∫ _τ, c ^ 2 ∂μI := by
    rw [show (fun τ => (h τ - c) ^ 2) = fun τ => ((h τ) ^ 2 - 2 * c * h τ) + c ^ 2 from by
      ext τ; ring]
    exact integral_add (hi2.sub (hi1.const_mul (2 * c))) hic
  have hs2 : ∫ τ, ((h τ) ^ 2 - 2 * c * h τ) ∂μI =
      (∫ τ, (h τ) ^ 2 ∂μI) - ∫ τ, (2 * c * h τ) ∂μI :=
    integral_sub hi2 (hi1.const_mul (2 * c))
  have hvol1 : (volume : Measure ℝ).real (Icc (0 : ℝ) 1) = 1 := by
    rw [measureReal_def, Real.volume_Icc]
    norm_num
  rw [hs1, hs2, integral_const_mul, show (∫ _τ, c ^ 2 ∂μI) = c ^ 2 from by
    dsimp [μI]; rw [setIntegral_const, hvol1, smul_eq_mul, one_mul]] at hnn
  change c ^ 2 ≤ ∫ τ, (h τ) ^ 2 ∂μI
  change 0 ≤ (∫ τ, (h τ) ^ 2 ∂μI) - 2 * c * c + c ^ 2 at hnn
  nlinarith

private lemma autocorr_second_order_expansion {g : ℝ → ℝ}
    (hg_smooth : ContDiff ℝ 1 g) (hg_L2 : MemLp g 2 volume)
    (hgd_L2 : MemLp (deriv g) 2 volume) :
    (fun b => (∫ u, gaussianPDFReal 0 1 u * (∫ x, g x * g (x + b * u))) -
        ((∫ x, (g x) ^ 2) - (1 / 2) * (∫ x, (deriv g x) ^ 2) * b ^ 2))
      =o[𝓝[>] 0] (fun b => b ^ 2) := by
  let phi0 := gaussianPDFReal 0 1
  let gd := deriv g
  have hgd_cont : Continuous gd := hg_smooth.continuous_deriv le_rfl
  have hg_meas : Measurable g := hg_smooth.continuous.measurable
  have hgd_meas : Measurable gd := hgd_cont.measurable
  set S0 := ∫ x, (g x) ^ 2
  set S1 := ∫ x, (gd x) ^ 2
  have hS1_nn : 0 ≤ S1 := integral_nonneg fun x => sq_nonneg _
  have hshift_g : ∀ t : ℝ, MemLp (fun x => g (x + t)) 2 volume := by
    intro t
    have haesm : AEStronglyMeasurable (fun x => g (x + t)) volume :=
      (hg_meas.comp (measurable_id.add_const t)).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq haesm]
    exact hg_L2.integrable_sq.comp_add_right t
  have hpolar : ∀ t : ℝ,
      ∫ x, g x * g (x + t) = S0 - (1 / 2) * ∫ x, (g (x + t) - g x) ^ 2 := by
    intro t
    have hi_prod : Integrable (fun x => g x * g (x + t)) volume :=
      hg_L2.integrable_mul (hshift_g t)
    have hs1 : ∫ x, (g (x + t) - g x) ^ 2 =
        (∫ x, ((g (x + t)) ^ 2 + (g x) ^ 2)) - ∫ x, 2 * (g x * g (x + t)) := by
      rw [show (fun x => (g (x + t) - g x) ^ 2) =
          fun x => ((g (x + t)) ^ 2 + (g x) ^ 2) - 2 * (g x * g (x + t)) from by ext x; ring]
      exact integral_sub (((hshift_g t).integrable_sq).add hg_L2.integrable_sq)
        (hi_prod.const_mul 2)
    have heq_int : ∫ x, (g (x + t) - g x) ^ 2 =
        2 * S0 - 2 * ∫ x, g x * g (x + t) := by
      rw [hs1, integral_add ((hshift_g t).integrable_sq) hg_L2.integrable_sq,
        integral_const_mul,
        integral_add_right_eq_self (μ := volume) (fun x => (g x) ^ 2) t]
      dsimp [S0]; ring
    linarith
  let Q : ℝ → ℝ := fun t => if t = 0 then S1 else ∫ x, ((g (x + t) - g x) / t) ^ 2
  have hdiff_eq_Q : ∀ t : ℝ, ∫ x, (g (x + t) - g x) ^ 2 = t ^ 2 * Q t := by
    intro t
    by_cases ht : t = 0
    · subst ht; simp [Q]
    · simp only [Q, ht, ↓reduceIte]
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      field_simp [ht]
  have hftc : ∀ {t : ℝ}, t ≠ 0 → ∀ x : ℝ,
      (g (x + t) - g x) / t = ∫ τ in Icc (0 : ℝ) 1, gd (x + τ * t) := by
    intro t ht x
    have hderiv : ∀ τ ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s => g (x + s * t)) (t * gd (x + τ * t)) τ := by
      intro τ _
      have hd_in : HasDerivAt (fun s => x + s * t) t τ := by
        have hd_mul : HasDerivAt (fun s => s * t) (1 * t) τ := (hasDerivAt_id τ).mul_const t
        rw [one_mul] at hd_mul
        have hd_add : HasDerivAt (fun s => x + s * t) (0 + t) τ :=
          (hasDerivAt_const τ x).add hd_mul
        rwa [zero_add] at hd_add
      have hd_out : HasDerivAt g (gd (x + τ * t)) (x + τ * t) :=
        (hg_smooth.differentiable one_ne_zero _).hasDerivAt
      have hd_comp : HasDerivAt (fun s => g (x + s * t)) (gd (x + τ * t) * t) τ :=
        hd_out.comp τ hd_in
      rwa [mul_comm] at hd_comp
    have hcont_t : Continuous (fun τ => t * gd (x + τ * t)) := by fun_prop
    have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont_t.intervalIntegrable 0 1)
    simp only [zero_mul, add_zero, one_mul] at hint_eq
    rw [← hint_eq, intervalIntegral.integral_of_le zero_le_one,
      ← MeasureTheory.integral_Icc_eq_integral_Ioc, integral_const_mul,
      mul_div_cancel_left₀ _ ht]
  have hQ_bounds : ∀ t : ℝ, 0 ≤ Q t ∧ Q t ≤ S1 := by
    intro t
    by_cases ht : t = 0
    · subst ht; simp [Q, hS1_nn]
    · simp only [Q, ht, ↓reduceIte]
      refine ⟨integral_nonneg fun x => sq_nonneg _, ?_⟩
      have hpt_le : ∀ x : ℝ, ((g (x + t) - g x) / t) ^ 2 ≤
          ∫ τ in Icc (0 : ℝ) 1, (gd (x + τ * t)) ^ 2 := by
        intro x
        rw [hftc ht x]
        exact sq_setIntegral_Icc_zero_one_le (by fun_prop)
      let μI := (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)
      have hprod_int : Integrable (Function.uncurry fun x τ => (gd (x + τ * t)) ^ 2)
          (volume.prod μI) := by
        have hm : AEStronglyMeasurable (Function.uncurry fun x τ => (gd (x + τ * t)) ^ 2)
            (volume.prod μI) :=
          ((hgd_meas.comp (measurable_fst.add (measurable_snd.mul_const t))).pow_const 2).aestronglyMeasurable
        rw [integrable_prod_iff' hm]
        refine ⟨ae_of_all _ fun τ => hgd_L2.integrable_sq.comp_add_right (τ * t), ?_⟩
        have hconst_int : Integrable (fun _ : ℝ => S1) μI :=
          continuousOn_const.integrableOn_compact isCompact_Icc
        refine hconst_int.congr (ae_of_all _ fun τ => ?_)
        simp only [Function.uncurry_apply_pair]
        have hnorm_sq : (fun x => ‖gd (x + τ * t) ^ 2‖) = fun x => gd (x + τ * t) ^ 2 := by
          ext x; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        rw [hnorm_sq]
        exact (integral_add_right_eq_self (μ := volume) (fun x => (gd x) ^ 2) (τ * t)).symm
      have hi_lhs : Integrable (fun x => ((g (x + t) - g x) / t) ^ 2) volume := by
        have h := ((hshift_g t).sub hg_L2).integrable_sq.mul_const (t ^ 2)⁻¹
        refine h.congr (ae_of_all _ fun x => ?_); dsimp; ring
      calc ∫ x, ((g (x + t) - g x) / t) ^ 2
          ≤ ∫ x, (∫ τ, (gd (x + τ * t)) ^ 2 ∂μI) :=
            integral_mono hi_lhs hprod_int.integral_prod_left hpt_le
        _ = ∫ τ, (∫ x, (gd (x + τ * t)) ^ 2) ∂μI := integral_integral_swap hprod_int
        _ = ∫ _τ, S1 ∂μI := by
            refine integral_congr_ae (ae_of_all _ fun τ => ?_)
            exact integral_add_right_eq_self (μ := volume) (fun x => (gd x) ^ 2) (τ * t)
        _ = S1 := by
            dsimp [μI]
            rw [setIntegral_const, measureReal_def, Real.volume_Icc]
            norm_num
  have hQ_tendsto : Tendsto Q (𝓝 0) (𝓝 S1) := by
    have hshift_gd : ∀ s : ℝ, MemLp (fun x => gd (x + s)) 2 volume := by
      intro s
      have haesm : AEStronglyMeasurable (fun x => gd (x + s)) volume :=
        (hgd_meas.comp (measurable_id.add_const s)).aestronglyMeasurable
      rw [memLp_two_iff_integrable_sq haesm]
      exact hgd_L2.integrable_sq.comp_add_right s
    let M_tr : ℝ → ℝ := fun s => ∫ x, (gd (x + s) - gd x) ^ 2
    have hM_tendsto : Tendsto M_tr (𝓝 0) (𝓝 0) := by
      have hlin := tendsto_lintegral_sq_sub_translate hgd_meas hgd_L2
      have htr := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlin
      rw [ENNReal.toReal_zero] at htr
      refine htr.congr' (Eventually.of_forall fun s => ?_)
      dsimp only [Function.comp_apply, M_tr]
      have hi_s : Integrable (fun x => (gd (x + s) - gd x) ^ 2) volume :=
        ((hshift_gd s).sub hgd_L2).integrable_sq
      rw [← ofReal_integral_eq_lintegral_ofReal hi_s (ae_of_all _ fun _ => sq_nonneg _),
        ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
    let Δ : ℝ → ℝ := fun t => if t = 0 then 0 else ∫ x, ((g (x + t) - g x) / t - gd x) ^ 2
    have hΔ_tendsto : Tendsto Δ (𝓝 0) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hM_ev := hM_tendsto.eventually (Metric.ball_mem_nhds 0 (half_pos hε))
      rw [Metric.eventually_nhds_iff] at hM_ev
      obtain ⟨δ, hδ_pos, hδ⟩ := hM_ev
      rw [Metric.eventually_nhds_iff]
      refine ⟨δ, hδ_pos, fun t ht_dist => ?_⟩
      rw [Real.dist_eq, sub_zero] at ht_dist ⊢
      by_cases ht : t = 0
      · simp [Δ, ht, hε]
      · simp only [Δ, ht, ↓reduceIte]
        rw [abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
        let μI := (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)
        have hpt_Δ : ∀ x : ℝ,
            ((g (x + t) - g x) / t - gd x) ^ 2 ≤
              ∫ τ, (gd (x + τ * t) - gd x) ^ 2 ∂μI := by
          intro x
          have hsub_const : (g (x + t) - g x) / t - gd x =
              ∫ τ in Icc (0 : ℝ) 1, (gd (x + τ * t) - gd x) := by
            rw [hftc ht x]
            have hi_gd : IntegrableOn (fun τ => gd (x + τ * t)) (Icc (0 : ℝ) 1) volume :=
              (by fun_prop : Continuous (fun τ => gd (x + τ * t))).continuousOn.integrableOn_compact
                isCompact_Icc
            have hi_c : IntegrableOn (fun _ : ℝ => gd x) (Icc (0 : ℝ) 1) volume :=
              continuousOn_const.integrableOn_compact isCompact_Icc
            rw [integral_sub hi_gd hi_c, setIntegral_const, measureReal_def, Real.volume_Icc]
            norm_num
          rw [hsub_const]
          exact sq_setIntegral_Icc_zero_one_le (by fun_prop)
        have hprod_Δ : Integrable (Function.uncurry fun x τ => (gd (x + τ * t) - gd x) ^ 2)
            (volume.prod μI) := by
          have hm_meas : Measurable (Function.uncurry fun x τ => (gd (x + τ * t) - gd x) ^ 2) :=
            (((hgd_meas.comp (measurable_fst.add (measurable_snd.mul_const t))).sub
              (hgd_meas.comp measurable_fst)).pow_const 2)
          rw [integrable_prod_iff' hm_meas.aestronglyMeasurable]
          refine ⟨ae_of_all _ fun τ => ((hshift_gd (τ * t)).sub hgd_L2).integrable_sq, ?_⟩
          have hconst_4 : Integrable (fun _ : ℝ => 4 * S1) μI :=
            continuousOn_const.integrableOn_compact isCompact_Icc
          refine hconst_4.mono' (hm_meas.norm.stronglyMeasurable.integral_prod_left'
            (μ := volume)).aestronglyMeasurable (ae_of_all _ fun τ => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
          simp only [Function.uncurry_apply_pair]
          have hnorm_sq2 : (fun x => ‖(gd (x + τ * t) - gd x) ^ 2‖) =
              fun x => (gd (x + τ * t) - gd x) ^ 2 := by
            ext x; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          rw [hnorm_sq2]
          have hi_a : Integrable (fun x => (gd (x + τ * t) - gd x) ^ 2) volume :=
            ((hshift_gd (τ * t)).sub hgd_L2).integrable_sq
          have hi_b : Integrable (fun x => 2 * (gd (x + τ * t)) ^ 2 + 2 * (gd x) ^ 2) volume :=
            ((hshift_gd (τ * t)).integrable_sq.const_mul 2).add (hgd_L2.integrable_sq.const_mul 2)
          calc ∫ x, (gd (x + τ * t) - gd x) ^ 2
              ≤ ∫ x, (2 * (gd (x + τ * t)) ^ 2 + 2 * (gd x) ^ 2) :=
                integral_mono hi_a hi_b fun x => by
                  nlinarith [sq_nonneg (gd (x + τ * t) + gd x)]
            _ = 4 * S1 := by
                rw [integral_add ((hshift_gd (τ * t)).integrable_sq.const_mul 2)
                  (hgd_L2.integrable_sq.const_mul 2), integral_const_mul, integral_const_mul,
                  integral_add_right_eq_self (μ := volume) (fun x => (gd x) ^ 2) (τ * t)]
                dsimp [S1]; ring
        have hi_dq : MemLp (fun x => (g (x + t) - g x) / t) 2 volume :=
          (((hshift_g t).sub hg_L2).const_mul t⁻¹).ae_eq (ae_of_all _ fun x => by dsimp; ring)
        calc ∫ x, ((g (x + t) - g x) / t - gd x) ^ 2
            ≤ ∫ x, (∫ τ, (gd (x + τ * t) - gd x) ^ 2 ∂μI) :=
              integral_mono (hi_dq.sub hgd_L2).integrable_sq hprod_Δ.integral_prod_left hpt_Δ
          _ = ∫ τ, M_tr (τ * t) ∂μI := integral_integral_swap hprod_Δ
          _ ≤ ∫ _τ, (ε / 2) ∂μI := by
              refine integral_mono_ae hprod_Δ.integral_prod_right (integrable_const _) ?_
              filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
              have hτ_dist : dist (τ * t) 0 < δ := by
                rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg hτ.1]
                calc τ * |t| ≤ 1 * |t| := mul_le_mul_of_nonneg_right hτ.2 (abs_nonneg t)
                  _ = |t| := one_mul _
                  _ < δ := ht_dist
              have hm_lt := hδ hτ_dist
              rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at hm_lt
              exact hm_lt.le
          _ = ε / 2 := by
              dsimp [μI]
              rw [setIntegral_const, measureReal_def, Real.volume_Icc]
              norm_num
          _ < ε := half_lt_self hε
    rw [Metric.tendsto_nhds]
    intro ε hε
    set η := ε / (3 * (S1 + 1))
    have hη_pos : 0 < η := div_pos hε (by positivity)
    set r := ε / (3 * (1 + η⁻¹))
    have hr_pos : 0 < r := div_pos hε (by positivity)
    filter_upwards [hΔ_tendsto.eventually (Metric.ball_mem_nhds 0 hr_pos)] with t ht_Δ
    rw [Real.dist_eq, sub_zero] at ht_Δ
    rw [Real.dist_eq]
    by_cases ht : t = 0
    · simp [Q, ht, hε]
    · have hΔ_nn : 0 ≤ Δ t := by simp only [Δ, ht, ↓reduceIte]; exact integral_nonneg fun _ => sq_nonneg _
      rw [abs_of_nonneg hΔ_nn] at ht_Δ
      have hi_dq : MemLp (fun x => (g (x + t) - g x) / t) 2 volume :=
        (((hshift_g t).sub hg_L2).const_mul t⁻¹).ae_eq (ae_of_all _ fun x => by dsimp; ring)
      let diff_x : ℝ → ℝ := fun x => (g (x + t) - g x) / t - gd x
      have hdiff_L2 : MemLp diff_x 2 volume := hi_dq.sub hgd_L2
      have hcross_int : Integrable (fun x => 2 * gd x * diff_x x) := by
        refine ((hgd_L2.integrable_mul hdiff_L2).const_mul 2).congr (ae_of_all _ fun x => ?_)
        simp only [Pi.mul_apply, gd]; ring
      have hQ_sub : Q t - S1 = Δ t + ∫ x, 2 * gd x * diff_x x := by
        simp only [Q, Δ, ht, ↓reduceIte]
        have hrew : (fun x => ((g (x + t) - g x) / t) ^ 2 - (gd x) ^ 2) =
            fun x => (diff_x x) ^ 2 + 2 * gd x * diff_x x := by
          ext x; dsimp [diff_x]; ring
        rw [← integral_sub hi_dq.integrable_sq hgd_L2.integrable_sq, hrew,
          integral_add hdiff_L2.integrable_sq hcross_int]
      have hcross_le : |∫ x, 2 * gd x * diff_x x| ≤ η * S1 + η⁻¹ * Δ t := by
        have hdom_int : Integrable (fun x => η * (gd x) ^ 2 + η⁻¹ * (diff_x x) ^ 2) :=
          (hgd_L2.integrable_sq.const_mul η).add (hdiff_L2.integrable_sq.const_mul η⁻¹)
        have hpt_young : ∀ x : ℝ, ‖2 * gd x * diff_x x‖ ≤ η * (gd x) ^ 2 + η⁻¹ * (diff_x x) ^ 2 := by
          intro x
          rw [Real.norm_eq_abs]
          have hsη : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη_pos
          have hsq := sq_nonneg (Real.sqrt η * |gd x| - (Real.sqrt η)⁻¹ * |diff_x x|)
          rw [sub_sq, mul_pow, mul_pow, inv_pow, Real.sq_sqrt hη_pos.le, sq_abs, sq_abs] at hsq
          have hcancel : 2 * (Real.sqrt η * |gd x|) * ((Real.sqrt η)⁻¹ * |diff_x x|) =
              2 * |gd x * diff_x x| := by
            rw [abs_mul]; field_simp [hsη.ne']
          rw [hcancel] at hsq
          have habs2 : |2 * gd x * diff_x x| = 2 * |gd x * diff_x x| := by
            rw [mul_assoc, abs_mul, abs_of_pos two_pos]
          linarith
        calc |∫ x, 2 * gd x * diff_x x|
            = ‖∫ x, 2 * gd x * diff_x x‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ x, ‖2 * gd x * diff_x x‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ x, (η * (gd x) ^ 2 + η⁻¹ * (diff_x x) ^ 2) :=
              integral_mono hcross_int.norm hdom_int hpt_young
          _ = η * S1 + η⁻¹ * Δ t := by
              simp only [Δ, ht, ↓reduceIte]
              rw [integral_add (hgd_L2.integrable_sq.const_mul η)
                (hdiff_L2.integrable_sq.const_mul η⁻¹), integral_const_mul, integral_const_mul]
      have habs_le : |Q t - S1| ≤ (1 + η⁻¹) * Δ t + η * S1 := by
        rw [hQ_sub]
        calc |Δ t + ∫ x, 2 * gd x * diff_x x|
            ≤ |Δ t| + |∫ x, 2 * gd x * diff_x x| := abs_add_le _ _
          _ = Δ t + |∫ x, 2 * gd x * diff_x x| := by rw [abs_of_nonneg hΔ_nn]
          _ ≤ Δ t + (η * S1 + η⁻¹ * Δ t) := add_le_add le_rfl hcross_le
          _ = (1 + η⁻¹) * Δ t + η * S1 := by ring
      have h1_lt : (1 + η⁻¹) * Δ t < ε / 3 := by
        have hpos : 0 < 1 + η⁻¹ := by positivity
        calc (1 + η⁻¹) * Δ t < (1 + η⁻¹) * r := mul_lt_mul_of_pos_left ht_Δ hpos
          _ = ε / 3 := by dsimp [r]; field_simp [hpos.ne']
      have h2_le : η * S1 ≤ ε / 3 := by
        calc η * S1 ≤ η * (S1 + 1) := mul_le_mul_of_nonneg_left (by linarith) hη_pos.le
          _ = ε / 3 := by
              dsimp [η]; have hp : S1 + 1 ≠ 0 := by positivity
              field_simp [hp]
      linarith
  have hQ_meas : Measurable Q := by
    have hjoint : Measurable (fun p : ℝ × ℝ => ((g (p.1 + p.2) - g p.1) / p.2) ^ 2) :=
      (((hg_meas.comp (measurable_fst.add measurable_snd)).sub
        (hg_meas.comp measurable_fst)).div measurable_snd).pow_const 2
    have hint_m : Measurable (fun t : ℝ => ∫ x, ((g (x + t) - g x) / t) ^ 2) :=
      (hjoint.stronglyMeasurable.integral_prod_left' (μ := volume)).measurable
    exact Measurable.ite (measurableSet_singleton 0) measurable_const hint_m
  have hu2phi_int : Integrable (fun u => u ^ 2 * phi0 u) volume :=
    integrable_pow_mul_stdNormalPDF 2
  have hu2phi_one : ∫ u, u ^ 2 * phi0 u = 1 := by
    have hv1 : (1 : ℝ≥0) ≠ 0 := by norm_num
    have hm := Hansen_PSE.Ch05.theorem_5_6 1
    rw [integral_gaussianReal_eq_integral_smul hv1] at hm
    rw [show 2 * 1 = 2 by omega] at hm
    have hdf1 : ((2 - 1)‼ : ℕ) = 1 := by decide
    rw [hdf1, Nat.cast_one] at hm
    rw [← hm]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp [phi0]; ring
  have hdct : Tendsto (fun b : ℝ => ∫ u, u ^ 2 * phi0 u * (Q (b * u) - S1)) (𝓝[>] 0) (𝓝 0) := by
    have hlim0 : (0 : ℝ) = ∫ _u : ℝ, (0 : ℝ) := by simp
    rw [hlim0]
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun u => S1 * (u ^ 2 * phi0 u)) ?_ ?_ (hu2phi_int.const_mul S1) ?_
    · filter_upwards [self_mem_nhdsWithin] with b _hb
      exact ((measurable_id.pow_const 2).mul contDiff_stdNormalPDF.continuous.measurable |>.mul
        ((hQ_meas.comp (measurable_const.mul measurable_id)).sub_const S1)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with b _hb
      refine ae_of_all _ fun u => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg u)
        (gaussianPDFReal_nonneg 0 1 u))]
      have hQb := hQ_bounds (b * u)
      have habsQ : |Q (b * u) - S1| ≤ S1 := abs_sub_le_iff.mpr ⟨by linarith [hQb.2], by linarith [hQb.1]⟩
      nlinarith [mul_nonneg (sq_nonneg u) (gaussianPDFReal_nonneg 0 1 u)]
    · refine ae_of_all _ fun u => ?_
      have h0 : Tendsto (fun b : ℝ => b) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      have hbu : Tendsto (fun b : ℝ => b * u) (𝓝[>] 0) (𝓝 0) := by
        simpa [zero_mul] using h0.mul_const u
      simpa [sub_self, mul_zero] using
        ((hQ_tendsto.comp hbu).sub (tendsto_const_nhds (x := S1))).const_mul (u ^ 2 * phi0 u)
  have hident_b : ∀ b : ℝ,
      (∫ u, phi0 u * (∫ x, g x * g (x + b * u))) - (S0 - (1 / 2) * S1 * b ^ 2) =
        -(1 / 2) * b ^ 2 * ∫ u, u ^ 2 * phi0 u * (Q (b * u) - S1) := by
    intro b
    have hphi_int : Integrable phi0 volume := integrable_gaussianPDFReal 0 1
    have hQu_int : Integrable (fun u => u ^ 2 * phi0 u * Q (b * u)) volume := by
      refine (hu2phi_int.const_mul S1).mono'
        (((measurable_id.pow_const 2).mul contDiff_stdNormalPDF.continuous.measurable |>.mul
          (hQ_meas.comp (measurable_const.mul measurable_id))).aestronglyMeasurable)
        (ae_of_all _ fun u => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg u) (gaussianPDFReal_nonneg 0 1 u)),
        abs_of_nonneg (hQ_bounds (b * u)).1]
      nlinarith [(hQ_bounds (b * u)).2, mul_nonneg (sq_nonneg u) (gaussianPDFReal_nonneg 0 1 u)]
    have hcongr : (fun u => phi0 u * (∫ x, g x * g (x + b * u))) =
        fun u => S0 * phi0 u - ((1 / 2) * b ^ 2) * (u ^ 2 * phi0 u * Q (b * u)) := by
      ext u
      rw [hpolar (b * u), hdiff_eq_Q (b * u)]
      ring
    rw [hcongr, integral_sub (hphi_int.const_mul S0) (hQu_int.const_mul _),
      integral_const_mul, integral_const_mul, Hansen_PSE.Ch05.theorem_5_1, mul_one]
    have hsub_Q : ∫ u, u ^ 2 * phi0 u * (Q (b * u) - S1) =
        (∫ u, u ^ 2 * phi0 u * Q (b * u)) - S1 := by
      have hrw : (fun u => u ^ 2 * phi0 u * (Q (b * u) - S1)) =
          fun u => u ^ 2 * phi0 u * Q (b * u) - S1 * (u ^ 2 * phi0 u) := by ext u; ring
      rw [hrw, integral_sub hQu_int (hu2phi_int.const_mul S1), integral_const_mul,
        hu2phi_one, mul_one]
    rw [hsub_Q]
    ring
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hdct_ev := hdct.eventually (Metric.ball_mem_nhds 0 (mul_pos two_pos hc))
  filter_upwards [self_mem_nhdsWithin, hdct_ev] with b _hb hlt
  rw [Real.dist_eq, sub_zero] at hlt
  rw [hident_b b, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg b),
    abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    abs_of_nonneg (sq_nonneg b)]
  nlinarith [sq_nonneg b]

/-- PSE Result (17.10 MSE-optimal pilot bandwidth).
(1) Asymptotic bias/expectation expansion of `Ŝ_m(b)` as `b → 0⁺`:
`𝔼[Ŝ_m(b)] = (2m-1)!! / (√(2π) n b^(2m+1)) + (1 - 1/n) * (S_m(f) - (1/2) S_{m+1}(f) b^2 + o(b^2))`.
(2) When `S_{m+1}(f) > 0`, `pilotBandwidth m n S_{m+1}(f)` is strictly positive and is the unique
`b > 0` cancelling the two leading opposite-signed bias terms
`(2m-1)!! / (√(2π) n b^(2m+1)) - (1/2) S_{m+1}(f) b^2 = 0`. -/
theorem result_17_10_mse_optimal_pilot_bandwidth {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n)
    {X : Fin n → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    {f : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∫ x, f x = 1)
    (m : ℕ) (hf_smooth : ContDiff ℝ (m + 1 : ℕ) f)
    (hf_L2 : ∀ k ≤ m + 1, MemLp (iteratedDeriv k f) 2 volume)
    (hs : IsIIDSample P X (densityMeasure f)) :
    ((fun b => (∫ ω, derivRoughnessEst X m b ω ∂P) -
        (((2 * m - 1)‼ : ℝ) / (Real.sqrt (2 * Real.pi) * (n : ℝ) * b ^ (2 * m + 1)) +
          (1 - 1 / (n : ℝ)) *
            (densityDerivRoughness f m - (1 / 2) * densityDerivRoughness f (m + 1) * b ^ 2)))
      =o[𝓝[>] 0] (fun b => b ^ 2)) ∧
    (0 < densityDerivRoughness f (m + 1) →
      0 < pilotBandwidth m n (densityDerivRoughness f (m + 1)) ∧
      ∀ b : ℝ, 0 < b →
        (((2 * m - 1)‼ : ℝ) / (Real.sqrt (2 * Real.pi) * (n : ℝ) * b ^ (2 * m + 1)) -
            (1 / 2) * densityDerivRoughness f (m + 1) * b ^ 2 = 0 ↔
          b = pilotBandwidth m n (densityDerivRoughness f (m + 1)))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hgm_smooth : ContDiff ℝ 1 (iteratedDeriv m f) :=
    (contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mp hf_smooth).2
  have hgd_eq : deriv (iteratedDeriv m f) = iteratedDeriv (m + 1) f :=
    (iteratedDeriv_succ (n := m) (f := f)).symm
  have ho_auto := autocorr_second_order_expansion hgm_smooth (hf_L2 m (Nat.le_succ m))
    (hgd_eq ▸ hf_L2 (m + 1) le_rfl)
  rw [hgd_eq] at ho_auto
  have ho_scaled := ho_auto.const_mul_left (1 - 1 / (n : ℝ))
  have hpart1 : (fun b => (∫ ω, derivRoughnessEst X m b ω ∂P) -
      (((2 * m - 1)‼ : ℝ) / (Real.sqrt (2 * Real.pi) * (n : ℝ) * b ^ (2 * m + 1)) +
        (1 - 1 / (n : ℝ)) *
          (densityDerivRoughness f m - (1 / 2) * densityDerivRoughness f (m + 1) * b ^ 2)))
      =o[𝓝[>] 0] (fun b => b ^ 2) := by
    refine ho_scaled.congr' ?_ (Eventually.of_forall fun _ => rfl)
    filter_upwards [self_mem_nhdsWithin] with b (hb : 0 < b)
    obtain ⟨M2m, _hM0, hM2m⟩ := exists_bound_iteratedDeriv_stdNormalPDF (2 * m)
    have hterm_int : ∀ i j : Fin n,
        Integrable (fun ω => iteratedDeriv (2 * m) (gaussianPDFReal 0 1) ((X i ω - X j ω) / b)) P := by
      intro i j
      refine Integrable.of_bound
        (((contDiff_stdNormalPDF.continuous_iteratedDeriv (2 * m)
          le_top).measurable.comp
          (((hX i).sub (hX j)).div_const b)).aestronglyMeasurable)
        M2m (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs]; exact hM2m _
    unfold derivRoughnessEst
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun j _ => hterm_int i j]
    simp_rw [integral_finsetSum Finset.univ fun j _ => hterm_int _ j]
    have hinner_split : ∀ i : Fin n,
        ∑ j : Fin n, ∫ ω, iteratedDeriv (2 * m) (gaussianPDFReal 0 1) ((X i ω - X j ω) / b) ∂P =
          ((-1 : ℝ) ^ m * ((2 * m - 1)‼ : ℝ) / Real.sqrt (2 * Real.pi)) +
            ((n : ℝ) - 1) * ((-1 : ℝ) ^ m * b ^ (2 * m + 1) *
              ∫ u, gaussianPDFReal 0 1 u *
                (∫ x, iteratedDeriv m f x * iteratedDeriv m f (x + b * u))) := by
      intro i
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hdiag : ∫ ω, iteratedDeriv (2 * m) (gaussianPDFReal 0 1) ((X i ω - X i ω) / b) ∂P =
          (-1 : ℝ) ^ m * ((2 * m - 1)‼ : ℝ) / Real.sqrt (2 * Real.pi) := by
        simp [sub_self, zero_div, iteratedDeriv_even_stdNormalPDF_zero m]
      have hoff : ∀ j ∈ Finset.univ.erase i,
          ∫ ω, iteratedDeriv (2 * m) (gaussianPDFReal 0 1) ((X i ω - X j ω) / b) ∂P =
            (-1 : ℝ) ^ m * b ^ (2 * m + 1) *
              ∫ u, gaussianPDFReal 0 1 u *
                (∫ x, iteratedDeriv m f x * iteratedDeriv m f (x + b * u)) := by
        intro j hj
        have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        have heq_off := offDiag_expectation_eq_autocorr hX hf0 hf1 hf_smooth hf_L2 hs hij hb
        have hpull : ∫ ω, (-1 : ℝ) ^ m / b ^ (2 * m + 1) *
            iteratedDeriv (2 * m) (gaussianPDFReal 0 1) ((X i ω - X j ω) / b) ∂P =
            ((-1 : ℝ) ^ m / b ^ (2 * m + 1)) *
              ∫ ω, iteratedDeriv (2 * m) (gaussianPDFReal 0 1) ((X i ω - X j ω) / b) ∂P :=
          integral_const_mul _ _
        rw [hpull] at heq_off
        have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
        have hb_pow_ne : b ^ (2 * m + 1) ≠ 0 := pow_ne_zero _ hb.ne'
        calc ∫ ω, iteratedDeriv (2 * m) (gaussianPDFReal 0 1) ((X i ω - X j ω) / b) ∂P
            = (-1 : ℝ) ^ m * b ^ (2 * m + 1) *
                (((-1 : ℝ) ^ m / b ^ (2 * m + 1)) *
                  ∫ ω, iteratedDeriv (2 * m) (gaussianPDFReal 0 1) ((X i ω - X j ω) / b) ∂P) := by
              field_simp [hb_pow_ne]; linear_combination
                -(∫ ω, iteratedDeriv (2 * m) (gaussianPDFReal 0 1) ((X i ω - X j ω) / b) ∂P) * hsign
          _ = (-1 : ℝ) ^ m * b ^ (2 * m + 1) *
                ∫ u, gaussianPDFReal 0 1 u *
                  (∫ x, iteratedDeriv m f x * iteratedDeriv m f (x + b * u)) := by rw [heq_off]
      rw [hdiag, Finset.sum_congr rfl hoff, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]
    simp_rw [hinner_split, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold densityDerivRoughness
    have hb_pow_ne : b ^ (2 * m + 1) ≠ 0 := pow_ne_zero _ hb.ne'
    have hspi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
    set I_auto := ∫ u, gaussianPDFReal 0 1 u *
      (∫ x, iteratedDeriv m f x * iteratedDeriv m f (x + b * u))
    set S_m := ∫ x, (iteratedDeriv m f x) ^ 2
    set S_m1 := ∫ x, (iteratedDeriv (m + 1) f x) ^ 2
    field_simp [hn_pos.ne', hb_pow_ne, hspi_ne]
    have hm2 : ((-1 : ℝ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [hm2]
    ring
  refine ⟨hpart1, fun hS_pos => ?_⟩
  set S_next := densityDerivRoughness f (m + 1)
  have hdf_pos : (0 : ℝ) < ((2 * m - 1)‼ : ℝ) := by
    exact_mod_cast Nat.doubleFactorial_pos (2 * m - 1)
  have hexp_pos : 0 < 3 + 2 * (m : ℝ) := by positivity
  have hbm_pos : 0 < pilotBandwidth m n S_next := by
    unfold pilotBandwidth
    positivity
  refine ⟨hbm_pos, fun b hb => ?_⟩
  have hspi2_pos : 0 < Real.sqrt (2 * Real.pi) := by positivity
  have hb_pow_pos : 0 < b ^ (2 * m + 1) := pow_pos hb _
  have hsqrt_id : (2 : ℝ) / Real.sqrt (2 * Real.pi) = Real.sqrt (2 / Real.pi) := by
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    rw [Real.sqrt_mul zero_le_two Real.pi, Real.sqrt_div zero_le_two]
    have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hspi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi_pos).ne'
    field_simp [hs2_ne, hspi_ne]
    exact (Real.sq_sqrt zero_le_two).symm
  set C_rhs := (Real.sqrt (2 / Real.pi) * ((2 * m - 1)‼ : ℝ) / S_next) * (n : ℝ)⁻¹
  have heq_iff : (((2 * m - 1)‼ : ℝ) / (Real.sqrt (2 * Real.pi) * (n : ℝ) * b ^ (2 * m + 1)) -
      (1 / 2) * S_next * b ^ 2 = 0) ↔ b ^ (2 * m + 3) = C_rhs := by
    dsimp [C_rhs]
    rw [← hsqrt_id]
    have hp_split : b ^ (2 * m + 3) = b ^ (2 * m + 1) * b ^ 2 := by
      rw [show 2 * m + 3 = (2 * m + 1) + 2 by omega, pow_add]
    rw [hp_split]
    constructor <;> intro hh
    · field_simp [hspi2_pos.ne', hn_pos.ne', hb_pow_pos.ne', hS_pos.ne'] at hh ⊢
      linarith
    · field_simp [hspi2_pos.ne', hn_pos.ne', hb_pow_pos.ne', hS_pos.ne'] at hh ⊢
      linarith
  rw [heq_iff]
  have hbm_pow : (pilotBandwidth m n S_next) ^ (2 * m + 3) = C_rhs := by
    unfold pilotBandwidth
    have hcast : ((2 * m + 3 : ℕ) : ℝ) = 3 + 2 * (m : ℝ) := by push_cast; ring
    have ha_pos : 0 < Real.sqrt (2 / Real.pi) * ((2 * m - 1)‼ : ℝ) / S_next := by positivity
    rw [mul_pow, ← Real.rpow_natCast (_ ^ _) (2 * m + 3),
      ← Real.rpow_natCast ((n : ℝ) ^ _) (2 * m + 3), hcast,
      ← Real.rpow_mul ha_pos.le, ← Real.rpow_mul hn_pos.le,
      one_div_mul_cancel hexp_pos.ne', neg_mul, one_div_mul_cancel hexp_pos.ne',
      Real.rpow_one, Real.rpow_neg_one]
  rw [← hbm_pow]
  constructor
  · intro hp_eq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (pow_lt_pow_left₀ hlt hb.le (by omega : 2 * m + 3 ≠ 0)).ne hp_eq
    · exact (pow_lt_pow_left₀ hgt hbm_pos.le (by omega : 2 * m + 3 ≠ 0)).ne' hp_eq
  · rintro rfl; rfl

end Hansen_PSE.Ch17
