import Hansen_PSE.Common.FisherF
import Hansen_PSE.Common.NoncentralChiSq
import Hansen_PSE.AppA.IntegrationAndGamma
import Hansen_PSE.Ch03.DiscreteLaws
import Hansen_PSE.Ch03.StudentTLogisticChiSq
import Mathlib.Probability.Distributions.Beta
import Mathlib.Probability.Distributions.Pareto

/-!
PSE Chapter 3, Part 4: Gamma, F, Non-Central Chi-Square, Beta, Pareto, Lognormal, Weibull, and Extreme Value Distributions
(Sections 3.17-3.24).
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Topology Nat

namespace Hansen_PSE.Ch03

open Hansen_PSE.Common

/-! ### Section 3.17: Gamma Distribution (Special Cases, Rescaling, Moments) -/

private lemma lintegral_comp_mul_pos {s : ℝ} (hs : 0 < s) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ u, F u = ∫⁻ x, ENNReal.ofReal s * F (s * x) := by
  conv_lhs => rw [← Real.smul_map_volume_mul_left hs.ne']
  rw [lintegral_smul_measure, lintegral_map hF (measurable_const_mul s), abs_of_pos hs,
    smul_eq_mul]
  exact (lintegral_const_mul _ (hF.comp (measurable_const_mul s))).symm

/-- PSE Result (3.17 gamma special cases and rescaling).
Part (i): `chiSqReal r = gammaMeasure (r / 2) (1 / 2)`. -/
theorem result_3_17_gamma_special_cases_rescaling_part1 (r : ℝ) :
    chiSqReal r = gammaMeasure (r / 2) (1 / 2) :=
  rfl

/-- PSE Result (3.17 gamma special cases and rescaling).
Part (ii): for `0 < α` and `0 < β`, rescaling `gammaMeasure α (1 / 2)` (`= chiSqReal (2 * α)`)
by `x ↦ x / (2 * β)` yields `gammaMeasure α β`. -/
theorem result_3_17_gamma_special_cases_rescaling_part2 {α β : ℝ} (_hα : 0 < α) (hβ : 0 < β) :
    (gammaMeasure α (1 / 2)).map (fun x : ℝ => x / (2 * β)) = gammaMeasure α β ∧
      (chiSqReal (2 * α)).map (fun x : ℝ => x / (2 * β)) = gammaMeasure α β := by
  have h1 : (gammaMeasure α (1 / 2)).map (fun x : ℝ => x / (2 * β)) = gammaMeasure α β := by
    set s : ℝ := 2 * β
    have hs : 0 < s := by positivity
    have hdiv_meas : Measurable (fun x : ℝ => x / s) := measurable_id.div_const s
    have hgpdf_meas : Measurable (gammaPDF α (1 / 2)) :=
      (measurable_gammaPDFReal α (1 / 2)).ennreal_ofReal
    ext B hB
    rw [Measure.map_apply hdiv_meas hB, gammaMeasure, gammaMeasure,
      withDensity_apply _ (hdiv_meas hB), withDensity_apply _ hB,
      ← lintegral_indicator (hdiv_meas hB),
      lintegral_comp_mul_pos hs (hgpdf_meas.indicator (hdiv_meas hB))]
    have hind_eq :
        (fun x : ℝ => ENNReal.ofReal s *
          (((fun q : ℝ => q / s) ⁻¹' B).indicator (gammaPDF α (1 / 2)) (s * x))) =
        B.indicator (fun x => ENNReal.ofReal (s * gammaPDFReal α (1 / 2) (s * x))) := by
      ext x
      have hmem : ((s * x) / s ∈ B) ↔ x ∈ B := by
        rw [mul_div_cancel_left₀ x hs.ne']
      by_cases hxB : x ∈ B
      · have hsx : s * x ∈ (fun q : ℝ => q / s) ⁻¹' B := hmem.mpr hxB
        rw [indicator_of_mem hsx, indicator_of_mem hxB, gammaPDF, ← ENNReal.ofReal_mul hs.le]
      · have hsx : s * x ∉ (fun q : ℝ => q / s) ⁻¹' B := fun h => hxB (hmem.mp h)
        rw [indicator_of_notMem hsx, indicator_of_notMem hxB, mul_zero]
    rw [hind_eq, lintegral_indicator hB]
    have hsplit : B = (B ∩ Iic 0) ∪ (B ∩ Ioi 0) := by
      rw [← inter_union_distrib_left, Iic_union_Ioi, inter_univ]
    have hdisj : Disjoint (B ∩ Iic 0) (B ∩ Ioi 0) :=
      (Iic_disjoint_Ioi le_rfl).mono inter_subset_right inter_subset_right
    rw [hsplit, lintegral_union (hB.inter measurableSet_Ioi) hdisj,
      lintegral_union (hB.inter measurableSet_Ioi) hdisj]
    congr 1
    · have hae_sub : (B ∩ Iio 0 : Set ℝ) =ᵐ[volume] (B ∩ Iic 0 : Set ℝ) :=
        Filter.EventuallyEqSet.inter EventuallyEq.rfl (Iio_ae_eq_Iic (a := (0 : ℝ)))
      rw [← setLIntegral_congr hae_sub, ← setLIntegral_congr hae_sub]
      have hL0 :
          (∫⁻ x in B ∩ Iio 0, ENNReal.ofReal (s * gammaPDFReal α (1 / 2) (s * x))) = 0 := by
        rw [setLIntegral_congr_fun (hB.inter measurableSet_Iio) (g := fun _ => 0)]
        · simp
        · intro x hx
          have hsx : s * x < 0 := mul_neg_of_pos_of_neg hs hx.2
          dsimp only
          rw [gammaPDFReal, ite_eq_right (not_le.mpr hsx), mul_zero, ENNReal.ofReal_zero]
      have hR0 : (∫⁻ x in B ∩ Iio 0, gammaPDF α β x) = 0 := by
        rw [setLIntegral_congr_fun (hB.inter measurableSet_Iio) (g := fun _ => 0)]
        · simp
        · intro x hx
          exact gammaPDF_of_neg hx.2
      rw [hL0, hR0]
    · refine setLIntegral_congr_fun (hB.inter measurableSet_Ioi) fun x hx => ?_
      have hx0 : 0 < x := hx.2
      have hsx0 : 0 < s * x := mul_pos hs hx0
      rw [gammaPDF, gammaPDFReal, ite_eq_left hsx0.le, gammaPDFReal, ite_eq_left hx0.le]
      congr 1
      rw [Real.mul_rpow hs.le hx0.le]
      have hs_pow : s * s ^ (α - 1) = s ^ α := by
        calc
          s * s ^ (α - 1) = s ^ (1 : ℝ) * s ^ (α - 1) := by rw [Real.rpow_one]
          _ = s ^ α := by rw [← Real.rpow_add hs]; congr 1; ring
      have h12s : (1 / 2 : ℝ) ^ α * s ^ α = β ^ α := by
        rw [← Real.mul_rpow (by norm_num) hs.le]
        congr 1
        dsimp only [s]; ring
      have hexp : 1 / 2 * (s * x) = β * x := by dsimp only [s]; ring
      rw [hexp]
      calc
        s * ((1 / 2 : ℝ) ^ α / Real.Gamma α * (s ^ (α - 1) * x ^ (α - 1)) * Real.exp (-(β * x)))
          = ((1 / 2 : ℝ) ^ α * (s * s ^ (α - 1))) / Real.Gamma α * x ^ (α - 1) *
              Real.exp (-(β * x)) := by ring
        _ = β ^ α / Real.Gamma α * x ^ (α - 1) * Real.exp (-(β * x)) := by
              rw [hs_pow, h12s]
  refine ⟨h1, ?_⟩
  have h2α : chiSqReal (2 * α) = gammaMeasure α (1 / 2) := by
    unfold chiSqReal
    congr 1
    ring
  rw [h2α, h1]

/-- PSE Result (3.17 gamma special cases and rescaling).
Part (iii): `gammaMeasure 1 β = expMeasure β` (the exponential distribution with scale `1 / β`). -/
theorem result_3_17_gamma_special_cases_rescaling_part3 (β : ℝ) :
    gammaMeasure 1 β = expMeasure β :=
  rfl

/-- PSE Result (3.17 gamma special cases and rescaling).
Combined special cases and rescaling identities for `gammaMeasure`. -/
theorem result_3_17_gamma_special_cases_rescaling :
    (∀ r : ℝ, chiSqReal r = gammaMeasure (r / 2) (1 / 2)) ∧
    (∀ {α β : ℝ}, 0 < α → 0 < β →
      (gammaMeasure α (1 / 2)).map (fun x : ℝ => x / (2 * β)) = gammaMeasure α β ∧
        (chiSqReal (2 * α)).map (fun x : ℝ => x / (2 * β)) = gammaMeasure α β) ∧
    (∀ β : ℝ, gammaMeasure 1 β = expMeasure β) :=
  ⟨result_3_17_gamma_special_cases_rescaling_part1,
   fun hα hβ => result_3_17_gamma_special_cases_rescaling_part2 hα hβ,
   result_3_17_gamma_special_cases_rescaling_part3⟩

/-- PSE Result (3.17 gamma moments).
Integrability of `x ↦ x ^ n` under `gammaMeasure α β` (`0 < α`, `0 < β`). -/
theorem integrable_pow_gammaMeasure' {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n) (gammaMeasure α β) := by
  have hgpdf : Measurable (gammaPDF α β) := (measurable_gammaPDFReal α β).ennreal_ofReal
  rw [gammaMeasure, integrable_withDensity_iff hgpdf (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have htoReal : (fun x : ℝ => x ^ n * (gammaPDF α β x).toReal) =
      fun x : ℝ => x ^ n * gammaPDFReal α β x := by
    ext x
    rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg hα hβ x)]
  rw [htoReal]
  have hmodel : IntegrableOn (fun x : ℝ => x ^ (α + (n : ℝ) - 1) * Real.exp (-(β * x)))
      (Ioi 0) volume := by
    have hb := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := α + (n : ℝ) - 1) (b := β)
      (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num) hβ
    refine hb.congr_fun (fun x _ => ?_) measurableSet_Ioi
    change x ^ (α + (n : ℝ) - 1) * Real.exp (-β * x ^ (1 : ℝ)) = _
    rw [Real.rpow_one, neg_mul]
  have hIoi : IntegrableOn (fun x : ℝ => x ^ n * gammaPDFReal α β x) (Ioi 0) volume := by
    refine IntegrableOn.congr_fun (hmodel.const_mul (β ^ α / Real.Gamma α))
      (fun x hx => ?_) measurableSet_Ioi
    rw [mem_Ioi] at hx
    rw [gammaPDFReal, ite_eq_left hx.le, ← Real.rpow_natCast x n,
      show α + (n : ℝ) - 1 = (n : ℝ) + (α - 1) from by ring, Real.rpow_add hx]
    ring
  have hIio : IntegrableOn (fun x : ℝ => x ^ n * gammaPDFReal α β x) (Iio 0) volume := by
    refine integrableOn_zero.congr_fun (fun x hx => ?_) measurableSet_Iio
    rw [mem_Iio] at hx
    dsimp only
    rw [gammaPDFReal, ite_eq_right (not_le.mpr hx), mul_zero]
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  exact ⟨(integrableOn_Iic_iff_integrableOn_Iio).mpr hIio, hIoi⟩

/-- PSE Result (3.17 gamma moments).
For `0 < α` and `0 < β`, `gammaMeasure α β` has mean `α / β` and variance `α / β ^ 2`. -/
theorem result_3_17_gamma_moments {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ x, x ∂(gammaMeasure α β) = α / β ∧
      Var[id; gammaMeasure α β] = α / β ^ 2 := by
  have : IsProbabilityMeasure (gammaMeasure α β) := isProbabilityMeasure_gammaMeasure hα hβ
  have hmean := StatLean.MultipleTesting.integral_id_gammaMeasure hα hβ
  refine ⟨hmean, ?_⟩
  rw [variance_eq_integral aemeasurable_id]
  simp only [id_eq, hmean]
  exact StatLean.MultipleTesting.variance_gammaMeasure hα hβ

/-- PSE Result (3.17 gamma moments).
`HasLaw` companion for `gammaMeasure α β`: if `0 < α`, `0 < β`, and `HasLaw X (gammaMeasure α β) P`,
then `𝔼[X] = α / β` and `Var[X] = α / β ^ 2`. -/
theorem result_3_17_gamma_moments_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hX : HasLaw X (gammaMeasure α β) P) :
    P[X] = α / β ∧ Var[X; P] = α / β ^ 2 := by
  obtain ⟨hmean, hvar⟩ := result_3_17_gamma_moments hα hβ
  exact ⟨hX.integral_eq.trans hmean, hX.variance_eq.trans hvar⟩

/-! ### Section 3.18: F Distribution (Mean and Chi-Square Limit) -/

/-- PSE Result (3.18 F mean).
For `0 < m` and `2 < r`, `id` is integrable under `fisherF m r` and
`∫ x, x ∂(fisherF m r) = r / (r - 2)`. -/
theorem result_3_18_f_mean {m r : ℝ} (hm : 0 < m) (hr : 2 < r) :
    Integrable (id : ℝ → ℝ) (fisherF m r) ∧
      ∫ x, x ∂(fisherF m r) = r / (r - 2) := by
  have hr0 : 0 < r := by linarith
  have : IsProbabilityMeasure (chiSqReal m) := isProbabilityMeasure_chiSqReal hm
  have : IsProbabilityMeasure (chiSqReal r) := isProbabilityMeasure_chiSqReal hr0
  let P := (chiSqReal m).prod (chiSqReal r)
  have hind : IndepFun Prod.fst Prod.snd P := indepFun_prod measurable_id measurable_id
  have hQm : HasLaw Prod.fst (chiSqReal m) P :=
    ⟨measurable_fst.aemeasurable, Measure.map_fst_prod.trans (by simp)⟩
  have hQr : HasLaw Prod.snd (chiSqReal r) P :=
    ⟨measurable_snd.aemeasurable, Measure.map_snd_prod.trans (by simp)⟩
  have hF := hasLaw_fisherF_of_chiSq hm hr0 hind hQm hQr
  have hrew : (fun p : ℝ × ℝ => (p.1 / m) / (p.2 / r)) =
      fun p : ℝ × ℝ => (p.1 / m) * (r * p.2⁻¹) := by
    ext p
    rw [div_eq_mul_inv (p.1 / m), inv_div, div_eq_mul_inv r]
  have hint_m : Integrable (fun q : ℝ => q / m) (chiSqReal m) := by
    have h1 := integrable_pow_gammaMeasure' (by linarith : 0 < m / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) 1
    have hid : Integrable (fun q : ℝ => q) (chiSqReal m) :=
      h1.congr (ae_of_all _ fun q => pow_one q)
    exact hid.div_const m
  have hint_r : Integrable (fun q : ℝ => r * q⁻¹) (chiSqReal r) :=
    (theorem_3_3 hr).1.const_mul r
  have hint_prod : Integrable (fun p : ℝ × ℝ => (p.1 / m) * (r * p.2⁻¹)) P :=
    hint_m.smul_prod hint_r
  have hint_F : Integrable (id : ℝ → ℝ) (fisherF m r) := by
    rw [← hF.map_eq, integrable_map_measure aestronglyMeasurable_id hF.aemeasurable]
    change Integrable (fun p : ℝ × ℝ => (p.1 / m) / (p.2 / r)) P
    rwa [hrew]
  refine ⟨hint_F, ?_⟩
  rw [← hF.map_eq, integral_map hF.aemeasurable (by fun_prop)]
  change ∫ p, (p.1 / m) / (p.2 / r) ∂P = r / (r - 2)
  rw [hrew]
  have hprod_mul := integral_prod_mul (μ := chiSqReal m) (ν := chiSqReal r)
    (fun q : ℝ => q / m) (fun q : ℝ => r * q⁻¹)
  dsimp only [P]
  rw [hprod_mul, integral_div, (result_3_16_chi_square_moments hm).1, div_self hm.ne', one_mul,
    integral_const_mul, (theorem_3_3 hr).2]
  ring

/-- PSE Result (3.18 F mean).
`HasLaw` companion for `fisherF m r`: if `0 < m`, `2 < r`, and `HasLaw X (fisherF m r) P`, then
`Integrable X P` and `𝔼[X] = r / (r - 2)`. -/
theorem result_3_18_f_mean_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {m r : ℝ} (hm : 0 < m) (hr : 2 < r)
    (hX : HasLaw X (fisherF m r) P) :
    Integrable X P ∧ P[X] = r / (r - 2) := by
  obtain ⟨hint, hmean⟩ := result_3_18_f_mean hm hr
  exact ⟨hX.integrable hint, hX.integral_eq.trans hmean⟩

/-- PSE Result (3.18 F mean).
Converse: for `0 < m` and `0 < r ≤ 2`, `id` is not integrable under
`fisherF m r`, so `𝔼[X] = +∞` and the condition `2 < r` of `result_3_18_f_mean` cannot be
dropped. -/
theorem result_3_18_f_mean_not_integrable {m r : ℝ} (hm : 0 < m) (hr0 : 0 < r) (hr : r ≤ 2) :
    ¬ Integrable (id : ℝ → ℝ) (fisherF m r) := by
  intro hint
  rw [fisherF, integrable_withDensity_iff (measurable_fisherFPDF m r)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hint
  have hmr : 0 < m / r := div_pos hm hr0
  have hGmr : 0 < Real.Gamma ((m + r) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hGm : 0 < Real.Gamma (m / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hGr : 0 < Real.Gamma (r / 2) := Real.Gamma_pos_of_pos (by linarith)
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (m / r) ^ (m / 2) * Real.Gamma ((m + r) / 2) /
      (Real.Gamma (m / 2) * Real.Gamma (r / 2)) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (1 + m / r) ^ ((m + r) / 2) := ⟨_, rfl⟩
  have hApos : 0 < A := by
    rw [hA]; exact div_pos (mul_pos (Real.rpow_pos_of_pos hmr _) hGmr) (mul_pos hGm hGr)
  have hBpos : 0 < B := by rw [hB]; exact Real.rpow_pos_of_pos (by linarith) _
  have hlow : IntegrableOn (fun x : ℝ => A / B * x ^ (-(r / 2))) (Ioi 1) volume := by
    refine hint.integrableOn.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [mem_Ioi] at hx
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    have hxpos : ∀ s : ℝ, 0 < x ^ s := fun s => Real.rpow_pos_of_pos hx0 s
    rw [Real.norm_of_nonneg (mul_nonneg (div_pos hApos hBpos).le (hxpos _).le), fisherFPDF,
      ENNReal.toReal_ofReal (fisherFPDFReal_nonneg hm hr0 x), fisherFPDFReal, ite_eq_left hx0, id_eq]
    have hbase : 0 < 1 + m / r * x := by positivity
    have hD : (1 + m / r * x) ^ ((m + r) / 2) ≤ B * x ^ ((m + r) / 2) := by
      rw [hB, ← Real.mul_rpow (by positivity) hx0.le]
      refine Real.rpow_le_rpow hbase.le ?_ (by linarith)
      nlinarith
    have hDpos : 0 < (1 + m / r * x) ^ ((m + r) / 2) := Real.rpow_pos_of_pos hbase _
    have hxm : x * x ^ (m / 2 - 1) = x ^ (m / 2) := by
      have h := Real.rpow_add hx0 1 (m / 2 - 1)
      rw [Real.rpow_one, show (1 : ℝ) + (m / 2 - 1) = m / 2 by ring] at h
      exact h.symm
    have hxr : x ^ (-(r / 2)) = x ^ (m / 2) / x ^ ((m + r) / 2) := by
      rw [← Real.rpow_sub hx0]; congr 1; ring
    have hRHS : x * ((m / r) ^ (m / 2) * x ^ (m / 2 - 1) * Real.Gamma ((m + r) / 2) /
        (Real.Gamma (m / 2) * Real.Gamma (r / 2) * (1 + m / r * x) ^ ((m + r) / 2))) =
        A * x ^ (m / 2) / (1 + m / r * x) ^ ((m + r) / 2) := by
      rw [hA, ← hxm]; ring
    have hLHS : A / B * x ^ (-(r / 2)) = A * x ^ (m / 2) / (B * x ^ ((m + r) / 2)) := by
      rw [hxr]; ring
    rw [hRHS, hLHS]
    exact div_le_div_of_nonneg_left (mul_pos hApos (hxpos _)).le hDpos hD
  have hpow : IntegrableOn (fun x : ℝ => x ^ (-(r / 2))) (Ioi 1) volume := by
    refine IntegrableOn.congr_fun (hlow.const_mul (A / B)⁻¹) (fun x _ => ?_) measurableSet_Ioi
    exact inv_mul_cancel_left₀ (div_pos hApos hBpos).ne' _
  rw [integrableOn_Ioi_rpow_iff zero_lt_one] at hpow
  linarith

/-- PSE Theorem 3.4.
Pointwise convergence of the scaled `F` density `m⁻¹ * f_{m, r}(x / m)` (density of `m * X` for
`X ~ F_{m, r}`) to the `χ²_m` density `gammaPDFReal (m / 2) (1 / 2) x` as `r → ∞`, for `0 < m` and
`0 < x`. -/
theorem theorem_3_4 {m x : ℝ} (hm : 0 < m) (hx : 0 < x) :
    Tendsto (fun r : ℝ => m⁻¹ * fisherFPDFReal m r (x / m)) atTop
      (𝓝 (gammaPDFReal (m / 2) (1 / 2) x)) := by
  have hxm : 0 < x / m := div_pos hx hm
  have hm2 : 0 < m / 2 := by linarith
  have hr_half : Tendsto (fun r : ℝ => r / 2) atTop atTop :=
    tendsto_id.atTop_div_const two_pos
  have hgamma_ratio :
      Tendsto (fun r : ℝ => Real.Gamma (r / 2 + m / 2) /
        (Real.Gamma (r / 2) * (r / 2) ^ (m / 2))) atTop (𝓝 1) :=
    (Hansen_PSE.AppA.theorem_A_28_part6_real (m / 2)).comp hr_half
  set C : ℝ := (1 / 2 : ℝ) ^ (m / 2) / Real.Gamma (m / 2) * x ^ (m / 2 - 1)
  have hpow1 : Tendsto (fun r : ℝ => ((1 + x / r) ^ r) ^ (-(1 / 2 : ℝ))) atTop
      (𝓝 ((Real.exp x) ^ (-(1 / 2 : ℝ)))) :=
    (Real.continuousAt_rpow_const _ _ (Or.inl (Real.exp_pos _).ne')).tendsto.comp
      (Real.tendsto_one_add_div_rpow_exp x)
  have hpow2 : Tendsto (fun r : ℝ => (1 + x / r) ^ (-(m / 2))) atTop
      (𝓝 ((1 : ℝ) ^ (-(m / 2)))) := by
    have hbase : Tendsto (fun r : ℝ => 1 + x / r) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    rw [add_zero] at hbase
    exact (Real.continuousAt_rpow_const 1 _ (Or.inl one_ne_zero)).tendsto.comp hbase
  have hpow :
      Tendsto (fun r : ℝ => ((1 + x / r) ^ ((m + r) / 2))⁻¹) atTop
        (𝓝 (Real.exp (-(1 / 2 * x)))) := by
    have hprod := hpow1.mul hpow2
    have hlim_eq : (Real.exp x) ^ (-(1 / 2 : ℝ)) * (1 : ℝ) ^ (-(m / 2)) =
        Real.exp (-(1 / 2 * x)) := by
      rw [Real.one_rpow, mul_one, ← Real.exp_mul]
      congr 1; ring
    rw [hlim_eq] at hprod
    refine hprod.congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with r (hr : 0 < r)
    have hb : 0 < 1 + x / r := by positivity
    rw [← Real.rpow_mul hb.le, ← Real.rpow_add hb, ← Real.rpow_neg hb.le]
    congr 1; ring
  have hfull := ((hgamma_ratio.const_mul C).mul hpow)
  have hlim_gpdf : C * 1 * Real.exp (-(1 / 2 * x)) = gammaPDFReal (m / 2) (1 / 2) x := by
    rw [mul_one, gammaPDFReal, ite_eq_left hx.le]
  rw [hlim_gpdf] at hfull
  refine hfull.congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with r (hr : 0 < r)
  have hr2 : 0 < r / 2 := by linarith
  rw [fisherFPDFReal, ite_eq_left hxm]
  have hmrx : m / r * (x / m) = x / r := by field_simp [hm.ne', hr.ne']
  have hm_num : m⁻¹ * ((m / r) ^ (m / 2) * (x / m) ^ (m / 2 - 1)) =
      (1 / 2 : ℝ) ^ (m / 2) * x ^ (m / 2 - 1) / (r / 2) ^ (m / 2) := by
    have h1 : (m / r) ^ (m / 2) = m ^ (m / 2) / r ^ (m / 2) := Real.div_rpow hm.le hr.le _
    have h2 : (x / m) ^ (m / 2 - 1) = x ^ (m / 2 - 1) / m ^ (m / 2 - 1) :=
      Real.div_rpow hx.le hm.le _
    have h3 : m ^ (m / 2) = m * m ^ (m / 2 - 1) := by
      calc
        m ^ (m / 2) = m ^ ((1 : ℝ) + (m / 2 - 1)) := by congr 1; ring
        _ = m * m ^ (m / 2 - 1) := by rw [Real.rpow_add hm, Real.rpow_one]
    have h4 : r ^ (m / 2) = (2 : ℝ) ^ (m / 2) * (r / 2) ^ (m / 2) := by
      rw [← Real.mul_rpow zero_le_two hr2.le]; congr 1; ring
    have h5 : (1 / 2 : ℝ) ^ (m / 2) = ((2 : ℝ) ^ (m / 2))⁻¹ := by
      rw [one_div, Real.inv_rpow zero_le_two]
    have hmp1 : m ^ (m / 2 - 1) ≠ 0 := (Real.rpow_pos_of_pos hm _).ne'
    have h2p : (2 : ℝ) ^ (m / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    have hr2p : (r / 2) ^ (m / 2) ≠ 0 := (Real.rpow_pos_of_pos hr2 _).ne'
    rw [h1, h2, h3, h4, h5]
    field_simp [hm.ne', hmp1, h2p, hr2p]
  have hm_add_r : (m + r) / 2 = r / 2 + m / 2 := by ring
  rw [hmrx, hm_add_r]
  dsimp only [C]
  have hGm : Real.Gamma (m / 2) ≠ 0 := (Real.Gamma_pos_of_pos hm2).ne'
  have hGr : Real.Gamma (r / 2) ≠ 0 := (Real.Gamma_pos_of_pos hr2).ne'
  have hr2p : (r / 2) ^ (m / 2) ≠ 0 := (Real.rpow_pos_of_pos hr2 _).ne'
  have hbase_p : (1 + x / r) ^ (r / 2 + m / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) _).ne'
  calc
    (1 / 2) ^ (m / 2) / Real.Gamma (m / 2) * x ^ (m / 2 - 1) *
        (Real.Gamma (r / 2 + m / 2) / (Real.Gamma (r / 2) * (r / 2) ^ (m / 2))) *
        ((1 + x / r) ^ (r / 2 + m / 2))⁻¹
      = (((1 / 2 : ℝ) ^ (m / 2) * x ^ (m / 2 - 1) / (r / 2) ^ (m / 2)) *
          Real.Gamma (r / 2 + m / 2)) /
          (Real.Gamma (m / 2) * Real.Gamma (r / 2) * (1 + x / r) ^ (r / 2 + m / 2)) := by
          field_simp [hGm, hGr, hr2p, hbase_p]
    _ = m⁻¹ * (((m / r) ^ (m / 2) * (x / m) ^ (m / 2 - 1) * Real.Gamma (r / 2 + m / 2)) /
          (Real.Gamma (m / 2) * Real.Gamma (r / 2) * (1 + x / r) ^ (r / 2 + m / 2))) := by
          rw [← hm_num]; ring

/-! ### Section 3.19: Non-Central Chi-Square Distribution -/

/-- PSE Result (3.19 central chi-square special case).
When the noncentrality parameter is `0`, `ncChiSqReal r 0 = chiSqReal r`. -/
theorem result_3_19_central_chi_square_special_case (r : ℝ) :
    ncChiSqReal r 0 = chiSqReal r := by
  have hpo0 : poissonMeasure 0 = Measure.dirac 0 := by
    refine Measure.ext_of_singleton fun n => ?_
    rw [poissonMeasure_singleton]
    cases n with
    | zero => simp
    | succ k => simp
  have h02 : (0 : ℝ≥0) / 2 = 0 := by norm_num
  rw [ncChiSqReal, h02, hpo0, Measure.dirac_bind Measurable.of_discrete]
  simp

/-- PSE Result (3.19 non-central chi-square moments).
For `0 < r` and `l : ℝ≥0`, `ncChiSqReal r l` has finite second moment (`MemLp id 2`),
mean `r + l`, and variance `2 * (r + 2 * l)`. -/
theorem result_3_19_non_central_chi_square_moments {r : ℝ} (hr : 0 < r) (l : ℝ≥0) :
    MemLp (id : ℝ → ℝ) 2 (ncChiSqReal r l) ∧
      ∫ x, x ∂(ncChiSqReal r l) = r + (l : ℝ) ∧
      Var[id; ncChiSqReal r l] = 2 * (r + 2 * (l : ℝ)) := by
  have : IsProbabilityMeasure (ncChiSqReal r l) := isProbabilityMeasure_ncChiSqReal hr l
  have hnull0 : ncChiSqReal r l (Iic 0) = 0 := by
    rw [ncChiSqReal, Measure.bind_apply measurableSet_Iic Measurable.of_discrete.aemeasurable]
    have h0 : ∀ i : ℕ, chiSqReal (r + 2 * (i : ℝ)) (Iic 0) = 0 :=
      fun i => chiSqReal_Iic_zero (by positivity)
    simp_rw [h0]
    exact lintegral_zero
  have hae_nn : ∀ᵐ x ∂ncChiSqReal r l, 0 ≤ x := by
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) hnull0
    exact le_of_not_gt fun hpos => hx hpos.le
  -- Central chi-square 1st and 2nd lintegrals
  have hchi_lint1 : ∀ a : ℝ, 0 < a →
      ∫⁻ x, ENNReal.ofReal x ∂(chiSqReal a) = ENNReal.ofReal a := by
    intro a ha
    have hint1 : Integrable (fun x : ℝ => x) (chiSqReal a) :=
      (integrable_pow_gammaMeasure' (by linarith : 0 < a / 2)
        (by norm_num : (0 : ℝ) < 1 / 2) 1).congr (ae_of_all _ fun x => pow_one x)
    have hae_a : ∀ᵐ x ∂chiSqReal a, 0 ≤ x := by
      rw [ae_iff]
      refine measure_mono_null (fun x hx => ?_) (chiSqReal_Iic_zero ha)
      exact le_of_not_gt fun hpos => hx hpos.le
    rw [← ofReal_integral_eq_lintegral_ofReal hint1 hae_a,
      (result_3_16_chi_square_moments ha).1]
  have hchi_lint2 : ∀ a : ℝ, 0 < a →
      ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂(chiSqReal a) = ENNReal.ofReal (2 * a + a ^ 2) := by
    intro a ha
    have : IsProbabilityMeasure (chiSqReal a) := isProbabilityMeasure_chiSqReal ha
    have hint2 : Integrable (fun x : ℝ => x ^ 2) (chiSqReal a) :=
      integrable_pow_gammaMeasure' (by linarith : 0 < a / 2) (by norm_num : (0 : ℝ) < 1 / 2) 2
    have hmem2_a : MemLp (id : ℝ → ℝ) 2 (chiSqReal a) :=
      (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr hint2
    obtain ⟨hm_a, hv_a⟩ := result_3_16_chi_square_moments ha
    rw [variance_eq_sub hmem2_a] at hv_a
    change (∫ x, x ^ 2 ∂chiSqReal a) - (∫ x, x ∂chiSqReal a) ^ 2 = 2 * a at hv_a
    rw [hm_a] at hv_a
    have hsq_a : ∫ x, x ^ 2 ∂(chiSqReal a) = 2 * a + a ^ 2 := by linarith
    rw [← ofReal_integral_eq_lintegral_ofReal hint2 (ae_of_all _ fun x => sq_nonneg x), hsq_a]
  -- Evaluate bind lintegrals against Po(l / 2)
  have hnc_lint1 :
      ∫⁻ x, ENNReal.ofReal x ∂(ncChiSqReal r l) = ENNReal.ofReal (r + (l : ℝ)) := by
    rw [ncChiSqReal, Measure.lintegral_bind Measurable.of_discrete.aemeasurable (by fun_prop)]
    have hcongr : (fun i : ℕ => ∫⁻ x, ENNReal.ofReal x ∂chiSqReal (r + 2 * (i : ℝ))) =
        fun i : ℕ => ENNReal.ofReal (r + 2 * (i : ℝ)) := by
      ext i
      exact hchi_lint1 _ (by positivity)
    rw [hcongr]
    have hint_po1 : Integrable (fun i : ℕ => r + 2 * (i : ℝ)) (poissonMeasure (l / 2)) :=
      (integrable_const r).add ((integrable_cast_poissonMeasure (l / 2)).const_mul 2)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_po1 (ae_of_all _ fun i => by positivity),
      integral_add (integrable_const r) ((integrable_cast_poissonMeasure (l / 2)).const_mul 2),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
      integral_cast_poissonMeasure]
    congr 1
    push_cast
    ring
  have hnc_lint2 :
      ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂(ncChiSqReal r l) =
        ENNReal.ofReal ((r + (l : ℝ)) ^ 2 + 2 * (r + 2 * (l : ℝ))) := by
    rw [ncChiSqReal, Measure.lintegral_bind Measurable.of_discrete.aemeasurable (by fun_prop)]
    have hcongr : (fun i : ℕ => ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂chiSqReal (r + 2 * (i : ℝ))) =
        fun i : ℕ => ENNReal.ofReal
          ((2 * r + r ^ 2) + (4 + 4 * r) * (i : ℝ) + 4 * (i : ℝ) ^ 2) := by
      ext i
      rw [hchi_lint2 _ (by positivity)]
      congr 1
      ring
    rw [hcongr]
    have hint_sq_po : Integrable (fun i : ℕ => (i : ℝ) ^ 2) (poissonMeasure (l / 2)) :=
      (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mp
        (memLp_two_cast_poissonMeasure (l / 2))
    have h12_po : Integrable (fun i : ℕ => (2 * r + r ^ 2) + (4 + 4 * r) * (i : ℝ))
        (poissonMeasure (l / 2)) :=
      (integrable_const _).add
        ((integrable_cast_poissonMeasure (l / 2)).const_mul (4 + 4 * r))
    have hint_po2 : Integrable
        (fun i : ℕ => (2 * r + r ^ 2) + (4 + 4 * r) * (i : ℝ) + 4 * (i : ℝ) ^ 2)
        (poissonMeasure (l / 2)) :=
      h12_po.add (hint_sq_po.const_mul 4)
    have hnn_po2 : ∀ i : ℕ, 0 ≤ (2 * r + r ^ 2) + (4 + 4 * r) * (i : ℝ) + 4 * (i : ℝ) ^ 2 :=
      fun i => by positivity
    rw [← ofReal_integral_eq_lintegral_ofReal hint_po2 (ae_of_all _ hnn_po2),
      integral_add (f := fun i : ℕ => (2 * r + r ^ 2) + (4 + 4 * r) * (i : ℝ))
        (g := fun i : ℕ => 4 * (i : ℝ) ^ 2) h12_po (hint_sq_po.const_mul 4),
      integral_add (f := fun _ : ℕ => 2 * r + r ^ 2)
        (g := fun i : ℕ => (4 + 4 * r) * (i : ℝ)) (integrable_const _)
        ((integrable_cast_poissonMeasure (l / 2)).const_mul (4 + 4 * r)),
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_const_mul, integral_cast_poissonMeasure,
      integral_const_mul, integral_cast_sq_poissonMeasure]
    congr 1
    push_cast
    ring
  have hint2 : Integrable (fun x : ℝ => x ^ 2) (ncChiSqReal r l) := by
    refine ⟨by fun_prop, ?_⟩
    rw [HasFiniteIntegral]
    have hen : (∫⁻ x, ‖x ^ 2‖ₑ ∂ncChiSqReal r l) =
        ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂ncChiSqReal r l :=
      lintegral_congr fun x => Real.enorm_eq_ofReal (sq_nonneg x)
    rw [hen, hnc_lint2]
    exact ENNReal.ofReal_lt_top
  have hmem2 : MemLp (id : ℝ → ℝ) 2 (ncChiSqReal r l) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr hint2
  have hint1 : Integrable (id : ℝ → ℝ) (ncChiSqReal r l) :=
    memLp_one_iff_integrable.mp (hmem2.mono_exponent one_le_two)
  have hmean : ∫ x, x ∂(ncChiSqReal r l) = r + (l : ℝ) := by
    have h := ofReal_integral_eq_lintegral_ofReal hint1 hae_nn
    simp only [id_eq] at h
    rw [hnc_lint1] at h
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hae_nn) (by positivity)).mp h
  have hsq : ∫ x, x ^ 2 ∂(ncChiSqReal r l) =
      (r + (l : ℝ)) ^ 2 + 2 * (r + 2 * (l : ℝ)) := by
    have h := ofReal_integral_eq_lintegral_ofReal hint2 (ae_of_all _ fun x => sq_nonneg x)
    rw [hnc_lint2] at h
    exact (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg fun x => sq_nonneg x) (by positivity)).mp h
  refine ⟨hmem2, hmean, ?_⟩
  rw [variance_eq_sub hmem2]
  change (∫ x, x ^ 2 ∂ncChiSqReal r l) - (∫ x, x ∂ncChiSqReal r l) ^ 2 = _
  rw [hsq, hmean]
  ring

/-- PSE Result (3.19 non-central chi-square moments).
Real-parameter companion (`0 ≤ lam`) for `ncChiSqReal r ⟨lam, hlam⟩`. -/
theorem result_3_19_non_central_chi_square_moments_real {r lam : ℝ} (hr : 0 < r) (hlam : 0 ≤ lam) :
    ∫ x, x ∂(ncChiSqReal r ⟨lam, hlam⟩) = r + lam ∧
      Var[id; ncChiSqReal r ⟨lam, hlam⟩] = 2 * (r + 2 * lam) := by
  obtain ⟨_, hm, hv⟩ := result_3_19_non_central_chi_square_moments hr ⟨lam, hlam⟩
  exact ⟨hm, hv⟩

/-! ### Section 3.20: Beta Distribution -/

private lemma integrable_and_moment_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k) (betaMeasure α β) ∧
      ∫ x, x ^ k ∂(betaMeasure α β) =
        ProbabilityTheory.beta (α + (k : ℝ)) β / ProbabilityTheory.beta α β := by
  have hαk : 0 < α + (k : ℝ) := by positivity
  have hb_pos : 0 < ProbabilityTheory.beta α β := ProbabilityTheory.beta_pos hα hβ
  have hbk_pos : 0 < ProbabilityTheory.beta (α + (k : ℝ)) β := ProbabilityTheory.beta_pos hαk hβ
  set R : ℝ := ProbabilityTheory.beta (α + (k : ℝ)) β / ProbabilityTheory.beta α β
  have hbpdf_meas : ∀ a b : ℝ, Measurable (betaPDF a b) :=
    fun a b => (measurable_betaPDFReal a b).ennreal_ofReal
  have hbpdf_nn : ∀ a b : ℝ, 0 < a → 0 < b → ∀ x : ℝ, 0 ≤ betaPDFReal a b x := by
    intro a b ha hb x
    by_cases hx : 0 < x ∧ x < 1
    · exact (betaPDFReal_pos hx.1 hx.2 ha hb).le
    · simp [betaPDFReal, hx]
  have hint_pdf_ak : Integrable (betaPDFReal (α + (k : ℝ)) β) volume := by
    refine ⟨(measurable_betaPDFReal _ _).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hen : (∫⁻ x, ‖betaPDFReal (α + (k : ℝ)) β x‖ₑ) = ∫⁻ x, betaPDF (α + (k : ℝ)) β x :=
      lintegral_congr fun x => Real.enorm_eq_ofReal (hbpdf_nn _ _ hαk hβ x)
    rw [hen, lintegral_betaPDF_eq_one hαk hβ]
    exact ENNReal.one_lt_top
  have hint_one_ak : ∫ x, betaPDFReal (α + (k : ℝ)) β x = 1 := by
    have h := lintegral_betaPDF_eq_one hαk hβ
    simp only [betaPDF] at h
    rw [← ofReal_integral_eq_lintegral_ofReal hint_pdf_ak
      (ae_of_all _ (hbpdf_nn _ _ hαk hβ)), ← ENNReal.ofReal_one] at h
    exact (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg (hbpdf_nn _ _ hαk hβ)) zero_le_one).mp h
  have hself : (fun x : ℝ => x ^ k * betaPDFReal α β x) =
      fun x : ℝ => R * betaPDFReal (α + (k : ℝ)) β x := by
    ext x
    by_cases hx : 0 < x ∧ x < 1
    · rw [betaPDFReal, ite_eq_left hx, betaPDFReal, ite_eq_left hx, ← Real.rpow_natCast x k]
      have hpow : x ^ (k : ℝ) * x ^ (α - 1) = x ^ (α + (k : ℝ) - 1) := by
        rw [← Real.rpow_add hx.1]; congr 1; ring
      dsimp only [R]
      calc
        x ^ (k : ℝ) * (1 / ProbabilityTheory.beta α β * x ^ (α - 1) * (1 - x) ^ (β - 1))
          = (ProbabilityTheory.beta (α + (k : ℝ)) β / ProbabilityTheory.beta α β) *
              (1 / ProbabilityTheory.beta (α + (k : ℝ)) β *
                (x ^ (k : ℝ) * x ^ (α - 1)) * (1 - x) ^ (β - 1)) := by
              field_simp [hb_pos.ne', hbk_pos.ne']
        _ = (ProbabilityTheory.beta (α + (k : ℝ)) β / ProbabilityTheory.beta α β) *
              (1 / ProbabilityTheory.beta (α + (k : ℝ)) β *
                x ^ (α + (k : ℝ) - 1) * (1 - x) ^ (β - 1)) := by rw [hpow]
    · simp [betaPDFReal, hx]
  have hint_k : Integrable (fun x : ℝ => x ^ k) (betaMeasure α β) := by
    rw [betaMeasure, integrable_withDensity_iff (hbpdf_meas α β)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine (hint_pdf_ak.const_mul R).congr (ae_of_all _ fun x => ?_)
    dsimp only
    rw [betaPDF, ENNReal.toReal_ofReal (hbpdf_nn α β hα hβ x), ← congrFun hself x]
  refine ⟨hint_k, ?_⟩
  rw [betaMeasure, integral_withDensity_eq_integral_toReal_smul (hbpdf_meas α β)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have htoReal : (fun x : ℝ => (betaPDF α β x).toReal • x ^ k) =
      fun x : ℝ => R * betaPDFReal (α + (k : ℝ)) β x := by
    ext x
    rw [betaPDF, ENNReal.toReal_ofReal (hbpdf_nn α β hα hβ x), smul_eq_mul, mul_comm,
      congrFun hself x]
  rw [htoReal, integral_const_mul, hint_one_ak, mul_one]

/-- PSE Result (3.20 beta moments).
For `0 < α` and `0 < β`, `betaMeasure α β` has mean `α / (α + β)` and variance
`α * β / ((α + β) ^ 2 * (α + β + 1))`. -/
theorem result_3_20_beta_moments {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ x, x ∂(betaMeasure α β) = α / (α + β) ∧
      Var[id; betaMeasure α β] = α * β / ((α + β) ^ 2 * (α + β + 1)) := by
  have : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
  have hαβ : 0 < α + β := add_pos hα hβ
  have hαβ1 : 0 < α + β + 1 := by linarith
  have hGα : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hGβ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  have hGαβ : Real.Gamma (α + β) ≠ 0 := (Real.Gamma_pos_of_pos hαβ).ne'
  have hmean : ∫ x, x ∂(betaMeasure α β) = α / (α + β) := by
    have h1 := (integrable_and_moment_betaMeasure hα hβ 1).2
    simp only [pow_one, Nat.cast_one] at h1
    rw [h1, ProbabilityTheory.beta, ProbabilityTheory.beta,
      show α + 1 + β = (α + β) + 1 from by ring,
      Real.Gamma_add_one hα.ne', Real.Gamma_add_one hαβ.ne']
    field_simp [hGα, hGβ, hGαβ, hαβ.ne']
  obtain ⟨hint2, hsq_raw⟩ := integrable_and_moment_betaMeasure hα hβ 2
  have hmem2 : MemLp (id : ℝ → ℝ) 2 (betaMeasure α β) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr hint2
  have hsq : ∫ x, x ^ 2 ∂(betaMeasure α β) = α * (α + 1) / ((α + β) * (α + β + 1)) := by
    simp only [Nat.cast_ofNat] at hsq_raw
    rw [hsq_raw, ProbabilityTheory.beta, ProbabilityTheory.beta]
    have hGa2 : Real.Gamma (α + 2) = (α + 1) * (α * Real.Gamma α) := by
      rw [show α + 2 = (α + 1) + 1 from by ring, Real.Gamma_add_one (by positivity),
        Real.Gamma_add_one hα.ne']
    have hGab2 : Real.Gamma (α + 2 + β) = (α + β + 1) * ((α + β) * Real.Gamma (α + β)) := by
      rw [show α + 2 + β = (α + β + 1) + 1 from by ring, Real.Gamma_add_one hαβ1.ne',
        Real.Gamma_add_one hαβ.ne']
    rw [hGa2, hGab2]
    field_simp [hGα, hGβ, hGαβ, hαβ.ne', hαβ1.ne']
  refine ⟨hmean, ?_⟩
  rw [variance_eq_sub hmem2]
  change (∫ x, x ^ 2 ∂betaMeasure α β) - (∫ x, x ∂betaMeasure α β) ^ 2 = _
  rw [hsq, hmean]
  field_simp [hαβ.ne', hαβ1.ne']
  ring

/-! ### Section 3.21: Pareto Distribution -/

private lemma integrable_and_moment_paretoMeasure {β α : ℝ} (hβ : 0 < β) {k : ℕ}
    (hk : (k : ℝ) < α) :
    Integrable (fun x : ℝ => x ^ k) (paretoMeasure β α) ∧
      ∫ x, x ^ k ∂(paretoMeasure β α) = α * β ^ k / (α - (k : ℝ)) := by
  have hα : 0 < α := lt_of_le_of_lt (Nat.cast_nonneg k) hk
  have hαk : 0 < α - (k : ℝ) := sub_pos.mpr hk
  set R : ℝ := α * β ^ k / (α - (k : ℝ))
  have hppdf_meas : ∀ b a : ℝ, Measurable (paretoPDF b a) :=
    fun b a => (measurable_paretoPDFReal b a).ennreal_ofReal
  have hint_pdf_ak : Integrable (paretoPDFReal β (α - (k : ℝ))) volume := by
    refine ⟨(measurable_paretoPDFReal _ _).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hen : (∫⁻ x, ‖paretoPDFReal β (α - (k : ℝ)) x‖ₑ) =
        ∫⁻ x, paretoPDF β (α - (k : ℝ)) x :=
      lintegral_congr fun x => Real.enorm_eq_ofReal (paretoPDFReal_nonneg hβ.le hαk.le x)
    rw [hen, lintegral_paretoPDF_eq_one hβ hαk]
    exact ENNReal.one_lt_top
  have hint_one_ak : ∫ x, paretoPDFReal β (α - (k : ℝ)) x = 1 := by
    have h := lintegral_paretoPDF_eq_one hβ hαk
    simp only [paretoPDF] at h
    rw [← ofReal_integral_eq_lintegral_ofReal hint_pdf_ak
      (ae_of_all _ (paretoPDFReal_nonneg hβ.le hαk.le)), ← ENNReal.ofReal_one] at h
    exact (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg (paretoPDFReal_nonneg hβ.le hαk.le)) zero_le_one).mp h
  have hself : (fun x : ℝ => x ^ k * paretoPDFReal β α x) =
      fun x : ℝ => R * paretoPDFReal β (α - (k : ℝ)) x := by
    ext x
    by_cases hx : β ≤ x
    · have hx0 : 0 < x := lt_of_lt_of_le hβ hx
      rw [paretoPDFReal, ite_eq_left hx, paretoPDFReal, ite_eq_left hx,
        ← Real.rpow_natCast x k]
      have hβ_split : β ^ α = β ^ k * β ^ (α - (k : ℝ)) := by
        rw [← Real.rpow_natCast β k, ← Real.rpow_add hβ]
        congr 1; ring
      have hx_split : x ^ (k : ℝ) * x ^ (-(α + 1)) = x ^ (-(α - (k : ℝ) + 1)) := by
        rw [← Real.rpow_add hx0]
        congr 1; ring
      dsimp only [R]
      rw [hβ_split]
      calc
        x ^ (k : ℝ) * (α * (β ^ k * β ^ (α - (k : ℝ))) * x ^ (-(α + 1)))
          = (α * β ^ k) * (β ^ (α - (k : ℝ)) * (x ^ (k : ℝ) * x ^ (-(α + 1)))) := by ring
        _ = (α * β ^ k / (α - (k : ℝ))) *
              ((α - (k : ℝ)) * β ^ (α - (k : ℝ)) * x ^ (-(α - (k : ℝ) + 1))) := by
              rw [hx_split]
              field_simp [hαk.ne']
    · simp [paretoPDFReal, hx]
  have hint_k : Integrable (fun x : ℝ => x ^ k) (paretoMeasure β α) := by
    rw [paretoMeasure, integrable_withDensity_iff (hppdf_meas β α)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine (hint_pdf_ak.const_mul R).congr (ae_of_all _ fun x => ?_)
    dsimp only
    rw [paretoPDF, ENNReal.toReal_ofReal (paretoPDFReal_nonneg hβ.le hα.le x),
      ← congrFun hself x]
  refine ⟨hint_k, ?_⟩
  rw [paretoMeasure, integral_withDensity_eq_integral_toReal_smul (hppdf_meas β α)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have htoReal : (fun x : ℝ => (paretoPDF β α x).toReal • x ^ k) =
      fun x : ℝ => R * paretoPDFReal β (α - (k : ℝ)) x := by
    ext x
    rw [paretoPDF, ENNReal.toReal_ofReal (paretoPDFReal_nonneg hβ.le hα.le x),
      smul_eq_mul, mul_comm, congrFun hself x]
  rw [htoReal, integral_const_mul, hint_one_ak, mul_one]

/-- PSE Result (3.21 Pareto moments).
Part 1: for `0 < β` and `1 < α`, `paretoMeasure β α` has finite mean `α * β / (α - 1)`. -/
theorem result_3_21_pareto_moments_part1 {β α : ℝ} (hβ : 0 < β) (hα : 1 < α) :
    Integrable (id : ℝ → ℝ) (paretoMeasure β α) ∧
      ∫ x, x ∂(paretoMeasure β α) = α * β / (α - 1) := by
  obtain ⟨hint, hval⟩ := integrable_and_moment_paretoMeasure hβ (k := 1) (by exact_mod_cast hα)
  exact ⟨hint.congr (ae_of_all _ fun x => pow_one x), by simpa using hval⟩

/-- PSE Result (3.21 Pareto moments).
Part 2: for `0 < β` and `2 < α`, `paretoMeasure β α` has `MemLp id 2` and variance
`α * β ^ 2 / ((α - 1) ^ 2 * (α - 2))`. -/
theorem result_3_21_pareto_moments_part2 {β α : ℝ} (hβ : 0 < β) (hα : 2 < α) :
    MemLp (id : ℝ → ℝ) 2 (paretoMeasure β α) ∧
      Var[id; paretoMeasure β α] = α * β ^ 2 / ((α - 1) ^ 2 * (α - 2)) := by
  have hα0 : 0 < α := by linarith
  have hα1 : 1 < α := by linarith
  have : IsProbabilityMeasure (paretoMeasure β α) := isProbabilityMeasure_paretoMeasure hβ hα0
  obtain ⟨hint2, hsq⟩ := integrable_and_moment_paretoMeasure hβ (k := 2) (by exact_mod_cast hα)
  simp only [Nat.cast_ofNat] at hsq
  have hmem2 : MemLp (id : ℝ → ℝ) 2 (paretoMeasure β α) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr hint2
  have hmean := (result_3_21_pareto_moments_part1 hβ hα1).2
  refine ⟨hmem2, ?_⟩
  rw [variance_eq_sub hmem2]
  change (∫ x, x ^ 2 ∂paretoMeasure β α) - (∫ x, x ∂paretoMeasure β α) ^ 2 = _
  rw [hsq, hmean]
  have ha1 : α - 1 ≠ 0 := by linarith
  have ha2 : α - 2 ≠ 0 := by linarith
  field_simp [ha1, ha2]
  ring

/-- PSE Result (3.21 Pareto moments).
Combined mean (`1 < α`) and variance (`2 < α`) of the Pareto distribution `paretoMeasure β α`
(`scale = β > 0`, `shape = α`). -/
theorem result_3_21_pareto_moments :
    (∀ {β α : ℝ}, 0 < β → 1 < α →
      Integrable (id : ℝ → ℝ) (paretoMeasure β α) ∧
        ∫ x, x ∂(paretoMeasure β α) = α * β / (α - 1)) ∧
    (∀ {β α : ℝ}, 0 < β → 2 < α →
      MemLp (id : ℝ → ℝ) 2 (paretoMeasure β α) ∧
        Var[id; paretoMeasure β α] = α * β ^ 2 / ((α - 1) ^ 2 * (α - 2))) :=
  ⟨fun hβ hα => result_3_21_pareto_moments_part1 hβ hα,
   fun hβ hα => result_3_21_pareto_moments_part2 hβ hα⟩

/-- PSE Result (3.21 Pareto moments).
Moment threshold, divergent half: for `0 < β`, `0 < α` and a natural `k` with
`α ≤ k`, `x ↦ x ^ k` is not integrable under `paretoMeasure β α`, so `𝔼[X ^ k] = +∞`. -/
theorem result_3_21_pareto_moments_not_integrable_pow {β α : ℝ} (hβ : 0 < β) (hα : 0 < α)
    {k : ℕ} (hk : α ≤ k) :
    ¬ Integrable (fun x : ℝ => x ^ k) (paretoMeasure β α) := by
  intro hint
  have hmeas : Measurable (paretoPDF β α) := (measurable_paretoPDFReal β α).ennreal_ofReal
  rw [paretoMeasure, integrable_withDensity_iff hmeas
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hint
  have hC : 0 < α * β ^ α := mul_pos hα (Real.rpow_pos_of_pos hβ α)
  have hon : IntegrableOn (fun x : ℝ => x ^ ((k : ℝ) - α - 1)) (Ioi β) volume := by
    refine IntegrableOn.congr_fun ((hint.integrableOn (s := Ioi β)).const_mul (α * β ^ α)⁻¹)
      (fun x hx => ?_) measurableSet_Ioi
    rw [mem_Ioi] at hx
    have hx0 : 0 < x := lt_trans hβ hx
    rw [paretoPDF, ENNReal.toReal_ofReal (paretoPDFReal_nonneg hβ.le hα.le x), paretoPDFReal,
      ite_eq_left hx.le, ← Real.rpow_natCast x k]
    have hsplit : x ^ (k : ℝ) * (α * β ^ α * x ^ (-(α + 1))) =
        α * β ^ α * x ^ ((k : ℝ) - α - 1) := by
      rw [show (k : ℝ) - α - 1 = (k : ℝ) + (-(α + 1)) by ring, Real.rpow_add hx0]; ring
    rw [hsplit]
    exact inv_mul_cancel_left₀ hC.ne' _
  rw [integrableOn_Ioi_rpow_iff hβ] at hon
  linarith

/-- PSE Result (3.21 Pareto moments).
For `0 < β` and `0 < α ≤ 1`, the Pareto mean is infinite: `id` is not integrable. -/
theorem result_3_21_pareto_moments_not_integrable {β α : ℝ} (hβ : 0 < β) (hα : 0 < α)
    (hα1 : α ≤ 1) :
    ¬ Integrable (id : ℝ → ℝ) (paretoMeasure β α) := by
  intro h
  exact result_3_21_pareto_moments_not_integrable_pow hβ hα (k := 1) (by exact_mod_cast hα1)
    (h.congr (ae_of_all _ fun x => (pow_one x).symm))

/-- PSE Result (3.21 Pareto moments).
For `0 < β` and `0 < α ≤ 2`, the Pareto variance is infinite: `id` is not in `L²`. -/
theorem result_3_21_pareto_moments_not_memLp_two {β α : ℝ} (hβ : 0 < β) (hα : 0 < α)
    (hα2 : α ≤ 2) :
    ¬ MemLp (id : ℝ → ℝ) 2 (paretoMeasure β α) := by
  intro h
  exact result_3_21_pareto_moments_not_integrable_pow hβ hα (k := 2) (by exact_mod_cast hα2)
    ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).mp h)

/-! ### Section 3.22: Lognormal Distribution -/

/-- PSE Result (3.22 lognormal moments).
If `Y` has the normal law `gaussianReal θ v`, then the lognormal variable `X = exp ∘ Y` has
mean `exp (θ + v / 2)` and variance `exp (2 * θ + 2 * v) - exp (2 * θ + v)`. -/
theorem result_3_22_lognormal_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {θ : ℝ} {v : ℝ≥0} (hY : HasLaw Y (gaussianReal θ v) P) :
    P[Real.exp ∘ Y] = Real.exp (θ + (v : ℝ) / 2) ∧
      Var[Real.exp ∘ Y; P] = Real.exp (2 * θ + 2 * (v : ℝ)) - Real.exp (2 * θ + (v : ℝ)) := by
  have : IsProbabilityMeasure (P.map Y) := by rw [hY.map_eq]; infer_instance
  have : IsProbabilityMeasure P := P.isProbabilityMeasure_of_map hY.aemeasurable
  have hmean : P[Real.exp ∘ Y] = Real.exp (θ + (v : ℝ) / 2) := by
    have h1 := mgf_gaussianReal hY 1
    simp only [mgf, one_mul, one_pow, mul_one] at h1
    exact h1
  have hsq_eq : (fun ω : Ω => (Real.exp (Y ω)) ^ 2) = fun ω : Ω => Real.exp (2 * Y ω) := by
    ext ω
    rw [← Real.exp_nat_mul, Nat.cast_ofNat]
  have hint_sq : Integrable (fun ω : Ω => (Real.exp (Y ω)) ^ 2) P := by
    rw [hsq_eq]
    exact hY.integrable_comp (f := fun y : ℝ => Real.exp (2 * y)) (integrable_exp_mul_gaussianReal 2)
  have hmem2 : MemLp (Real.exp ∘ Y) 2 P :=
    (memLp_two_iff_integrable_sq (Real.measurable_exp.comp_aemeasurable
      hY.aemeasurable).aestronglyMeasurable).mpr hint_sq
  have hsq : ∫ ω, (Real.exp (Y ω)) ^ 2 ∂P = Real.exp (2 * θ + 2 * (v : ℝ)) := by
    rw [hsq_eq]
    have h2 := mgf_gaussianReal hY 2
    simp only [mgf] at h2
    rw [h2]
    congr 1; ring
  refine ⟨hmean, ?_⟩
  rw [variance_eq_sub hmem2]
  change (∫ ω, (Real.exp (Y ω)) ^ 2 ∂P) - (P[Real.exp ∘ Y]) ^ 2 = _
  rw [hsq, hmean, ← Real.exp_nat_mul]
  congr 1
  congr 1
  push_cast
  ring

/-! ### Section 3.23: Weibull Distribution (Moments and Exponential Power) -/

/-- PSE Result (3.23 Weibull moments).
Cumulative distribution function `F(x | α, l) = 1 - exp (-((x / l) ^ α))` (`0 ≤ x`, `0` for `x < 0`)
of the Weibull distribution with shape `α > 0` and scale `l > 0`. -/
def weibullCDFReal (α l x : ℝ) : ℝ :=
  if 0 ≤ x then 1 - Real.exp (-((x / l) ^ α)) else 0

/-- PSE Result (3.23 Weibull moments).
Probability density function `(α / l) * (x / l) ^ (α - 1) * exp (-((x / l) ^ α))` (`0 < x`, `0`
for `x ≤ 0`) of the Weibull distribution with shape `α > 0` and scale `l > 0`. -/
def weibullPDFReal (α l x : ℝ) : ℝ :=
  if 0 < x then (α / l) * (x / l) ^ (α - 1) * Real.exp (-((x / l) ^ α)) else 0

/-- PSE Result (3.23 Weibull moments).
`ℝ≥0∞`-valued density of the Weibull distribution. -/
def weibullPDF (α l x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (weibullPDFReal α l x)

/-- PSE Result (3.23 Weibull moments).
Weibull probability measure on `ℝ` with shape `α > 0` and scale `l > 0`. -/
def weibull (α l : ℝ) : Measure ℝ :=
  volume.withDensity (weibullPDF α l)

/-- PSE Result (3.23 Weibull moments).
Nonnegativity of `weibullPDFReal α l x` for `0 < α` and `0 < l`. -/
theorem weibullPDFReal_nonneg {α l : ℝ} (hα : 0 < α) (hl : 0 < l) (x : ℝ) :
    0 ≤ weibullPDFReal α l x := by
  unfold weibullPDFReal
  split_ifs with hx
  · have hxl : 0 < x / l := div_pos hx hl
    positivity
  · exact le_rfl

/-- PSE Result (3.23 Weibull moments).
Measurability of `weibullPDFReal α l`. -/
@[fun_prop]
theorem measurable_weibullPDFReal (α l : ℝ) : Measurable (weibullPDFReal α l) := by
  unfold weibullPDFReal
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  exact ((measurable_const.mul ((measurable_id.div_const l).pow_const _)).mul
    (Real.measurable_exp.comp (((measurable_id.div_const l).pow_const _).neg)))

/-- PSE Result (3.23 Weibull moments).
Measurability of `weibullPDF α l`. -/
@[fun_prop]
theorem measurable_weibullPDF (α l : ℝ) : Measurable (weibullPDF α l) :=
  (measurable_weibullPDFReal α l).ennreal_ofReal

private lemma integrable_and_moment_weibull_vol {α l : ℝ} (hα : 0 < α) (hl : 0 < l) (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k * weibullPDFReal α l x) volume ∧
      ∫ x : ℝ, x ^ k * weibullPDFReal α l x = l ^ k * Real.Gamma (1 + (k : ℝ) / α) := by
  set b : ℝ := l ^ (-α) with hb_def
  have hb : 0 < b := Real.rpow_pos_of_pos hl (-α)
  have hq : -1 < (k : ℝ) + α - 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hpt : EqOn (fun x : ℝ => x ^ k * weibullPDFReal α l x)
      (fun x : ℝ => (α * b) * (x ^ ((k : ℝ) + α - 1) * Real.exp (-b * x ^ α))) (Ioi 0) := by
    intro x hx
    rw [mem_Ioi] at hx
    dsimp only
    rw [weibullPDFReal, ite_eq_left hx, ← Real.rpow_natCast x k]
    have hxl_pow : (x / l) ^ (α - 1) = l ^ (-(α - 1)) * x ^ (α - 1) := by
      rw [div_eq_inv_mul, Real.mul_rpow (inv_nonneg.mpr hl.le) hx.le,
        Real.inv_rpow hl.le, Real.rpow_neg hl.le]
    have hxl_a : (x / l) ^ α = b * x ^ α := by
      rw [div_eq_inv_mul, Real.mul_rpow (inv_nonneg.mpr hl.le) hx.le,
        Real.inv_rpow hl.le, ← Real.rpow_neg hl.le, ← hb_def]
    have hl_prod : (α / l) * l ^ (-(α - 1)) = α * b := by
      have hl1 : l⁻¹ * l ^ (-(α - 1)) = l ^ (-α) := by
        rw [← Real.rpow_neg_one l, ← Real.rpow_add hl]
        congr 1; ring
      rw [div_eq_mul_inv, mul_assoc, hl1, ← hb_def]
    have hx_prod : x ^ (k : ℝ) * x ^ (α - 1) = x ^ ((k : ℝ) + α - 1) := by
      rw [← Real.rpow_add hx]; congr 1; ring
    rw [hxl_pow, hxl_a, neg_mul]
    calc
      x ^ (k : ℝ) * (α / l * (l ^ (-(α - 1)) * x ^ (α - 1)) * Real.exp (-(b * x ^ α)))
        = ((α / l) * l ^ (-(α - 1))) * ((x ^ (k : ℝ) * x ^ (α - 1)) * Real.exp (-(b * x ^ α))) := by
            ring
      _ = α * b * (x ^ ((k : ℝ) + α - 1) * Real.exp (-(b * x ^ α))) := by
            rw [hl_prod, hx_prod]
  have hmodel := integrableOn_rpow_mul_exp_neg_mul_rpow (p := α) (s := (k : ℝ) + α - 1) (b := b)
    hq hα hb
  have hIoi : IntegrableOn (fun x : ℝ => x ^ k * weibullPDFReal α l x) (Ioi 0) volume :=
    IntegrableOn.congr_fun (hmodel.const_mul (α * b)) hpt.symm measurableSet_Ioi
  have hIic : IntegrableOn (fun x : ℝ => x ^ k * weibullPDFReal α l x) (Iic 0) volume := by
    refine integrableOn_zero.congr_fun (fun x hx => ?_) measurableSet_Iic
    rw [mem_Iic] at hx
    dsimp only
    rw [weibullPDFReal, ite_eq_right (not_lt.mpr hx), mul_zero]
  have hint : Integrable (fun x : ℝ => x ^ k * weibullPDFReal α l x) volume := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
    exact ⟨hIic, hIoi⟩
  refine ⟨hint, ?_⟩
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn]
  have hzero_left : ∫ x in Iic (0 : ℝ), x ^ k * weibullPDFReal α l x = 0 := by
    rw [setIntegral_congr_fun measurableSet_Iic (g := fun _ => 0)]
    · simp
    · intro x hx
      rw [mem_Iic] at hx
      dsimp only
      rw [weibullPDFReal, ite_eq_right (not_lt.mpr hx), mul_zero]
  rw [hzero_left, zero_add, setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul,
    integral_rpow_mul_exp_neg_mul_rpow hα hq hb]
  have hexp_b : b ^ (-((k : ℝ) + α - 1 + 1) / α) = l ^ ((k : ℝ) + α) := by
    rw [hb_def, ← Real.rpow_mul hl.le]
    congr 1
    field_simp [hα.ne']
    ring
  have hb_mul : b * l ^ ((k : ℝ) + α) = l ^ k := by
    rw [hb_def, ← Real.rpow_add hl, show -α + ((k : ℝ) + α) = (k : ℝ) from by ring,
      Real.rpow_natCast]
  have hg_arg : ((k : ℝ) + α - 1 + 1) / α = 1 + (k : ℝ) / α := by
    field_simp [hα.ne']; ring
  rw [hexp_b, hg_arg]
  calc
    α * b * (l ^ ((k : ℝ) + α) * (1 / α) * Real.Gamma (1 + (k : ℝ) / α))
      = (α * (1 / α)) * (b * l ^ ((k : ℝ) + α)) * Real.Gamma (1 + (k : ℝ) / α) := by ring
    _ = l ^ k * Real.Gamma (1 + (k : ℝ) / α) := by
          rw [mul_one_div_cancel hα.ne', one_mul, hb_mul]

/-- PSE Result (3.23 Weibull moments).
For `0 < α` and `0 < l`, `weibull α l` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_weibull {α l : ℝ} (hα : 0 < α) (hl : 0 < l) :
    IsProbabilityMeasure (weibull α l) := by
  refine ⟨?_⟩
  rw [weibull, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  obtain ⟨hint0, hval0⟩ := integrable_and_moment_weibull_vol hα hl 0
  have hint : Integrable (weibullPDFReal α l) volume := by simpa using hint0
  have hval : ∫ x, weibullPDFReal α l x = 1 := by
    simpa [Real.Gamma_one] using hval0
  simp only [weibullPDF]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (weibullPDFReal_nonneg hα hl)),
    hval, ENNReal.ofReal_one]

/-- PSE Result (3.23 Weibull moments).
For `0 < α` and `0 < l`, `weibull α l` has mean `l * Γ(1 + 1 / α)` and variance
`l ^ 2 * (Γ(1 + 2 / α) - Γ(1 + 1 / α) ^ 2)`. -/
theorem result_3_23_weibull_moments {α l : ℝ} (hα : 0 < α) (hl : 0 < l) :
    ∫ x, x ∂(weibull α l) = l * Real.Gamma (1 + 1 / α) ∧
      Var[id; weibull α l] =
        l ^ 2 * (Real.Gamma (1 + 2 / α) - (Real.Gamma (1 + 1 / α)) ^ 2) := by
  have : IsProbabilityMeasure (weibull α l) := isProbabilityMeasure_weibull hα hl
  have hpdf_nn := weibullPDFReal_nonneg hα hl
  obtain ⟨hint1_vol, hval1⟩ := integrable_and_moment_weibull_vol hα hl 1
  obtain ⟨hint2_vol, hval2⟩ := integrable_and_moment_weibull_vol hα hl 2
  have hint2 : Integrable (fun x : ℝ => x ^ 2) (weibull α l) := by
    rw [weibull, integrable_withDensity_iff (measurable_weibullPDF α l)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine hint2_vol.congr (ae_of_all _ fun x => ?_)
    dsimp only
    rw [weibullPDF, ENNReal.toReal_ofReal (hpdf_nn x)]
  have hmem2 : MemLp (id : ℝ → ℝ) 2 (weibull α l) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr hint2
  have hmean : ∫ x, x ∂(weibull α l) = l * Real.Gamma (1 + 1 / α) := by
    rw [weibull, integral_withDensity_eq_integral_toReal_smul (measurable_weibullPDF α l)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have htoReal : (fun x : ℝ => (weibullPDF α l x).toReal • x) =
        fun x : ℝ => x ^ 1 * weibullPDFReal α l x := by
      ext x
      rw [weibullPDF, ENNReal.toReal_ofReal (hpdf_nn x), smul_eq_mul, pow_one, mul_comm]
    rw [htoReal, hval1]
    simp
  have hsq : ∫ x, x ^ 2 ∂(weibull α l) = l ^ 2 * Real.Gamma (1 + 2 / α) := by
    rw [weibull, integral_withDensity_eq_integral_toReal_smul (measurable_weibullPDF α l)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have htoReal : (fun x : ℝ => (weibullPDF α l x).toReal • x ^ 2) =
        fun x : ℝ => x ^ 2 * weibullPDFReal α l x := by
      ext x
      rw [weibullPDF, ENNReal.toReal_ofReal (hpdf_nn x), smul_eq_mul, mul_comm]
    rw [htoReal, hval2]
    norm_cast
  refine ⟨hmean, ?_⟩
  rw [variance_eq_sub hmem2]
  change (∫ x, x ^ 2 ∂weibull α l) - (∫ x, x ∂weibull α l) ^ 2 = _
  rw [hsq, hmean]
  ring

/-- PSE Result (3.23 Weibull moments).
The cumulative distribution function of `weibull α l` (`0 < α`, `0 < l`) is `weibullCDFReal α l`. -/
theorem cdf_weibull_eq {α l : ℝ} (hα : 0 < α) (hl : 0 < l) (x : ℝ) :
    cdf (weibull α l) x = weibullCDFReal α l x := by
  have : IsProbabilityMeasure (weibull α l) := isProbabilityMeasure_weibull hα hl
  rcases le_or_gt x 0 with hx | hx
  · rw [cdf_eq_real, measureReal_def, weibull, withDensity_apply _ measurableSet_Iic]
    have h0 : ∫⁻ y in Iic x, weibullPDF α l y = 0 := by
      rw [setLIntegral_congr_fun measurableSet_Iic (g := fun _ => 0)]
      · simp
      · intro y hy
        have hy0 : y ≤ 0 := le_trans hy hx
        simp [weibullPDF, weibullPDFReal, not_lt.mpr hy0]
    rw [h0, ENNReal.toReal_zero, weibullCDFReal]
    rcases lt_or_eq_of_le hx with hlt | rfl
    · rw [ite_eq_right (not_le.mpr hlt)]
    · rw [ite_eq_left le_rfl, zero_div, Real.zero_rpow hα.ne', neg_zero, Real.exp_zero, sub_self]
  · -- For x > 0, use survival integral on Ioi x where y / l > 0 is smooth
    have hcompl : (weibull α l).real (Iic x) = 1 - (weibull α l).real (Ioi x) := by
      have hu : (Iic x ∪ Ioi x : Set ℝ) = univ := Iic_union_Ioi
      have hd : Disjoint (Iic x) (Ioi x) := Iic_disjoint_Ioi le_rfl
      have hm := measureReal_union hd measurableSet_Ioi (μ := weibull α l)
      rw [hu, probReal_univ] at hm
      linarith
    rw [cdf_eq_real, hcompl, measureReal_def, weibull, withDensity_apply _ measurableSet_Ioi]
    obtain ⟨hint0, _⟩ := integrable_and_moment_weibull_vol hα hl 0
    have hint_pdf : Integrable (weibullPDFReal α l) volume := by simpa using hint0
    simp only [weibullPDF]
    rw [← ofReal_integral_eq_lintegral_ofReal (hint_pdf.integrableOn (s := Ioi x))
      (ae_of_all _ (weibullPDFReal_nonneg hα hl))]
    let G : ℝ → ℝ := fun y => -Real.exp (-((y / l) ^ α))
    have hG_deriv : ∀ y ∈ Ici x, HasDerivAt G (weibullPDFReal α l y) y := by
      intro y hy
      have hy0 : 0 < y := lt_of_lt_of_le hx hy
      have hyl : 0 < y / l := div_pos hy0 hl
      have hd1 : HasDerivAt (fun t : ℝ => (t / l) ^ α) (α * (y / l) ^ (α - 1) * l⁻¹) y := by
        have hlin : HasDerivAt (fun t : ℝ => t / l) l⁻¹ y := by
          simpa [div_eq_mul_inv] using (hasDerivAt_id y).mul_const l⁻¹
        exact (Real.hasDerivAt_rpow_const (p := α) (Or.inl hyl.ne')).comp y hlin
      have hd2 := ((hd1.neg).exp).neg
      have hd2' : HasDerivAt G (-(Real.exp (-((y / l) ^ α)) *
          -(α * (y / l) ^ (α - 1) * l⁻¹))) y := hd2
      refine hd2'.congr_deriv ?_
      rw [weibullPDFReal, ite_eq_left hy0]
      ring
    have hG_top : Tendsto G atTop (𝓝 0) := by
      have h1 : Tendsto (fun y : ℝ => y / l) atTop atTop := tendsto_id.atTop_div_const hl
      have h2 : Tendsto (fun y : ℝ => (y / l) ^ α) atTop atTop :=
        (tendsto_rpow_atTop hα).comp h1
      have h3 : Tendsto (fun y : ℝ => Real.exp (-((y / l) ^ α))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h2)
      have h4 := h3.neg
      rw [neg_zero] at h4
      exact h4.congr (fun _ => rfl)
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (a := x)
      hG_deriv (hint_pdf.integrableOn (s := Ioi x)) hG_top
    have hGx : 0 - G x = Real.exp (-((x / l) ^ α)) := by simp [G]
    rw [hGx] at hftc
    rw [hftc, ENNReal.toReal_ofReal (Real.exp_pos _).le, weibullCDFReal, ite_eq_left hx.le]

/-- PSE Result (3.23 power of an exponential variable).
If `0 < l`, `0 < α`, and `Y` has the scale-`l` exponential distribution `expMeasure (1 / l)`,
then `Y ^ (1 / α)` has the Weibull distribution `weibull α (l ^ (1 / α))`. -/
theorem result_3_23_power_exponential_variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {l α : ℝ} (hl : 0 < l) (hα : 0 < α)
    (hY : HasLaw Y (expMeasure (1 / l)) P) :
    HasLaw (fun ω => (Y ω) ^ (1 / α)) (weibull α (l ^ (1 / α))) P := by
  have hr : 0 < 1 / l := one_div_pos.mpr hl
  have hla : 0 < l ^ (1 / α) := Real.rpow_pos_of_pos hl (1 / α)
  have : IsProbabilityMeasure (expMeasure (1 / l)) := isProbabilityMeasure_expMeasure hr
  have : IsProbabilityMeasure (weibull α (l ^ (1 / α))) := isProbabilityMeasure_weibull hα hla
  have : IsProbabilityMeasure (P.map Y) := by rw [hY.map_eq]; infer_instance
  have : IsProbabilityMeasure P := P.isProbabilityMeasure_of_map hY.aemeasurable
  let g : ℝ → ℝ := fun y => y ^ (1 / α)
  have hg : Measurable g := measurable_id.pow_const (1 / α)
  have haem : AEMeasurable (fun ω => (Y ω) ^ (1 / α)) P := hg.comp_aemeasurable hY.aemeasurable
  refine ⟨haem, ?_⟩
  have : IsProbabilityMeasure (P.map (fun ω => (Y ω) ^ (1 / α))) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable haem MeasurableSet.univ, preimage_univ, measure_univ]⟩
  apply Measure.eq_of_cdf
  ext x
  rw [cdf_weibull_eq hα hla x, cdf_eq_real]
  have hmap : P.map (fun ω => (Y ω) ^ (1 / α)) = (expMeasure (1 / l)).map g := by
    change P.map (g ∘ Y) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hY.aemeasurable, hY.map_eq]
  rw [hmap, measureReal_def, Measure.map_apply hg measurableSet_Iic]
  have hnull_neg : (expMeasure (1 / l)) (Iio 0) = 0 := by
    rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iio]
    exact lintegral_gammaPDF_of_nonpos le_rfl
  have hpos_inter : (expMeasure (1 / l)) (Ici 0 ∩ g ⁻¹' Iic x) =
      (expMeasure (1 / l)) (g ⁻¹' Iic x) := by
    have hdiff : (g ⁻¹' Iic x) \ (Ici 0 ∩ g ⁻¹' Iic x) ⊆ Iio 0 := by
      intro y hy
      simp only [Set.mem_sdiff, mem_inter_iff, mem_Ici, not_and] at hy
      exact not_le.mp (fun h => hy.2 h hy.1)
    exact measure_eq_measure_of_null_sdiff inter_subset_right (measure_mono_null hdiff hnull_neg)
  rw [← hpos_inter]
  rcases lt_or_ge x 0 with hx | hx
  · have hempty : Ici 0 ∩ g ⁻¹' Iic x = ∅ := by
      ext y
      simp only [mem_inter_iff, mem_Ici, mem_preimage, mem_Iic, mem_empty_iff_false, iff_false,
        not_and, g]
      intro hy0 hle
      have hnn : 0 ≤ y ^ (1 / α) := Real.rpow_nonneg hy0 (1 / α)
      linarith
    rw [hempty, measure_empty, ENNReal.toReal_zero, weibullCDFReal, ite_eq_right (not_le.mpr hx)]
  · have hset : Ici 0 ∩ g ⁻¹' Iic x = Ici 0 ∩ Iic (x ^ α) := by
      ext y
      simp only [mem_inter_iff, mem_Ici, mem_preimage, mem_Iic, g]
      constructor
      · rintro ⟨hy0, hle⟩
        refine ⟨hy0, ?_⟩
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hy0 (1 / α)) hle hα.le
        rwa [← Real.rpow_mul hy0, one_div_mul_cancel hα.ne', Real.rpow_one] at hpow
      · rintro ⟨hy0, hle⟩
        refine ⟨hy0, ?_⟩
        have hpow := Real.rpow_le_rpow hy0 hle (one_div_pos.mpr hα).le
        rwa [← Real.rpow_mul hx, mul_one_div_cancel hα.ne', Real.rpow_one] at hpow
    have hpos_inter2 : (expMeasure (1 / l)) (Ici 0 ∩ Iic (x ^ α)) =
        (expMeasure (1 / l)) (Iic (x ^ α)) := by
      have hdiff : Iic (x ^ α) \ (Ici 0 ∩ Iic (x ^ α)) ⊆ Iio 0 := by
        intro y hy
        simp only [Set.mem_sdiff, mem_inter_iff, mem_Ici, not_and] at hy
        exact not_le.mp (fun h => hy.2 h hy.1)
      exact measure_eq_measure_of_null_sdiff inter_subset_right (measure_mono_null hdiff hnull_neg)
    have hxa_nn : 0 ≤ x ^ α := Real.rpow_nonneg hx α
    rw [hset, hpos_inter2, ← measureReal_def, ← cdf_eq_real,
      cdf_expMeasure_eq hr (x ^ α), ite_eq_left hxa_nn, weibullCDFReal, ite_eq_left hx]
    congr 2
    rw [Real.div_rpow hx hla.le, ← Real.rpow_mul hl.le, one_div_mul_cancel hα.ne', Real.rpow_one]
    ring

/-! ### Section 3.24: Type I Extreme Value (Gumbel) Distribution -/

/-- PSE Result (3.24 extreme value transformations).
Cumulative distribution function `F(x) = exp (-exp (-x))` of the standard Type I Extreme Value
(maximum Gumbel) distribution. -/
def gumbelCDFReal (x : ℝ) : ℝ :=
  Real.exp (-Real.exp (-x))

/-- PSE Result (3.24 extreme value transformations).
Probability density function `f(x) = exp (-x) * exp (-exp (-x))` of the standard Type I Extreme
Value (maximum Gumbel) distribution. -/
def gumbelPDFReal (x : ℝ) : ℝ :=
  Real.exp (-x) * Real.exp (-Real.exp (-x))

/-- PSE Result (3.24 extreme value transformations).
`ℝ≥0∞`-valued density of the standard Gumbel distribution. -/
def gumbelPDF (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (gumbelPDFReal x)

/-- PSE Result (3.24 extreme value transformations).
Standard Type I Extreme Value (maximum Gumbel) probability measure on `ℝ`. -/
def gumbel : Measure ℝ :=
  volume.withDensity gumbelPDF

/-- PSE Result (3.24 extreme value transformations).
Strict positivity of `gumbelPDFReal x`. -/
theorem gumbelPDFReal_pos (x : ℝ) : 0 < gumbelPDFReal x := by
  unfold gumbelPDFReal
  positivity

/-- PSE Result (3.24 extreme value transformations).
Nonnegativity of `gumbelPDFReal x`. -/
theorem gumbelPDFReal_nonneg (x : ℝ) : 0 ≤ gumbelPDFReal x :=
  (gumbelPDFReal_pos x).le

/-- PSE Result (3.24 extreme value transformations).
Measurability of `gumbelPDFReal`. -/
@[fun_prop]
theorem measurable_gumbelPDFReal : Measurable gumbelPDFReal := by
  unfold gumbelPDFReal
  fun_prop

/-- PSE Result (3.24 extreme value transformations).
Measurability of `gumbelPDF`. -/
@[fun_prop]
theorem measurable_gumbelPDF : Measurable gumbelPDF := by
  unfold gumbelPDF
  fun_prop

/-- PSE Result (3.24 extreme value transformations).
Derivative of `gumbelCDFReal` is `gumbelPDFReal`. -/
theorem hasDerivAt_gumbelCDFReal (x : ℝ) :
    HasDerivAt gumbelCDFReal (gumbelPDFReal x) x := by
  unfold gumbelCDFReal gumbelPDFReal
  have hd1 := ((hasDerivAt_neg x).exp).neg
  have hd2 : HasDerivAt (fun t : ℝ => Real.exp (-Real.exp (-t)))
      (Real.exp (-Real.exp (-x)) * - (Real.exp (-x) * -1)) x := hd1.exp
  exact hd2.congr_deriv (by ring)

private lemma tendsto_gumbelCDFReal_atBot :
    Tendsto gumbelCDFReal atBot (𝓝 0) := by
  unfold gumbelCDFReal
  have h1 : Tendsto (fun x : ℝ => Real.exp (-x)) atBot atTop :=
    Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop
  exact (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)).congr (fun _ => rfl)

private lemma tendsto_gumbelCDFReal_atTop :
    Tendsto gumbelCDFReal atTop (𝓝 1) := by
  unfold gumbelCDFReal
  have h1 : Tendsto (fun x : ℝ => -Real.exp (-x)) atTop (𝓝 (-0)) :=
    (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).neg
  rw [neg_zero] at h1
  have h2 := Real.continuous_exp.continuousAt.tendsto.comp h1
  rw [Real.exp_zero] at h2
  exact h2.congr (fun _ => rfl)

/-- PSE Result (3.24 extreme value transformations).
Integrability of `gumbelPDFReal` on `ℝ`. -/
theorem integrable_gumbelPDFReal : Integrable gumbelPDFReal volume := by
  have hIoi : IntegrableOn gumbelPDFReal (Ioi 0) volume :=
    integrableOn_Ioi_deriv_of_nonneg' (a := 0)
      (fun x _ => hasDerivAt_gumbelCDFReal x)
      (fun x _ => gumbelPDFReal_nonneg x)
      tendsto_gumbelCDFReal_atTop
  have hIoi_neg : IntegrableOn (fun u : ℝ => gumbelPDFReal (-u)) (Ioi 0) volume := by
    have hd : ∀ u ∈ Ici (0 : ℝ),
        HasDerivAt (fun t : ℝ => -gumbelCDFReal (-t)) (gumbelPDFReal (-u)) u := by
      intro u _
      have hc := (hasDerivAt_gumbelCDFReal (-u)).comp u (hasDerivAt_neg u)
      exact (hc.neg).congr_deriv (by ring)
    have ht : Tendsto (fun t : ℝ => -gumbelCDFReal (-t)) atTop (𝓝 (-0)) :=
      (tendsto_gumbelCDFReal_atBot.comp tendsto_neg_atTop_atBot).neg
    exact integrableOn_Ioi_deriv_of_nonneg' (a := 0) hd
      (fun u _ => gumbelPDFReal_nonneg (-u)) ht
  have hIio : IntegrableOn gumbelPDFReal (Iio 0) volume := by
    have hmp : MeasurePreserving (fun x : ℝ => -x) volume volume :=
      Measure.measurePreserving_neg volume
    have hpre : (fun x : ℝ => -x) ⁻¹' Ioi (0 : ℝ) = Iio 0 := by ext x; simp
    have hc := (hmp.integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hIoi_neg
    rw [hpre] at hc
    exact hc.congr_fun (fun x _ => by simp) measurableSet_Iio
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  exact ⟨(integrableOn_Iic_iff_integrableOn_Iio).mpr hIio, hIoi⟩

/-- PSE Result (3.24 extreme value transformations).
`gumbel` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_gumbel : IsProbabilityMeasure gumbel := by
  refine ⟨?_⟩
  rw [gumbel, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp only [gumbelPDF]
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_gumbelPDFReal
    (ae_of_all _ gumbelPDFReal_nonneg)]
  have hint := integral_of_hasDerivAt_of_tendsto hasDerivAt_gumbelCDFReal
    integrable_gumbelPDFReal tendsto_gumbelCDFReal_atBot tendsto_gumbelCDFReal_atTop
  rw [sub_zero] at hint
  rw [hint, ENNReal.ofReal_one]

/-- PSE Result (3.24 extreme value transformations).
The cumulative distribution function of `gumbel` is `gumbelCDFReal x = exp (-exp (-x))`. -/
theorem cdf_gumbel_eq (x : ℝ) : cdf gumbel x = gumbelCDFReal x := by
  have : IsProbabilityMeasure gumbel := isProbabilityMeasure_gumbel
  rw [cdf_eq_real, measureReal_def, gumbel, withDensity_apply _ measurableSet_Iic]
  simp only [gumbelPDF]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_gumbelPDFReal.integrableOn (s := Iic x))
    (ae_of_all _ gumbelPDFReal_nonneg)]
  have hftc := integral_Iic_of_hasDerivAt_of_tendsto' (a := x)
    (fun y _ => hasDerivAt_gumbelCDFReal y)
    (integrable_gumbelPDFReal.integrableOn (s := Iic x))
    tendsto_gumbelCDFReal_atBot
  rw [sub_zero] at hftc
  rw [hftc, ENNReal.toReal_ofReal (by unfold gumbelCDFReal; positivity)]

/-- PSE Result (3.24 extreme value transformations).
Part (i): if `Y` has the unit-scale exponential distribution `expMeasure 1`, then `-log Y` has the
standard Type I Extreme Value (Gumbel) distribution `gumbel`. -/
theorem result_3_24_extreme_value_transformations_part1 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} (hY : HasLaw Y (expMeasure 1) P) :
    HasLaw (fun ω => -Real.log (Y ω)) gumbel P := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have : IsProbabilityMeasure gumbel := isProbabilityMeasure_gumbel
  have : IsProbabilityMeasure (P.map Y) := by rw [hY.map_eq]; infer_instance
  have : IsProbabilityMeasure P := P.isProbabilityMeasure_of_map hY.aemeasurable
  let g : ℝ → ℝ := fun y => -Real.log y
  have hg : Measurable g := Real.measurable_log.neg
  have haem : AEMeasurable (fun ω => -Real.log (Y ω)) P := hg.comp_aemeasurable hY.aemeasurable
  refine ⟨haem, ?_⟩
  have : IsProbabilityMeasure (P.map (fun ω => -Real.log (Y ω))) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable haem MeasurableSet.univ, preimage_univ, measure_univ]⟩
  apply Measure.eq_of_cdf
  ext x
  rw [cdf_gumbel_eq x, cdf_eq_real]
  have hmap : P.map (fun ω => -Real.log (Y ω)) = (expMeasure 1).map g := by
    change P.map (g ∘ Y) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hY.aemeasurable, hY.map_eq]
  rw [hmap, measureReal_def, Measure.map_apply hg measurableSet_Iic]
  have hnull0 : (expMeasure 1) (Iic 0) = 0 := by
    have hc := ofReal_cdf (expMeasure 1) 0
    rw [cdf_expMeasure_eq zero_lt_one 0] at hc
    simpa using hc.symm
  have hpos_inter : (expMeasure 1) (Ioi 0 ∩ g ⁻¹' Iic x) = (expMeasure 1) (g ⁻¹' Iic x) := by
    have hdiff : (g ⁻¹' Iic x) \ (Ioi 0 ∩ g ⁻¹' Iic x) ⊆ Iic 0 := by
      intro y hy
      simp only [Set.mem_sdiff, mem_inter_iff, mem_Ioi, not_and] at hy
      exact not_lt.mp (fun h => hy.2 h hy.1)
    exact measure_eq_measure_of_null_sdiff inter_subset_right (measure_mono_null hdiff hnull0)
  rw [← hpos_inter]
  have hset : Ioi 0 ∩ g ⁻¹' Iic x = Ici (Real.exp (-x)) := by
    ext y
    simp only [mem_inter_iff, mem_Ioi, mem_preimage, mem_Iic, mem_Ici, g]
    constructor
    · rintro ⟨hy0, hlog⟩
      rw [← Real.le_log_iff_exp_le hy0]
      linarith
    · intro hexp
      have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos (-x)) hexp
      refine ⟨hy0, ?_⟩
      have hle := (Real.le_log_iff_exp_le hy0).mpr hexp
      linarith
  have hIci_eq_Ioi : (expMeasure 1) (Ici (Real.exp (-x))) =
      (expMeasure 1) (Ioi (Real.exp (-x))) := by
    rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Ici,
      withDensity_apply _ measurableSet_Ioi, setLIntegral_congr Ioi_ae_eq_Ici.symm]
  have hcompl : (expMeasure 1).real (Ioi (Real.exp (-x))) =
      1 - (expMeasure 1).real (Iic (Real.exp (-x))) := by
    have hu : (Iic (Real.exp (-x)) ∪ Ioi (Real.exp (-x)) : Set ℝ) = univ := Iic_union_Ioi
    have hd : Disjoint (Iic (Real.exp (-x))) (Ioi (Real.exp (-x))) := Iic_disjoint_Ioi le_rfl
    have hm := measureReal_union hd measurableSet_Ioi (μ := expMeasure 1)
    rw [hu, probReal_univ] at hm
    linarith
  rw [hset, hIci_eq_Ioi, ← measureReal_def, hcompl, ← cdf_eq_real,
    cdf_expMeasure_eq zero_lt_one (Real.exp (-x)), ite_eq_left (Real.exp_pos _).le]
  simp [gumbelCDFReal]

private lemma hasLaw_exp_neg_of_gumbel {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (hX : HasLaw X gumbel P) :
    HasLaw (fun ω => Real.exp (-X ω)) (expMeasure 1) P := by
  have : IsProbabilityMeasure gumbel := isProbabilityMeasure_gumbel
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have : IsProbabilityMeasure (P.map X) := by rw [hX.map_eq]; infer_instance
  have : IsProbabilityMeasure P := P.isProbabilityMeasure_of_map hX.aemeasurable
  let g : ℝ → ℝ := fun x => Real.exp (-x)
  have hg : Measurable g := Real.measurable_exp.comp measurable_neg
  have haem : AEMeasurable (fun ω => Real.exp (-X ω)) P := hg.comp_aemeasurable hX.aemeasurable
  refine ⟨haem, ?_⟩
  have : IsProbabilityMeasure (P.map (fun ω => Real.exp (-X ω))) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable haem MeasurableSet.univ, preimage_univ, measure_univ]⟩
  apply Measure.eq_of_cdf
  ext u
  rw [cdf_expMeasure_eq zero_lt_one u, cdf_eq_real]
  simp only [one_mul]
  have hmap : P.map (fun ω => Real.exp (-X ω)) = gumbel.map g := by
    change P.map (g ∘ X) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hX.aemeasurable, hX.map_eq]
  rw [hmap, measureReal_def, Measure.map_apply hg measurableSet_Iic]
  rcases le_or_gt u 0 with hu | hu
  · have hempty : g ⁻¹' Iic u = ∅ := by
      ext x
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, g]
      exact not_le.mpr (lt_of_le_of_lt hu (Real.exp_pos (-x)))
    rw [hempty, measure_empty, ENNReal.toReal_zero]
    rcases lt_or_eq_of_le hu with hlt | rfl
    · rw [ite_eq_right (not_le.mpr hlt)]
    · simp
  · have hset : g ⁻¹' Iic u = Ici (-Real.log u) := by
      ext x
      simp only [mem_preimage, mem_Iic, mem_Ici, g]
      rw [← Real.le_log_iff_exp_le hu]
      constructor <;> intro h <;> linarith
    have hIci_eq_Ioi : gumbel (Ici (-Real.log u)) = gumbel (Ioi (-Real.log u)) := by
      rw [gumbel, withDensity_apply _ measurableSet_Ici,
        withDensity_apply _ measurableSet_Ioi, setLIntegral_congr Ioi_ae_eq_Ici.symm]
    have hcompl : gumbel.real (Ioi (-Real.log u)) = 1 - gumbel.real (Iic (-Real.log u)) := by
      have hu_univ : (Iic (-Real.log u) ∪ Ioi (-Real.log u) : Set ℝ) = univ := Iic_union_Ioi
      have hd : Disjoint (Iic (-Real.log u)) (Ioi (-Real.log u)) := Iic_disjoint_Ioi le_rfl
      have hm := measureReal_union hd measurableSet_Ioi (μ := gumbel)
      rw [hu_univ, probReal_univ] at hm
      linarith
    rw [hset, hIci_eq_Ioi, ← measureReal_def, hcompl, ← cdf_eq_real,
      cdf_gumbel_eq (-Real.log u), gumbelCDFReal, neg_neg, Real.exp_log hu, ite_eq_left hu.le]

/-- PSE Result (3.24 extreme value transformations).
Part (ii): if `X₁` and `X₂` are independent standard Type I Extreme Value (Gumbel) random
variables, then `X₁ - X₂` has the standard Logistic distribution `logistic`. -/
theorem result_3_24_extreme_value_transformations_part2 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X₁ X₂ : Ω → ℝ}
    (hInd : IndepFun X₁ X₂ P)
    (hX₁ : HasLaw X₁ gumbel P)
    (hX₂ : HasLaw X₂ gumbel P) :
    HasLaw (fun ω => X₁ ω - X₂ ω) logistic P := by
  have hU₁ : HasLaw (fun ω => Real.exp (-X₁ ω)) (expMeasure 1) P := hasLaw_exp_neg_of_gumbel hX₁
  have hU₂ : HasLaw (fun ω => Real.exp (-X₂ ω)) (expMeasure 1) P := hasLaw_exp_neg_of_gumbel hX₂
  have hIndU : IndepFun (fun ω => Real.exp (-X₂ ω)) (fun ω => Real.exp (-X₁ ω)) P :=
    hInd.symm.comp (Real.measurable_exp.comp measurable_neg)
      (Real.measurable_exp.comp measurable_neg)
  have hlog := result_3_15_logistic_transformations_part1 hIndU hU₂ hU₁
  have hpt : (fun ω => Real.log (Real.exp (-X₂ ω)) - Real.log (Real.exp (-X₁ ω))) =
      fun ω => X₁ ω - X₂ ω := by
    ext ω
    rw [Real.log_exp, Real.log_exp]
    ring
  rwa [hpt] at hlog

/-- PSE Result (3.24 extreme value transformations).
Combined exponential-to-Gumbel (`-log Y ~ gumbel`) and Gumbel-difference-to-Logistic
(`X₁ - X₂ ~ logistic`) transformations. -/
theorem result_3_24_extreme_value_transformations :
    (∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ},
      HasLaw Y (expMeasure 1) P → HasLaw (fun ω => -Real.log (Y ω)) gumbel P) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X₁ X₂ : Ω → ℝ},
      IndepFun X₁ X₂ P → HasLaw X₁ gumbel P → HasLaw X₂ gumbel P →
      HasLaw (fun ω => X₁ ω - X₂ ω) logistic P) :=
  ⟨fun hY => result_3_24_extreme_value_transformations_part1 hY,
   fun hInd hX₁ hX₂ => result_3_24_extreme_value_transformations_part2 hInd hX₁ hX₂⟩

/-- PSE Result (3.24 extreme value transformations).
Minimum form, first claim: if `Y ~ exponential(1)` then `log Y` has the
minimum Gumbel law, the law of `-X` for `X ~ gumbel`. -/
theorem result_3_24_extreme_value_transformations_part1_min {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} (hY : HasLaw Y (expMeasure 1) P) :
    HasLaw (fun ω => Real.log (Y ω)) (gumbel.map (fun x : ℝ => -x)) P := by
  have h1 := result_3_24_extreme_value_transformations_part1 hY
  have h : HasLaw (fun x : ℝ => -x) (gumbel.map (fun x : ℝ => -x)) gumbel :=
    ⟨measurable_neg.aemeasurable, rfl⟩
  exact (h.comp h1).congr
    (ae_of_all _ fun ω => show Real.log (Y ω) = -(-Real.log (Y ω)) by ring)

/-- PSE Result (3.24 extreme value transformations).
Minimum form, second claim: if `X₁, X₂` are independent with the minimum
Gumbel law `gumbel.map (-·)`, then `X₁ - X₂ ~ logistic`. -/
theorem result_3_24_extreme_value_transformations_part2_min {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X₁ X₂ : Ω → ℝ}
    (hInd : IndepFun X₁ X₂ P)
    (hX₁ : HasLaw X₁ (gumbel.map (fun x : ℝ => -x)) P)
    (hX₂ : HasLaw X₂ (gumbel.map (fun x : ℝ => -x)) P) :
    HasLaw (fun ω => X₁ ω - X₂ ω) logistic P := by
  have hneg : ∀ {X : Ω → ℝ}, HasLaw X (gumbel.map (fun x : ℝ => -x)) P →
      HasLaw (fun ω => -X ω) gumbel P := by
    intro X hX
    have h : HasLaw (fun x : ℝ => -x) gumbel (gumbel.map (fun x : ℝ => -x)) :=
      ⟨measurable_neg.aemeasurable, by
        rw [Measure.map_map measurable_neg measurable_neg]
        simp⟩
    exact h.comp hX
  have hInd' : IndepFun (fun ω => -X₂ ω) (fun ω => -X₁ ω) P :=
    hInd.symm.comp measurable_neg measurable_neg
  have h := result_3_24_extreme_value_transformations_part2 hInd' (hneg hX₂) (hneg hX₁)
  exact h.congr (ae_of_all _ fun ω => show X₁ ω - X₂ ω = -X₂ ω - -X₁ ω by ring)

-- Non-vacuity: the independence + law hypothesis bundles are met on product spaces.

end Hansen_PSE.Ch03
