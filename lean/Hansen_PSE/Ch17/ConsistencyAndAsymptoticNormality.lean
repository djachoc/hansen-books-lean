import StatLean.AsymptoticStatistics.EmpiricalProcess.TriangularLindeberg
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.Distributions.Gaussian.Real
import Hansen_PSE.Ch17.KernelBasicsAndBiasVariance

/-!
PSE Chapter 17, Part 5: Pointwise Consistency and Asymptotic Normality (Sections 17.13-17.14).

Formalizes:
- `theorem_17_6` (pointwise consistency in probability under `h_n → 0`, `n h_n → ∞`),
- `theorem_17_7` (pointwise asymptotic normality of the bias-centered KDE via the scalar
  triangular-array Lindeberg CLT under `h_n = O(n^{-1/5})`),
- `theorem_17_8` (pointwise asymptotic normality of `√(n h_n) (f̂_n(x) - f(x))` under
  undersmoothing `n h_n^5 → 0`).
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Real Asymptotics
open StatLean.NonparametricStatistics AsymptoticStatistics.EmpiricalProcess
open scoped ENNReal NNReal Topology Nat

namespace Hansen_PSE.Ch17

/-- PSE Theorem 17.6.
Pointwise consistency in probability of the kernel density estimator: if `f` is continuous at `x`,
`K` is a second-order kernel with bounded support (`Condition 17.16`), `h n > 0` eventually,
`h n → 0`, and `n * h n → ∞`, then `kde (X n) K (h n) · x →p f x`. -/
theorem theorem_17_6 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ∀ n : ℕ, Fin n → Ω → ℝ} {f K : ℝ → ℝ} {Kbar : ℝ} {h : ℕ → ℝ}
    (hX : ∀ n i, Measurable (X n i))
    (hs : ∀ᶠ n in atTop, IsIIDSample P (X n) (densityMeasure f))
    (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z) (hf1 : ∫ z, f z = 1)
    (hK : IsSecondOrderKernel K Kbar) (hbdd : ∃ a : ℝ, ∀ u, a < |u| → K u = 0)
    {x : ℝ} (hcont : ContinuousAt f x)
    (hh_pos : ∀ᶠ n in atTop, 0 < h n)
    (hh_zero : Tendsto h atTop (𝓝 0))
    (hnh_inf : Tendsto (fun n : ℕ => (n : ℝ) * h n) atTop atTop) :
    TendstoInMeasure P (fun n ω => kde (X n) K (h n) ω x) atTop (fun _ => f x) := by
  refine tendstoInMeasure_of_tendsto_eLpNorm (p := (2 : ℝ≥0∞)) (by norm_num) ?_
  have hnhds : Tendsto h atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hh_zero, hh_pos⟩
  have hmean_pop : Tendsto (fun n => ∫ u, K u * f (x + u * h n)) atTop (𝓝 (f x)) := by
    have hlim := tendsto_integral_bdd_compact_mul_density
      hK.measurable hK.nonneg hK.le_bound hK.integrable hbdd hf0 hf1 hcont
    rw [hK.integral_eq_one, mul_one] at hlim
    exact hlim.comp hnhds
  have hbias_sq : Tendsto (fun n => ((∫ u, K u * f (x + u * h n)) - f x) ^ 2) atTop (𝓝 0) := by
    simpa [sub_self] using (hmean_pop.sub (tendsto_const_nhds (x := f x))).pow 2
  have hvar_scaled := theorem_17_2_part2 (ι := ℕ) (l := atTop) (Ω := fun _ => Ω) (P := fun _ => P)
    (m := id) (X := X) (h := h)
    (Ici_mem_atTop 1) (Eventually.of_forall hX) hs hf hf0 hf1 hK hbdd hcont hh_pos hh_zero
  have hinv_nh : Tendsto (fun n : ℕ => ((n : ℝ) * h n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hnh_inf
  have hvar_zero : Tendsto (fun n : ℕ => variance (fun ω => kde (X n) K (h n) ω x) P)
      atTop (𝓝 0) := by
    have hprod := hvar_scaled.mul hinv_nh
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [Ici_mem_atTop 1, hh_pos] with n (hn1 : 1 ≤ n) hhn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hnh_ne : (n : ℝ) * h n ≠ 0 := mul_ne_zero hn_pos.ne' hhn.ne'
    dsimp [id_eq]
    field_simp [hnh_ne]
  have hmse_real : Tendsto
      (fun n : ℕ => ((∫ u, K u * f (x + u * h n)) - f x) ^ 2 +
        variance (fun ω => kde (X n) K (h n) ω x) P)
      atTop (𝓝 0) := by
    simpa using hbias_sq.add hvar_zero
  have hmse_enn : Tendsto
      (fun n : ℕ => (ENNReal.ofReal (((∫ u, K u * f (x + u * h n)) - f x) ^ 2 +
        variance (fun ω => kde (X n) K (h n) ω x) P)) ^ (1 / 2 : ℝ))
      atTop (𝓝 0) := by
    have h1 : Tendsto
        (fun n : ℕ => ENNReal.ofReal (((∫ u, K u * f (x + u * h n)) - f x) ^ 2 +
          variance (fun ω => kde (X n) K (h n) ω x) P))
        atTop (𝓝 (ENNReal.ofReal 0)) :=
      ENNReal.continuous_ofReal.tendsto 0 |>.comp hmse_real
    rw [ENNReal.ofReal_zero] at h1
    have h2 := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0 |>.comp h1
    dsimp only [Function.comp_def] at h2
    simpa using h2
  refine hmse_enn.congr' ?_
  filter_upwards [Ici_mem_atTop 1, hh_pos, hs] with n (hn1 : 1 ≤ n) hhn hsn
  have hL2 : MemLp (fun ω => kde (X n) K (h n) ω x) 2 P :=
    memLp_two_kde (hX n) hK (h n) x
  have hdiff_meas : AEStronglyMeasurable
      ((fun ω => kde (X n) K (h n) ω x) - (fun _ : Ω => f x)) P :=
    hL2.aestronglyMeasurable.sub aestronglyMeasurable_const
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (p := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)
    hdiff_meas]
  simp only [ENNReal.toReal_ofNat, one_div]
  congr 1
  have hlin_eq : (∫⁻ ω, ‖((fun ω => kde (X n) K (h n) ω x) - (fun _ : Ω => f x)) ω‖ₑ ^ (2 : ℝ) ∂P) =
      kdeMseAt P (X n) K (h n) f x := by
    unfold kdeMseAt
    refine lintegral_congr fun ω => ?_
    simp only [Pi.sub_apply]
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
      Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [hlin_eq, kdeMseAt_eq_bias_sq_add_variance hL2,
    kdeVarianceAt_eq_ofReal_variance hL2,
    ← ENNReal.ofReal_add (sq_nonneg _) (variance_nonneg _ _)]
  congr 2
  unfold kdeBiasAt
  rw [kdeMeanAt_eq_integral_kernel hn1 hhn hsn hf hf0 hK.measurable
    (integrable_kernel_mul_density_shift hK hf0 hf1 hhn x)]

private lemma tendstoInMeasure_of_eventually_const_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℕ → Ω → ℝ} {b : ℕ → ℝ}
    (hev : ∀ᶠ n in atTop, ∀ ω, Y n ω = b n)
    (hb : Tendsto b atTop (𝓝 0)) :
    TendstoInMeasure P Y atTop (fun _ => (0 : ℝ)) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  refine tendsto_const_nhds.congr' ?_
  have hb_lt : ∀ᶠ n in atTop, |b n| < ε := by
    simpa [Real.dist_eq] using hb.eventually (Metric.ball_mem_nhds 0 hε)
  filter_upwards [hev, hb_lt] with n hYn hbn
  have hempty : {ω : Ω | ε ≤ ‖Y n ω - 0‖} = ∅ := by
    ext ω
    simp only [mem_ofPred_eq, sub_zero, Real.norm_eq_abs, hYn ω, mem_empty_iff_false,
      iff_false, not_le]
    exact hbn
  rw [hempty, measure_empty]

/-- PSE Theorem 17.7.
Pointwise asymptotic normality of the bias-centered kernel density estimator: for an i.i.d.
sequence `X : ℕ → Ω → ℝ` with law `densityMeasure f`, `f` `C²` near `x`, a normalized second-order
kernel `K` with bounded support (`Condition 17.16`), `n * h n → ∞`, and `h = O(n^(-1/5))`,
`√(n * h_n) * (f̂_n(x) - f(x) - (1/2) * f''(x) * h_n^2) ⇝ N(0, f(x) * R_K)`. -/
theorem theorem_17_7 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X P) {f K : ℝ → ℝ} {Kbar : ℝ}
    (hX_law : ∀ i, HasLaw (X i) (densityMeasure f) P)
    (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z) (hf1 : ∫ z, f z = 1)
    {x δ : ℝ} (hδ : 0 < δ) (hf2 : ContDiffOn ℝ 2 f (Ioo (x - δ) (x + δ)))
    (hK : IsNormalizedSecondOrderKernel K Kbar) (hbdd : ∃ a : ℝ, ∀ u, a < |u| → K u = 0)
    {h : ℕ → ℝ} (hh_pos : ∀ᶠ n in atTop, 0 < h n)
    (hnh_inf : Tendsto (fun n : ℕ => (n : ℝ) * h n) atTop atTop)
    (hh_rate : h =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-(1 / 5 : ℝ)))) :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt ((n : ℝ) * h n) *
        (kde (fun i : Fin n => X i.val) K (h n) ω x - f x -
          (1 / 2) * deriv^[2] f x * (h n) ^ 2))
      atTop (id : ℝ → ℝ) (fun _ => P)
      (gaussianReal 0 (f x * kernelRoughness K).toNNReal) := by
  let P_pop : Measure ℝ := densityMeasure f
  have : IsProbabilityMeasure P_pop := isProbabilityMeasure_densityMeasure hf hf0 hf1
  have hh_zero : Tendsto h atTop (𝓝 0) :=
    hh_rate.trans_tendsto
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp tendsto_natCast_atTop_atTop)
  have hnhds : Tendsto h atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hh_zero, hh_pos⟩
  have hcont_fx : ContinuousAt f x :=
    hf2.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
  let g : ℕ → ℝ → ℝ := fun n z =>
    if 0 < h n then (Real.sqrt (h n))⁻¹ * K ((z - x) / h n) else 0
  have hg_meas : ∀ n, Measurable (g n) := by
    intro n
    dsimp [g]
    split_ifs
    · exact measurable_const.mul (hK.measurable.comp ((measurable_id.sub_const x).div_const (h n)))
    · exact measurable_const
  have hg_memLp : ∀ n, MemLp (g n) 2 P_pop := by
    intro n
    dsimp [g]
    split_ifs
    · exact (memLp_two_kernel_summand measurable_id hK.toIsSecondOrderKernel (h n) x).const_mul _
    · exact memLp_const 0
  have hX_idem : ∀ i, IdentDistrib (X i) (X 0) P P := fun i =>
    ⟨(hX_meas i).aemeasurable, (hX_meas 0).aemeasurable,
      by rw [(hX_law i).map_eq, (hX_law 0).map_eq]⟩
  have hvar_row : Tendsto (fun n => ∫ z, (centeredScalarRow P_pop g n z) ^ 2 ∂P_pop)
      atTop (𝓝 (f x * kernelRoughness K)) := by
    have hpop := (tendsto_inv_mul_variance_kernel_densityMeasure hf hf0 hf1
      hK.toIsSecondOrderKernel hbdd hcont_fx).comp hnhds
    refine hpop.congr' ?_
    filter_upwards [hh_pos] with n hhn
    dsimp only [Function.comp_apply, centeredScalarRow]
    have hg_eq : g n = fun z => (Real.sqrt (h n))⁻¹ * K ((z - x) / h n) := by
      ext z; simp [g, hhn]
    rw [hg_eq, ← variance_eq_integral (hg_eq ▸ (hg_memLp n).aemeasurable),
      variance_const_mul, inv_pow, Real.sq_sqrt hhn.le]
  have hLin : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => ∫⁻ z in {z | ε * Real.sqrt n < |centeredScalarRow P_pop g n z|},
        ENNReal.ofReal ((centeredScalarRow P_pop g n z) ^ 2) ∂P_pop)
        atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_const_nhds.congr' ?_
    have hev_nh : ∀ᶠ n : ℕ in atTop, (Kbar / ε) ^ 2 < (n : ℝ) * h n :=
      hnh_inf.eventually (eventually_gt_atTop ((Kbar / ε) ^ 2))
    filter_upwards [Ici_mem_atTop 1, hh_pos, hev_nh] with n (_hn1 : 1 ≤ n) hhn hgt
    have hg_eq : ∀ z, g n z = (Real.sqrt (h n))⁻¹ * K ((z - x) / h n) := fun z => by simp [g, hhn]
    have hg_nn : ∀ z, 0 ≤ g n z := fun z => by
      rw [hg_eq z]
      exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (hK.nonneg _)
    have hg_ub : ∀ z, g n z ≤ (Real.sqrt (h n))⁻¹ * Kbar := fun z => by
      rw [hg_eq z]
      exact mul_le_mul_of_nonneg_left (hK.le_bound _) (inv_nonneg.mpr (Real.sqrt_nonneg _))
    have hmean_nn : 0 ≤ ∫ y, g n y ∂P_pop := integral_nonneg hg_nn
    have hmean_ub : ∫ y, g n y ∂P_pop ≤ (Real.sqrt (h n))⁻¹ * Kbar := by
      calc ∫ y, g n y ∂P_pop
          ≤ ∫ _y, ((Real.sqrt (h n))⁻¹ * Kbar) ∂P_pop :=
            integral_mono ((hg_memLp n).integrable (by norm_num)) (integrable_const _) hg_ub
        _ = (Real.sqrt (h n))⁻¹ * Kbar := by simp
    have hcent_ub : ∀ z, |centeredScalarRow P_pop g n z| ≤ (Real.sqrt (h n))⁻¹ * Kbar := by
      intro z
      dsimp [centeredScalarRow]
      rw [abs_le]
      exact ⟨by linarith [hg_nn z, hmean_ub], by linarith [hg_ub z, hmean_nn]⟩
    have hempty : {z | ε * Real.sqrt n < |centeredScalarRow P_pop g n z|} = ∅ := by
      ext z
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      have hsq_lt : Kbar / ε < Real.sqrt ((n : ℝ) * h n) :=
        Real.lt_sqrt_of_sq_lt hgt
      have hmul_lt : (Real.sqrt (h n))⁻¹ * Kbar < ε * Real.sqrt n := by
        rw [Real.sqrt_mul (Nat.cast_nonneg n), div_lt_iff₀ hε] at hsq_lt
        have hsh_pos : 0 < Real.sqrt (h n) := Real.sqrt_pos.mpr hhn
        rw [inv_mul_lt_iff₀ hsh_pos]
        linarith
      exact (hcent_ub z).trans hmul_lt.le
    simp [hempty]
  have hclt := tendstoInDistribution_triangular_iid_lindeberg_real
    P_pop P X hX_meas hX_indep hX_idem (hX_law 0).map_eq g hg_meas hg_memLp hvar_row hLin
  let W : ℕ → Ω → ℝ := fun n ω =>
    (Real.sqrt n)⁻¹ • ∑ i : Fin n, (g n (X i.val ω) - ∫ z, g n z ∂P_pop)
  let Target : ℕ → Ω → ℝ := fun n ω =>
    Real.sqrt ((n : ℝ) * h n) *
      (kde (fun i : Fin n => X i.val) K (h n) ω x - f x -
        (1 / 2) * deriv^[2] f x * (h n) ^ 2)
  let Y : ℕ → Ω → ℝ := fun n ω => Target n ω - W n ω
  have hY_meas : ∀ n, AEMeasurable (Y n) P := by
    intro n
    dsimp [Y, Target, W]
    have hkde_m : Measurable (fun ω : Ω => kde (fun i : Fin n => X i.val) K (h n) ω x) := by
      simp only [kde, kdeData]
      refine measurable_const.mul (Finset.measurable_sum _ fun i _ => ?_)
      exact hK.measurable.comp (((hX_meas i.val).sub_const x).div_const (h n))
    have hW_m : Measurable (fun ω : Ω => (Real.sqrt n)⁻¹ •
        ∑ i : Fin n, (g n (X i.val ω) - ∫ z, g n z ∂P_pop)) := by
      simp only [smul_eq_mul]
      refine measurable_const.mul (Finset.measurable_sum _ fun i _ => ?_)
      exact ((hg_meas n).comp (hX_meas i.val)).sub_const _
    exact (((hkde_m.sub_const _).sub_const _).const_mul _ |>.sub hW_m).aemeasurable
  let hs1 : IsIIDSample P_pop (fun _ : Fin 1 => (id : ℝ → ℝ)) P_pop :=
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
  have hbias_o := (theorem_17_1_part2 (by omega : 0 < 1) hs1 hf hf0 hf1
    hK.toIsSecondOrderKernel hK.second_moment_eq_one hbdd hδ hf2).comp_tendsto hnhds
  obtain ⟨C, _hC_pos, hC⟩ := hh_rate.exists_pos
  rw [Asymptotics.IsBigOWith] at hC
  let b : ℕ → ℝ := fun n =>
    Real.sqrt ((n : ℝ) * h n) *
      (kdeMeanAt P_pop (fun _ : Fin 1 => (id : ℝ → ℝ)) K (h n) x - f x -
        deriv^[2] f x * (h n) ^ 2 / 2)
  have hb_zero : Tendsto b atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set M := Real.sqrt (C ^ 5) + 1
    have hM_pos : 0 < M := by positivity
    have ho_ev := hbias_o.def (div_pos (half_pos hε) hM_pos)
    filter_upwards [Ici_mem_atTop 1, hh_pos, hC, ho_ev] with n (hn1 : 1 ≤ n) hhn hCn hon
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hrp_pos : 0 < (n : ℝ) ^ (-(1 / 5 : ℝ)) := Real.rpow_pos_of_pos hn_pos _
    rw [Real.norm_eq_abs, abs_of_pos hhn, Real.norm_eq_abs, abs_of_pos hrp_pos] at hCn
    simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (h n))] at hon
    have hhn5 : (n : ℝ) * (h n) ^ 5 ≤ C ^ 5 := by
      have hp5 : (h n) ^ 5 ≤ C ^ 5 * (n : ℝ)⁻¹ := by
        calc (h n) ^ 5 ≤ (C * (n : ℝ) ^ (-(1 / 5 : ℝ))) ^ 5 :=
              pow_le_pow_left₀ hhn.le hCn 5
          _ = C ^ 5 * ((n : ℝ) ^ (-(1 / 5 : ℝ))) ^ (5 : ℕ) := mul_pow _ _ 5
          _ = C ^ 5 * (n : ℝ)⁻¹ := by
              rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le,
                show -(1 / 5 : ℝ) * (5 : ℕ) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
      calc (n : ℝ) * (h n) ^ 5 ≤ (n : ℝ) * (C ^ 5 * (n : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_left hp5 hn_pos.le
        _ = C ^ 5 := by field_simp [hn_pos.ne']
    have hrate_le : Real.sqrt ((n : ℝ) * h n) * (h n) ^ 2 ≤ Real.sqrt (C ^ 5) := by
      have hlhs : Real.sqrt ((n : ℝ) * h n) * (h n) ^ 2 = Real.sqrt ((n : ℝ) * (h n) ^ 5) := by
        have hsq4 : (h n) ^ 2 = Real.sqrt ((h n) ^ 4) := by
          rw [show (h n) ^ 4 = ((h n) ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
        rw [hsq4, ← Real.sqrt_mul (mul_nonneg hn_pos.le hhn.le)]
        congr 1; ring
      rw [hlhs]
      exact Real.sqrt_le_sqrt hhn5
    rw [Real.dist_eq, sub_zero]
    dsimp [b]
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc Real.sqrt ((n : ℝ) * h n) *
          |kdeMeanAt P_pop (fun _ : Fin 1 => id) K (h n) x - f x -
            deriv^[2] f x * h n ^ 2 / 2|
        ≤ Real.sqrt ((n : ℝ) * h n) * ((ε / 2 / M) * (h n) ^ 2) :=
          mul_le_mul_of_nonneg_left hon (Real.sqrt_nonneg _)
      _ = (ε / 2 / M) * (Real.sqrt ((n : ℝ) * h n) * (h n) ^ 2) := by ring
      _ ≤ (ε / 2 / M) * Real.sqrt (C ^ 5) :=
          mul_le_mul_of_nonneg_left hrate_le (div_pos (half_pos hε) hM_pos).le
      _ ≤ (ε / 2 / M) * M :=
          mul_le_mul_of_nonneg_left (by dsimp [M]; linarith) (div_pos (half_pos hε) hM_pos).le
      _ = ε / 2 := div_mul_cancel₀ _ hM_pos.ne'
      _ < ε := half_lt_self hε
  have hY_eq_b : ∀ᶠ n in atTop, ∀ ω : Ω, Y n ω = b n := by
    filter_upwards [Ici_mem_atTop 1, hh_pos] with n (hn1 : 1 ≤ n) hhn ω
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    have hsh_pos : 0 < Real.sqrt (h n) := Real.sqrt_pos.mpr hhn
    have hg_eq : g n = fun z => (Real.sqrt (h n))⁻¹ * K ((z - x) / h n) := by
      ext z; simp [g, hhn]
    have hmean1 := kdeMeanAt_eq_integral_kernel (by omega : 0 < 1) hhn hs1 hf hf0 hK.measurable
      (integrable_kernel_mul_density_shift hK.toIsSecondOrderKernel hf0 hf1 hhn x)
    have hint_g : ∫ z, g n z ∂P_pop =
        Real.sqrt (h n) * kdeMeanAt P_pop (fun _ : Fin 1 => (id : ℝ → ℝ)) K (h n) x := by
      rw [hg_eq, integral_const_mul, hmean1]
      have hZ_law : HasLaw (id : ℝ → ℝ) P_pop P_pop := ⟨measurable_id.aemeasurable, Measure.map_id⟩
      have hint1 := integrable_kernel_mul_density_shift hK.toIsSecondOrderKernel hf0 hf1 hhn x
      have hint1_z : Integrable (fun z => K ((z - x) / h n) * f z) := by
        have h1 := (integrable_comp_mul_right_iff
          (fun y => K (((x + y) - x) / h n) * f (x + y)) hhn.ne').mp
          (hint1.congr (ae_of_all _ fun u => by simp [mul_div_cancel_right₀ _ hhn.ne']))
        exact ((measurePreserving_add_left volume x).integrable_comp_emb
          (measurableEmbedding_addLeft x)).mp h1
      have htr := integral_comp_law_densityMeasure (g := fun z => K ((z - x) / h n))
        hZ_law hf hf0 (hK.measurable.comp ((measurable_id.sub_const x).div_const (h n))) hint1_z
      dsimp only [id_eq] at htr
      have hscale : (∫ z, K ((z - x) / h n) * f z) = h n * ∫ u, K u * f (x + u * h n) := by
        have hcomp_mul := Measure.integral_comp_mul_right
          (fun y => K (((x + y) - x) / h n) * f (x + y)) (h n)
        rw [smul_eq_mul, abs_of_pos (inv_pos.mpr hhn),
          integral_add_left_eq_self (fun z => K ((z - x) / h n) * f z) x] at hcomp_mul
        have hmul_eq : h n * ∫ u, K (((x + u * h n) - x) / h n) * f (x + u * h n) =
            ∫ z, K ((z - x) / h n) * f z := by
          rw [hcomp_mul, ← mul_assoc, mul_inv_cancel₀ hhn.ne', one_mul]
        rw [← hmul_eq]
        congr 1
        refine integral_congr_ae (ae_of_all _ fun u => ?_)
        simp [mul_div_cancel_right₀ _ hhn.ne']
      rw [htr, hscale]
      field_simp [hsh_pos.ne']
      rw [Real.sq_sqrt hhn.le]
    dsimp only [Y, Target, W, b, kde, kdeData]
    rw [hint_g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hg_sum : ∑ i : Fin n, g n (X i.val ω) =
        (Real.sqrt (h n))⁻¹ * ∑ i : Fin n, K ((X i.val ω - x) / h n) := by
      rw [hg_eq, ← Finset.mul_sum]
    rw [hg_sum, smul_eq_mul, Real.sqrt_mul hn_pos.le]
    field_simp [hsn_pos.ne', hsh_pos.ne', hn_pos.ne', hhn.ne']
    rw [show (Real.sqrt n) ^ 2 = (n : ℝ) from Real.sq_sqrt hn_pos.le,
      show (Real.sqrt (h n)) ^ 2 = h n from Real.sq_sqrt hhn.le]
    ring
  have hY_prob : TendstoInMeasure P Y atTop (fun _ => (0 : ℝ)) :=
    tendstoInMeasure_of_eventually_const_tendsto_zero hY_eq_b hb_zero
  have hsum := hclt.add_of_tendstoInMeasure_const hY_prob hY_meas
  have hfun_eq : (fun n : ℕ => W n + Y n) = Target := by
    ext n ω; dsimp [Y]; ring
  have hid_eq : (fun ω : ℝ => id ω + (0 : ℝ)) = (id : ℝ → ℝ) := by
    ext ω; simp
  rwa [hfun_eq, hid_eq] at hsum

/-- PSE Theorem 17.8.
Pointwise asymptotic normality under undersmoothing (`n * h_n^5 → 0`):
`√(n * h_n) * (f̂_n(x) - f(x)) ⇝ N(0, f(x) * R_K)`. -/
theorem theorem_17_8 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X P) {f K : ℝ → ℝ} {Kbar : ℝ}
    (hX_law : ∀ i, HasLaw (X i) (densityMeasure f) P)
    (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z) (hf1 : ∫ z, f z = 1)
    {x δ : ℝ} (hδ : 0 < δ) (hf2 : ContDiffOn ℝ 2 f (Ioo (x - δ) (x + δ)))
    (hK : IsNormalizedSecondOrderKernel K Kbar) (hbdd : ∃ a : ℝ, ∀ u, a < |u| → K u = 0)
    {h : ℕ → ℝ} (hh_pos : ∀ᶠ n in atTop, 0 < h n)
    (hnh_inf : Tendsto (fun n : ℕ => (n : ℝ) * h n) atTop atTop)
    (hnh5_zero : Tendsto (fun n : ℕ => (n : ℝ) * (h n) ^ 5) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt ((n : ℝ) * h n) *
        (kde (fun i : Fin n => X i.val) K (h n) ω x - f x))
      atTop (id : ℝ → ℝ) (fun _ => P)
      (gaussianReal 0 (f x * kernelRoughness K).toNNReal) := by
  have hh_rate : h =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-(1 / 5 : ℝ))) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    have hev1 : ∀ᶠ n : ℕ in atTop, (n : ℝ) * (h n) ^ 5 < 1 :=
      hnh5_zero.eventually (Iio_mem_nhds one_pos)
    filter_upwards [Ici_mem_atTop 1, hh_pos, hev1] with n (hn1 : 1 ≤ n) hhn hlt1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hrp_pos : 0 < (n : ℝ) ^ (-(1 / 5 : ℝ)) := Real.rpow_pos_of_pos hn_pos _
    rw [one_mul, Real.norm_eq_abs, abs_of_pos hhn, Real.norm_eq_abs, abs_of_pos hrp_pos]
    have hp5 : (h n) ^ (5 : ℝ) < ((n : ℝ) ^ (-(1 / 5 : ℝ))) ^ (5 : ℝ) := by
      rw [Real.rpow_ofNat, ← Real.rpow_mul hn_pos.le]
      norm_num
      rw [Real.rpow_neg_one, inv_eq_one_div, lt_div_iff₀ hn_pos]
      linarith
    by_contra hnot
    have hlt : (n : ℝ) ^ (-(1 / 5 : ℝ)) < h n := not_le.mp hnot
    exact not_le.mpr hp5 (Real.rpow_le_rpow hrp_pos.le hlt.le (by norm_num))
  have ht7 := theorem_17_7 hX_meas hX_indep hX_law hf hf0 hf1 hδ hf2 hK hbdd hh_pos hnh_inf hh_rate
  let shift : ℕ → ℝ := fun n =>
    Real.sqrt ((n : ℝ) * h n) * ((1 / 2) * deriv^[2] f x * (h n) ^ 2)
  have hshift_zero : Tendsto shift atTop (𝓝 0) := by
    have hsqrt_zero : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) * (h n) ^ 5)) atTop (𝓝 0) := by
      have h0 := (Real.continuous_sqrt.tendsto 0).comp hnh5_zero
      rwa [Real.sqrt_zero] at h0
    have hmul_zero : Tendsto
        (fun n : ℕ => ((1 / 2) * deriv^[2] f x) * Real.sqrt ((n : ℝ) * (h n) ^ 5))
        atTop (𝓝 0) := by
      simpa using hsqrt_zero.const_mul ((1 / 2) * deriv^[2] f x)
    refine hmul_zero.congr' ?_
    filter_upwards [Ici_mem_atTop 1, hh_pos] with n (hn1 : 1 ≤ n) hhn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    dsimp only [shift]
    have hsq4 : (h n) ^ 2 = Real.sqrt ((h n) ^ 4) := by
      rw [show (h n) ^ 4 = ((h n) ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
    rw [show Real.sqrt ((n : ℝ) * h n) * (1 / 2 * deriv^[2] f x * h n ^ 2) =
        (1 / 2 * deriv^[2] f x) * (Real.sqrt ((n : ℝ) * h n) * h n ^ 2) by ring,
      hsq4, ← Real.sqrt_mul (mul_nonneg hn_pos.le hhn.le)]
    congr 2; ring
  let Y : ℕ → Ω → ℝ := fun n _ => shift n
  have hY_prob : TendstoInMeasure P Y atTop (fun _ => (0 : ℝ)) :=
    tendstoInMeasure_of_eventually_const_tendsto_zero
      (Eventually.of_forall fun _ _ => rfl) hshift_zero
  have hY_meas : ∀ n, AEMeasurable (Y n) P := fun _ => aemeasurable_const
  have hsum := ht7.add_of_tendstoInMeasure_const hY_prob hY_meas
  have hfun_eq : (fun n : ℕ =>
      (fun ω => Real.sqrt ((n : ℝ) * h n) *
        (kde (fun i : Fin n => X i.val) K (h n) ω x - f x -
          (1 / 2) * deriv^[2] f x * (h n) ^ 2)) + Y n) =
      fun (n : ℕ) ω => Real.sqrt ((n : ℝ) * h n) *
        (kde (fun i : Fin n => X i.val) K (h n) ω x - f x) := by
    ext n ω; dsimp [Y, shift]; ring
  have hid_eq : (fun ω : ℝ => id ω + (0 : ℝ)) = (id : ℝ → ℝ) := by ext ω; simp
  rwa [hfun_eq, hid_eq] at hsum

/-- PSE Theorem 17.7.
Version for a kernel satisfying `Definition 17.1` only (no unit second moment), with the bias
centring `(1/2) μ₂(K) f''(x) h_n^2`, `μ₂(K) = ∫ u² K`, the centring that applies to Theorem 17.8 for such kernels:
`√(n h_n) (f̂_n(x) - f(x) - (1/2) μ₂(K) f''(x) h_n^2) ⇝ N(0, f(x) R_K)`. -/
theorem theorem_17_7_unnormalized {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X P) {f K : ℝ → ℝ} {Kbar : ℝ}
    (hX_law : ∀ i, HasLaw (X i) (densityMeasure f) P)
    (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z) (hf1 : ∫ z, f z = 1)
    {x δ : ℝ} (hδ : 0 < δ) (hf2 : ContDiffOn ℝ 2 f (Ioo (x - δ) (x + δ)))
    (hK : IsSecondOrderKernel K Kbar) (hbdd : ∃ a : ℝ, ∀ u, a < |u| → K u = 0)
    {h : ℕ → ℝ} (hh_pos : ∀ᶠ n in atTop, 0 < h n)
    (hnh_inf : Tendsto (fun n : ℕ => (n : ℝ) * h n) atTop atTop)
    (hh_rate : h =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-(1 / 5 : ℝ)))) :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt ((n : ℝ) * h n) *
        (kde (fun i : Fin n => X i.val) K (h n) ω x - f x -
          (1 / 2) * (∫ u, u ^ 2 * K u) * deriv^[2] f x * (h n) ^ 2))
      atTop (id : ℝ → ℝ) (fun _ => P)
      (gaussianReal 0 (f x * kernelRoughness K).toNNReal) := by
  -- the second moment `μ₂ = ∫ u² K` is strictly positive
  have hint2 : Integrable (fun u => u ^ 2 * K u) := hK.integrable_pow_mul 2
  have hμ2_nn : 0 ≤ ∫ u, u ^ 2 * K u :=
    integral_nonneg fun u => mul_nonneg (sq_nonneg u) (hK.nonneg u)
  have hμ2_pos : 0 < ∫ u, u ^ 2 * K u := by
    rcases hμ2_nn.lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      have hae := (integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun u => mul_nonneg (sq_nonneg u) (hK.nonneg u)) hint2).mp heq.symm
      have hne : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := by
        rw [ae_iff]
        simp
      have hK0 : K =ᵐ[volume] 0 := by
        filter_upwards [hae, hne] with u hu hu0
        have hu' : u ^ 2 * K u = 0 := by simpa using hu
        have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu0
        simpa using (mul_eq_zero.mp hu').resolve_left hu2
      have hint0 : ∫ u, K u = 0 := by
        rw [integral_congr_ae hK0]
        simp
      linarith [hK.integral_eq_one]
  set μ2 : ℝ := ∫ u, u ^ 2 * K u with hμ2_def
  set s : ℝ := Real.sqrt μ2 with hs_def
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hμ2_pos
  have hs2 : s ^ 2 = μ2 := Real.sq_sqrt hμ2_nn
  let Kt : ℝ → ℝ := fun u => s * K (s * u)
  -- `Kt` is a normalized second-order kernel
  have hKt : IsNormalizedSecondOrderKernel Kt (s * Kbar) :=
    { measurable := measurable_const.mul (hK.measurable.comp (measurable_const_mul s))
      nonneg := fun u => mul_nonneg hs_pos.le (hK.nonneg _)
      le_bound := fun u => mul_le_mul_of_nonneg_left (hK.le_bound _) hs_pos.le
      symm := fun u => by
        show s * K (s * -u) = s * K (s * u)
        rw [show s * -u = -(s * u) by ring, hK.symm]
      integrable := ((integrable_comp_mul_left_iff K hs_pos.ne').mpr hK.integrable).const_mul s
      integral_eq_one := by
        show ∫ u, s * K (s * u) = 1
        rw [integral_const_mul, Measure.integral_comp_mul_left K s, smul_eq_mul,
          abs_of_pos (inv_pos.mpr hs_pos), hK.integral_eq_one, mul_one,
          mul_inv_cancel₀ hs_pos.ne']
      integrable_abs_pow_mul := fun r => by
        have hsr : s ^ r ≠ 0 := pow_ne_zero r hs_pos.ne'
        have base := ((integrable_comp_mul_left_iff (fun v => |v| ^ r * K v)
          hs_pos.ne').mpr (hK.integrable_abs_pow_mul r)).const_mul (s / s ^ r)
        refine base.congr (ae_of_all _ fun u => ?_)
        show s / s ^ r * (|s * u| ^ r * K (s * u)) = |u| ^ r * (s * K (s * u))
        rw [abs_mul, abs_of_pos hs_pos, mul_pow]
        field_simp
      second_moment_eq_one := by
        show ∫ u, u ^ 2 * (s * K (s * u)) = 1
        have hpt : (fun u => u ^ 2 * (s * K (s * u))) =
            fun u => s⁻¹ * ((fun v => v ^ 2 * K v) (s * u)) := by
          ext u
          field_simp
        rw [hpt, integral_const_mul, Measure.integral_comp_mul_left (fun v => v ^ 2 * K v) s,
          smul_eq_mul, abs_of_pos (inv_pos.mpr hs_pos), ← hμ2_def, ← hs2]
        field_simp }
  -- bounded support of `Kt`
  have hbdd_t : ∃ a : ℝ, ∀ u, a < |u| → Kt u = 0 := by
    obtain ⟨a, ha⟩ := hbdd
    refine ⟨a / s, fun u hu => ?_⟩
    show s * K (s * u) = 0
    have hlt : a < |s * u| := by
      rw [abs_mul, abs_of_pos hs_pos]
      have := (div_lt_iff₀ hs_pos).mp hu
      linarith
    rw [ha (s * u) hlt, mul_zero]
  -- roughness of `Kt`
  have hrough : kernelRoughness Kt = s * kernelRoughness K := by
    unfold kernelRoughness
    show ∫ u, (s * K (s * u)) ^ 2 = s * ∫ u, (K u) ^ 2
    have hpt : (fun u => (s * K (s * u)) ^ 2) = fun u => s ^ 2 * ((fun v => (K v) ^ 2) (s * u)) := by
      ext u; ring
    rw [hpt, integral_const_mul, Measure.integral_comp_mul_left (fun v => (K v) ^ 2) s,
      smul_eq_mul, abs_of_pos (inv_pos.mpr hs_pos)]
    field_simp
  -- the estimator with `(K, h)` equals the estimator with `(Kt, s h)`
  have hkde : ∀ (n : ℕ) (ω : Ω), kde (fun i : Fin n => X i.val) K (h n) ω x =
      kde (fun i : Fin n => X i.val) Kt (s * h n) ω x := by
    intro n ω
    have hres := (result_17_3_rescaling_kernels_observations (P := P)
      (fun i : Fin n => X i.val ω) Kt (s * h n) x x hs_pos one_pos hf (hX_law 0)).1
    have hfun : (fun u => Kt (u / s) / s) = K := by
      ext u
      show s * K (s * (u / s)) / s = K u
      have hsu : s * (u / s) = u := by field_simp
      rw [hsu]
      field_simp
    have hhs : s * h n / s = h n := by field_simp
    rw [hfun, hhs] at hres
    exact hres
  -- apply `theorem_17_7` to `Kt` with bandwidth `s * h n`
  have hh_pos' : ∀ᶠ n in atTop, 0 < s * h n := hh_pos.mono fun n hn => mul_pos hs_pos hn
  have hnh_inf' : Tendsto (fun n : ℕ => (n : ℝ) * (s * h n)) atTop atTop :=
    (Tendsto.const_mul_atTop hs_pos hnh_inf).congr fun n => by ring
  have hh_rate' : (fun n : ℕ => s * h n) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-(1 / 5 : ℝ))) :=
    hh_rate.const_mul_left s
  have ht8 := theorem_17_7 hX_meas hX_indep hX_law hf hf0 hf1 hδ hf2 hKt hbdd_t hh_pos'
    hnh_inf' hh_rate'
  have hsq_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
  have hcomp := ht8.continuous_comp (g := fun y : ℝ => (Real.sqrt s)⁻¹ * y)
    (continuous_const.mul continuous_id)
  have hfun_eq : (fun (n : ℕ) ω => Real.sqrt ((n : ℝ) * h n) *
        (kde (fun i : Fin n => X i.val) K (h n) ω x - f x -
          (1 / 2) * μ2 * deriv^[2] f x * (h n) ^ 2)) =
      fun (n : ℕ) => (fun y : ℝ => (Real.sqrt s)⁻¹ * y) ∘
        (fun ω => Real.sqrt ((n : ℝ) * (s * h n)) *
          (kde (fun i : Fin n => X i.val) Kt (s * h n) ω x - f x -
            (1 / 2) * deriv^[2] f x * (s * h n) ^ 2)) := by
    ext n ω
    simp only [Function.comp_apply]
    rw [← hkde n ω, show (n : ℝ) * (s * h n) = s * ((n : ℝ) * h n) by ring,
      Real.sqrt_mul hs_pos.le, mul_assoc (Real.sqrt s), inv_mul_cancel_left₀ hsq_pos.ne', ← hs2]
    ring
  have hlim : (gaussianReal 0 (f x * kernelRoughness Kt).toNNReal).map
        ((fun y : ℝ => (Real.sqrt s)⁻¹ * y) ∘ (id : ℝ → ℝ)) =
      (gaussianReal 0 (f x * kernelRoughness K).toNNReal).map (id : ℝ → ℝ) := by
    rw [Measure.map_id, Function.comp_id, gaussianReal_map_const_mul, mul_zero, hrough]
    congr 1
    ext
    simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal']
    rw [inv_pow, Real.sq_sqrt hs_pos.le,
      show f x * (s * kernelRoughness K) = s * (f x * kernelRoughness K) by ring]
    rcases le_total 0 (f x * kernelRoughness K) with ha | ha
    · rw [max_eq_left (mul_nonneg hs_pos.le ha), max_eq_left ha]
      field_simp
    · have hsa : s * (f x * kernelRoughness K) ≤ 0 := by nlinarith
      rw [max_eq_right hsa, max_eq_right ha, mul_zero]
  rw [hfun_eq]
  refine ⟨hcomp.forall_aemeasurable, measurable_id.aemeasurable, ?_⟩
  have hpm : (⟨(gaussianReal 0 (f x * kernelRoughness K).toNNReal).map (id : ℝ → ℝ),
        inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨(gaussianReal 0 (f x * kernelRoughness Kt).toNNReal).map
        ((fun y : ℝ => (Real.sqrt s)⁻¹ * y) ∘ (id : ℝ → ℝ)), inferInstance⟩ :=
    Subtype.ext hlim.symm
  rw [hpm]
  exact hcomp.tendsto

/-- PSE Theorem 17.8.
Version for a kernel satisfying `Definition 17.1` only (no unit second moment):
rescaling `K` to the normalized kernel `s K(s u)`, `s = (∫ u² K)^{1/2}`, and
`n h_n^5 → 0` give `√(n h_n) (f̂_n(x) - f(x)) ⇝ N(0, f(x) R_K)`. -/
theorem theorem_17_8_unnormalized {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X P) {f K : ℝ → ℝ} {Kbar : ℝ}
    (hX_law : ∀ i, HasLaw (X i) (densityMeasure f) P)
    (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z) (hf1 : ∫ z, f z = 1)
    {x δ : ℝ} (hδ : 0 < δ) (hf2 : ContDiffOn ℝ 2 f (Ioo (x - δ) (x + δ)))
    (hK : IsSecondOrderKernel K Kbar) (hbdd : ∃ a : ℝ, ∀ u, a < |u| → K u = 0)
    {h : ℕ → ℝ} (hh_pos : ∀ᶠ n in atTop, 0 < h n)
    (hnh_inf : Tendsto (fun n : ℕ => (n : ℝ) * h n) atTop atTop)
    (hnh5_zero : Tendsto (fun n : ℕ => (n : ℝ) * (h n) ^ 5) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt ((n : ℝ) * h n) *
        (kde (fun i : Fin n => X i.val) K (h n) ω x - f x))
      atTop (id : ℝ → ℝ) (fun _ => P)
      (gaussianReal 0 (f x * kernelRoughness K).toNNReal) := by
  -- the second moment `μ₂ = ∫ u² K` is strictly positive
  have hint2 : Integrable (fun u => u ^ 2 * K u) := hK.integrable_pow_mul 2
  have hμ2_nn : 0 ≤ ∫ u, u ^ 2 * K u :=
    integral_nonneg fun u => mul_nonneg (sq_nonneg u) (hK.nonneg u)
  have hμ2_pos : 0 < ∫ u, u ^ 2 * K u := by
    rcases hμ2_nn.lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      have hae := (integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun u => mul_nonneg (sq_nonneg u) (hK.nonneg u)) hint2).mp heq.symm
      have hne : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := by
        rw [ae_iff]
        simp
      have hK0 : K =ᵐ[volume] 0 := by
        filter_upwards [hae, hne] with u hu hu0
        have hu' : u ^ 2 * K u = 0 := by simpa using hu
        have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu0
        simpa using (mul_eq_zero.mp hu').resolve_left hu2
      have hint0 : ∫ u, K u = 0 := by
        rw [integral_congr_ae hK0]
        simp
      linarith [hK.integral_eq_one]
  set μ2 : ℝ := ∫ u, u ^ 2 * K u with hμ2_def
  set s : ℝ := Real.sqrt μ2 with hs_def
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hμ2_pos
  have hs2 : s ^ 2 = μ2 := Real.sq_sqrt hμ2_nn
  let Kt : ℝ → ℝ := fun u => s * K (s * u)
  -- `Kt` is a normalized second-order kernel
  have hKt : IsNormalizedSecondOrderKernel Kt (s * Kbar) :=
    { measurable := measurable_const.mul (hK.measurable.comp (measurable_const_mul s))
      nonneg := fun u => mul_nonneg hs_pos.le (hK.nonneg _)
      le_bound := fun u => mul_le_mul_of_nonneg_left (hK.le_bound _) hs_pos.le
      symm := fun u => by
        show s * K (s * -u) = s * K (s * u)
        rw [show s * -u = -(s * u) by ring, hK.symm]
      integrable := ((integrable_comp_mul_left_iff K hs_pos.ne').mpr hK.integrable).const_mul s
      integral_eq_one := by
        show ∫ u, s * K (s * u) = 1
        rw [integral_const_mul, Measure.integral_comp_mul_left K s, smul_eq_mul,
          abs_of_pos (inv_pos.mpr hs_pos), hK.integral_eq_one, mul_one,
          mul_inv_cancel₀ hs_pos.ne']
      integrable_abs_pow_mul := fun r => by
        have hsr : s ^ r ≠ 0 := pow_ne_zero r hs_pos.ne'
        have base := ((integrable_comp_mul_left_iff (fun v => |v| ^ r * K v)
          hs_pos.ne').mpr (hK.integrable_abs_pow_mul r)).const_mul (s / s ^ r)
        refine base.congr (ae_of_all _ fun u => ?_)
        show s / s ^ r * (|s * u| ^ r * K (s * u)) = |u| ^ r * (s * K (s * u))
        rw [abs_mul, abs_of_pos hs_pos, mul_pow]
        field_simp
      second_moment_eq_one := by
        show ∫ u, u ^ 2 * (s * K (s * u)) = 1
        have hpt : (fun u => u ^ 2 * (s * K (s * u))) =
            fun u => s⁻¹ * ((fun v => v ^ 2 * K v) (s * u)) := by
          ext u
          field_simp
        rw [hpt, integral_const_mul, Measure.integral_comp_mul_left (fun v => v ^ 2 * K v) s,
          smul_eq_mul, abs_of_pos (inv_pos.mpr hs_pos), ← hμ2_def, ← hs2]
        field_simp }
  -- bounded support of `Kt`
  have hbdd_t : ∃ a : ℝ, ∀ u, a < |u| → Kt u = 0 := by
    obtain ⟨a, ha⟩ := hbdd
    refine ⟨a / s, fun u hu => ?_⟩
    show s * K (s * u) = 0
    have hlt : a < |s * u| := by
      rw [abs_mul, abs_of_pos hs_pos]
      have := (div_lt_iff₀ hs_pos).mp hu
      linarith
    rw [ha (s * u) hlt, mul_zero]
  -- roughness of `Kt`
  have hrough : kernelRoughness Kt = s * kernelRoughness K := by
    unfold kernelRoughness
    show ∫ u, (s * K (s * u)) ^ 2 = s * ∫ u, (K u) ^ 2
    have hpt : (fun u => (s * K (s * u)) ^ 2) = fun u => s ^ 2 * ((fun v => (K v) ^ 2) (s * u)) := by
      ext u; ring
    rw [hpt, integral_const_mul, Measure.integral_comp_mul_left (fun v => (K v) ^ 2) s,
      smul_eq_mul, abs_of_pos (inv_pos.mpr hs_pos)]
    field_simp
  -- the estimator with `(K, h)` equals the estimator with `(Kt, s h)`
  have hkde : ∀ (n : ℕ) (ω : Ω), kde (fun i : Fin n => X i.val) K (h n) ω x =
      kde (fun i : Fin n => X i.val) Kt (s * h n) ω x := by
    intro n ω
    have hres := (result_17_3_rescaling_kernels_observations (P := P)
      (fun i : Fin n => X i.val ω) Kt (s * h n) x x hs_pos one_pos hf (hX_law 0)).1
    have hfun : (fun u => Kt (u / s) / s) = K := by
      ext u
      show s * K (s * (u / s)) / s = K u
      have hsu : s * (u / s) = u := by field_simp
      rw [hsu]
      field_simp
    have hhs : s * h n / s = h n := by field_simp
    rw [hfun, hhs] at hres
    exact hres
  -- apply `theorem_17_8` to `Kt` with bandwidth `s * h n`
  have hh_pos' : ∀ᶠ n in atTop, 0 < s * h n := hh_pos.mono fun n hn => mul_pos hs_pos hn
  have hnh_inf' : Tendsto (fun n : ℕ => (n : ℝ) * (s * h n)) atTop atTop :=
    (Tendsto.const_mul_atTop hs_pos hnh_inf).congr fun n => by ring
  have hnh5' : Tendsto (fun n : ℕ => (n : ℝ) * (s * h n) ^ 5) atTop (𝓝 0) := by
    have h0 := hnh5_zero.const_mul (s ^ 5)
    rw [mul_zero] at h0
    exact h0.congr fun n => by ring
  have ht8 := theorem_17_8 hX_meas hX_indep hX_law hf hf0 hf1 hδ hf2 hKt hbdd_t hh_pos'
    hnh_inf' hnh5'
  have hsq_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
  have hcomp := ht8.continuous_comp (g := fun y : ℝ => (Real.sqrt s)⁻¹ * y)
    (continuous_const.mul continuous_id)
  have hfun_eq : (fun (n : ℕ) ω => Real.sqrt ((n : ℝ) * h n) *
        (kde (fun i : Fin n => X i.val) K (h n) ω x - f x)) =
      fun (n : ℕ) => (fun y : ℝ => (Real.sqrt s)⁻¹ * y) ∘
        (fun ω => Real.sqrt ((n : ℝ) * (s * h n)) *
          (kde (fun i : Fin n => X i.val) Kt (s * h n) ω x - f x)) := by
    ext n ω
    simp only [Function.comp_apply]
    rw [← hkde n ω, show (n : ℝ) * (s * h n) = s * ((n : ℝ) * h n) by ring,
      Real.sqrt_mul hs_pos.le]
    field_simp
  have hlim : (gaussianReal 0 (f x * kernelRoughness Kt).toNNReal).map
        ((fun y : ℝ => (Real.sqrt s)⁻¹ * y) ∘ (id : ℝ → ℝ)) =
      (gaussianReal 0 (f x * kernelRoughness K).toNNReal).map (id : ℝ → ℝ) := by
    rw [Measure.map_id, Function.comp_id, gaussianReal_map_const_mul, mul_zero, hrough]
    congr 1
    ext
    simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal']
    rw [inv_pow, Real.sq_sqrt hs_pos.le,
      show f x * (s * kernelRoughness K) = s * (f x * kernelRoughness K) by ring]
    rcases le_total 0 (f x * kernelRoughness K) with ha | ha
    · rw [max_eq_left (mul_nonneg hs_pos.le ha), max_eq_left ha]
      field_simp
    · have hsa : s * (f x * kernelRoughness K) ≤ 0 := by nlinarith
      rw [max_eq_right hsa, max_eq_right ha, mul_zero]
  rw [hfun_eq]
  refine ⟨hcomp.forall_aemeasurable, measurable_id.aemeasurable, ?_⟩
  have hpm : (⟨(gaussianReal 0 (f x * kernelRoughness K).toNNReal).map (id : ℝ → ℝ),
        inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨(gaussianReal 0 (f x * kernelRoughness Kt).toNNReal).map
        ((fun y : ℝ => (Real.sqrt s)⁻¹ * y) ∘ (id : ℝ → ℝ)), inferInstance⟩ :=
    Subtype.ext hlim.symm
  rw [hpm]
  exact hcomp.tendsto

/-- PSE Definition (17.3 common normalized kernels).
The Gaussian kernel of Table 17.1, `φ = gaussianPDFReal 0 1`, is a normalized second-order kernel
(`Definition 17.1` and `Definition 17.2`) with bound `K̄ = (2π)^{-1/2}`. It does not have bounded
support, so `Condition 17.16` fails for it. -/
theorem isNormalizedSecondOrderKernel_gaussianPDFReal :
    IsNormalizedSecondOrderKernel (gaussianPDFReal 0 1) (Real.sqrt (2 * π))⁻¹ where
  measurable := measurable_gaussianPDFReal 0 1
  nonneg := gaussianPDFReal_nonneg 0 1
  le_bound := fun u => by
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
    have := sq_nonneg u
    linarith
  symm := fun u => by
    simp only [gaussianPDFReal_def, sub_zero, neg_sq]
  integrable := integrable_gaussianPDFReal 0 1
  integral_eq_one := integral_gaussianPDFReal_eq_one 0 one_ne_zero
  integrable_abs_pow_mul := fun r => by
    have hg : Integrable (fun x : ℝ => |x| ^ r) (gaussianReal 0 1) := by
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · simp
      · have hmem : MemLp (id : ℝ → ℝ) (r : ℝ≥0) (gaussianReal 0 1) := memLp_id_gaussianReal r
        have hnorm := hmem.integrable_norm_pow hr.ne'
        refine Integrable.mono' hnorm (by fun_prop) (ae_of_all _ fun x => ?_)
        simp
    rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0),
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
        (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hg
    refine hg.congr (ae_of_all _ fun x => ?_)
    simp [toReal_gaussianPDF, smul_eq_mul, mul_comm]
  second_moment_eq_one := by
    have hmem : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal' 2 (by norm_num)
    have hv := variance_eq_sub hmem
    rw [variance_id_gaussianReal] at hv
    have hmean : ∫ x, id x ∂(gaussianReal 0 1) = 0 := integral_id_gaussianReal
    rw [hmean] at hv
    have h2 : ∫ x, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
      have h3 : ∫ x, (id ^ 2 : ℝ → ℝ) x ∂(gaussianReal 0 1) = ∫ x, x ^ 2 ∂(gaussianReal 0 1) := by
        rfl
      rw [h3] at hv
      norm_num at hv
      linarith
    rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)] at h2
    simpa [smul_eq_mul, mul_comm] using h2

/-- PSE Theorem 17.1.
Gaussian-kernel instance (`K = φ`, which `Condition 17.16` excludes): for a bounded density `f`,
`E f̂(x) → f(x)` at continuity points (17.4) and the `o(h^2)` bias expansion (17.5) when `f` is
`C²` near `x`. -/
theorem theorem_17_1_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → ℝ} {f : ℝ → ℝ} {M : ℝ}
    (hs : IsIIDSample P X (densityMeasure f))
    (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z) (hf1 : ∫ z, f z = 1) (hfb : ∀ z, f z ≤ M)
    (x : ℝ) :
    (ContinuousAt f x →
      Tendsto (fun h => kdeMeanAt P X (gaussianPDFReal 0 1) h x) (𝓝[>] 0) (𝓝 (f x))) ∧
    (∀ δ : ℝ, 0 < δ → ContDiffOn ℝ 2 f (Ioo (x - δ) (x + δ)) →
      (fun h => kdeMeanAt P X (gaussianPDFReal 0 1) h x - f x - deriv^[2] f x * h ^ 2 / 2)
        =o[𝓝[>] 0] (fun h => h ^ 2)) :=
  ⟨fun hcont => theorem_17_1_part1_of_bounded_density hn hs hf hf0 hf1 hfb
      isNormalizedSecondOrderKernel_gaussianPDFReal.toIsSecondOrderKernel hcont,
    fun _ hδ hf2 => theorem_17_1_part2_of_bounded_density hn hs hf hf0 hf1 hfb
      isNormalizedSecondOrderKernel_gaussianPDFReal.toIsSecondOrderKernel
      isNormalizedSecondOrderKernel_gaussianPDFReal.second_moment_eq_one hδ hf2⟩

/-- PSE Theorem 17.6.
Version of `theorem_17_6` for kernels without bounded support (e.g. the Gaussian kernel):
`Condition 17.16` is replaced by a bounded density `f ≤ M`. Then `kde (X n) K (h n) · x →p f x`
when `f` is continuous at `x`, `h n → 0⁺` and `n * h n → ∞`. -/
theorem theorem_17_6_of_bounded_density {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {X : ∀ n : ℕ, Fin n → Ω → ℝ} {f K : ℝ → ℝ} {Kbar M : ℝ} {h : ℕ → ℝ}
    (hX : ∀ n i, Measurable (X n i))
    (hs : ∀ᶠ n in atTop, IsIIDSample P (X n) (densityMeasure f))
    (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z) (hf1 : ∫ z, f z = 1) (hfb : ∀ z, f z ≤ M)
    (hK : IsSecondOrderKernel K Kbar)
    {x : ℝ} (hcont : ContinuousAt f x)
    (hh_pos : ∀ᶠ n in atTop, 0 < h n)
    (hh_zero : Tendsto h atTop (𝓝 0))
    (hnh_inf : Tendsto (fun n : ℕ => (n : ℝ) * h n) atTop atTop) :
    TendstoInMeasure P (fun n ω => kde (X n) K (h n) ω x) atTop (fun _ => f x) := by
  refine tendstoInMeasure_of_tendsto_eLpNorm (p := (2 : ℝ≥0∞)) (by norm_num) ?_
  have hnhds : Tendsto h atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hh_zero, hh_pos⟩
  have hmean_pop : Tendsto (fun n => ∫ u, K u * f (x + u * h n)) atTop (𝓝 (f x)) := by
    have hlim := tendsto_integral_bdd_compact_mul_density_of_bounded_density
      hK.nonneg hK.integrable hf0 hf1 hfb hcont
    rw [hK.integral_eq_one, mul_one] at hlim
    exact hlim.comp hnhds
  have hbias_sq : Tendsto (fun n => ((∫ u, K u * f (x + u * h n)) - f x) ^ 2) atTop (𝓝 0) := by
    simpa [sub_self] using (hmean_pop.sub (tendsto_const_nhds (x := f x))).pow 2
  have hvar_scaled := theorem_17_2_part2_of_bounded_density (ι := ℕ) (l := atTop)
    (Ω := fun _ => Ω) (P := fun _ => P)
    (m := id) (X := X) (h := h)
    (Ici_mem_atTop 1) (Eventually.of_forall hX) hs hf hf0 hf1 hfb hK hcont hh_pos hh_zero
  have hinv_nh : Tendsto (fun n : ℕ => ((n : ℝ) * h n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hnh_inf
  have hvar_zero : Tendsto (fun n : ℕ => variance (fun ω => kde (X n) K (h n) ω x) P)
      atTop (𝓝 0) := by
    have hprod := hvar_scaled.mul hinv_nh
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [Ici_mem_atTop 1, hh_pos] with n (hn1 : 1 ≤ n) hhn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hnh_ne : (n : ℝ) * h n ≠ 0 := mul_ne_zero hn_pos.ne' hhn.ne'
    dsimp [id_eq]
    field_simp [hnh_ne]
  have hmse_real : Tendsto
      (fun n : ℕ => ((∫ u, K u * f (x + u * h n)) - f x) ^ 2 +
        variance (fun ω => kde (X n) K (h n) ω x) P)
      atTop (𝓝 0) := by
    simpa using hbias_sq.add hvar_zero
  have hmse_enn : Tendsto
      (fun n : ℕ => (ENNReal.ofReal (((∫ u, K u * f (x + u * h n)) - f x) ^ 2 +
        variance (fun ω => kde (X n) K (h n) ω x) P)) ^ (1 / 2 : ℝ))
      atTop (𝓝 0) := by
    have h1 : Tendsto
        (fun n : ℕ => ENNReal.ofReal (((∫ u, K u * f (x + u * h n)) - f x) ^ 2 +
          variance (fun ω => kde (X n) K (h n) ω x) P))
        atTop (𝓝 (ENNReal.ofReal 0)) :=
      ENNReal.continuous_ofReal.tendsto 0 |>.comp hmse_real
    rw [ENNReal.ofReal_zero] at h1
    have h2 := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0 |>.comp h1
    dsimp only [Function.comp_def] at h2
    simpa using h2
  refine hmse_enn.congr' ?_
  filter_upwards [Ici_mem_atTop 1, hh_pos, hs] with n (hn1 : 1 ≤ n) hhn hsn
  have hL2 : MemLp (fun ω => kde (X n) K (h n) ω x) 2 P :=
    memLp_two_kde (hX n) hK (h n) x
  have hdiff_meas : AEStronglyMeasurable
      ((fun ω => kde (X n) K (h n) ω x) - (fun _ : Ω => f x)) P :=
    hL2.aestronglyMeasurable.sub aestronglyMeasurable_const
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (p := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)
    hdiff_meas]
  simp only [ENNReal.toReal_ofNat, one_div]
  congr 1
  have hlin_eq : (∫⁻ ω, ‖((fun ω => kde (X n) K (h n) ω x) - (fun _ : Ω => f x)) ω‖ₑ ^ (2 : ℝ) ∂P) =
      kdeMseAt P (X n) K (h n) f x := by
    unfold kdeMseAt
    refine lintegral_congr fun ω => ?_
    simp only [Pi.sub_apply]
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
      Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [hlin_eq, kdeMseAt_eq_bias_sq_add_variance hL2,
    kdeVarianceAt_eq_ofReal_variance hL2,
    ← ENNReal.ofReal_add (sq_nonneg _) (variance_nonneg _ _)]
  congr 2
  unfold kdeBiasAt
  rw [kdeMeanAt_eq_integral_kernel hn1 hhn hsn hf hf0 hK.measurable
    (integrable_kernel_mul_density_shift hK hf0 hf1 hhn x)]

/-- PSE Theorem 17.7.
Helper for the bounded-density versions: a sequence
that is eventually the deterministic `b n → 0` converges to `0` in probability. -/
private theorem ch17_6_tendstoInMeasure_of_eventually_const_tendsto_zero {Ω : Type*}
    [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℕ → Ω → ℝ} {b : ℕ → ℝ}
    (hev : ∀ᶠ n in atTop, ∀ ω, Y n ω = b n)
    (hb : Tendsto b atTop (𝓝 0)) :
    TendstoInMeasure P Y atTop (fun _ => (0 : ℝ)) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  refine tendsto_const_nhds.congr' ?_
  have hb_lt : ∀ᶠ n in atTop, |b n| < ε := by
    simpa [Real.dist_eq] using hb.eventually (Metric.ball_mem_nhds 0 hε)
  filter_upwards [hev, hb_lt] with n hYn hbn
  have hempty : {ω : Ω | ε ≤ ‖Y n ω - 0‖} = ∅ := by
    ext ω
    simp only [mem_ofPred_eq, sub_zero, Real.norm_eq_abs, hYn ω, mem_empty_iff_false,
      iff_false, not_le]
    exact hbn
  rw [hempty, measure_empty]

/-- PSE Theorem 17.7.
Version of `theorem_17_7` for kernels without bounded support (e.g. the Gaussian kernel):
`Condition 17.16` is replaced by a bounded density `f ≤ M` (that is,
`‖f‖_∞ < ∞`), giving `√(n h_n) (f̂_n(x) - f(x) - (1/2) f''(x) h_n^2) ⇝ N(0, f(x) R_K)`. -/
theorem theorem_17_7_of_bounded_density {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X P) {f K : ℝ → ℝ} {Kbar M : ℝ}
    (hX_law : ∀ i, HasLaw (X i) (densityMeasure f) P)
    (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z) (hf1 : ∫ z, f z = 1) (hfb : ∀ z, f z ≤ M)
    {x δ : ℝ} (hδ : 0 < δ) (hf2 : ContDiffOn ℝ 2 f (Ioo (x - δ) (x + δ)))
    (hK : IsNormalizedSecondOrderKernel K Kbar)
    {h : ℕ → ℝ} (hh_pos : ∀ᶠ n in atTop, 0 < h n)
    (hnh_inf : Tendsto (fun n : ℕ => (n : ℝ) * h n) atTop atTop)
    (hh_rate : h =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-(1 / 5 : ℝ)))) :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt ((n : ℝ) * h n) *
        (kde (fun i : Fin n => X i.val) K (h n) ω x - f x -
          (1 / 2) * deriv^[2] f x * (h n) ^ 2))
      atTop (id : ℝ → ℝ) (fun _ => P)
      (gaussianReal 0 (f x * kernelRoughness K).toNNReal) := by
  let P_pop : Measure ℝ := densityMeasure f
  have : IsProbabilityMeasure P_pop := isProbabilityMeasure_densityMeasure hf hf0 hf1
  have hh_zero : Tendsto h atTop (𝓝 0) :=
    hh_rate.trans_tendsto
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp tendsto_natCast_atTop_atTop)
  have hnhds : Tendsto h atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hh_zero, hh_pos⟩
  have hcont_fx : ContinuousAt f x :=
    hf2.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
  let g : ℕ → ℝ → ℝ := fun n z =>
    if 0 < h n then (Real.sqrt (h n))⁻¹ * K ((z - x) / h n) else 0
  have hg_meas : ∀ n, Measurable (g n) := by
    intro n
    dsimp [g]
    split_ifs
    · exact measurable_const.mul (hK.measurable.comp ((measurable_id.sub_const x).div_const (h n)))
    · exact measurable_const
  have hg_memLp : ∀ n, MemLp (g n) 2 P_pop := by
    intro n
    dsimp [g]
    split_ifs
    · exact (memLp_two_kernel_summand measurable_id hK.toIsSecondOrderKernel (h n) x).const_mul _
    · exact memLp_const 0
  have hX_idem : ∀ i, IdentDistrib (X i) (X 0) P P := fun i =>
    ⟨(hX_meas i).aemeasurable, (hX_meas 0).aemeasurable,
      by rw [(hX_law i).map_eq, (hX_law 0).map_eq]⟩
  have hvar_row : Tendsto (fun n => ∫ z, (centeredScalarRow P_pop g n z) ^ 2 ∂P_pop)
      atTop (𝓝 (f x * kernelRoughness K)) := by
    have hpop := (tendsto_inv_mul_variance_kernel_densityMeasure_of_bounded_density hf hf0 hf1
      hfb hK.toIsSecondOrderKernel hcont_fx).comp hnhds
    refine hpop.congr' ?_
    filter_upwards [hh_pos] with n hhn
    dsimp only [Function.comp_apply, centeredScalarRow]
    have hg_eq : g n = fun z => (Real.sqrt (h n))⁻¹ * K ((z - x) / h n) := by
      ext z; simp [g, hhn]
    rw [hg_eq, ← variance_eq_integral (hg_eq ▸ (hg_memLp n).aemeasurable),
      variance_const_mul, inv_pow, Real.sq_sqrt hhn.le]
  have hLin : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => ∫⁻ z in {z | ε * Real.sqrt n < |centeredScalarRow P_pop g n z|},
        ENNReal.ofReal ((centeredScalarRow P_pop g n z) ^ 2) ∂P_pop)
        atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_const_nhds.congr' ?_
    have hev_nh : ∀ᶠ n : ℕ in atTop, (Kbar / ε) ^ 2 < (n : ℝ) * h n :=
      hnh_inf.eventually (eventually_gt_atTop ((Kbar / ε) ^ 2))
    filter_upwards [Ici_mem_atTop 1, hh_pos, hev_nh] with n (_hn1 : 1 ≤ n) hhn hgt
    have hg_eq : ∀ z, g n z = (Real.sqrt (h n))⁻¹ * K ((z - x) / h n) := fun z => by simp [g, hhn]
    have hg_nn : ∀ z, 0 ≤ g n z := fun z => by
      rw [hg_eq z]
      exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (hK.nonneg _)
    have hg_ub : ∀ z, g n z ≤ (Real.sqrt (h n))⁻¹ * Kbar := fun z => by
      rw [hg_eq z]
      exact mul_le_mul_of_nonneg_left (hK.le_bound _) (inv_nonneg.mpr (Real.sqrt_nonneg _))
    have hmean_nn : 0 ≤ ∫ y, g n y ∂P_pop := integral_nonneg hg_nn
    have hmean_ub : ∫ y, g n y ∂P_pop ≤ (Real.sqrt (h n))⁻¹ * Kbar := by
      calc ∫ y, g n y ∂P_pop
          ≤ ∫ _y, ((Real.sqrt (h n))⁻¹ * Kbar) ∂P_pop :=
            integral_mono ((hg_memLp n).integrable (by norm_num)) (integrable_const _) hg_ub
        _ = (Real.sqrt (h n))⁻¹ * Kbar := by simp
    have hcent_ub : ∀ z, |centeredScalarRow P_pop g n z| ≤ (Real.sqrt (h n))⁻¹ * Kbar := by
      intro z
      dsimp [centeredScalarRow]
      rw [abs_le]
      exact ⟨by linarith [hg_nn z, hmean_ub], by linarith [hg_ub z, hmean_nn]⟩
    have hempty : {z | ε * Real.sqrt n < |centeredScalarRow P_pop g n z|} = ∅ := by
      ext z
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      have hsq_lt : Kbar / ε < Real.sqrt ((n : ℝ) * h n) :=
        Real.lt_sqrt_of_sq_lt hgt
      have hmul_lt : (Real.sqrt (h n))⁻¹ * Kbar < ε * Real.sqrt n := by
        rw [Real.sqrt_mul (Nat.cast_nonneg n), div_lt_iff₀ hε] at hsq_lt
        have hsh_pos : 0 < Real.sqrt (h n) := Real.sqrt_pos.mpr hhn
        rw [inv_mul_lt_iff₀ hsh_pos]
        linarith
      exact (hcent_ub z).trans hmul_lt.le
    simp [hempty]
  have hclt := tendstoInDistribution_triangular_iid_lindeberg_real
    P_pop P X hX_meas hX_indep hX_idem (hX_law 0).map_eq g hg_meas hg_memLp hvar_row hLin
  let W : ℕ → Ω → ℝ := fun n ω =>
    (Real.sqrt n)⁻¹ • ∑ i : Fin n, (g n (X i.val ω) - ∫ z, g n z ∂P_pop)
  let Target : ℕ → Ω → ℝ := fun n ω =>
    Real.sqrt ((n : ℝ) * h n) *
      (kde (fun i : Fin n => X i.val) K (h n) ω x - f x -
        (1 / 2) * deriv^[2] f x * (h n) ^ 2)
  let Y : ℕ → Ω → ℝ := fun n ω => Target n ω - W n ω
  have hY_meas : ∀ n, AEMeasurable (Y n) P := by
    intro n
    dsimp [Y, Target, W]
    have hkde_m : Measurable (fun ω : Ω => kde (fun i : Fin n => X i.val) K (h n) ω x) := by
      simp only [kde, kdeData]
      refine measurable_const.mul (Finset.measurable_sum _ fun i _ => ?_)
      exact hK.measurable.comp (((hX_meas i.val).sub_const x).div_const (h n))
    have hW_m : Measurable (fun ω : Ω => (Real.sqrt n)⁻¹ •
        ∑ i : Fin n, (g n (X i.val ω) - ∫ z, g n z ∂P_pop)) := by
      simp only [smul_eq_mul]
      refine measurable_const.mul (Finset.measurable_sum _ fun i _ => ?_)
      exact ((hg_meas n).comp (hX_meas i.val)).sub_const _
    exact (((hkde_m.sub_const _).sub_const _).const_mul _ |>.sub hW_m).aemeasurable
  let hs1 : IsIIDSample P_pop (fun _ : Fin 1 => (id : ℝ → ℝ)) P_pop :=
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
  have hbias_o := (theorem_17_1_part2_of_bounded_density (by omega : 0 < 1) hs1 hf hf0 hf1 hfb
    hK.toIsSecondOrderKernel hK.second_moment_eq_one hδ hf2).comp_tendsto hnhds
  obtain ⟨C, _hC_pos, hC⟩ := hh_rate.exists_pos
  rw [Asymptotics.IsBigOWith] at hC
  let b : ℕ → ℝ := fun n =>
    Real.sqrt ((n : ℝ) * h n) *
      (kdeMeanAt P_pop (fun _ : Fin 1 => (id : ℝ → ℝ)) K (h n) x - f x -
        deriv^[2] f x * (h n) ^ 2 / 2)
  have hb_zero : Tendsto b atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set M := Real.sqrt (C ^ 5) + 1
    have hM_pos : 0 < M := by positivity
    have ho_ev := hbias_o.def (div_pos (half_pos hε) hM_pos)
    filter_upwards [Ici_mem_atTop 1, hh_pos, hC, ho_ev] with n (hn1 : 1 ≤ n) hhn hCn hon
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hrp_pos : 0 < (n : ℝ) ^ (-(1 / 5 : ℝ)) := Real.rpow_pos_of_pos hn_pos _
    rw [Real.norm_eq_abs, abs_of_pos hhn, Real.norm_eq_abs, abs_of_pos hrp_pos] at hCn
    simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (h n))] at hon
    have hhn5 : (n : ℝ) * (h n) ^ 5 ≤ C ^ 5 := by
      have hp5 : (h n) ^ 5 ≤ C ^ 5 * (n : ℝ)⁻¹ := by
        calc (h n) ^ 5 ≤ (C * (n : ℝ) ^ (-(1 / 5 : ℝ))) ^ 5 :=
              pow_le_pow_left₀ hhn.le hCn 5
          _ = C ^ 5 * ((n : ℝ) ^ (-(1 / 5 : ℝ))) ^ (5 : ℕ) := mul_pow _ _ 5
          _ = C ^ 5 * (n : ℝ)⁻¹ := by
              rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le,
                show -(1 / 5 : ℝ) * (5 : ℕ) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
      calc (n : ℝ) * (h n) ^ 5 ≤ (n : ℝ) * (C ^ 5 * (n : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_left hp5 hn_pos.le
        _ = C ^ 5 := by field_simp [hn_pos.ne']
    have hrate_le : Real.sqrt ((n : ℝ) * h n) * (h n) ^ 2 ≤ Real.sqrt (C ^ 5) := by
      have hlhs : Real.sqrt ((n : ℝ) * h n) * (h n) ^ 2 = Real.sqrt ((n : ℝ) * (h n) ^ 5) := by
        have hsq4 : (h n) ^ 2 = Real.sqrt ((h n) ^ 4) := by
          rw [show (h n) ^ 4 = ((h n) ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
        rw [hsq4, ← Real.sqrt_mul (mul_nonneg hn_pos.le hhn.le)]
        congr 1; ring
      rw [hlhs]
      exact Real.sqrt_le_sqrt hhn5
    rw [Real.dist_eq, sub_zero]
    dsimp [b]
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc Real.sqrt ((n : ℝ) * h n) *
          |kdeMeanAt P_pop (fun _ : Fin 1 => id) K (h n) x - f x -
            deriv^[2] f x * h n ^ 2 / 2|
        ≤ Real.sqrt ((n : ℝ) * h n) * ((ε / 2 / M) * (h n) ^ 2) :=
          mul_le_mul_of_nonneg_left hon (Real.sqrt_nonneg _)
      _ = (ε / 2 / M) * (Real.sqrt ((n : ℝ) * h n) * (h n) ^ 2) := by ring
      _ ≤ (ε / 2 / M) * Real.sqrt (C ^ 5) :=
          mul_le_mul_of_nonneg_left hrate_le (div_pos (half_pos hε) hM_pos).le
      _ ≤ (ε / 2 / M) * M :=
          mul_le_mul_of_nonneg_left (by dsimp [M]; linarith) (div_pos (half_pos hε) hM_pos).le
      _ = ε / 2 := div_mul_cancel₀ _ hM_pos.ne'
      _ < ε := half_lt_self hε
  have hY_eq_b : ∀ᶠ n in atTop, ∀ ω : Ω, Y n ω = b n := by
    filter_upwards [Ici_mem_atTop 1, hh_pos] with n (hn1 : 1 ≤ n) hhn ω
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    have hsh_pos : 0 < Real.sqrt (h n) := Real.sqrt_pos.mpr hhn
    have hg_eq : g n = fun z => (Real.sqrt (h n))⁻¹ * K ((z - x) / h n) := by
      ext z; simp [g, hhn]
    have hmean1 := kdeMeanAt_eq_integral_kernel (by omega : 0 < 1) hhn hs1 hf hf0 hK.measurable
      (integrable_kernel_mul_density_shift hK.toIsSecondOrderKernel hf0 hf1 hhn x)
    have hint_g : ∫ z, g n z ∂P_pop =
        Real.sqrt (h n) * kdeMeanAt P_pop (fun _ : Fin 1 => (id : ℝ → ℝ)) K (h n) x := by
      rw [hg_eq, integral_const_mul, hmean1]
      have hZ_law : HasLaw (id : ℝ → ℝ) P_pop P_pop := ⟨measurable_id.aemeasurable, Measure.map_id⟩
      have hint1 := integrable_kernel_mul_density_shift hK.toIsSecondOrderKernel hf0 hf1 hhn x
      have hint1_z : Integrable (fun z => K ((z - x) / h n) * f z) := by
        have h1 := (integrable_comp_mul_right_iff
          (fun y => K (((x + y) - x) / h n) * f (x + y)) hhn.ne').mp
          (hint1.congr (ae_of_all _ fun u => by simp [mul_div_cancel_right₀ _ hhn.ne']))
        exact ((measurePreserving_add_left volume x).integrable_comp_emb
          (measurableEmbedding_addLeft x)).mp h1
      have htr := integral_comp_law_densityMeasure (g := fun z => K ((z - x) / h n))
        hZ_law hf hf0 (hK.measurable.comp ((measurable_id.sub_const x).div_const (h n))) hint1_z
      dsimp only [id_eq] at htr
      have hscale : (∫ z, K ((z - x) / h n) * f z) = h n * ∫ u, K u * f (x + u * h n) := by
        have hcomp_mul := Measure.integral_comp_mul_right
          (fun y => K (((x + y) - x) / h n) * f (x + y)) (h n)
        rw [smul_eq_mul, abs_of_pos (inv_pos.mpr hhn),
          integral_add_left_eq_self (fun z => K ((z - x) / h n) * f z) x] at hcomp_mul
        have hmul_eq : h n * ∫ u, K (((x + u * h n) - x) / h n) * f (x + u * h n) =
            ∫ z, K ((z - x) / h n) * f z := by
          rw [hcomp_mul, ← mul_assoc, mul_inv_cancel₀ hhn.ne', one_mul]
        rw [← hmul_eq]
        congr 1
        refine integral_congr_ae (ae_of_all _ fun u => ?_)
        simp [mul_div_cancel_right₀ _ hhn.ne']
      rw [htr, hscale]
      field_simp [hsh_pos.ne']
      rw [Real.sq_sqrt hhn.le]
    dsimp only [Y, Target, W, b, kde, kdeData]
    rw [hint_g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hg_sum : ∑ i : Fin n, g n (X i.val ω) =
        (Real.sqrt (h n))⁻¹ * ∑ i : Fin n, K ((X i.val ω - x) / h n) := by
      rw [hg_eq, ← Finset.mul_sum]
    rw [hg_sum, smul_eq_mul, Real.sqrt_mul hn_pos.le]
    field_simp [hsn_pos.ne', hsh_pos.ne', hn_pos.ne', hhn.ne']
    rw [show (Real.sqrt n) ^ 2 = (n : ℝ) from Real.sq_sqrt hn_pos.le,
      show (Real.sqrt (h n)) ^ 2 = h n from Real.sq_sqrt hhn.le]
    ring
  have hY_prob : TendstoInMeasure P Y atTop (fun _ => (0 : ℝ)) :=
    ch17_6_tendstoInMeasure_of_eventually_const_tendsto_zero hY_eq_b hb_zero
  have hsum := hclt.add_of_tendstoInMeasure_const hY_prob hY_meas
  have hfun_eq : (fun n : ℕ => W n + Y n) = Target := by
    ext n ω; dsimp [Y]; ring
  have hid_eq : (fun ω : ℝ => id ω + (0 : ℝ)) = (id : ℝ → ℝ) := by
    ext ω; simp
  rwa [hfun_eq, hid_eq] at hsum

/-- PSE Theorem 17.8.
Version of `theorem_17_8` for kernels without bounded support (e.g. the Gaussian kernel):
`Condition 17.16` is replaced by a bounded density `f ≤ M`. Under undersmoothing `n h_n^5 → 0`,
`√(n h_n) (f̂_n(x) - f(x)) ⇝ N(0, f(x) R_K)`. -/
theorem theorem_17_8_of_bounded_density {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X P) {f K : ℝ → ℝ} {Kbar M : ℝ}
    (hX_law : ∀ i, HasLaw (X i) (densityMeasure f) P)
    (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z) (hf1 : ∫ z, f z = 1) (hfb : ∀ z, f z ≤ M)
    {x δ : ℝ} (hδ : 0 < δ) (hf2 : ContDiffOn ℝ 2 f (Ioo (x - δ) (x + δ)))
    (hK : IsNormalizedSecondOrderKernel K Kbar)
    {h : ℕ → ℝ} (hh_pos : ∀ᶠ n in atTop, 0 < h n)
    (hnh_inf : Tendsto (fun n : ℕ => (n : ℝ) * h n) atTop atTop)
    (hnh5_zero : Tendsto (fun n : ℕ => (n : ℝ) * (h n) ^ 5) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt ((n : ℝ) * h n) *
        (kde (fun i : Fin n => X i.val) K (h n) ω x - f x))
      atTop (id : ℝ → ℝ) (fun _ => P)
      (gaussianReal 0 (f x * kernelRoughness K).toNNReal) := by
  have hh_rate : h =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-(1 / 5 : ℝ))) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    have hev1 : ∀ᶠ n : ℕ in atTop, (n : ℝ) * (h n) ^ 5 < 1 :=
      hnh5_zero.eventually (Iio_mem_nhds one_pos)
    filter_upwards [Ici_mem_atTop 1, hh_pos, hev1] with n (hn1 : 1 ≤ n) hhn hlt1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hrp_pos : 0 < (n : ℝ) ^ (-(1 / 5 : ℝ)) := Real.rpow_pos_of_pos hn_pos _
    rw [one_mul, Real.norm_eq_abs, abs_of_pos hhn, Real.norm_eq_abs, abs_of_pos hrp_pos]
    have hp5 : (h n) ^ (5 : ℝ) < ((n : ℝ) ^ (-(1 / 5 : ℝ))) ^ (5 : ℝ) := by
      rw [Real.rpow_ofNat, ← Real.rpow_mul hn_pos.le]
      norm_num
      rw [Real.rpow_neg_one, inv_eq_one_div, lt_div_iff₀ hn_pos]
      linarith
    by_contra hnot
    have hlt : (n : ℝ) ^ (-(1 / 5 : ℝ)) < h n := not_le.mp hnot
    exact not_le.mpr hp5 (Real.rpow_le_rpow hrp_pos.le hlt.le (by norm_num))
  have ht7 := theorem_17_7_of_bounded_density hX_meas hX_indep hX_law hf hf0 hf1 hfb hδ hf2 hK
    hh_pos hnh_inf hh_rate
  let shift : ℕ → ℝ := fun n =>
    Real.sqrt ((n : ℝ) * h n) * ((1 / 2) * deriv^[2] f x * (h n) ^ 2)
  have hshift_zero : Tendsto shift atTop (𝓝 0) := by
    have hsqrt_zero : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) * (h n) ^ 5)) atTop (𝓝 0) := by
      have h0 := (Real.continuous_sqrt.tendsto 0).comp hnh5_zero
      rwa [Real.sqrt_zero] at h0
    have hmul_zero : Tendsto
        (fun n : ℕ => ((1 / 2) * deriv^[2] f x) * Real.sqrt ((n : ℝ) * (h n) ^ 5))
        atTop (𝓝 0) := by
      simpa using hsqrt_zero.const_mul ((1 / 2) * deriv^[2] f x)
    refine hmul_zero.congr' ?_
    filter_upwards [Ici_mem_atTop 1, hh_pos] with n (hn1 : 1 ≤ n) hhn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    dsimp only [shift]
    have hsq4 : (h n) ^ 2 = Real.sqrt ((h n) ^ 4) := by
      rw [show (h n) ^ 4 = ((h n) ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
    rw [show Real.sqrt ((n : ℝ) * h n) * (1 / 2 * deriv^[2] f x * h n ^ 2) =
        (1 / 2 * deriv^[2] f x) * (Real.sqrt ((n : ℝ) * h n) * h n ^ 2) by ring,
      hsq4, ← Real.sqrt_mul (mul_nonneg hn_pos.le hhn.le)]
    congr 2; ring
  let Y : ℕ → Ω → ℝ := fun n _ => shift n
  have hY_prob : TendstoInMeasure P Y atTop (fun _ => (0 : ℝ)) :=
    ch17_6_tendstoInMeasure_of_eventually_const_tendsto_zero
      (Eventually.of_forall fun _ _ => rfl) hshift_zero
  have hY_meas : ∀ n, AEMeasurable (Y n) P := fun _ => aemeasurable_const
  have hsum := ht7.add_of_tendstoInMeasure_const hY_prob hY_meas
  have hfun_eq : (fun n : ℕ =>
      (fun ω => Real.sqrt ((n : ℝ) * h n) *
        (kde (fun i : Fin n => X i.val) K (h n) ω x - f x -
          (1 / 2) * deriv^[2] f x * (h n) ^ 2)) + Y n) =
      fun (n : ℕ) ω => Real.sqrt ((n : ℝ) * h n) *
        (kde (fun i : Fin n => X i.val) K (h n) ω x - f x) := by
    ext n ω; dsimp [Y, shift]; ring
  have hid_eq : (fun ω : ℝ => id ω + (0 : ℝ)) = (id : ℝ → ℝ) := by ext ω; simp
  rwa [hfun_eq, hid_eq] at hsum

/-- PSE Theorem 17.2.
Gaussian-kernel instance (`K = φ`, which `Condition 17.16` excludes): for a bounded density `f`,
the exact variance (17.6) and `n h Var[f̂(x)] → f(x) R_φ` (17.7) at continuity points. -/
theorem theorem_17_2_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    {f : ℝ → ℝ} {M : ℝ}
    (hs : IsIIDSample P X (densityMeasure f))
    (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z) (hf1 : ∫ z, f z = 1) (hfb : ∀ z, f z ≤ M)
    (x : ℝ) :
    (∀ h : ℝ, 0 < h →
      variance (fun ω => kde X (gaussianPDFReal 0 1) h ω x) P =
        ((n : ℝ) * h ^ 2)⁻¹ *
          variance (fun ω => gaussianPDFReal 0 1 ((X ⟨0, hn⟩ ω - x) / h)) P) ∧
    (ContinuousAt f x →
      Tendsto (fun h => (n : ℝ) * h * variance (fun ω => kde X (gaussianPDFReal 0 1) h ω x) P)
        (𝓝[>] 0) (𝓝 (f x * kernelRoughness (gaussianPDFReal 0 1)))) :=
  theorem_17_2_of_bounded_density hn hX hs hf hf0 hf1 hfb
    isNormalizedSecondOrderKernel_gaussianPDFReal.toIsSecondOrderKernel x

/-- PSE Theorem 17.6.
Gaussian-kernel instance (`K = φ`, which `Condition 17.16` excludes): for a bounded density `f`
continuous at `x`, `h n → 0⁺` and `n * h n → ∞` give `f̂_n(x) →p f(x)`. -/
theorem theorem_17_6_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {X : ∀ n : ℕ, Fin n → Ω → ℝ} {f : ℝ → ℝ} {M : ℝ} {h : ℕ → ℝ}
    (hX : ∀ n i, Measurable (X n i))
    (hs : ∀ᶠ n in atTop, IsIIDSample P (X n) (densityMeasure f))
    (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z) (hf1 : ∫ z, f z = 1) (hfb : ∀ z, f z ≤ M)
    {x : ℝ} (hcont : ContinuousAt f x)
    (hh_pos : ∀ᶠ n in atTop, 0 < h n)
    (hh_zero : Tendsto h atTop (𝓝 0))
    (hnh_inf : Tendsto (fun n : ℕ => (n : ℝ) * h n) atTop atTop) :
    TendstoInMeasure P (fun n ω => kde (X n) (gaussianPDFReal 0 1) (h n) ω x) atTop
      (fun _ => f x) :=
  theorem_17_6_of_bounded_density hX hs hf hf0 hf1 hfb
    isNormalizedSecondOrderKernel_gaussianPDFReal.toIsSecondOrderKernel hcont hh_pos hh_zero
    hnh_inf

/-- PSE Theorem 17.7.
Gaussian-kernel instance (`K = φ`, which `Condition 17.16` excludes): for a bounded density `f`
that is `C²` near `x`, `√(n h_n) (f̂_n(x) - f(x) - (1/2) f''(x) h_n^2) ⇝ N(0, f(x) R_φ)`. -/
theorem theorem_17_7_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X P) {f : ℝ → ℝ} {M : ℝ}
    (hX_law : ∀ i, HasLaw (X i) (densityMeasure f) P)
    (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z) (hf1 : ∫ z, f z = 1) (hfb : ∀ z, f z ≤ M)
    {x δ : ℝ} (hδ : 0 < δ) (hf2 : ContDiffOn ℝ 2 f (Ioo (x - δ) (x + δ)))
    {h : ℕ → ℝ} (hh_pos : ∀ᶠ n in atTop, 0 < h n)
    (hnh_inf : Tendsto (fun n : ℕ => (n : ℝ) * h n) atTop atTop)
    (hh_rate : h =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-(1 / 5 : ℝ)))) :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt ((n : ℝ) * h n) *
        (kde (fun i : Fin n => X i.val) (gaussianPDFReal 0 1) (h n) ω x - f x -
          (1 / 2) * deriv^[2] f x * (h n) ^ 2))
      atTop (id : ℝ → ℝ) (fun _ => P)
      (gaussianReal 0 (f x * kernelRoughness (gaussianPDFReal 0 1)).toNNReal) :=
  theorem_17_7_of_bounded_density hX_meas hX_indep hX_law hf hf0 hf1 hfb hδ hf2
    isNormalizedSecondOrderKernel_gaussianPDFReal hh_pos hnh_inf hh_rate

/-- PSE Theorem 17.8.
Gaussian-kernel instance (`K = φ`, which `Condition 17.16` excludes): for a bounded density `f`
that is `C²` near `x`, undersmoothing `n h_n^5 → 0` gives
`√(n h_n) (f̂_n(x) - f(x)) ⇝ N(0, f(x) R_φ)`. -/
theorem theorem_17_8_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X P) {f : ℝ → ℝ} {M : ℝ}
    (hX_law : ∀ i, HasLaw (X i) (densityMeasure f) P)
    (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z) (hf1 : ∫ z, f z = 1) (hfb : ∀ z, f z ≤ M)
    {x δ : ℝ} (hδ : 0 < δ) (hf2 : ContDiffOn ℝ 2 f (Ioo (x - δ) (x + δ)))
    {h : ℕ → ℝ} (hh_pos : ∀ᶠ n in atTop, 0 < h n)
    (hnh_inf : Tendsto (fun n : ℕ => (n : ℝ) * h n) atTop atTop)
    (hnh5_zero : Tendsto (fun n : ℕ => (n : ℝ) * (h n) ^ 5) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt ((n : ℝ) * h n) *
        (kde (fun i : Fin n => X i.val) (gaussianPDFReal 0 1) (h n) ω x - f x))
      atTop (id : ℝ → ℝ) (fun _ => P)
      (gaussianReal 0 (f x * kernelRoughness (gaussianPDFReal 0 1)).toNNReal) :=
  theorem_17_8_of_bounded_density hX_meas hX_indep hX_law hf hf0 hf1 hfb hδ hf2
    isNormalizedSecondOrderKernel_gaussianPDFReal hh_pos hnh_inf hnh5_zero

end Hansen_PSE.Ch17
