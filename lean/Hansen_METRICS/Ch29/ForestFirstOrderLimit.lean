import Hansen_METRICS.Ch29.HonestForestProjection
import StatLean.AsymptoticStatistics.EmpiricalProcess.TriangularLindeberg

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter MeasureTheory ProbabilityTheory AsymptoticStatistics.EmpiricalProcess
open scoped ENNReal NNReal Real Topology

namespace Hansen_METRICS.Ch29

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

/-- The second population moment of a centered tree score. -/
noncomputable def forestScoreSecondMoment (Q : Measure Ω) (ψ : Ω → ℝ) : ℝ :=
  ∫ z, ψ z ^ 2 ∂Q

/-- Variance of the first-order projection of the average over size-«s» subsamples. -/
noncomputable def forestFirstOrderVariance (Q : Measure Ω) (ψ : ℕ → Ω → ℝ)
    (s : ℕ → ℕ) (n : ℕ) : ℝ :=
  ((s n : ℝ) ^ 2 / n) * forestScoreSecondMoment Q (ψ n)

/-- The linear Hájek projection of the subsample average, before normalization. -/
noncomputable def forestFirstOrderProjection (Z : ℕ → Ξ → Ω)
    (ψ : ℕ → Ω → ℝ) (s : ℕ → ℕ) (n : ℕ) (ω : Ξ) : ℝ :=
  ((s n : ℝ) / n) * ∑ i : Fin n, ψ n (Z i.val ω)

private theorem forest_normalized_projection_eq {m n : ℕ} (hm : 0 < m)
    (hn : 0 < n) {v : ℝ} (hv : 0 < v) (A : ℝ) :
    ((m : ℝ) / n) * A / Real.sqrt (((m : ℝ) ^ 2 / n) * v) =
      (Real.sqrt n)⁻¹ * ((Real.sqrt v)⁻¹ * A) := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [Real.sqrt_mul (by positivity), Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hm'.le]
  have hs : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn').ne'
  field_simp [hm'.ne', hn'.ne', (Real.sqrt_pos.2 hv).ne', hs]
  rw [Real.sq_sqrt hn'.le, mul_comm]

/-- The Hájek projection has a standard normal limit under the standardized row Lindeberg
condition. Its normalizing variance is the finite subsample projection variance. -/
theorem forest_firstOrderProjection_gaussian
    (Q : Measure Ω) [IsProbabilityMeasure Q] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (Z : ℕ → Ξ → Ω) (hZ : ∀ i, Measurable (Z i))
    (hIndep : iIndepFun Z μ) (hIdent : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    (hLaw : μ.map (Z 0) = Q) (ψ : ℕ → Ω → ℝ) (s : ℕ → ℕ)
    (hψ : ∀ n, Measurable (ψ n)) (hψ₂ : ∀ n, MemLp (ψ n) 2 Q)
    (hMean : ∀ n, ∫ z, ψ n z ∂Q = 0)
    (hs : ∀ᶠ n in atTop, 0 < s n)
    (hVar : ∀ᶠ n in atTop, 0 < forestScoreSecondMoment Q (ψ n))
    (hLin : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => ∫⁻ z in
        {z | ε * Real.sqrt n < |(Real.sqrt (forestScoreSecondMoment Q (ψ n)))⁻¹ * ψ n z|},
        ENNReal.ofReal (((Real.sqrt (forestScoreSecondMoment Q (ψ n)))⁻¹ * ψ n z) ^ 2) ∂Q)
        atTop (𝓝 0)) :
    TendstoInDistribution
      (fun n ω => forestFirstOrderProjection Z ψ s n ω / Real.sqrt
        (forestFirstOrderVariance Q ψ s n)) atTop
      (id : ℝ → ℝ) (fun _ => μ) (gaussianReal 0 1) := by
  let v (n : ℕ) := forestScoreSecondMoment Q (ψ n)
  let g (n : ℕ) (z : Ω) := (Real.sqrt (v n))⁻¹ * ψ n z
  have hg : ∀ n, Measurable (g n) := fun n => measurable_const.mul (hψ n)
  have hg₂ : ∀ n, MemLp (g n) 2 Q := fun n => (hψ₂ n).const_mul _
  have hgMean (n : ℕ) : ∫ z, g n z ∂Q = 0 := by simp [g, integral_const_mul, hMean]
  have hCenter (n : ℕ) (z : Ω) : centeredScalarRow Q g n z = g n z := by
    rw [centeredScalarRow, hgMean, sub_zero]
  have hgVar : Tendsto (fun n => ∫ z, (centeredScalarRow Q g n z) ^ 2 ∂Q)
      atTop (𝓝 (1 : ℝ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hVar] with n hn
    change 0 < v n at hn
    simp only [hCenter, g, mul_pow, integral_const_mul]
    change 1 = (Real.sqrt (v n))⁻¹ ^ 2 * v n
    rw [inv_pow, Real.sq_sqrt hn.le, inv_mul_cancel₀ hn.ne']
  have hclt :=
    tendstoInDistribution_triangular_iid_lindeberg_real Q μ Z hZ hIndep hIdent hLaw
      g hg hg₂ hgVar (by simpa only [hCenter] using hLin)
  have heq : ∀ᶠ n : ℕ in atTop, (fun ω =>
      (Real.sqrt (n : ℝ))⁻¹ • ∑ i : Fin n, (g n (Z i.val ω) - ∫ z, g n z ∂Q)) =
      (fun ω => forestFirstOrderProjection Z ψ s n ω /
        Real.sqrt (forestFirstOrderVariance Q ψ s n)) := by
    filter_upwards [hs, hVar, eventually_gt_atTop (0 : ℕ)] with n hsn hv hn
    funext ω
    simp only [hgMean, sub_zero, g, smul_eq_mul, ← Finset.mul_sum]
    exact (forest_normalized_projection_eq hsn hn hv _).symm
  refine ⟨?_, by fun_prop, ?_⟩
  · intro n
    apply Measurable.aemeasurable
    unfold forestFirstOrderProjection
    exact (measurable_const.mul
      (Finset.measurable_sum _ (fun i _ => (hψ n).comp (hZ i.val)))).div_const _
  · rw [Real.toNNReal_one] at hclt
    refine hclt.tendsto.congr' ?_
    filter_upwards [heq] with n hn
    exact Subtype.ext (congrArg (fun f : Ξ → ℝ => μ.map f) hn)

/-- Average the kernel over all injections of its argument positions into the sample. -/
noncomputable def forestSubsampleAverage {n s : ℕ} (τ : (Fin s → Ω) → ℝ) (data : Fin n → Ω) :
    ℝ :=
  (Fintype.card (Fin s ↪ Fin n) : ℝ)⁻¹ * ∑ e : Fin s ↪ Fin n, τ (data ∘ e)

/-- The centered forest prediction minus its Hájek projection. -/
noncomputable def forestProjectionRemainder (Q : Measure Ω) (Z : ℕ → Ξ → Ω)
    (s : ℕ → ℕ) (τ : ∀ n, (Fin (s n) → Ω) → ℝ) (ψ : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ξ) : ℝ :=
  forestSubsampleAverage (τ n) (fun i : Fin n => Z i.val ω) -
    (∫ data, τ n data ∂Measure.pi (fun _ : Fin (s n) => Q)) -
    forestFirstOrderProjection Z ψ s n ω

/-- A mean-square remainder and a deterministic normalized bias that both vanish
transfer the Hájek projection's limit to the exact subsample average. -/
theorem forest_subsampleAverage_gaussian_of_projection (Q : Measure Ω) [IsProbabilityMeasure Q]
    (μ : Measure Ξ) [IsProbabilityMeasure μ] (Z : ℕ → Ξ → Ω)
    (hZ : ∀ i, Measurable (Z i)) (s : ℕ → ℕ)
    (τ : ∀ n, (Fin (s n) → Ω) → ℝ) (ψ : ℕ → Ω → ℝ) (target : ℝ)
    (hτ : ∀ n, Measurable (τ n))
    (hCLT : TendstoInDistribution
      (fun n ω => forestFirstOrderProjection Z ψ s n ω /
        Real.sqrt (forestFirstOrderVariance Q ψ s n)) atTop
      (id : ℝ → ℝ) (fun _ => μ) (gaussianReal 0 1))
    (hRInt : ∀ᶠ n in atTop,
      Integrable (fun ω => (forestProjectionRemainder Q Z s τ ψ n ω) ^ 2) μ)
    (hRRate : Tendsto (fun n =>
      (∫ ω, (forestProjectionRemainder Q Z s τ ψ n ω) ^ 2 ∂μ) /
        forestFirstOrderVariance Q ψ s n) atTop (𝓝 0))
    (hBias : Tendsto (fun n =>
      ((∫ data, τ n data ∂Measure.pi (fun _ : Fin (s n) => Q)) - target) /
        Real.sqrt (forestFirstOrderVariance Q ψ s n)) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun n ω => (forestSubsampleAverage (τ n) (fun i : Fin n => Z i.val ω) - target) /
        Real.sqrt (forestFirstOrderVariance Q ψ s n))
      atTop (id : ℝ → ℝ) (fun _ => μ) (gaussianReal 0 1) := by
  let V := forestFirstOrderVariance Q ψ s
  let R := forestProjectionRemainder Q Z s τ ψ
  let H (n : ℕ) (ω : Ξ) := forestFirstOrderProjection Z ψ s n ω / Real.sqrt (V n)
  let F (n : ℕ) (ω : Ξ) :=
    (forestSubsampleAverage (τ n) (fun i : Fin n => Z i.val ω) - target) / Real.sqrt (V n)
  let b (n : ℕ) := ((∫ data, τ n data ∂Measure.pi (fun _ : Fin (s n) => Q)) - target) /
    Real.sqrt (V n)
  have hV (n : ℕ) : 0 ≤ V n := by
    refine mul_nonneg (by positivity) ?_
    exact integral_nonneg fun z => sq_nonneg (ψ n z)
  have hR (n : ℕ) :
      (∫ ω, (R n ω / Real.sqrt (V n)) ^ 2 ∂μ) =
        (∫ ω, R n ω ^ 2 ∂μ) / V n := by
    simp only [div_pow, Real.sq_sqrt (hV n)]
    rw [div_eq_mul_inv, ← integral_mul_const]
    simp only [div_eq_mul_inv]
  change TendstoInDistribution F atTop id (fun _ => μ) (gaussianReal 0 1)
  refine tendstoInDistribution_of_tendstoInMeasure_sub F id hCLT ?_ ?_
  · rw [tendstoInMeasure_iff_measureReal_norm]
    intro ε hε
    have hRZero : Tendsto
        (fun n => (∫ ω, (R n ω / Real.sqrt (V n)) ^ 2 ∂μ) / (ε / 2) ^ 2) atTop
        (𝓝 0) := by
      simp_rw [hR]
      simpa using hRRate.div_const ((ε / 2) ^ 2)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hRZero
    · exact Eventually.of_forall fun _ => measureReal_nonneg
    · have hBiasSmall : ∀ᶠ n in atTop, |b n| < ε / 2 := by
        simpa only [Real.dist_eq, sub_zero] using
          (Metric.tendsto_nhds.1 hBias (ε / 2) (by positivity))
      filter_upwards [hRInt, hBiasSmall] with n hInt hb
      have hInt' : Integrable (fun ω => (R n ω / Real.sqrt (V n)) ^ 2) μ := by
        simp_rw [div_pow, div_eq_mul_inv]
        exact hInt.mul_const _
      have hbound := mul_meas_ge_le_integral_of_nonneg
        (Eventually.of_forall fun ω => sq_nonneg (R n ω / Real.sqrt (V n))) hInt'
        ((ε / 2) ^ 2)
      have hsets : {ω | ε ≤ ‖(F - H) n ω - (0 : Ξ → ℝ) ω‖} ⊆
          {ω | (ε / 2) ^ 2 ≤ (R n ω / Real.sqrt (V n)) ^ 2} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq, Pi.sub_apply, Pi.zero_apply, sub_zero, Real.norm_eq_abs] at hω ⊢
        have hU : F n ω - H n ω = R n ω / Real.sqrt (V n) + b n := by
          dsimp [F, H, R, b, forestProjectionRemainder]
          ring
        rw [hU] at hω
        have htri := abs_add_le (R n ω / Real.sqrt (V n)) (b n)
        have hlarge : ε / 2 ≤ |R n ω / Real.sqrt (V n)| := by linarith
        rw [← sq_abs (R n ω / Real.sqrt (V n))]
        exact pow_le_pow_left₀ (by positivity) hlarge 2
      exact le_trans (measureReal_mono hsets (measure_ne_top _ _))
        ((le_div_iff₀ (by positivity)).2 (by simpa only [mul_comm] using hbound))
  · intro n
    apply Measurable.aemeasurable
    apply Measurable.div_const
    apply Measurable.sub_const
    unfold forestSubsampleAverage
    apply measurable_const.mul
    exact Finset.measurable_sum _ fun e _ => (hτ n).comp
      (Measurable.of_eval (fun i => hZ (e i).val))

/-- A Lyapunov bound for the standardized population row implies the tail bound in the
row-wise iid Lindeberg theorem. -/
theorem forest_lindeberg_of_lyapunov
    (Q : Measure Ω) (g : ℕ → Ω → ℝ) (hg : ∀ n, Measurable (g n))
    (δ : ℝ) (hδ : 0 < δ)
    (hMoment : ∀ᶠ n in atTop, Integrable (fun z => |g n z| ^ (2 + δ)) Q)
    (hRate : Tendsto (fun n =>
      (∫ z, |g n z| ^ (2 + δ) ∂Q) / (n : ℝ) ^ (δ / 2)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => ∫⁻ z in {z | ε * Real.sqrt n < |g n z|},
        ENNReal.ofReal ((g n z) ^ 2) ∂Q) atTop (𝓝 0) := by
  intro ε hε
  have hlimit : Tendsto (fun n => ENNReal.ofReal
      (((∫ z, |g n z| ^ (2 + δ) ∂Q) / (n : ℝ) ^ (δ / 2)) / ε ^ δ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (hRate.div_const (ε ^ δ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlimit
  · exact Eventually.of_forall fun _ => bot_le
  · filter_upwards [hMoment, eventually_gt_atTop (0 : ℕ)] with n hn hnp
    let cutoff : ℝ := ε * Real.sqrt n
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast hnp
    have hcutoff : 0 < cutoff := mul_pos hε (Real.sqrt_pos.2 hnpos)
    let S : Set Ω := {z | cutoff < |g n z|}
    have hS : MeasurableSet S := measurableSet_lt measurable_const (hg n).abs
    let L (z : Ω) := |g n z| ^ (2 + δ) / cutoff ^ δ
    have hL_nonneg (z : Ω) : 0 ≤ L z := by
      exact div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hcutoff.le _)
    have hL_int : Integrable L Q := by
      simpa only [L, div_eq_mul_inv] using hn.mul_const ((cutoff ^ δ)⁻¹)
    have hbound : ∀ z ∈ S, (g n z) ^ 2 ≤ L z := by
      intro z hz
      have hz' : cutoff < |g n z| := hz
      have hzpos := hcutoff.trans hz'
      dsimp only [L]
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hcutoff _), Real.rpow_add hzpos,
        Real.rpow_two, sq_abs]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hcutoff.le hz'.le hδ.le) (sq_nonneg _)
    calc
      (∫⁻ z in S, ENNReal.ofReal ((g n z) ^ 2) ∂Q)
          ≤ ∫⁻ z in S, ENNReal.ofReal (L z) ∂Q := by
            apply lintegral_mono_ae
            rw [ae_restrict_iff' hS]
            exact Eventually.of_forall fun z hz => ENNReal.ofReal_le_ofReal (hbound z hz)
      _ ≤ ∫⁻ z, ENNReal.ofReal (L z) ∂Q :=
        lintegral_mono' Measure.restrict_le_self le_rfl
      _ = ENNReal.ofReal
          (((∫ z, |g n z| ^ (2 + δ) ∂Q) / (n : ℝ) ^ (δ / 2)) / ε ^ δ) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hL_int (Eventually.of_forall hL_nonneg)]
        congr 1
        have hsqrt : (Real.sqrt (n : ℝ)) ^ δ = (n : ℝ) ^ (δ / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hnpos.le]
          congr 1
          ring
        simp only [L, integral_div, cutoff, Real.mul_rpow hε.le (Real.sqrt_nonneg _), hsqrt]
        rw [mul_comm, ← div_div]

/-- Raw population score moments imply the standardized Lyapunov bound with the
sample-size factor required by the triangular-array CLT. -/
theorem forest_standardized_lyapunov_of_score_moment
    (Q : Measure Ω) (ψ : ℕ → Ω → ℝ) (δ : ℝ)
    (hVar : ∀ᶠ n in atTop, 0 < forestScoreSecondMoment Q (ψ n))
    (hMoment : ∀ᶠ n in atTop, Integrable (fun z => |ψ n z| ^ (2 + δ)) Q)
    (hRate : Tendsto (fun n =>
      (∫ z, |ψ n z| ^ (2 + δ) ∂Q) /
        ((forestScoreSecondMoment Q (ψ n)) ^ ((2 + δ) / 2) * (n : ℝ) ^ (δ / 2)))
        atTop (𝓝 0)) :
    let g (n : ℕ) (z : Ω) := (Real.sqrt (forestScoreSecondMoment Q (ψ n)))⁻¹ * ψ n z
    (∀ᶠ n in atTop, Integrable (fun z => |g n z| ^ (2 + δ)) Q) ∧
    Tendsto (fun n => (∫ z, |g n z| ^ (2 + δ) ∂Q) / (n : ℝ) ^ (δ / 2)) atTop (𝓝 0) := by
  dsimp only
  have hscale (n : ℕ) (hv : 0 < forestScoreSecondMoment Q (ψ n)) (z : Ω) :
      |(Real.sqrt (forestScoreSecondMoment Q (ψ n)))⁻¹ * ψ n z| ^ (2 + δ) =
        ((forestScoreSecondMoment Q (ψ n)) ^ ((2 + δ) / 2))⁻¹ * |ψ n z| ^ (2 + δ) := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)),
      Real.mul_rpow (inv_nonneg.2 (Real.sqrt_nonneg _)) (abs_nonneg _),
      Real.inv_rpow (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hv.le]
    congr 3
    ring
  constructor
  · filter_upwards [hVar, hMoment] with n hv hm
    simpa only [hscale n hv] using hm.const_mul
      (((forestScoreSecondMoment Q (ψ n)) ^ ((2 + δ) / 2))⁻¹)
  · apply hRate.congr'
    filter_upwards [hVar] with n hv
    simp_rw [hscale n hv]
    rw [integral_const_mul, ← div_eq_inv_mul, div_div]
/-- The standardized score satisfies Lindeberg when its bounded part is smaller than
the Lindeberg cutoff and its residual part is negligible in mean square. -/
theorem forest_lindeberg_of_truncated_scores
    (Q : Measure Ω) (ψ bounded residual : ℕ → Ω → ℝ) (hψ : ∀ n, Measurable (ψ n))
    (hSplit : ∀ n z, ψ n z = bounded n z + residual n z)
    (hSmall : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z,
      |(Real.sqrt (forestScoreSecondMoment Q (ψ n)))⁻¹ * bounded n z| ≤ ε * Real.sqrt n / 2)
    (hResidual₂ : ∀ᶠ n in atTop, Integrable (fun z => (residual n z)^2) Q)
    (hRate : Tendsto (fun n =>
      (∫ z, (residual n z)^2 ∂Q) / forestScoreSecondMoment Q (ψ n)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => ∫⁻ z in
      {z | ε * Real.sqrt n < |(Real.sqrt (forestScoreSecondMoment Q (ψ n)))⁻¹ * ψ n z|},
      ENNReal.ofReal (((Real.sqrt (forestScoreSecondMoment Q (ψ n)))⁻¹ * ψ n z)^2) ∂Q)
        atTop (𝓝 0) := by
  intro ε hε
  have hRate' : Tendsto (fun n => ENNReal.ofReal
      (4 * ((∫ z, (residual n z)^2 ∂Q) / forestScoreSecondMoment Q (ψ n)))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (hRate.const_mul 4)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hRate'
  · exact Eventually.of_forall fun _ => bot_le
  · filter_upwards [hResidual₂, hSmall ε hε] with n hInt hm
    let v := forestScoreSecondMoment Q (ψ n)
    let a : ℝ := (Real.sqrt v)⁻¹
    let S : Set Ω := {z | ε * Real.sqrt n < |a * ψ n z|}
    have hS : MeasurableSet S := measurableSet_lt measurable_const (measurable_const.mul (hψ n)).abs
    have hv : 0 ≤ v := integral_nonneg fun _ => sq_nonneg _
    have hL2 : Integrable (fun z => 4 * (a * residual n z)^2) Q := by
      simp only [mul_pow, ← mul_assoc]
      exact hInt.const_mul _
    have hbound : ∀ z ∈ S, (a * ψ n z)^2 ≤ 4 * (a * residual n z)^2 := by
      intro z hz
      change ε * Real.sqrt (n : ℝ) < |a * ψ n z| at hz
      have htri := abs_add_le (a * bounded n z) (a * residual n z)
      have hkey : |a * ψ n z| ≤ 2 * |a * residual n z| := by
        rw [hSplit n z, mul_add] at hz ⊢
        have hLow := hm z
        change |a * bounded n z| ≤ ε * Real.sqrt (n : ℝ) / 2 at hLow
        linarith
      have hp := pow_le_pow_left₀ (abs_nonneg _) hkey 2
      simpa only [sq_abs, mul_pow, show (2 : ℝ)^2 = 4 by norm_num] using hp
    calc
      (∫⁻ z in S, ENNReal.ofReal ((a * ψ n z)^2) ∂Q)
          ≤ ∫⁻ z in S, ENNReal.ofReal (4 * (a * residual n z)^2) ∂Q := by
        apply lintegral_mono_ae
        rw [ae_restrict_iff' hS]
        exact Eventually.of_forall fun z hz => ENNReal.ofReal_le_ofReal (hbound z hz)
      _ ≤ ∫⁻ z, ENNReal.ofReal (4 * (a * residual n z)^2) ∂Q :=
        lintegral_mono' Measure.restrict_le_self le_rfl
      _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hL2 (Eventually.of_forall fun z => by positivity)]
        congr 1
        simp only [mul_pow, integral_const_mul, a, inv_pow, Real.sq_sqrt hv, div_eq_mul_inv]
        ring


end Hansen_METRICS.Ch29
