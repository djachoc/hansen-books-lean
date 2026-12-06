import Hansen_METRICS.Ch21.SharpRDDesignLimits
import Hansen_METRICS.Ch21.SharpRDResidual
import Hansen_METRICS.Ch19.NormalLimits

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter Matrix MeasureTheory ProbabilityTheory AsymptoticStatistics
open scoped Topology ENNReal

namespace Hansen_METRICS.Ch21

private theorem rd_zero_in_prob_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : ℕ → Ω → ℝ} :
    TendstoInProbZero (fun _ => P) U ↔ TendstoInMeasure P U atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm, TendstoInProbZero]
  simp only [sub_zero]

set_option maxHeartbeats 700000 in
private theorem rd_in_measure_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U V : ℕ → Ω → ℝ} {u v : ℝ} (hu : TendstoInMeasure P U atTop (fun _ => u))
    (hv : TendstoInMeasure P V atTop (fun _ => v)) :
    TendstoInMeasure P (fun n ω => U n ω - V n ω) atTop (fun _ => u - v) := by
  have hp := Ch19.tendstoInMeasure_pair (E := ℝ) (F := ℝ) hu hv
  have hc : ContinuousAt (fun z : ℝ × ℝ => z.1 - z.2) (u, v) :=
    continuousAt_fst.sub continuousAt_snd
  have h := Ch19.tendstoInMeasure_continuousAt (E := ℝ × ℝ) (F := ℝ) hp hc
  change TendstoInMeasure P (fun n ω => U n ω - V n ω) atTop (fun _ => u - v) at h
  exact h

set_option maxHeartbeats 700000 in
private theorem rd_in_measure_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U V : ℕ → Ω → ℝ} {u v : ℝ} (hu : TendstoInMeasure P U atTop (fun _ => u))
    (hv : TendstoInMeasure P V atTop (fun _ => v)) :
    TendstoInMeasure P (fun n ω => U n ω + V n ω) atTop (fun _ => u + v) := by
  have hp := Ch19.tendstoInMeasure_pair (E := ℝ) (F := ℝ) hu hv
  have hc : ContinuousAt (fun z : ℝ × ℝ => z.1 + z.2) (u, v) :=
    continuousAt_fst.add continuousAt_snd
  have h := Ch19.tendstoInMeasure_continuousAt (E := ℝ × ℝ) (F := ℝ) hp hc
  change TendstoInMeasure P (fun n ω => U n ω + V n ω) atTop (fun _ => u + v) at h
  exact h

private theorem rd_tight_of_distribution {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : ℕ → Ω → ℝ} {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (hU : TendstoInDistribution U atTop (id : ℝ → ℝ) (fun _ => P) Q)
    (hUm : ∀ n, Measurable (U n)) : IsBoundedInProb (fun _ => P) U := by
  apply isBoundedInProb_of_weakConverges hUm (ν := Q)
  intro g
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hU.tendsto) g
  change Tendsto (fun n => ∫ ω, g ω ∂P.map (U n)) atTop (𝓝 (∫ ω, g ω ∂Q.map id)) at h
  rwa [Measure.map_id] at h

private theorem rd_scaled_bias_negligible {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : ℕ → Ω → ℝ} {h : ℕ → ℝ}
    (hh : ∀ n, 0 < h n) (hR : ∃ D : ℝ, ∀ᶠ n : ℕ in atTop, (n : ℝ) * h n ^ 5 ≤ D)
    (hB : TendstoInMeasure P (fun n ω => U n ω / h n ^ 2) atTop (fun _ => 0)) :
    TendstoInMeasure P (fun (n : ℕ) ω => Real.sqrt ((n : ℝ) * h n) * U n ω) atTop (fun _ => 0) := by
  obtain ⟨D, hD⟩ := hR
  let a := fun (n : ℕ) => Real.sqrt ((n : ℝ) * h n) * h n ^ 2
  let cap := Real.sqrt (max D 0)
  let b := fun n => min (a n) cap
  have ha (n : ℕ) : 0 ≤ a n := mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  have heq : ∀ᶠ n in atTop, b n = a n := by
    filter_upwards [hD] with n hn
    apply min_eq_left
    have hsq : a n ^ 2 = (n : ℝ) * h n ^ 5 := by
      dsimp [a]
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (hh n).le)]
      ring
    rw [← Real.sqrt_sq (ha n), hsq]
    exact Real.sqrt_le_sqrt (hn.trans (le_max_left _ _))
  have hb : IsBoundedInProb (fun _ => P) (fun n (_ : Ω) => b n) := by
    intro ε hε
    refine ⟨cap, fun n => ?_⟩
    have hnorm : ‖b n‖ ≤ cap := by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (ha n) (Real.sqrt_nonneg _))]
      exact min_le_right _ _
    have hset : {ω : Ω | cap < ‖b n‖} = ∅ := by
      ext ω
      exact iff_false_intro (not_lt_of_ge hnorm)
    simpa only [hset, measureReal_empty] using hε.le
  have ht := rd_zero_in_prob_iff.mp (tendstoInProbZero_of_isBoundedInProb_mul hb (rd_zero_in_prob_iff.mpr hB))
  refine ht.congr' ?_ EventuallyEq.rfl
  filter_upwards [heq] with n hn
  refine Eventually.of_forall fun ω => ?_
  change b n * (U n ω / h n ^ 2) = _
  rw [hn]
  dsimp [a]
  field_simp [(hh n).ne']

private theorem rd_residual_fit {n : ℕ} (a : ℝ) (ha : a ≠ 0) (K : ℝ → ℝ) (c h : ℝ)
    (X e : Fin n → ℝ) (scale : ℝ) :
    let S := fun j => a⁻¹ * Ch19.sampleDesignMoment K c h X j
    let D := rdMomentDet (S 0) (S 1) (S 2)
    let T := fun j => scale * (a⁻¹ * ∑ i, K (Ch19.kernelOffset c h (X i)) *
      Ch19.kernelOffset c h (X i) ^ j * e i)
    scale * (∑ i, Ch19.llWeight K c h X i * e i) = T 0 * (S 2 / D) + T 1 * (-S 1 / D) := by
  intro S D T
  change scale * Ch19.llFit K c h X e = _
  rw [Ch19.ll_normalized_identity a ha K c h X e]
  dsimp only [D, S, T, rdMomentDet]
  simp only [pow_zero, pow_one, mul_one]
  ring

private theorem rd_affine_profile_square {K : ℝ → ℝ} (f : ℝ)
    (right : Bool) :
    let ν := rdHalfMoment K 1
    let a₀ := ν 2 / (f * rdHalfDet K)
    let a₁ := -(rdSign right * ν 1) / (f * rdHalfDet K)
    (∫ u, (rdSign right * (signedKernel K right u * a₀ + signedKernel K right u * u * a₁))^2) =
      varianceConstant K / f ^ 2 := by
  intro ν a₀ a₁
  let F := fun u => (equivalentKernel K u / f) ^ 2
  have hForm (u : ℝ) :
      (signedKernel K right u * a₀ + signedKernel K right u * u * a₁) =
        (if (if right then 0 ≤ u else u < 0) then equivalentKernel K (rdReflected right u) / f else 0) := by
    cases right
    · by_cases hu : u < 0
      · have hneg := neg_pos.mpr hu
        simp only [signedKernel, rdKernel, rdReflected, Bool.false_eq_true, ↓reduceIte,
          ite_eq_left hneg, ite_eq_left hu, rd_equivalent_kernel, a₀, a₁, ν, rdSign]
        simp only [div_eq_mul_inv, _root_.mul_inv_rev]
        ring
      · have hneg : ¬0 < -u := not_lt_of_ge (neg_nonpos.mpr (le_of_not_gt hu))
        simp [signedKernel, rdKernel, rdReflected, hu, hneg]
    · by_cases hu : 0 ≤ u
      · simp only [signedKernel, rdKernel, rdReflected, ↓reduceIte, ite_eq_left hu,
          rd_equivalent_kernel, a₀, a₁, ν, rdSign]
        simp only [div_eq_mul_inv, _root_.mul_inv_rev]
        ring
      · simp [signedKernel, rdKernel, rdReflected, hu]
  have hF : ∫ u in Ioi (0 : ℝ), F u = varianceConstant K / f ^ 2 := by
    simp only [F, varianceConstant, div_pow, integral_div]
  cases right
  · have heq : (fun u : ℝ => (rdSign false *
        (signedKernel K false u * a₀ + signedKernel K false u * u * a₁))^2) =
        (Iio (0 : ℝ)).indicator (fun u => F (-u)) := by
      funext u
      rw [hForm]
      by_cases hu : u < 0 <;> simp [rdSign, rdReflected, hu, F]
    rw [heq, integral_indicator measurableSet_Iio, ← integral_Iic_eq_integral_Iio,
      integral_comp_neg_Iic, neg_zero, hF]
  · have heq : (fun u : ℝ => (rdSign true *
        (signedKernel K true u * a₀ + signedKernel K true u * u * a₁))^2) =
        (Ici (0 : ℝ)).indicator F := by
      funext u
      rw [hForm]
      by_cases hu : 0 ≤ u <;> simp [rdSign, rdReflected, hu, F]
    rw [heq, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi, hF]

set_option maxHeartbeats 4000000 in
/-- ECON Result (21.5 asymptotic bias and variance of sharp RDD estimator).
The two one-sided local linear fits have nonsingular normalized design with
probability tending to one, the leading conditional bias and variance stated
in the book, and the corresponding centered Gaussian limit. -/
theorem result_21_5_asymptotic_bias_variance_sharp {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y : ℕ → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω => (X i ω, Y i ω)) μ)
    (hident : ∀ i, IdentDistrib (fun ω => (X i ω, Y i ω)) (fun ω => (X 0 ω, Y 0 ω)) μ μ)
    (c δ : ℝ) (hδ : 0 < δ)
    (m f variance : Bool → ℝ → ℝ)
    (hmm : ∀ right, Measurable (m right)) (hfm : ∀ right, Measurable (f right))
    (hvarianceM : ∀ right, Measurable (variance right))
    (hm : ∀ right, ContDiffOn ℝ 2 (m right) (rdClosedSide right c δ))
    (hf : ∀ right, ContinuousOn (f right) (rdClosedSide right c δ))
    (hf₀ : ∀ right, 0 < f right c)
    (hvariance : ∀ right, ContinuousOn (variance right) (rdClosedSide right c δ))
    (hdensity : ∀ right, (μ.map (X 0)).restrict (rdSide right c δ) =
      (volume.withDensity (fun x => ENNReal.ofReal (f right x))).restrict (rdSide right c δ))
    (hYint : Integrable (Y 0) μ)
    (hMean : μ[Y 0 | MeasurableSpace.comap (X 0) inferInstance] =ᵐ[μ]
      fun ω => rdBySide m c (X 0 ω))
    (r C : ℝ) (hr : 2 < r)
    (hLocalMoment : let e := fun ω => Y 0 ω - rdBySide m c (X 0 ω)
      Integrable ((X 0 ⁻¹' Icc (c - δ) (c + δ)).indicator (fun ω => |e ω| ^ r)) μ)
    (hMomentBound : let e := fun ω => Y 0 ω - rdBySide m c (X 0 ω)
      let moment := (X 0 ⁻¹' Icc (c - δ) (c + δ)).indicator (fun ω => |e ω| ^ r)
      ∀ᵐ ω ∂μ, X 0 ω ∈ Icc (c - δ) (c + δ) →
        μ[moment | MeasurableSpace.comap (X 0) inferInstance] ω ≤ C)
    (hVar : let e := fun ω => Y 0 ω - rdBySide m c (X 0 ω)
      let sq := (X 0 ⁻¹' Icc (c - δ) (c + δ)).indicator (fun ω => e ω ^ 2)
      ∀ᵐ ω ∂μ, X 0 ω ∈ Icc (c - δ) (c + δ) →
        μ[sq | MeasurableSpace.comap (X 0) inferInstance] ω = rdBySide variance c (X 0 ω))
    (K : ℝ → ℝ) (hKm : Measurable K) (hKn : ∀ u, 0 ≤ K u)
    (a B : ℝ) (ha : 0 < a) (hKb : ∀ u, K u ≤ B) (hKs : ∀ u, a < |u| → K u = 0)
    (hKsym : ∀ u, K (-u) = K u) (hKint : (∫ u, K u) = 1)
    (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh₀ : Tendsto h atTop (𝓝 0))
    (hnh : Tendsto (fun (n : ℕ) => (n : ℝ) * h n) atTop atTop)
    (hnh5 : ∃ D : ℝ, ∀ᶠ n : ℕ in atTop, (n : ℝ) * h n ^ 5 ≤ D) :
    let θ := m true c - m false c
    let bias := fun n => (h n ^ 2 / 2) * curvatureConstant K *
      (iteratedDerivWithin 2 (m true) (rdClosedSide true c δ) c -
        iteratedDerivWithin 2 (m false) (rdClosedSide false c δ) c)
    let vc := varianceConstant K * (variance true c / f true c + variance false c / f false c)
    let estimator := fun (n : ℕ) (ω : Ω) => ∑ i : Fin n,
      localWeight (fun j => X j ω) K c (h n) n i * Y i ω
    let designMean := fun (n : ℕ) (ω : Ω) => ∑ i : Fin n,
      localWeight (fun j => X j ω) K c (h n) n i * rdBySide m c (X i ω)
    let designVariance := fun (n : ℕ) (ω : Ω) => ∑ i : Fin n,
      (localWeight (fun j => X j ω) K c (h n) n i) ^ 2 * rdBySide variance c (X i ω)
    Tendsto (fun n => μ.real {ω |
      0 < (localGram (fun i => X i ω) K c (h n) n true).det ∧
      0 < (localGram (fun i => X i ω) K c (h n) n false).det}) atTop (𝓝 1) ∧
    TendstoInMeasure μ (fun n ω => (designMean n ω - θ - bias n) / h n ^ 2)
      atTop (fun _ => 0) ∧
    TendstoInMeasure μ (fun (n : ℕ) ω => (n : ℝ) * h n * designVariance n ω)
      atTop (fun _ => vc) ∧
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt ((n : ℝ) * h n) * (estimator n ω - θ - bias n))
      atTop (id : ℝ → ℝ) (fun _ => μ) (gaussianReal 0 vc.toNNReal) := by
  intro θ bias vc estimator designMean designVariance
  let Z := fun i ω => (X i ω, Y i ω)
  have hZ (i : ℕ) : Measurable (Z i) := (hX i).prodMk (hY i)
  have hIndX : iIndepFun X μ := hindep.comp (fun _ => Prod.fst) (fun _ => measurable_fst)
  have hIDX (i : ℕ) : IdentDistrib (X i) (X 0) μ μ := (hident i).comp measurable_fst
  have hB : 0 ≤ B := (hKn 0).trans (hKb 0)
  have hBn (u : ℝ) : ‖K u‖ ≤ B := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hKn u)] using hKb u
  have hD₀ : 0 < rdHalfDet K := rd_half_det_pos hKm hKn ha.le hBn hKs hKsym hKint
  have hSignedM (side : Bool) : Measurable (signedKernel K side) :=
    (rd_signed_kernel_bounds hKm hBn hKs side).1
  have hMoment (side : Bool) {g : ℝ → ℝ} (hgm : Measurable g)
      (hgc : ContinuousWithinAt g (rdClosedSide side c δ) c)
      {q : ℕ} (hq : 0 < q) (j : ℕ) :
      TendstoInMeasure μ (rdSampleMoment X K side c h q j g) atTop
        (fun _ => rdMomentLimit K side q j (f side c) (g c)) :=
    rd_sample_moment_limit hX hIndX hIDX hδ side (hfm side) hgm
      (hf side c (rd_mem_closedSide side hδ.le)) (hf₀ side) hgc (hdensity side)
      ha.le hKm hBn hKs hq j hh hh₀ hnh
  let S := fun side j => rdSampleMoment X K side c h 1 j (fun _ => 1)
  let s := fun side j => rdMomentLimit K side 1 j (f side c) 1
  have hS (side : Bool) (j : ℕ) :
      TendstoInMeasure μ (S side j) atTop (fun _ => s side j) :=
    hMoment side measurable_const continuousWithinAt_const (by decide : 0 < 1) j
  let W := fun side n ω => (S side 0 n ω, S side 1 n ω, S side 2 n ω)
  let w := fun side => (s side 0, s side 1, s side 2)
  have hW (side : Bool) : TendstoInMeasure μ (W side) atTop (fun _ => w side) :=
    Ch19.tendstoInMeasure_pair (E := ℝ) (F := ℝ × ℝ) (hS side 0)
      (Ch19.tendstoInMeasure_pair (E := ℝ) (F := ℝ) (hS side 1) (hS side 2))
  let det := fun z : ℝ × ℝ × ℝ => rdMomentDet z.1 z.2.1 z.2.2
  have hdet : Continuous det := by dsimp only [det, rdMomentDet]; fun_prop
  have hdetLim (side : Bool) : det (w side) = f side c ^ 2 * rdHalfDet K :=
    rd_moment_det_limit K side (f side c)
  have hdetPos (side : Bool) : 0 < det (w side) := by
    rw [hdetLim]
    exact mul_pos (sq_pos_of_pos (hf₀ side)) hD₀
  have hDmeas (side : Bool) (n : ℕ) : Measurable (fun ω => det (W side n ω)) := by
    apply hdet.measurable.comp
    have hM (j : ℕ) := rd_measurable_sampleMoment hX side (c := c) (h := h) (hSignedM side) 1 j
      (measurable_const (a := (1 : ℝ))) n
    exact (hM 0).prodMk ((hM 1).prodMk (hM 2))
  have hGram := rd_tendsto_gram_pos hDmeas hdetPos
    (fun side => Ch19.tendstoInMeasure_continuousAt (E := ℝ × ℝ × ℝ) (F := ℝ)
      (hW side) hdet.continuousAt)
  have hGram' : Tendsto (fun n => μ.real {ω |
      0 < (localGram (fun i => X i ω) K c (h n) n true).det ∧
      0 < (localGram (fun i => X i ω) K c (h n) n false).det}) atTop (𝓝 1) := by
    simpa only [rd_localGram_moment_det X K, S, det, W] using hGram
  let d := fun side => iteratedDerivWithin 2 (m side) (rdClosedSide side c δ) c
  let sideBias := fun side n => h n ^ 2 * curvatureConstant K * (d side / 2)
  let mean := fun side n ω =>
    Ch19.designWeightedMean (Ch19.llWeight (signedKernel K side) c (h n)
      (fun i : Fin n => X i ω)) (fun i => X i ω) (m side)
  have hSideBias (side : Bool) :
      TendstoInMeasure μ (fun n ω => (mean side n ω - m side c - sideBias side n) / h n ^ 2)
        atTop (fun _ => 0) := by
    obtain ⟨q, hqm, hqc, hq, hrep⟩ := Ch19.secondOrderExtension (hmm side)
      (rd_convex_closedSide side c δ) (rd_mem_closedSide side hδ.le) (hm side)
    have hLim := rd_bias_from_moments side hh hrep (hS side)
      (hMoment side hqm hqc (by decide : 0 < 1)) (hf₀ side) hD₀
      (rd_curvature_formula hKm ha.le hBn hKs)
    simpa only [mean, sideBias, hq, d] using hLim
  have hWeightedMean (n : ℕ) (ω : Ω) : designMean n ω = mean true n ω - mean false n ω := by
    dsimp only [designMean, mean, Ch19.designWeightedMean, localWeight]
    simp only [sub_mul, Finset.sum_sub_distrib]
    have hw (side : Bool) (i : Fin n) :
        sideWeight (fun j => X j ω) K c (h n) n side i * rdBySide m c (X i ω) =
        Ch19.llWeight (signedKernel K side) c (h n) (fun j : Fin n => X j ω) i * m side (X i ω) := by
      simpa only [pow_one] using rd_sideWeight_bySide (fun j => X j ω) K c (hh n)
        n side i m 1 (by decide : 0 < 1)
    simp_rw [hw]
  have hBias : TendstoInMeasure μ (fun n ω => (designMean n ω - θ - bias n) / h n ^ 2)
      atTop (fun _ => 0) := by
    have hLim := rd_in_measure_sub (hSideBias true) (hSideBias false)
    simp only [sub_self] at hLim
    refine hLim.congr_left (fun n => Eventually.of_forall fun ω => ?_)
    change _ = (designMean n ω - θ - bias n) / h n ^ 2
    rw [hWeightedMean]
    dsimp only [θ, bias, sideBias, d]
    ring
  let V := fun side n ω =>
    Ch19.designWeightedVariance (Ch19.llWeight (signedKernel K side) c (h n)
      (fun i : Fin n => X i ω)) (fun i => X i ω) (variance side)
  have hSideVar (side : Bool) :
      TendstoInMeasure μ (fun (n : ℕ) ω => ((n : ℝ) * h n) * V side n ω) atTop
        (fun _ => varianceConstant K * (variance side c / f side c)) :=
    rd_variance_from_moments side hh (hS side)
      (hMoment side (hvarianceM side) (hvariance side c (rd_mem_closedSide side hδ.le))
        (by decide : 0 < 2)) (hf₀ side) hD₀ (rd_variance_formula hKm ha.le hBn hKs)
  have hWeightedVar (n : ℕ) (ω : Ω) : designVariance n ω = V true n ω + V false n ω := by
    dsimp only [designVariance, V, Ch19.designWeightedVariance]
    rw [localVariance_sum_sides (fun j => X j ω) K c (hh n)]
    simp only [rd_sideWeight_bySide _ K c (hh n) n _ _ variance 2 (by decide : 0 < 2)]
  have hVarLim : TendstoInMeasure μ (fun (n : ℕ) ω => (n : ℝ) * h n * designVariance n ω)
      atTop (fun _ => vc) := by
    have hLim := rd_in_measure_add (hSideVar true) (hSideVar false)
    have hvc : varianceConstant K * (variance true c / f true c) +
        varianceConstant K * (variance false c / f false c) = vc := by dsimp [vc]; ring
    rw [hvc] at hLim
    refine hLim.congr_left (fun n => Eventually.of_forall fun ω => ?_)
    change _ = (n : ℝ) * h n * designVariance n ω
    rw [hWeightedVar, mul_add]
  refine ⟨hGram', hBias, hVarLim, ?_⟩
  let e := fun z : ℝ × ℝ => z.2 - rdBySide m c z.1
  let scale := fun (n : ℕ) => Real.sqrt ((n : ℝ) * h n)
  let T := fun side j n ω => scale n * Ch19.normalizedKernelSum Z h
    (fun n z => signedKernel K side (Ch19.kernelOffset c (h n) z.1) *
      Ch19.kernelOffset c (h n) z.1 ^ j * e z) n ω
  have hmE := rd_measurable_bySide hmm c
  have hE : Measurable e := measurable_snd.sub (hmE.comp measurable_fst)
  have hTm (side : Bool) (j n : ℕ) : Measurable (T side j n) := by
    unfold T Ch19.normalizedKernelSum
    apply measurable_const.mul
    apply measurable_const.mul
    refine Finset.measurable_sum _ fun i _ => ?_
    have hu := ((hX i).sub_const c).div_const (h n)
    exact (((hSignedM side).comp hu).mul (hu.pow_const _)).mul (hE.comp (hZ i))
  have joint {G : Bool → ℝ → ℝ} (hGm : ∀ side, Measurable (G side))
      (hGz : ∀ side u, signedKernel K side u = 0 → G side u = 0)
      {B' : ℝ} (hB' : 0 < B') (hGb : ∀ side u, ‖G side u‖ ≤ B') :=
    rd_weighted_residual_clt hZ hindep hident hδ hmm hfm hf hf₀ hvarianceM hvariance hdensity
      hYint hMean hr hLocalMoment hMomentBound hVar ha.le hKs hGm hGz hB' hGb hh hh₀ hnh
  have hTight (side : Bool) (j : ℕ) : IsBoundedInProb (fun _ => μ) (T side j) := by
    obtain ⟨hm', _, hb⟩ := rd_weighted_moment_bounds (hSignedM side) ha.le
      (rd_signed_kernel_bounds hKm hBn hKs side).2.2
      (rd_signed_kernel_bounds hKm hBn hKs side).2.1 (by decide : 0 < 1) j
    simp only [pow_one] at hm' hb
    let G := fun r u => if r = side then signedKernel K side u * u ^ j else 0
    have hGm (r : Bool) : Measurable (G r) := by
      by_cases hr : r = side <;> simp [G, hr, hm']
    have hGz (r : Bool) (u : ℝ) (hz : signedKernel K r u = 0) : G r u = 0 := by
      by_cases heq : r = side
      · subst r
        simp [G, hz]
      · simp [G, heq]
    have hp : 0 < B * a ^ j + 1 := by positivity
    have hGb (r : Bool) (u : ℝ) : ‖G r u‖ ≤ B * a ^ j + 1 := by
      by_cases h : r = side
      · simp only [G, h, ↓reduceIte]
        exact (hb u).trans (le_add_of_nonneg_right zero_le_one)
      · simp only [G, h, ↓reduceIte, norm_zero]
        exact hp.le
    have hc := joint hGm hGz hp hGb
    refine rd_tight_of_distribution (U := T side j)
      (Q := gaussianReal 0 (((∫ u, G true u ^ 2) * (f true c * variance true c)) +
        (∫ u, G false u ^ 2) * (f false c * variance false c)).toNNReal) ?_ (hTm side j)
    cases side <;> simpa [T, scale, e, G] using hc
  let a₀ := fun side => rdHalfMoment K 1 2 / (f side c * rdHalfDet K)
  let a₁ := fun side => -(rdSign side * rdHalfMoment K 1 1) / (f side c * rdHalfDet K)
  let G := fun side (u : ℝ) => rdSign side *
    (signedKernel K side u * a₀ side + signedKernel K side u * u * a₁ side)
  have hGm (side : Bool) : Measurable (G side) :=
    measurable_const.mul (((hSignedM side).mul_const _).add
      (((hSignedM side).mul measurable_id).mul_const _))
  have hGz (side : Bool) (u : ℝ) (hz : signedKernel K side u = 0) : G side u = 0 := by
    simp [G, hz]
  let cap := fun side => B * ‖a₀ side‖ + B * a * ‖a₁ side‖
  have hcap₀ (side : Bool) : 0 ≤ cap side := by dsimp only [cap]; positivity
  have hcap (side : Bool) (u : ℝ) : ‖G side u‖ ≤ cap side := by
    have hsign : ‖rdSign side‖ = 1 := by cases side <;> simp [rdSign]
    obtain ⟨_, _, hb'⟩ := rd_weighted_moment_bounds (hSignedM side) ha.le
      (rd_signed_kernel_bounds hKm hBn hKs side).2.2
      (rd_signed_kernel_bounds hKm hBn hKs side).2.1 (by decide : 0 < 1) 1
    have hb₀ := (rd_signed_kernel_bounds hKm hBn hKs side).2.2 u
    have hb₁ : ‖signedKernel K side u * u‖ ≤ B * a := by
      simpa only [pow_one] using hb' u
    dsimp only [G]
    rw [norm_mul, hsign, one_mul]
    refine (norm_add_le _ _).trans ?_
    dsimp only [cap]
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right hb₀ (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hb₁ (norm_nonneg _))
  have hGp : 0 < cap true + cap false + 1 := by linarith [hcap₀ true, hcap₀ false]
  have hGbounds (side : Bool) (u : ℝ) : ‖G side u‖ ≤ cap true + cap false + 1 := by
    refine (hcap side u).trans ?_
    cases side <;> linarith [hcap₀ true, hcap₀ false]
  have hBase := joint hGm hGz hGp hGbounds
  have hIntG (side : Bool) : (∫ u, G side u ^ 2) = varianceConstant K / f side c ^ 2 :=
    rd_affine_profile_square (f side c) side
  rw [hIntG true, hIntG false] at hBase
  have hVc : varianceConstant K / f true c ^ 2 * (f true c * variance true c) +
      varianceConstant K / f false c ^ 2 * (f false c * variance false c) = vc := by
    dsimp [vc]
    field_simp [(hf₀ true).ne', (hf₀ false).ne']
  rw [hVc] at hBase
  let F₀ := fun n ω => T true 0 n ω * a₀ true + T true 1 n ω * a₁ true -
    (T false 0 n ω * a₀ false + T false 1 n ω * a₁ false)
  have hBase' : TendstoInDistribution F₀ atTop (id : ℝ → ℝ) (fun _ => μ)
      (gaussianReal 0 vc.toNNReal) := by
    refine hBase.congr (fun n => Eventually.of_forall fun ω => ?_) EventuallyEq.rfl
    let u := fun i : Fin n => Ch19.kernelOffset c (h n) (Z i ω).1
    let k := fun side i => signedKernel K side (u i)
    let ec := fun i : Fin n => e (Z i ω)
    let s₁ := fun side j => ∑ i : Fin n, k side i * u i ^ j * ec i
    have heq : (∑ i : Fin n, (G true (u i) + G false (u i)) * ec i) =
        s₁ true 0 * a₀ true + s₁ true 1 * a₁ true -
          (s₁ false 0 * a₀ false + s₁ false 1 * a₁ false) := by
      dsimp only [s₁]
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [G, rdSign, ↓reduceIte, pow_zero, mul_one, pow_one, one_mul,
        Bool.false_eq_true, neg_one_mul, k]
      ring
    change scale n * (((n : ℝ) * h n)⁻¹ * ∑ i : Fin n, (G true (u i) + G false (u i)) * ec i) = _
    rw [heq]
    change _ = (scale n * (((n : ℝ) * h n)⁻¹ * s₁ true 0)) * a₀ true +
      (scale n * (((n : ℝ) * h n)⁻¹ * s₁ true 1)) * a₁ true -
      ((scale n * (((n : ℝ) * h n)⁻¹ * s₁ false 0)) * a₀ false +
        (scale n * (((n : ℝ) * h n)⁻¹ * s₁ false 1)) * a₁ false)
    ring
  let L := fun z : ℝ × ℝ × ℝ => z.2.2 / det z
  let R := fun z : ℝ × ℝ × ℝ => -z.2.1 / det z
  have hL₀ (side : Bool) : L (w side) = a₀ side := by
    change s side 2 / det (w side) = _
    rw [hdetLim]
    have h₂ : s side 2 = rdHalfMoment K 1 2 * f side c := by
      cases side <;> norm_num [s, rdMomentLimit, rdSign]
    rw [h₂]
    dsimp only [a₀]
    field_simp [(hf₀ side).ne', hD₀.ne']
  have hR₀ (side : Bool) : R (w side) = a₁ side := by
    change -s side 1 / det (w side) = _
    rw [hdetLim]
    have h₁ : s side 1 = rdSign side * rdHalfMoment K 1 1 * f side c := by
      simp [s, rdMomentLimit]
    rw [h₁]
    dsimp only [a₁]
    field_simp [(hf₀ side).ne', hD₀.ne']
  have hL (side : Bool) : TendstoInMeasure μ (fun n ω => L (W side n ω) - a₀ side) atTop
      (fun _ => 0) := by
    have hcont : ContinuousAt (fun z => L z - a₀ side) (w side) :=
      ((by fun_prop : ContinuousAt (fun z : ℝ × ℝ × ℝ => z.2.2) (w side)).div
        hdet.continuousAt (hdetPos side).ne').sub continuousAt_const
    simpa only [hL₀ side, sub_self] using
      Ch19.tendstoInMeasure_continuousAt (E := ℝ × ℝ × ℝ) (F := ℝ) (hW side) hcont
  have hR (side : Bool) : TendstoInMeasure μ (fun n ω => R (W side n ω) - a₁ side) atTop
      (fun _ => 0) := by
    have hcont : ContinuousAt (fun z => R z - a₁ side) (w side) :=
      ((by fun_prop : ContinuousAt (fun z : ℝ × ℝ × ℝ => -z.2.1) (w side)).div
        hdet.continuousAt (hdetPos side).ne').sub continuousAt_const
    simpa only [hR₀ side, sub_self] using
      Ch19.tendstoInMeasure_continuousAt (E := ℝ × ℝ × ℝ) (F := ℝ) (hW side) hcont
  let err := fun side n ω => T side 0 n ω * (L (W side n ω) - a₀ side) +
    T side 1 n ω * (R (W side n ω) - a₁ side)
  have hErr (side : Bool) : TendstoInMeasure μ (err side) atTop (fun _ => 0) := by
    have h₀ := rd_zero_in_prob_iff.mp
      (tendstoInProbZero_of_isBoundedInProb_mul (hTight side 0) (rd_zero_in_prob_iff.mpr (hL side)))
    have h₁ := rd_zero_in_prob_iff.mp
      (tendstoInProbZero_of_isBoundedInProb_mul (hTight side 1) (rd_zero_in_prob_iff.mpr (hR side)))
    change TendstoInMeasure μ
      (fun n ω => T side 0 n ω * (L (W side n ω) - a₀ side) +
        T side 1 n ω * (R (W side n ω) - a₁ side)) atTop (fun _ => 0)
    simpa only [zero_add, smul_eq_mul] using rd_in_measure_add h₀ h₁
  have hBsmall := rd_scaled_bias_negligible hh hnh5 hBias
  let F := fun n ω => scale n * (estimator n ω - θ - bias n)
  have hFm (n : ℕ) : Measurable (F n) := by
    have hWm (side : Bool) (i : Fin n) :
        Measurable (fun ω => sideWeight (fun j => X j ω) K c (h n) n side i) := by
      simp_rw [rd_sideWeight _ K c (hh n)]
      unfold Ch19.llWeight Ch19.sampleDesignMoment Ch19.kernelOffset
      dsimp only
      have hmK := hSignedM side
      fun_prop
    dsimp only [F, estimator, localWeight]
    apply measurable_const.mul
    apply Measurable.sub_const
    apply Measurable.sub_const
    exact Finset.measurable_sum _ fun i _ => ((hWm true i).sub (hWm false i)).mul (hY i)
  apply tendstoInDistribution_of_tendstoInMeasure_sub F id hBase' _ (fun n => (hFm n).aemeasurable)
  have hSum := rd_in_measure_add (rd_in_measure_sub (hErr true) (hErr false)) hBsmall
  simp only [zero_sub, neg_zero, zero_add] at hSum
  refine hSum.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  refine Eventually.of_forall fun ω => ?_
  have hA : (n : ℝ) * h n ≠ 0 := (mul_pos (Nat.cast_pos.mpr hn) (hh n)).ne'
  have hRes (side : Bool) : scale n *
      (∑ i : Fin n, sideWeight (fun j => X j ω) K c (h n) n side i * e (Z i ω)) =
      T side 0 n ω * L (W side n ω) + T side 1 n ω * R (W side n ω) := by
    simp_rw [rd_sideWeight _ K c (hh n)]
    simpa only [S, W, det, L, R, T, rdSampleMoment, Ch19.normalizedKernelSum,
      Ch19.sampleDesignMoment, pow_one, mul_one, Z] using
      rd_residual_fit _ hA (signedKernel K side) c (h n) (fun i : Fin n => X i ω)
        (fun i => e (Z i ω)) (scale n)
  have hFit : scale n * (estimator n ω - designMean n ω) =
      scale n * (∑ i : Fin n, sideWeight (fun j => X j ω) K c (h n) n true i * e (Z i ω)) -
      scale n * (∑ i : Fin n, sideWeight (fun j => X j ω) K c (h n) n false i * e (Z i ω)) := by
    dsimp only [estimator, designMean, e, Z]
    rw [← Finset.sum_sub_distrib, ← mul_sub, ← Finset.sum_sub_distrib]
    apply congrArg (scale n * ·)
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [localWeight]
    ring
  change err true n ω - err false n ω + scale n * (designMean n ω - θ - bias n) =
    F n ω - F₀ n ω
  rw [hRes true, hRes false] at hFit
  calc
    _ = scale n * (estimator n ω - designMean n ω) +
        scale n * (designMean n ω - θ - bias n) - F₀ n ω := by
      rw [hFit]
      dsimp only [err, F₀]
      ring
    _ = _ := by dsimp only [F]; ring

end Hansen_METRICS.Ch21
