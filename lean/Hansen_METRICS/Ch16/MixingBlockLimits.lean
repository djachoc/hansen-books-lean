import Hansen_METRICS.Ch16.MixingCovariance
import Hansen_METRICS.Ch16.MartingaleGridLevels
import Hansen_METRICS.Ch16.GaussianCovarianceTransforms
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.4. A sum over a consecutive block of increments. -/
def mixingVectorSum {Ω : Type*} {m : ℕ} (u : VectorSeries Ω m) (s : ℤ) (k : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin m) := ∑ i ∈ Finset.range k, u (s+(i : ℤ)+1) ω

theorem mixingVectorSum_measurable {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (u : VectorSeries Ω m) (h : ∀ t, Measurable (u t)) (s : ℤ) (n : ℕ) :
    Measurable (mixingVectorSum u s n) :=
  Finset.measurable_fun_sum _ fun _ _ => h _

theorem mixingVectorSum_zero_shift {Ω : Type*} {m : ℕ}
    (u : VectorSeries Ω m) (n : ℕ) :
    mixingVectorSum u 0 n = vectorPartialSum u n := by
  funext ω
  unfold mixingVectorSum vectorPartialSum
  simp only [zero_add]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => u ((i : ℤ)+1) ω)]

theorem mixingVectorSum_split {Ω : Type*} {m : ℕ} (u : VectorSeries Ω m)
    (s : ℤ) (a b : ℕ) (ω : Ω) :
    mixingVectorSum u s (a+b) ω = mixingVectorSum u s a ω + mixingVectorSum u (s+a) b ω := by
  unfold mixingVectorSum
  rw [Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  push_cast
  ring

theorem mixingVectorSum_coord {Ω : Type*} {m : ℕ} (u : VectorSeries Ω m)
    (s : ℤ) (n : ℕ) (ω : Ω) (j : Fin m) :
    (mixingVectorSum u s n ω).ofLp j = ∑ i ∈ Finset.range n, (u (s+(i : ℤ)+1) ω).ofLp j :=
  map_sum (EuclideanSpace.proj (𝕜 := ℝ) j) _ _

private theorem mixingVectorSum_identDistrib {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {u : VectorSeries Ω m} {r : ℝ} (h : StationaryMixingIncrements P u r)
    (s : ℤ) (n : ℕ) : IdentDistrib (mixingVectorSum u s n) (vectorPartialSum u n) P P := by
  let f (z : ℤ → EuclideanSpace ℝ (Fin m)) := ∑ i ∈ Finset.range n, z ((i : ℤ)+1)
  have hf : Measurable f := Finset.measurable_fun_sum _ fun _ _ => measurable_pi_apply _
  let y (ω : Ω) (t : ℤ) := u t ω
  have hy : Measurable y := measurable_pi_iff.mpr h.measurable
  have hShift := Ch14.strictlyStationary_shiftBy (stationaryMixingIncrements_strictlyStationary h) s
  have he : mixingVectorSum u s n = (f ∘ Ch14.timeShiftBy s) ∘ y := by
    funext ω
    simp only [mixingVectorSum, f, y, Function.comp_apply, Ch14.timeShiftBy]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (i : ℤ) + 1 + s = s + (i : ℤ) + 1 by ring]
  refine ⟨(mixingVectorSum_measurable u h.measurable s n).aemeasurable,
    (mixingVectorSum_zero_shift u n) ▸ (mixingVectorSum_measurable u h.measurable 0 n).aemeasurable, ?_⟩
  rw [he, ← mixingVectorSum_zero_shift,
    ← Measure.map_map (hf.comp hShift.measurable) hy, ← Measure.map_map hf hShift.measurable]
  change ((Ch14.processLaw P u).map (Ch14.timeShiftBy s)).map f = P.map (mixingVectorSum u 0 n)
  rw [hShift.map_eq]
  change (P.map y).map f = _
  rw [Measure.map_map hf hy]
  congr 1
  funext ω
  simp only [mixingVectorSum, f, y, Function.comp_apply, zero_add]

/-- ECON Theorem 16.4. Endpoint limits apply to translated blocks whose sizes
are asymptotically a prescribed positive fraction of the sample size. -/
theorem mixing_scaledBlock_tendsto {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {u : VectorSeries Ω m} {r : ℝ}
    (h : StationaryMixingIncrements P u r) (s : ℕ → ℤ) (len : ℕ → ℕ)
    {c : ℝ} (hc : 0 ≤ c) (h0 : Tendsto len atTop atTop)
    (h1 : Tendsto (fun n : ℕ => (len n : ℝ)/(n : ℝ)) atTop (𝓝 c)) :
    TendstoInDistribution (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ • mixingVectorSum u (s n) (len n) ω)
      atTop id (fun _ => P)
      (multivariateGaussian 0 (c • seriesLongRunCovariance P u)) := by
  let S := seriesLongRunCovariance P u
  let X (n : ℕ) (ω : Ω) := (Real.sqrt (len n))⁻¹ • mixingVectorSum u (s n) (len n) ω
  have hXm n : Measurable (X n) := by
    change Measurable ((Real.sqrt (len n))⁻¹ • mixingVectorSum u (s n) (len n))
    exact (mixingVectorSum_measurable u h.measurable (s n) (len n)).const_smul _
  have hT := (stationaryMixingIncrements_endpoint h).2.2
  have hL : TendstoInDistribution X atTop id (fun _ => P) (multivariateGaussian 0 S) := by
    refine ⟨fun n => (hXm n).aemeasurable,measurable_id.aemeasurable,?_⟩
    refine (hT.tendsto.comp h0).congr fun n => ?_
    apply Subtype.ext
    exact ((mixingVectorSum_identDistrib h (s n) (len n)).comp
      (measurable_const_smul ((Real.sqrt (len n))⁻¹))).map_eq.symm
  let d (n : ℕ) (ω : Ω) := Real.sqrt ((len n : ℝ)/(n : ℝ))
  have hd : TendstoInMeasure P d atTop (fun _ => Real.sqrt c) :=
    tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (Eventually.of_forall fun _ => Real.continuous_sqrt.continuousAt.tendsto.comp h1)
  have hcR : Continuous (fun z : EuclideanSpace ℝ (Fin m) × ℝ => z.2 • z.1) :=
    continuous_snd.smul continuous_fst
  have hR := hL.continuous_comp_prodMk_of_tendstoInMeasure_const hcR hd
    (fun _ => aemeasurable_const)
  let D : Matrix (Fin m) (Fin m) ℝ := Real.sqrt c • 1
  let L := (Matrix.toEuclideanLin D).toContinuousLinearMap
  have hL' (x : EuclideanSpace ℝ (Fin m)) : L x = Real.sqrt c • x := by
    apply PiLp.ext
    intro j
    change ((Real.sqrt c • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ x.ofLp) j = _
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  have hCov : D * S * Dᵀ = c • S := by
    simp only [D, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
    rw [← pow_two, Real.sq_sqrt hc]
  have hGauss := (multivariateGaussian_zero_map_matrix
    (stationaryMixingIncrements_endpoint h).2.1 D).trans (congrArg (multivariateGaussian 0) hCov)
  have hMap : (multivariateGaussian 0 S).map (fun x : EuclideanSpace ℝ (Fin m) => Real.sqrt c • x) =
      multivariateGaussian 0 (c • S) := by
    simp_rw [← hL']
    exact hGauss
  have hEv : ∀ᶠ n : ℕ in atTop, (fun ω => d n ω • X n ω) =
      (fun ω => (Real.sqrt n)⁻¹ • mixingVectorSum u (s n) (len n) ω) := by
    filter_upwards [h0.eventually_gt_atTop 0] with n hln
    funext ω
    have hn0 : Real.sqrt (len n) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hln)).ne'
    change Real.sqrt ((len n : ℝ)/(n : ℝ)) • ((Real.sqrt (len n))⁻¹ • _) = _
    rw [Real.sqrt_div (Nat.cast_nonneg (len n)), smul_smul]
    have hd' : (Real.sqrt (len n) / Real.sqrt n) * (Real.sqrt (len n))⁻¹ = (Real.sqrt n)⁻¹ := by
      rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hn0, one_mul]
    rw [hd']
  refine ⟨fun n => ?_, measurable_id.aemeasurable, ?_⟩
  · change AEMeasurable ((Real.sqrt n)⁻¹ • mixingVectorSum u (s n) (len n)) P
    exact ((mixingVectorSum_measurable u h.measurable (s n) (len n)).const_smul _).aemeasurable
  ·
    have hProb (n : ℕ) : IsProbabilityMeasure
        (P.map (fun ω => (Real.sqrt n)⁻¹ • mixingVectorSum u (s n) (len n) ω)) := by
      have hm : AEMeasurable ((Real.sqrt n)⁻¹ • mixingVectorSum u (s n) (len n)) P :=
        ((mixingVectorSum_measurable u h.measurable _ _).const_smul _).aemeasurable
      exact (Measure.isProbabilityMeasure_map_iff hm).mpr inferInstance
    have hEv' : ∀ᶠ n in atTop,
        (⟨P.map (fun ω => (X n ω,d n ω).2 • (X n ω,d n ω).1), inferInstance⟩ : ProbabilityMeasure _) =
        ⟨P.map (fun ω => (Real.sqrt n)⁻¹ • mixingVectorSum u (s n) (len n) ω), hProb n⟩ :=
      hEv.mono fun n hn => Subtype.ext (congrArg (fun f => P.map f) hn)
    have he : Tendsto (β := ProbabilityMeasure (EuclideanSpace ℝ (Fin m)))
        (fun n : ℕ => ⟨P.map (fun ω => (Real.sqrt n)⁻¹ • mixingVectorSum u (s n) (len n) ω), hProb n⟩)
        atTop (𝓝 ⟨(multivariateGaussian 0 S).map (fun x => Real.sqrt c • id x), inferInstance⟩) :=
      hR.tendsto.congr' hEv'
    have heq : (⟨(multivariateGaussian 0 S).map (fun x => Real.sqrt c • x), inferInstance⟩ :
        ProbabilityMeasure (EuclideanSpace ℝ (Fin m))) =
        ⟨multivariateGaussian 0 (c • S), inferInstance⟩ := Subtype.ext hMap
    have hLimit : (⟨(multivariateGaussian 0 S).map (fun x => Real.sqrt c • id x), inferInstance⟩ :
        ProbabilityMeasure (EuclideanSpace ℝ (Fin m))) =
        ⟨multivariateGaussian 0 (c • S), inferInstance⟩ := heq
    simpa only [hLimit, Measure.map_id] using he

end Hansen_METRICS.Ch16
