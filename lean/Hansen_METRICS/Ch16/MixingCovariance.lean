import Hansen_METRICS.Ch14.MixingCLT
import Hansen_METRICS.Ch16.MixingStationarity
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Hansen_PSE.Common
open scoped ENNReal Topology

namespace Hansen_METRICS.Ch16

private theorem stationaryMixingIncrements_memLp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℕ} {u : VectorSeries Ω m} {r : ℝ}
    (h : StationaryMixingIncrements P u r) (t : ℤ) :
    MemLp (u t) (ENNReal.ofReal r) P := by
  have hr : 0 < r := by linarith [h.order]
  apply (integrable_norm_rpow_iff (h.measurable t).aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top).mp
  simpa only [ENNReal.toReal_ofReal hr.le] using h.moments t

/-- Under the Chapter 16 mixing hypotheses the bilateral covariance series
is absolutely summable, its sum is positive semidefinite, and the normalized
sample sum at the endpoint has that Gaussian limit. -/
theorem stationaryMixingIncrements_endpoint {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {u : VectorSeries Ω m} {r : ℝ}
    (h : StationaryMixingIncrements P u r) :
    (∀ i j, Summable (fun l : ℤ => |seriesLagCovariance P u l i j|)) ∧
    (seriesLongRunCovariance P u).PosSemidef ∧
    TendstoInDistribution (m := fun _ : ℕ => mΩ)
      (fun n ω => (Real.sqrt n)⁻¹ • vectorPartialSum u n ω)
      atTop id (fun _ : ℕ => P) (multivariateGaussian 0 (seriesLongRunCovariance P u)) := by
  have hS := stationaryMixingIncrements_strictlyStationary h
  have hMix : Summable (fun l => (Ch14.alphaMix P u l) ^ (1 - 2 / r)) := by
    simpa only [stationaryMixingIncrements_alphaMix_eq h] using h.mixing
  have hMom := stationaryMixingIncrements_memLp h 0
  let Γ := fun (l : ℤ) => Matrix.of fun i j : Fin m =>
    cov[fun ω => u 0 ω i, fun ω => u l ω j; P]
  let V := Matrix.of fun i j : Fin m => ∑' l : ℤ, Γ l i j
  have h₂ (t : ℤ) : MemLp (u t) 2 P :=
    (stationaryMixingIncrements_memLp h t).mono_exponent
      (by exact_mod_cast ENNReal.ofReal_le_ofReal h.order.le)
  have hΓ (l : ℤ) (i j : Fin m) : seriesLagCovariance P u l i j = Γ (-l) i j := by
    let L (k : Fin m) : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := EuclideanSpace.proj k
    have hmean (t : ℤ) (k : Fin m) : (∫ ω, u t ω k ∂P) = 0 := by
      change (∫ ω, L k (u t ω) ∂P) = _
      rw [(L k).integral_comp_comm ((h₂ t).integrable one_le_two), h.centered, map_zero]
    change (∫ ω, u 0 ω i * u (-l) ω j ∂P) = cov[fun ω => u 0 ω i, fun ω => u (-l) ω j; P]
    have hi : MemLp (fun ω => u 0 ω i) 2 P := (L i).comp_memLp' (h₂ 0)
    have hj : MemLp (fun ω => u (-l) ω j) 2 P := (L j).comp_memLp' (h₂ (-l))
    rw [covariance_eq_sub hi hj, hmean, zero_mul, sub_zero]
    rfl
  obtain ⟨hCovSum, hCovLim⟩ := Ch14.result_14_13_of_mixing h.measurable hS h.order hMom hMix
  let neg : ℤ ≃ ℤ := ⟨Neg.neg, Neg.neg, neg_neg, neg_neg⟩
  have hSum (i j : Fin m) : Summable (fun l : ℤ => |seriesLagCovariance P u l i j|) := by
    simp_rw [hΓ]
    exact neg.summable_iff.mpr (hCovSum i j)
  have hV : seriesLongRunCovariance P u = V := by
    have hs : HasSum (seriesLagCovariance P u) (Matrix.of fun i j =>
        ∑' l : ℤ, seriesLagCovariance P u l i j) :=
      Pi.hasSum.mpr fun i => Pi.hasSum.mpr fun j => (summable_abs_iff.mp (hSum i j)).hasSum
    unfold seriesLongRunCovariance
    rw [hs.tsum_eq]
    ext i j
    change (∑' l : ℤ, seriesLagCovariance P u l i j) = ∑' l : ℤ, Γ l i j
    simp_rw [hΓ]
    exact neg.tsum_eq (fun l : ℤ => Γ l i j)
  have hZ₂ (n : ℕ) : MemLp (Ch14.normalizedSampleSum14 u n) 2 P := by
    change MemLp ((Real.sqrt n)⁻¹ • (fun ω => ∑ i ∈ Finset.range n, u i ω)) 2 P
    exact (memLp_finsetSum (Finset.range n) (fun i _ => h₂ i)).const_smul _
  have hPSD : V.PosSemidef := Matrix.posSemidef_is_closed.mem_of_tendsto hCovLim
    (Eventually.of_forall fun n => covMatrix_posSemidef (hZ₂ n))
  refine ⟨hSum, hV ▸ hPSD, ?_⟩
  have hShiftLaw (n : ℕ) :
      P.map (fun ω => (Real.sqrt n)⁻¹ • vectorPartialSum u n ω) =
        P.map (Ch14.normalizedSampleSum14 u n) := by
    let F := fun y : ℤ → EuclideanSpace ℝ (Fin m) =>
      (Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n, y (i : ℤ)
    let path : Ω → ℤ → EuclideanSpace ℝ (Fin m) := fun ω t => u t ω
    have hF : Measurable F := by
      unfold F
      exact (Finset.measurable_sum (Finset.range n)
        (f := fun (i : ℕ) (y : ℤ → EuclideanSpace ℝ (Fin m)) => y (i : ℤ))
        fun i _ => measurable_pi_apply (i : ℤ)).const_smul (Real.sqrt n)⁻¹
    have hP : Measurable path := measurable_pi_iff.mpr h.measurable
    have heq : (fun ω => (Real.sqrt n)⁻¹ • vectorPartialSum u n ω) =
        F ∘ Ch14.timeShift ∘ path := by
      funext ω
      change (Real.sqrt n)⁻¹ • (∑ i : Fin n, u ((i.val : ℤ) + 1) ω) =
        (Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n, u ((i : ℤ) + 1) ω
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => u ((i : ℤ) + 1) ω)]
    rw [heq, ← comp_assoc, ← Measure.map_map (hF.comp Ch14.measurable_timeShift) hP,
      ← Measure.map_map hF Ch14.measurable_timeShift]
    change ((Ch14.processLaw P u).map Ch14.timeShift).map F = P.map (F ∘ path)
    rw [hS.map_eq, ← Measure.map_map hF hP]
    rfl
  rw [hV]
  have ht := (Ch14.theorem_14_15 h.measurable hS (h.centered 0) h.order hMom hMix).2
  have hMeas (n : ℕ) : AEMeasurable (fun ω => (Real.sqrt n)⁻¹ • vectorPartialSum u n ω) P :=
    ((Finset.measurable_sum (Finset.univ : Finset (Fin n))
      (f := fun i => u ((i.val : ℤ) + 1)) (fun i _ => h.measurable ((i.val : ℤ) + 1))).const_smul
      (Real.sqrt n)⁻¹).aemeasurable
  refine ⟨hMeas, measurable_id.aemeasurable, ht.tendsto.congr' (Eventually.of_forall fun n => ?_)⟩
  exact Subtype.ext (hShiftLaw n).symm

set_option maxHeartbeats 1300000 in
/-- The Chapter 16 strong-mixing exponent also controls the summable
products with conditional future means used in projective invariance
principles. -/
theorem stationaryMixingIncrements_conditional_product_summable
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ} {u : VectorSeries Ω m} {r : ℝ} (h : StationaryMixingIncrements P u r)
    (i j : Fin m) :
    Summable (fun l : ℕ => ∫ ω, |u 0 ω i *
      P[(fun w => u (l : ℤ) w j) | Ch14.pastSigma u 0] ω| ∂P) := by
  let L (k : Fin m) : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := EuclideanSpace.proj k
  let X := fun ω => u 0 ω i
  let Y := fun (l : ℕ) ω => u (l : ℤ) ω j
  have hF := Ch14.pastSigma_le h.measurable 0
  have hr : 0 < r := by linarith [h.order]
  have hr₂ : (2 : ℝ≥0∞) ≤ ENNReal.ofReal r := by exact_mod_cast ENNReal.ofReal_le_ofReal h.order.le
  have hX : Measurable[Ch14.pastSigma u 0] X := (L i).continuous.measurable.comp
    (Ch14.pastSigma_measurable (Y := u) (s := 0) (t := 0) le_rfl)
  have hXLp : MemLp X (ENNReal.ofReal r) P :=
    (L i).comp_memLp' (stationaryMixingIncrements_memLp h 0)
  have hYLp (l : ℕ) : MemLp (Y l) (ENNReal.ofReal r) P :=
    (L j).comp_memLp' (stationaryMixingIncrements_memLp h (l : ℤ))
  have hMean (l : ℕ) : (∫ w, Y l w ∂P) = 0 := by
    change (∫ w, L j (u (l : ℤ) w) ∂P) = 0
    rw [(L j).integral_comp_comm (((stationaryMixingIncrements_memLp h l).mono_exponent
      hr₂).integrable one_le_two), h.centered, map_zero]
  let C := 8 * lpNorm X (ENNReal.ofReal r) P * lpNorm (Y 0) (ENNReal.ofReal r) P
  apply (h.mixing.mul_left C).of_nonneg_of_le (fun l => integral_nonneg fun _ => abs_nonneg _)
  intro l
  let Z := P[Y l | Ch14.pastSigma u 0]
  let G := fun ω => if 0 ≤ X ω * Z ω then X ω else -X ω
  have hZ : Measurable[Ch14.pastSigma u 0] Z := stronglyMeasurable_condExp.measurable
  have hG : Measurable[Ch14.pastSigma u 0] G := by
    let _ : MeasurableSpace Ω := Ch14.pastSigma u 0
    exact Measurable.ite (measurableSet_le measurable_const (hX.mul hZ)) hX hX.neg
  have hGm := hG.mono hF le_rfl
  have hNormEq (ω : Ω) : ‖G ω‖ = ‖X ω‖ := by
    simp only [G]
    split <;> simp
  have hGLp := hXLp.of_le hGm.aestronglyMeasurable (ae_of_all _ fun ω => (hNormEq ω).le)
  have hG₂ := hGLp.mono_exponent hr₂
  have hY₂ := (hYLp l).mono_exponent hr₂
  have hInt : Integrable (G * Y l) P := hG₂.integrable_mul hY₂
  have hPull : P[G * Y l | Ch14.pastSigma u 0] =ᵐ[P] G * Z :=
    condExp_mul_of_stronglyMeasurable_left hG.stronglyMeasurable hInt (hY₂.integrable one_le_two)
  have hAbs (ω : Ω) : |X ω * Z ω| = (G * Z) ω := by
    by_cases hPos : 0 ≤ X ω * Z ω
    · simp [G, hPos, abs_of_nonneg hPos]
    · simp [G, hPos, abs_of_neg (lt_of_not_ge hPos), neg_mul]
  have hCov : (∫ ω, |X ω * Z ω| ∂P) = cov[G, Y l; P] := by
    simp_rw [hAbs]
    rw [← integral_congr_ae hPull, integral_condExp hF, covariance_eq_sub hG₂ hY₂, hMean, mul_zero,
      sub_zero]
  have hGNorm : lpNorm G (ENNReal.ofReal r) P = lpNorm X (ENNReal.ofReal r) P := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm,
      eLpNorm_congr_norm_ae hGm.aestronglyMeasurable hXLp.aestronglyMeasurable (ae_of_all _ hNormEq)]
  have hYNorm : lpNorm (Y l) (ENNReal.ofReal r) P = lpNorm (Y 0) (ENNReal.ofReal r) P := by
    have hID := (Ch14.strictlyStationary_identDistrib h.measurable
      (stationaryMixingIncrements_strictlyStationary h) (l : ℤ)).comp (L j).continuous.measurable
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    exact congrArg ENNReal.toReal (hID.eLpNorm_eq (ENNReal.ofReal r))
  have hPast : Measurable[Ch14.pastSigma u ((l : ℤ) - (l : ℤ))] G := by
    rwa [sub_self]
  have hFuture : Measurable[Ch14.futureSigma u (l : ℤ)] (Y l) :=
    (L j).continuous.measurable.comp (Ch14.futureSigma_measurable (Y := u) le_rfl)
  have ha : 1 - r⁻¹ - r⁻¹ = 1 - 2 / r := by ring
  have hr' : r⁻¹ + r⁻¹ < 1 := by
    linarith only [(div_lt_one hr).mpr h.order, show r⁻¹ + r⁻¹ = 2 / r by ring]
  have hb := Ch14.abs_covariance_le_alphaMix h.measurable hPast hFuture (by linarith [h.order])
    (by linarith [h.order]) hr' hGLp (hYLp l)
  rw [hGNorm, hYNorm, ha, stationaryMixingIncrements_alphaMix_eq h] at hb
  exact hCov.trans_le ((le_abs_self _).trans hb)

end Hansen_METRICS.Ch16
