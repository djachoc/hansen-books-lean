import Hansen_METRICS.Ch16.DickeyFuller
import Hansen_METRICS.Ch16.BrownianSpatialTransform
import Hansen_METRICS.Ch16.PathIntegralExtension
import Hansen_METRICS.Ch16.MartingalePathAverages
import Mathlib.LinearAlgebra.Matrix.Adjugate

noncomputable section

open Set Filter Function MeasureTheory ProbabilityTheory Hansen_METRICS.Ch14 StatLean.TimeSeries
open scoped Topology ENNReal NNReal Matrix Interval

namespace Hansen_METRICS.Ch16

/-- The scalar lagged-level score is the endpoint squares minus the
sum of squared first differences. -/
theorem dickeyFuller_score_identity (Y : ℕ → ℝ) (n : ℕ) :
    (2 : ℝ) * (∑ i ∈ Finset.range n, Y i * (Y (i+1) - Y i)) =
      (Y n)^2 - (Y 0)^2 - ∑ i ∈ Finset.range n, (Y (i+1) - Y i)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih]
    ring

private theorem df_noDeterministic_coefficient (n : ℕ) (Y : ℤ → ℝ) :
    adfCoefficient 0 n .none Y 0 =
      (∑ i : Fin n, Y i.val * (Y (↑i.val+1) - Y i.val)) /
        (∑ i : Fin n, (Y i.val)^2) := by
  let A : Matrix (Fin n) (Fin 1) ℝ := adfDesign 0 n .none Y
  let G : Matrix (Fin 1) (Fin 1) ℝ := Aᵀ * A
  have hA (i : Fin n) : A i 0 = Y i.val := by
    simp [A, adfDesign, DFDeterministic.columns]
  change (G⁻¹ *ᵥ (Aᵀ *ᵥ adfResponse 0 n Y)) 0 = _
  have hGram : G 0 0 = ∑ i : Fin n, (Y i.val)^2 := by
    change (Aᵀ * A) 0 0 = _
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hA, pow_two]
  have hScore : (Aᵀ *ᵥ adfResponse 0 n Y) 0 =
      ∑ i : Fin n, Y i.val * (Y (↑i.val+1) - Y i.val) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hA, adfResponse, Nat.cast_zero, add_zero]
  rw [Matrix.inv_def, Matrix.adjugate_fin_one, Matrix.det_fin_one, hGram]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.smul_apply, Matrix.one_apply,
    ↓reduceIte, smul_eq_mul, mul_one, Ring.inverse_eq_inv]
  change (∑ i : Fin n, (Y i.val)^2)⁻¹ * (Aᵀ *ᵥ adfResponse 0 n Y) 0 = _
  rw [hScore, div_eq_mul_inv, mul_comm]

/-- The constant-free, unaugmented least-squares coefficient in terms
of the two endpoints, squared differences, and the lagged-level Gram. -/
theorem dickeyFuller_coefficient_endpoint_ratio (n : ℕ) (Y : ℤ → ℝ) :
    adfCoefficient 0 n .none Y 0 =
      ((Y n)^2 - (Y 0)^2 - ∑ i : Fin n, (Y (↑i.val+1) - Y i.val)^2) /
        (2 * ∑ i : Fin n, (Y i.val)^2) := by
  rw [df_noDeterministic_coefficient]
  have h := dickeyFuller_score_identity (fun i : ℕ => Y i) n
  simp only [← Fin.sum_univ_eq_sum_range, Nat.cast_add, Nat.cast_one, Nat.cast_zero] at h
  rw [← h, mul_div_mul_left _ _ two_ne_zero]

/-- The mean squared increment of the scalar stationary ergodic process
converges almost surely to its population second moment. -/
theorem dickeyFuller_squareMean_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (e : ℤ → Ω → ℝ) (F : Filtration ℤ ‹MeasurableSpace Ω›)
    (hM : StationaryErgodicMDS P (scalarAsVector e) F) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (e (↑i+1) ω)^2)
      atTop (𝓝 (∫ ω, (e 0 ω)^2 ∂P)) := by
  let path (ω : Ω) (t : ℤ) := (scalarAsVector e t ω).ofLp
  let Q := timeSeriesLaw P (scalarAsVector e)
  have hPath : MeasurePreserving path P Q := ⟨
    measurable_pi_iff.mpr fun t => (PiLp.continuous_ofLp 2 _).measurable.comp (hM.measurable t),
    rfl⟩
  have : IsProbabilityMeasure Q := ⟨by rw [← hPath.map_eq]; simp⟩
  let G (p : ℤ → Fin 1 → ℝ) : ℝ := (p 0 0)^2
  have hGm : Measurable G := (((measurable_pi_apply (0 : Fin 1)).comp
    (measurable_pi_apply (0 : ℤ))).pow_const _)
  have hI : Integrable (fun ω => (e 0 ω)^2) P := by
    have h := (hM.square_integrable 0).norm_rpow (by norm_num) (by norm_num)
    have hnorm (ω : Ω) : ‖scalarAsVector e 0 ω‖ = |e 0 ω| := by
      rw [EuclideanSpace.norm_eq]
      simp [scalarAsVector, Real.sqrt_sq_eq_abs]
    have hpow : ((2 : ℝ≥0∞).toReal) = ((2 : ℕ) : ℝ) := by norm_num
    rw [memLp_one_iff_integrable] at h
    simpa only [hpow, Real.rpow_natCast, hnorm, sq_abs] using h
  have hG : Integrable G Q := (integrable_map_measure hGm.aestronglyMeasurable
      hPath.measurable.aemeasurable).mpr hI
  have hMean : (∫ p, (G ∘ seriesTimeShift) p ∂Q) = ∫ ω, (e 0 ω)^2 ∂P := by
    have hb : AEStronglyMeasurable G (Q.map seriesTimeShift) := by
      rw [hM.stationary.map_eq]
      exact hG.aestronglyMeasurable
    change (∫ p, G (seriesTimeShift p) ∂Q) = _
    rw [← integral_map hM.stationary.measurable.aemeasurable hb, hM.stationary.map_eq]
    change (∫ p, G p ∂Q) = _
    rw [← hPath.map_eq, integral_map hPath.measurable.aemeasurable hGm.aestronglyMeasurable]
    rfl
  have hL := birkhoffAverage_ae_tendsto_integral hM.ergodic hM.stationary.measurable
    (hM.stationary.integrable_comp_of_integrable hG)
  filter_upwards [hPath.quasiMeasurePreserving.ae hL] with ω hω
  rw [hMean] at hω
  refine hω.congr fun n => ?_
  simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hIter (i : ℕ) (p : ℤ → Fin 1 → ℝ) (t : ℤ) :
      (seriesTimeShift^[i] p) t = p (t + i) := by
    induction i generalizing p t with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      change ((seriesTimeShift^[i]) p) (t + 1) = p (t + (↑(i+1) : ℤ))
      rw [ih, Nat.cast_succ, add_right_comm, ← add_assoc]
  change (((seriesTimeShift^[i] (path ω)) (0+1) 0)^2) = _
  simp only [hIter, zero_add, path, scalarAsVector, WithLp.ofLp_toLp, add_comm]

private def dfEndTime : UnitTime := ⟨1, by simp [UnitTime]⟩

/-- A scalar Brownian path starts at zero almost surely. -/
theorem scalarBrownian_start_eq_zero_ae {ν : Measure (UnitPath 1)}
    (hB : IsVectorBrownianPathLaw 1 ν) (t : UnitTime) (ht : (t : ℝ) = 0) :
    ∀ᵐ p ∂ν, p (t,0) = 0 := by
  let E := EuclideanSpace ℝ (Fin 1 × Fin 1)
  let f (p : UnitPath 1) : E := WithLp.toLp 2 (fun ij : Fin 1 × Fin 1 => p (t,ij.2))
  let g (x : E) := x (0,0)
  have hg : Measurable g := (EuclideanSpace.proj (0,0)).continuous.measurable
  have hf : Measurable f := (PiLp.continuous_toLp 2 _).measurable.comp
    (Measurable.of_eval fun i =>
      (lp.evalCLM ℝ (fun _ : UnitTime × Fin 1 => ℝ) ∞ (t,i.2)).continuous.measurable)
  have h : ν.map f = multivariateGaussian 0 (0 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ) := by
    have hV : (fun i j : Fin 1 × Fin 1 =>
        min (t : ℝ) (t : ℝ) * (1 : Matrix (Fin 1) (Fin 1) ℝ) i.2 j.2) =
        (0 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ) := by
      funext i j
      simp [ht]
    exact (hB.gaussian_marginals (fun _ : Fin 1 => t)).trans
      (congrArg (multivariateGaussian (0 : E)) hV)
  have hdeg : (ν.map f).map g = Measure.dirac 0 := by
    rw [h]
    simpa [g, gaussianReal_zero_var] using
      (measurePreserving_eval_multivariateGaussian
        (μ := (0 : E)) (Matrix.PosSemidef.zero (R := ℝ)) (i := (0,0))).map_eq
  refine (ae_map_iff (hg.comp hf).aemeasurable (measurableSet_singleton (0 : ℝ))).1 ?_
  rw [← Measure.map_map hg hf, hdeg]
  change ∀ᵐ y : ℝ ∂Measure.dirac 0, y = 0
  rw [ae_iff]
  change Measure.dirac (0 : ℝ) ({0}ᶜ) = 0
  rw [Measure.dirac_apply' (0 : ℝ) (measurableSet_singleton (0 : ℝ)).compl]
  simp

private theorem dfEndTime_marginal {ν : Measure (UnitPath 1)}
    (hB : IsVectorBrownianPathLaw 1 ν) :
    ν.map (fun p => p (dfEndTime,0)) = gaussianReal 0 1 := by
  let E := EuclideanSpace ℝ (Fin 1 × Fin 1)
  let f (p : UnitPath 1) : E := WithLp.toLp 2 (fun ij : Fin 1 × Fin 1 => p (dfEndTime,ij.2))
  let g (x : E) := x (0,0)
  have hg : Measurable g := (EuclideanSpace.proj (0,0)).continuous.measurable
  have hf : Measurable f := (PiLp.continuous_toLp 2 _).measurable.comp
    (Measurable.of_eval fun i =>
      (lp.evalCLM ℝ (fun _ : UnitTime × Fin 1 => ℝ) ∞ (dfEndTime, i.2)).continuous.measurable)
  have h : ν.map f = multivariateGaussian 0 (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ) := by
    have hV : (fun i j : Fin 1 × Fin 1 =>
        min (dfEndTime : ℝ) (dfEndTime : ℝ) *
          (1 : Matrix (Fin 1) (Fin 1) ℝ) i.2 j.2) =
          (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ) := by
      funext i j
      have h : i = j := Subsingleton.elim _ _
      simp [h, dfEndTime, Matrix.one_apply]
    exact (hB.gaussian_marginals (fun _ : Fin 1 => dfEndTime)).trans
      (congrArg (multivariateGaussian (0 : E)) hV)
  change ν.map (g ∘ f) = _
  rw [← Measure.map_map hg hf, h]
  simpa [g] using
    (measurePreserving_eval_multivariateGaussian
      (μ := (0 : E)) (Matrix.PosSemidef.one (R := ℝ)) (i := (0,0))).map_eq

/-- Brownian paths with unit covariance have a strictly positive
square integral almost surely. -/
theorem scalarBrownian_squareIntegral_pos_ae {ν : Measure (UnitPath 1)}
    (hB : IsVectorBrownianPathLaw 1 ν) :
    ∀ᵐ p ∂ν, 0 < scalarPathSquareIntegral p := by
  have hMap := dfEndTime_marginal hB
  have hf : Measurable (fun p : UnitPath 1 => p (dfEndTime,0)) :=
    (lp.evalCLM ℝ (fun _ : UnitTime × Fin 1 => ℝ) ∞ (dfEndTime, (0 : Fin 1))).continuous.measurable
  have ha : ∀ᵐ p ∂ν, p (dfEndTime,0) ≠ 0 := by
    rw [ae_iff]
    simp only [not_not]
    change ν ((fun p : UnitPath 1 => p (dfEndTime,0)) ⁻¹' {0}) = 0
    rw [← Measure.map_apply hf (measurableSet_singleton _), hMap,
      gaussianReal_apply 0 one_ne_zero]
    simp
  filter_upwards [hB.continuous_paths, ha] with p hpc hp
  unfold scalarPathSquareIntegral
  apply intervalIntegral.integral_pos zero_lt_one
  · have h : ContinuousOn (fun t : ℝ => unitPathCoordinate p 0 t) UnitTime := by
      apply ((hpc 0).comp continuous_projIcc).continuousOn.congr
      intro t ht
      change t ∈ Icc (0 : ℝ) 1 at ht
      change (if h : t ∈ UnitTime then p (⟨t,h⟩,0) else 0) =
        p (projIcc 0 1 zero_le_one t,0)
      rw [dite_eq_left ht, projIcc_of_mem zero_le_one ht]
    exact h.pow 2
  · intro t _
    exact sq_nonneg _
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa [unitPathCoordinate, UnitTime, dfEndTime] using sq_pos_of_ne_zero hp⟩

/-- The squared-path integral has a continuous extension to the bounded
path space, agreeing with the integral on every time-measurable path. -/
theorem exists_scalarPathSquareIntegral_extension :
    ∃ g : UnitPath 1 → ℝ, Continuous g ∧
      EqOn g scalarPathSquareIntegral (measurableUnitPaths 1) := by
  obtain ⟨L, hL, heq⟩ := exists_continuous_unitPathIntegral_extension (m := 1)
    (w := fun _ => 1) (a := 0) (b := 1) (W := 1) measurable_const zero_le_one zero_le_one
    (by simp)
  obtain ⟨K,hK⟩ := hL
  refine ⟨fun p => (L (p * p)).ofLp 0,
    (EuclideanSpace.proj 0).continuous.comp (hK.continuous.comp (continuous_id.mul continuous_id)),
    fun p hp => ?_⟩
  have hpm : p * p ∈ measurableUnitPaths 1 := fun j => (hp j).mul (hp j)
  change (L (p * p)).ofLp 0 = _
  rw [heq hpm]
  change (∫ t in (0 : ℝ)..1, 1 * unitPathCoordinate (p*p) 0 t) =
    ∫ t in (0 : ℝ)..1, (unitPathCoordinate p 0 t)^2
  apply intervalIntegral.integral_congr
  intro t _
  by_cases ht : t ∈ UnitTime <;> simp [unitPathCoordinate, ht, pow_two]

end Hansen_METRICS.Ch16






