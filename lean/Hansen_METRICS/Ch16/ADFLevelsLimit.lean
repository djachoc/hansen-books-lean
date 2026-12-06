import Hansen_METRICS.Ch16.ADFLevelsCovariance
import Hansen_METRICS.Ch16.GaussianCovarianceTransforms
import StatLean.AsymptoticStatistics.ForMathlib.WeakConvergence.OuterSlutsky
import StatLean.AsymptoticStatistics.ForMathlib.WeakConvergence.OuterFiniteProduct

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Matrix Topology ENNReal

namespace Hansen_METRICS.Ch16

/-- ECON Result (16.12 asymptotic normality of levels AR(p) estimator). The root-n limits of the levels coefficients are the difference matrix
applied to the short-run mixed-rate limit, since the level coordinate has rate n. -/
theorem adf_levels_transfer {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {q : ℕ}
    {X : ℕ → Ω → ℝ × EuclideanSpace ℝ (Fin q)}
    {ν : Measure (ℝ × EuclideanSpace ℝ (Fin q))} [IsProbabilityMeasure ν]
    {V : Matrix (Fin q) (Fin q) ℝ} (hV : V.PosSemidef)
    (hCov : ν.map Prod.snd = multivariateGaussian 0 V)
    (hW : WeakConvergesOuter (fun _ => P) X ν) :
    let G := ARLevelDifferenceMatrix q
    let h₁ : Fin (q+1) → ℝ := fun j => if j.val = 0 then 1 else 0
    WeakConvergesOuter (fun _ => P) (fun n ω =>
      WithLp.toLp 2 (fun j => (Real.sqrt n)⁻¹ * (h₁ j * (X n ω).1) +
        (G *ᵥ (X n ω).2.ofLp) j))
      (multivariateGaussian 0 (G * V * Gᵀ)) := by
  intro G h₁
  let E := EuclideanSpace ℝ (Fin q)
  let H := WithLp.toLp 2 h₁
  let L := (Matrix.toEuclideanLin G).toContinuousLinearMap
  let g (z : ℝ × E) : (ℝ × E) × ℝ := (z, 0)
  have hg : Continuous g := continuous_id.prodMk continuous_const
  let X' (n : ℕ) (ω : Ω) : (ℝ × E) × ℝ := (X n ω, (Real.sqrt n)⁻¹)
  have hc : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  let _ : IsProbabilityMeasure (ν.map g) := 
    (Measure.isProbabilityMeasure_map_iff hg.measurable.aemeasurable).mpr inferInstance
  have hX' : WeakConvergesOuter (fun _ => P) X' (ν.map g) := by
    apply (hW.map g hg hg.measurable.aemeasurable).slutsky_of_tendstoInOuterProbability_dist
    intro ε hε
    have hev : ∀ᶠ n : ℕ in atTop, |(Real.sqrt n)⁻¹| < ε :=
      hc.abs.eventually (Iio_mem_nhds (by simpa using hε))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with n hn
    have he : {ω | ε ≤ dist (g (X n ω)) (X' n ω)} = ∅ := by
      ext ω
      simp only [g, X', mem_ofPred_eq, mem_empty_iff_false, Prod.dist_eq, dist_self,
        Real.dist_eq, zero_sub, abs_neg, le_max_iff, not_le.mpr hε, hn.not_ge, or_self]
    rw [he, measureReal_empty]
  let R (z : (ℝ × E) × ℝ) := (z.2 * z.1.1) • H + L z.1.2
  have hR : Continuous R :=
    (continuous_snd.mul (continuous_fst.fst) |>.smul continuous_const).add
      (L.continuous.comp continuous_fst.snd)
  have h := hX'.map R hR hR.measurable.aemeasurable
  have hComp : R ∘ g = L ∘ Prod.snd := by
    funext z
    simp [R, g, Function.comp_apply]
  rw [Measure.map_map hR.measurable hg.measurable, hComp,
    ← Measure.map_map L.continuous.measurable measurable_snd, hCov,
    multivariateGaussian_zero_map_matrix hV G] at h
  convert h using 1
  funext n ω
  apply PiLp.ext
  intro j
  change _ = (Real.sqrt n)⁻¹ * (X n ω).1 * h₁ j + (G *ᵥ (X n ω).2.ofLp) j
  rw [mul_assoc, mul_comm ((X n ω).1)]

end Hansen_METRICS.Ch16
