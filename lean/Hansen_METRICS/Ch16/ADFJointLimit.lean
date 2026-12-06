import Hansen_METRICS.Ch16.ADFScoreProcess
import Hansen_METRICS.Ch16.ADFLevelCorrection
import Hansen_METRICS.Ch16.BrownianEndpoint
import Hansen_METRICS.Ch16.GaussianCovarianceTransforms
import Hansen_METRICS.Ch16.MartingaleFunctionalLimit

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open Hansen_METRICS.Ch14
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Matrix Topology ENNReal

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.13. A shifted martingale difference uses the correspondingly shifted filtration. -/
def adfShiftedFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (F : Filtration ℤ mΩ) (s : ℤ) : Filtration ℤ mΩ where
  seq t := F (t + s)
  mono' _ _ h := F.mono (add_le_add_left h _)
  le' _ := F.le _

theorem adf_stationaryMDS_shift {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {q : ℕ} {W : VectorSeries Ω q}
    {F : Filtration ℤ mΩ} (h : StationaryErgodicMDS P W F) (s : ℤ) :
    StationaryErgodicMDS P (fun t => W (t+s)) (adfShiftedFiltration F s) := by
  have hE : ErgodicProcess P (fun t ω => (W t ω).ofLp) := h.ergodic
  have hMeas t : Measurable (fun ω => (W t ω).ofLp) :=
    (PiLp.continuous_ofLp 2 _).measurable.comp (h.measurable t)
  have hs := ergodicProcess_shift hMeas hE s
  refine ⟨fun t => h.measurable (t+s), fun t => h.adapted (t+s),
    fun t => h.square_integrable (t+s), ?_, hs.toMeasurePreserving, hs⟩
  intro t
  change P[W (t+s) | F (t-1+s)] =ᵐ[P] 0
  rw [show t-1+s = t+s-1 by omega]
  exact h.zero_conditional_mean (t+s)

theorem adf_lagZeroCovariance_shift {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {q : ℕ} {W : VectorSeries Ω q}
    {F : Filtration ℤ ‹MeasurableSpace Ω›} (h : StationaryErgodicMDS P W F) (s : ℤ) :
    seriesLagCovariance P (fun t => W (t+s)) 0 = seriesLagCovariance P W 0 := by
  have hE : ErgodicProcess P (fun t ω => (W t ω).ofLp) := h.ergodic
  have hMeas t : Measurable (fun ω => (W t ω).ofLp) :=
    (PiLp.continuous_ofLp 2 _).measurable.comp (h.measurable t)
  ext i j
  have hs := (strictlyStationary_identDistrib hMeas hE.toMeasurePreserving s).comp
    ((measurable_pi_apply i).mul (measurable_pi_apply j))
  simpa only [seriesLagCovariance, neg_zero, zero_add, Function.comp_apply, Pi.mul_apply] using hs.integral_eq

/-- ECON Theorem 16.13. Evaluating the terminal vector and applying a fixed matrix transports the
Brownian law to the corresponding centered Gaussian law. -/
theorem brownian_terminal_linearLaw {m d : ℕ} {S : Matrix (Fin m) (Fin m) ℝ}
    {ν : Measure (UnitPath m)} (hB : IsVectorBrownianPathLaw S ν)
    (hS : S.PosSemidef) (A : Matrix (Fin d) (Fin m) ℝ) :
    ν.map (fun p => WithLp.toLp 2 (A *ᵥ fun i => brownianTerminal i p)) =
      multivariateGaussian 0 (A * S * Aᵀ) := by
  let F (p : UnitPath m) : EuclideanSpace ℝ (Fin 1 × Fin m) :=
    WithLp.toLp 2 (fun ij => brownianTerminal ij.2 p)
  let V : Matrix (Fin 1 × Fin m) (Fin 1 × Fin m) ℝ := fun ij ab => S ij.2 ab.2
  have hF : ν.map F = multivariateGaussian 0 V := by
    simpa only [F, V, brownianTerminal, brownianEval, brownianEnd, min_self, one_mul] using
      hB.gaussian_marginals (fun _ : Fin 1 => brownianEnd)
  have hmF : Measurable F := (PiLp.continuous_toLp 2 _).measurable.comp
    (measurable_pi_iff.mpr (fun i => measurable_brownianTerminal i.2))
  have hp : V.PosSemidef := hS.submatrix Prod.snd
  let D : Matrix (Fin d) (Fin 1 × Fin m) ℝ := fun i j => A i j.2
  let L := (Matrix.toEuclideanLin D).toContinuousLinearMap
  have hcomp : (fun p => WithLp.toLp 2 (A *ᵥ fun i => brownianTerminal i p)) = L ∘ F := by
    funext p
    apply PiLp.ext
    intro i
    change (A *ᵥ fun j => brownianTerminal j p) i =
      (D *ᵥ fun j => brownianTerminal j.2 p) i
    simp [D, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hCov : D * V * Dᵀ = A * S * Aᵀ := by
    ext i j
    change (∑ y : Fin 1 × Fin m, (∑ z : Fin 1 × Fin m, A i z.2 * S z.2 y.2) *
      A j y.2) = ∑ y : Fin m, (∑ z : Fin m, A i z * S z y) * A j y
    simp only [Fintype.sum_prod_type, Fin.sum_univ_one]
  rw [hcomp, ← Measure.map_map L.continuous.measurable hmF, hF,
    multivariateGaussian_zero_map_matrix hp D, hCov]

end Hansen_METRICS.Ch16
