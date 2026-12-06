import Mathlib.Probability.Moments.CovarianceBilin
import Mathlib.Probability.Moments.Variance

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace Hansen_METRICS.Ch26

/-- ECON Result (26.7 mixed logit error correlation across alternatives). The common
random coefficient supplies the cross covariance and adds to the alternative's variance. -/
theorem result_26_7_mixed_logit_error_correlation {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {k : ℕ}
    {η : Ω → EuclideanSpace ℝ (Fin k)} {εj εl : Ω → ℝ}
    (hη : MemLp η 2 μ) (hj : MemLp εj 2 μ) (hl : MemLp εl 2 μ)
    (hindep : IndepFun η (fun ω => (εj ω, εl ω)) μ)
    (hjl : IndepFun εj εl μ) (xj xl : EuclideanSpace ℝ (Fin k)) :
    let Vj := fun ω => ⟪xj, η ω⟫_ℝ + εj ω
    let Vl := fun ω => ⟪xl, η ω⟫_ℝ + εl ω
    cov[Vj, Vl; μ] = covarianceBilin (μ.map η) xj xl ∧
      Var[Vj; μ] = covarianceBilin (μ.map η) xj xj + Var[εj; μ] := by
  let q (x : EuclideanSpace ℝ (Fin k)) := fun ω => ⟪x, η ω⟫_ℝ
  have hq (x : EuclideanSpace ℝ (Fin k)) : MemLp (q x) 2 μ := hη.const_inner x
  have hmeas (x : EuclideanSpace ℝ (Fin k)) :
      Measurable (fun z : EuclideanSpace ℝ (Fin k) => ⟪x, z⟫_ℝ) :=
    (innerSL ℝ x).continuous.measurable
  have hid : MemLp id 2 (μ.map η) :=
    (memLp_map_measure_iff measurable_id.aestronglyMeasurable hη.aemeasurable).mpr hη
  have hc (x y : EuclideanSpace ℝ (Fin k)) :
      covarianceBilin (μ.map η) x y = cov[q x, q y; μ] := by
    rw [covarianceBilin_apply_eq_cov hid]
    exact covariance_map_fun (hmeas x).aestronglyMeasurable (hmeas y).aestronglyMeasurable hη.aemeasurable
  have hij (x : EuclideanSpace ℝ (Fin k)) : IndepFun (q x) εj μ :=
    hindep.comp (hmeas x) measurable_fst
  have hil (x : EuclideanSpace ℝ (Fin k)) : IndepFun (q x) εl μ :=
    hindep.comp (hmeas x) measurable_snd
  change cov[q xj + εj, q xl + εl; μ] = _ ∧ Var[q xj + εj; μ] = _
  constructor
  · rw [covariance_add_left (hq xj) hj ((hq xl).add hl),
      covariance_add_right (hq xj) (hq xl) hl, covariance_add_right hj (hq xl) hl,
      (hil xj).covariance_eq_zero (hq xj) hl,
      (hij xl).symm.covariance_eq_zero hj (hq xl),
      hjl.covariance_eq_zero hj hl, add_zero, add_zero, add_zero, hc]
  · rw [variance_add (hq xj) hj, (hij xj).covariance_eq_zero (hq xj) hj,
      mul_zero, add_zero, hc, covariance_self (hq xj).aemeasurable]

end Hansen_METRICS.Ch26
