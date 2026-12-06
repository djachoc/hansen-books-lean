import Hansen_METRICS.Ch19.KernelWeakLaw
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Hansen_METRICS.Ch21

private theorem integral_restrict_of_support {s : Set ℝ} (hs : MeasurableSet s)
    (μ : Measure ℝ) (A : ℝ → ℝ) (hA : ∀ v ∉ s, A v = 0) :
    ∫ v in s, A v ∂μ = ∫ v, A v ∂μ := by
  rw [← integral_indicator hs]
  congr 1
  ext v
  by_cases hv : v ∈ s
  · simp [hv]
  · simp [hv, hA v hv]

/-- ECON Result (21.5 asymptotic bias and variance of sharp RDD estimator).
Within either side of the cutoff, only the local design density enters the
transformed kernel moment. This identity allows arbitrary mass outside that side. -/
theorem boundary_kernel_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hX : Measurable X) {s : Set ℝ} (hs : MeasurableSet s)
    {f g G : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) (hG : Measurable G)
    (hdensity : (μ.map X).restrict s =
      (volume.withDensity fun v => ENNReal.ofReal (f v)).restrict s)
    {x b : ℝ} (hb : 0 < b) (hSupport : ∀ u, G u ≠ 0 → x + u * b ∈ s) :
    (∫ ω, G ((X ω - x) / b) * g (X ω) ∂μ) =
      b * ∫ u, G u * (max (f (x + u * b)) 0 * g (x + u * b)) := by
  let A := fun v => G ((v - x) / b) * g v
  have hAm : Measurable A := by dsimp [A]; fun_prop
  have hAs : ∀ v ∉ s, A v = 0 := by
    intro v hv
    have hGV : G ((v - x) / b) = 0 := by
      by_contra h
      apply hv
      convert hSupport _ h using 1
      rw [div_mul_cancel₀ _ hb.ne']
      ring
    simp [A, hGV]
  change (∫ ω, A (X ω) ∂μ) = _
  rw [← integral_map hX.aemeasurable hAm.aestronglyMeasurable,
    ← integral_restrict_of_support hs (μ.map X) A hAs, hdensity,
    integral_restrict_of_support hs _ A hAs,
    integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) A]
  let T := fun v => G ((v - x) / b) * (max (f v) 0 * g v)
  have hEq₁ : (fun v => (ENNReal.ofReal (f v)).toReal • A v) = T := by
    ext v
    simp only [ENNReal.toReal_ofReal', smul_eq_mul, A, T]
    ring
  have hEq₂ : (fun u => G u * (max (f (x + u * b)) 0 * g (x + u * b))) = fun u => T (x + u * b) := by
    ext u
    simp [T, hb.ne']
  rw [hEq₁, hEq₂]
  have hsc := Measure.integral_comp_mul_right (fun v => T (x + v)) b
  rw [abs_of_pos (inv_pos.mpr hb)] at hsc
  change (∫ u, T (x + u * b)) = b⁻¹ * ∫ v, T (x + v) at hsc
  rw [hsc, ← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul]
  exact (integral_add_left_eq_self T x).symm

end Hansen_METRICS.Ch21
