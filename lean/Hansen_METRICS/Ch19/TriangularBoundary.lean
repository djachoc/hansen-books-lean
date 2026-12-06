import Hansen_METRICS.Ch19.KernelModel
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

noncomputable section

open MeasureTheory Set

namespace Hansen_METRICS.Ch19

/-- ECON Theorem 19.6. The triangular kernel on unit support, before rescaling
to unit second moment. -/
def triangularKernel19 (u : ℝ) : ℝ := if |u| ≤ 1 then 1 - |u| else 0

private theorem triangularMoment (j : ℕ) :
    boundaryMoment triangularKernel19 j = 1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2) := by
  have hInt : (∫ u in Ici (0 : ℝ), u ^ j * triangularKernel19 u) =
      ∫ u in Icc (0 : ℝ) 1, u ^ j * (1 - u) := by
    rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Icc]
    congr 1
    funext u
    by_cases hu : 0 ≤ u
    · by_cases h₁ : u ≤ 1 <;> simp [triangularKernel19, abs_of_nonneg hu, hu, h₁]
    · simp [hu]
  rw [boundaryMoment, hInt, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hEq : (fun u : ℝ => u ^ j * (1 - u)) = fun u => u ^ j - u ^ (j + 1) := by
    funext u
    rw [pow_succ]
    ring
  rw [hEq, intervalIntegral.integral_sub ((continuous_pow j).intervalIntegrable 0 1)
    ((continuous_pow (j + 1)).intervalIntegrable 0 1), integral_pow, integral_pow]
  simp [Nat.cast_add]
  ring

/-- ECON Theorem 19.6. The unit-support triangular local-linear equivalent
kernel is `6 * (1-u) * (1-2*u)` on `[0,1]`. -/
theorem triangularBoundaryKernel_eq :
    boundaryKernel triangularKernel19 = triangularBoundaryKernel := by
  have h₀ : boundaryMoment triangularKernel19 0 = 1 / 2 := by
    rw [triangularMoment]
    norm_num
  have h₁ : boundaryMoment triangularKernel19 1 = 1 / 6 := by
    rw [triangularMoment]
    norm_num
  have h₂ : boundaryMoment triangularKernel19 2 = 1 / 12 := by
    rw [triangularMoment]
    norm_num
  funext u
  by_cases hu : 0 ≤ u
  · by_cases h₁u : u ≤ 1 <;>
      simp [boundaryKernel, triangularBoundaryKernel, triangularKernel19, hu, abs_of_nonneg hu, h₁u,
        h₀, h₁, h₂]
    norm_num
    ring
  · simp [boundaryKernel, triangularBoundaryKernel, hu]

/-- ECON Theorem 19.6. The corrected squared integral of the triangular
boundary equivalent kernel is `24/5`. -/
theorem triangularBoundaryKernel_roughness : kernelRoughness triangularBoundaryKernel = 24 / 5 := by
  let F := fun u : ℝ => (144 / 5 : ℝ) * u ^ 5 - 108 * u ^ 4 + 156 * u ^ 3 - 108 * u ^ 2 + 36 * u
  have hpoly : (fun u => triangularBoundaryKernel u ^ 2) =
      (Icc (0 : ℝ) 1).indicator fun u => (6 * (1 - u) * (1 - 2 * u)) ^ 2 := by
    funext u
    by_cases hu : u ∈ Icc (0 : ℝ) 1 <;> simp [triangularBoundaryKernel, hu]
  have hderiv (u : ℝ) : HasDerivAt F ((6 * (1 - u) * (1 - 2 * u)) ^ 2) u := by
    have hu := hasDerivAt_id u
    have h := (((((hu.pow 5).const_mul (144 / 5 : ℝ)).sub ((hu.pow 4).const_mul 108)).add
      ((hu.pow 3).const_mul 156)).sub ((hu.pow 2).const_mul 108)).add (hu.const_mul 36)
    convert h using 1
    · funext v
      dsimp [F]
    · dsimp
      ring
  have hC : Continuous (fun u : ℝ => (6 * (1 - u) * (1 - 2 * u)) ^ 2) := by fun_prop
  rw [kernelRoughness, hpoly, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv u) (hC.intervalIntegrable 0 1)]
  norm_num [F]

end Hansen_METRICS.Ch19
