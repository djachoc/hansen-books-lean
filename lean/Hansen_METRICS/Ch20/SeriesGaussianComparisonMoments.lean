import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.MeanInequalities

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace Hansen_METRICS.Ch20

/-- ECON Result (20.21 Gaussian strong approximation for series process).
Each linear projection of the standard comparison Gaussian is centered. -/
theorem series_standardGaussian_projection_mean_zero (d : ℕ)
    (u : EuclideanSpace ℝ (Fin d)) :
    (∫ x, ⟪u,x⟫_ℝ ∂stdGaussian (EuclideanSpace ℝ (Fin d))) = 0 := by
  change (∫ x, (innerSL ℝ u) x ∂stdGaussian (EuclideanSpace ℝ (Fin d))) = 0
  rw [(innerSL ℝ u).integral_comp_id_comm IsGaussian.integrable_id, integral_id_stdGaussian,
    map_zero]

/-- ECON Result (20.21 Gaussian strong approximation for series process).
The bilinear second moments of the standard comparison Gaussian are the
Euclidean inner product. -/
theorem series_standardGaussian_projection_second (d : ℕ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    (∫ x, ⟪u,x⟫_ℝ * ⟪v,x⟫_ℝ ∂stdGaussian (EuclideanSpace ℝ (Fin d))) = ⟪u,v⟫_ℝ := by
  let γ := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hp (w : EuclideanSpace ℝ (Fin d)) : MemLp (fun x => ⟪w,x⟫_ℝ) 2 γ :=
    (innerSL ℝ w).comp_memLp' IsGaussian.memLp_two_id
  have hC := covarianceBilin_apply_eq_cov (μ := γ) IsGaussian.memLp_two_id u v
  rw [covariance_eq_sub (hp u) (hp v), series_standardGaussian_projection_mean_zero,
    zero_mul, sub_zero, covarianceBilin_stdGaussian, innerSL_apply_apply] at hC
  exact hC.symm

/-- ECON Result (20.21 Gaussian strong approximation for series process).
The standard Gaussian has a third norm moment bounded by one absolute
constant times dimension to the power three halves. -/
theorem series_standardGaussian_third_moment_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ,
      (∫ z, ‖z‖^3 ∂stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
        C * (Real.sqrt d * d) := by
  let I := ∫ t : ℝ, |t|^3 ∂gaussianReal 0 1
  have hI : 0 ≤ I := integral_nonneg (fun _ => pow_nonneg (abs_nonneg _) _)
  refine ⟨1+I, by positivity, fun d => ?_⟩
  let E := EuclideanSpace ℝ (Fin d)
  let γ := stdGaussian E
  have hm (j : Fin d) : MeasurePreserving (fun z : E => z j) γ (gaussianReal 0 1) := by
    simpa [γ,E] using measurePreserving_eval_multivariateGaussian (μ := (0 : E))
      (S := (1 : Matrix (Fin d) (Fin d) ℝ)) Matrix.PosSemidef.one (i := j)
  have hScalar : Integrable (fun t : ℝ => |t|^3) (gaussianReal 0 1) := by
    simpa only [Real.norm_eq_abs,id_eq] using (memLp_id_gaussianReal (μ := 0) (v := 1) 3).integrable_norm_pow'
  have hCoord (j : Fin d) : Integrable (fun z : E => |z j|^3) γ := by
    rw [← (hm j).map_eq] at hScalar
    exact (integrable_map_measure (by fun_prop) (hm j).measurable.aemeasurable).mp hScalar
  have hV : Integrable (fun z : E => ‖z‖^3) γ :=
    (IsGaussian.memLp_id _ _ (by simp)).integrable_norm_pow'
  have norm_cubed (u : ℝ) : (u^2) ^ (3/2 : ℝ) = |u|^3 := by
    rw [← sq_abs, ← Real.rpow_natCast |u| 2, ← Real.rpow_mul (abs_nonneg _)]
    norm_num
  have hPt (z : E) : ‖z‖^3 ≤ (Real.sqrt d) * ∑ i : Fin d, |z i|^3 := by
    have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
      (s := Finset.univ) (f := fun i : Fin d => z i ^ 2)
      (p := (3/2 : ℝ)) (by norm_num) (fun _ _ => sq_nonneg _)
    rw [← EuclideanSpace.real_norm_sq_eq] at h
    simp only [norm_cubed, abs_of_nonneg (norm_nonneg _), Finset.card_univ, Fintype.card_fin] at h
    have hpow : (3 / 2 : ℝ) - 1 = 1/2 := by ring
    rwa [hpow, ← Real.sqrt_eq_rpow] at h
  have hpre := integral_mono hV
    ((integrable_finsetSum _ (fun i _ => hCoord i)).const_mul (Real.sqrt d)) hPt
  change (∫ z, ‖z‖^3 ∂γ) ≤ _
  calc
    _ ≤ ∫ z : E, (Real.sqrt d) * ∑ i : Fin d, |z i|^3 ∂γ := hpre
    _ = (Real.sqrt d) * ((d : ℝ) * I) := by
      rw [integral_const_mul, integral_finsetSum _ (fun i _ => hCoord i)]
      have hcoord (j : Fin d) : (∫ z : E, |z j|^3 ∂γ) = I := by
        change _ = ∫ t : ℝ, |t|^3 ∂gaussianReal 0 1
        rw [← (hm j).map_eq, integral_map (hm j).measurable.aemeasurable (by fun_prop)]
      simp [hcoord]
    _ = I * (Real.sqrt d * d) := by ring
    _ ≤ (1+I) * (Real.sqrt d * d) := 
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end Hansen_METRICS.Ch20
