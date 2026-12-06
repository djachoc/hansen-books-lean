import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Hansen_METRICS.Ch20

/-- ECON Result (20.21 Gaussian strong approximation for series process).
The expected squared Euclidean norm of the standard Gaussian is its dimension. -/
theorem series_standardGaussian_second_moment (d : ℕ) :
    (∫ z, ‖z‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d))) = (d : ℝ) := by
  let E := EuclideanSpace ℝ (Fin d)
  let γ := stdGaussian E
  have hm (j : Fin d) : MeasurePreserving (fun z : E => z j) γ (gaussianReal 0 1) := by
    simpa [γ,E] using measurePreserving_eval_multivariateGaussian
      (μ := (0 : E)) (S := (1 : Matrix (Fin d) (Fin d) ℝ)) Matrix.PosSemidef.one (i := j)
  have hi : Integrable (fun y : ℝ => y^2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have h1 : (∫ y : ℝ, y^2 ∂gaussianReal 0 1) = 1 := by
    have hv := variance_eq_sub (μ := gaussianReal 0 1) (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
    rw [variance_id_gaussianReal] at hv
    simpa [id_eq, Pi.pow_apply] using hv.symm
  have hN (z : E) : ‖z‖^2 = ∑ j : Fin d, z j ^ 2 := EuclideanSpace.real_norm_sq_eq z
  have hCoord (j : Fin d) : (∫ z : E, z j ^ 2 ∂γ) = 1 := by
    rw [← h1, ← (hm j).map_eq, integral_map (hm j).measurable.aemeasurable (by fun_prop)]
  have hInt (j : Fin d) : Integrable (fun z : E => z j ^ 2) γ := by
    rw [← (hm j).map_eq] at hi
    exact (integrable_map_measure (by fun_prop) (hm j).measurable.aemeasurable).mp hi
  change (∫ z, ‖z‖ ^ 2 ∂γ) = _
  simp_rw [hN, integral_finsetSum _ (fun i _ => hInt i), hCoord]
  simp

/-- ECON Result (20.21 Gaussian strong approximation for series process).
The squared Gaussian norm gives a dimension-linear noise-tail bound. -/
theorem series_standardGaussian_noise_tail (d : ℕ) {s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))) {z | r ≤ s * ‖z‖} ≤
      ENNReal.ofReal (s^2 * d) / ENNReal.ofReal (r^2) := by
  let E := EuclideanSpace ℝ (Fin d)
  let γ := stdGaussian E
  let f (z : E) := ENNReal.ofReal ((s * ‖z‖)^2)
  have hf : Measurable f := by dsimp [f]; fun_prop
  have heq : {z : E | r ≤ s * ‖z‖} = {z : E | ENNReal.ofReal (r^2) ≤ f z} := by
    ext z
    change r ≤ s * ‖z‖ ↔ ENNReal.ofReal (r^2) ≤ ENNReal.ofReal ((s * ‖z‖)^2)
    rw [ENNReal.ofReal_le_ofReal_iff (sq_nonneg _),
      sq_le_sq₀ hr.le (mul_nonneg hs (norm_nonneg _))]
  rw [heq]
  refine (meas_ge_le_lintegral_div hf.aemeasurable
    (ENNReal.ofReal_ne_zero_iff.mpr (pow_pos hr 2)) ENNReal.ofReal_ne_top).trans ?_
  have hInt : Integrable (fun z : E => (s * ‖z‖)^2) γ := by
    simpa only [mul_pow,id_eq] using (IsGaussian.memLp_two_id (μ := γ)).norm.integrable_sq.const_mul (s^2)
  change (∫⁻ z, ENNReal.ofReal ((s * ‖z‖)^2) ∂γ) / _ ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ (fun _ => sq_nonneg _))]
  have hs2 : (∫ z, ‖z‖^2 ∂γ) = d := series_standardGaussian_second_moment d
  simp only [mul_pow, integral_const_mul, hs2, le_refl]

/-- ECON Result (20.21 Gaussian strong approximation for series process).
At Gaussian smoothing width 1/d, multiplying noise by sqrt(log d) gives
vanishing tails as the sieve dimension tends to infinity. -/
theorem series_standardGaussian_scaled_smoothing_tail {k : ℕ → ℕ}
    (hk : Tendsto k atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (stdGaussian (EuclideanSpace ℝ (Fin (k n))))
      {z | ε ≤ (Real.sqrt (Real.log (k n))) * (k n : ℝ)⁻¹ * ‖z‖}) atTop (𝓝 0) := by
  have hkR : Tendsto (fun n => (k n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hk
  have hlog : Tendsto (fun n => Real.log (k n : ℝ) / (k n : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hkR
  have hreal : Tendsto (fun n => (Real.log (k n : ℝ) / (k n : ℝ)) / ε^2) atTop (𝓝 0) := by
    simpa only [zero_div] using hlog.div_const (ε^2)
  have ht : Tendsto (fun n =>
      ENNReal.ofReal (Real.log (k n : ℝ) / (k n : ℝ)) / ENNReal.ofReal (ε^2)) atTop (𝓝 0) := by
    have hcont := (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hreal
    change Tendsto (fun n => ENNReal.ofReal ((Real.log (k n : ℝ) / (k n : ℝ)) / ε^2))
      atTop (𝓝 (ENNReal.ofReal (0 : ℝ))) at hcont
    simpa only [ENNReal.ofReal_zero, ENNReal.ofReal_div_of_pos (pow_pos hε 2)] using hcont
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall (fun _ => bot_le)) ?_
  filter_upwards [(tendsto_atTop.1 hk) 1] with n hd
  have hdR : (0 : ℝ) < k n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hd)
  have hlogn : 0 ≤ Real.log (k n : ℝ) := Real.log_nonneg (by exact_mod_cast hd)
  have h := series_standardGaussian_noise_tail (k n)
    (s := (Real.sqrt (Real.log (k n : ℝ))) * (k n : ℝ)⁻¹) (by positivity) hε
  have heq : ((Real.sqrt (Real.log (k n : ℝ))) * (k n : ℝ)⁻¹)^2 * (k n : ℝ) =
      Real.log (k n : ℝ) / (k n : ℝ) := by
    rw [mul_pow, Real.sq_sqrt hlogn]
    field_simp
  simpa only [heq] using h

/-- ECON Result (20.21 Gaussian strong approximation for series process).
A fixed radius of order d^(-1/4) is above the typical Gaussian perturbation
at width 1/d and below the process precision. -/
def seriesSmoothingRadius (d : ℕ) : ℝ := (Real.sqrt (Real.sqrt d))⁻¹

/-- ECON Result (20.21 Gaussian strong approximation for series process).
The same deterministic radius controls the noise tails and is negligible
after scaling the resulting coupling by sqrt(log d). -/
theorem series_standardGaussian_smoothing_radius_rates {k : ℕ → ℕ}
    (hk : Tendsto k atTop atTop) :
    Tendsto (fun n => (stdGaussian (EuclideanSpace ℝ (Fin (k n))))
      {z | seriesSmoothingRadius (k n) ≤ (k n : ℝ)⁻¹ * ‖z‖}) atTop (𝓝 0) ∧
    Tendsto (fun n => Real.sqrt (Real.log (k n : ℝ)) * seriesSmoothingRadius (k n))
      atTop (𝓝 0) := by
  have hkR : Tendsto (fun n => (k n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hk
  have hK : ∀ᶠ n in atTop, 1 ≤ k n := (tendsto_atTop.1 hk) 1
  constructor
  · have ht : Tendsto (fun n => (Real.sqrt (k n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hkR)
    have hE : Tendsto (fun n => ENNReal.ofReal ((Real.sqrt (k n : ℝ))⁻¹)) atTop (𝓝 0) := by
      have hcomp := (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp ht
      change Tendsto (fun n => ENNReal.ofReal ((Real.sqrt (k n : ℝ))⁻¹))
        atTop (𝓝 (ENNReal.ofReal 0)) at hcomp
      simpa only [ENNReal.ofReal_zero] using hcomp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hE
      (Eventually.of_forall (fun _ => bot_le)) ?_
    filter_upwards [hK] with n h
    have hd : 0 < (k n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one h)
    have hdS := Real.sqrt_pos.mpr hd
    have hr : 0 < seriesSmoothingRadius (k n) :=
      inv_pos.mpr (Real.sqrt_pos.mpr hdS)
    have hBound := series_standardGaussian_noise_tail (k n) (inv_nonneg.mpr hd.le) hr
    rw [← ENNReal.ofReal_div_of_pos (pow_pos hr 2)] at hBound
    have heq : ((k n : ℝ)⁻¹ ^ 2 * (k n : ℝ)) / (seriesSmoothingRadius (k n))^2 =
        (Real.sqrt (k n : ℝ))⁻¹ := by
      unfold seriesSmoothingRadius
      rw [inv_pow, inv_pow, Real.sq_sqrt hdS.le]
      field_simp [hd.ne', hdS.ne']
      nlinarith [Real.sq_sqrt hd.le]
    exact heq ▸ hBound
  · have hlog : Tendsto (fun n => Real.log (k n : ℝ) / Real.sqrt (k n : ℝ))
        atTop (𝓝 0) := by
      have h := ((isLittleO_log_rpow_atTop (by norm_num : 0 < (1/2 : ℝ))).tendsto_div_nhds_zero).comp hkR
      change Tendsto (fun n => Real.log (k n : ℝ) / (k n : ℝ) ^ (1/2 : ℝ)) atTop (𝓝 0) at h
      simpa only [Real.sqrt_eq_rpow] using h
    have hS := (Real.continuous_sqrt.tendsto 0).comp hlog
    rw [Real.sqrt_zero] at hS
    refine hS.congr' ?_
    filter_upwards [hK] with n h
    simp [Function.comp_apply, seriesSmoothingRadius,div_eq_mul_inv]

end Hansen_METRICS.Ch20
