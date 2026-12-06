import Hansen_METRICS.Ch20.SeriesGaussianHybrid
import Hansen_METRICS.Ch20.SeriesGaussianTiltSwap
import Hansen_METRICS.Ch20.SeriesAsymptoticCoupling
import Hansen_METRICS.Ch20.SeriesRealTVDiscrepancy
import Hansen_METRICS.Ch20.SeriesSmoothingSchedule
import Hansen_METRICS.Ch20.SeriesGaussianComparisonMoments

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology InnerProductSpace MeasureTheory

namespace Hansen_METRICS.Ch20

private theorem series_integrable_norm_pow_of_cube {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {ρ : Measure E} [IsFiniteMeasure ρ]
    (h : Integrable (fun z : E => ‖z‖^3) ρ) {j : ℕ} (hj : j ≤ 3) :
    Integrable (fun z : E => ‖z‖^j) ρ := by
  refine ((integrable_const (1 : ℝ)).add h).mono' (by fun_prop) (ae_of_all _ fun z => ?_)
  change ‖‖z‖^j‖ ≤ 1 + ‖z‖^3
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  rcases le_or_gt ‖z‖ 1 with hz | hz
  · have h := pow_le_one₀ (n := j) (norm_nonneg z) hz
    linarith only [h, pow_nonneg (norm_nonneg z) 3]
  · have h := pow_le_pow_right₀ hz.le hj
    linarith only [h]

/-- ECON Result (20.21 Gaussian strong approximation for series process).
The trace of the projected covariance of an isotropic law is its dimension. -/
theorem series_isotropic_norm_second_moment {q : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin q))) [IsFiniteMeasure ρ]
    (hCov : ∀ u v : EuclideanSpace ℝ (Fin q), (∫ z, ⟪u,z⟫_ℝ * ⟪v,z⟫_ℝ ∂ρ) = ⟪u,v⟫_ℝ)
    (hCube : Integrable (fun z => ‖z‖^3) ρ) :
    (∫ z, ‖z‖^2 ∂ρ) = (q : ℝ) := by
  let E := EuclideanSpace ℝ (Fin q)
  have hi (j : Fin q) : Integrable (fun z : E => z j ^ 2) ρ := by
    refine (series_integrable_norm_pow_of_cube hCube (by decide : 2 ≤ 3)).mono'
      (by fun_prop) (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have habs : |z j| ≤ ‖z‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z j
    have hSq := (sq_le_sq₀ (abs_nonneg (z j)) (norm_nonneg z)).mpr habs
    simpa only [sq_abs] using hSq
  have hj (j : Fin q) : (∫ z : E, z j ^ 2 ∂ρ) = 1 := by
    let u := EuclideanSpace.basisFun (Fin q) ℝ j
    have hc := hCov u u
    have he (z : E) : ⟪u,z⟫_ℝ = z j := by
      simp [u, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
    simp_rw [he, ← pow_two] at hc
    have hu : u j = 1 := by simp [u, EuclideanSpace.basisFun_apply]
    simpa only [hu] using hc
  have hs (z : E) : ‖z‖^2 = ∑ j : Fin q, z j ^ 2 := EuclideanSpace.real_norm_sq_eq z
  change (∫ z : E, ‖z‖^2 ∂ρ) = _
  simp_rw [hs, integral_finsetSum _ (fun j _ => hi j), hj]
  simp

private theorem series_addNoise_eq_conv {q : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin q))) [IsProbabilityMeasure μ] (σ : ℝ) :
    seriesAddNoise μ (stdGaussian (EuclideanSpace ℝ (Fin q))) σ =
      μ ∗ seriesScaledStandardGaussian q σ := by
  let E := EuclideanSpace ℝ (Fin q)
  let γ := stdGaussian E
  let f (z : E) := σ • z
  calc
    _ = ((μ.prod γ).map (Prod.map id f)).map (fun z => z.1 + z.2) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    _ = _ := by
      rw [← Measure.map_prod_map μ γ measurable_id (by fun_prop), Measure.map_id]
      rfl

/-- ECON Result (20.21 Gaussian strong approximation for series process).
For normalized iid row sums with isotropic covariance, there is one sequence of
standard Gaussian couplings at the logarithmic Euclidean rate, provided
the third norm moment schedule tends to zero. -/
theorem series_normalized_iid_pairwise_coupling {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (ν : (n : ℕ) → Measure (EuclideanSpace ℝ (Fin (k n)))) [∀n, IsProbabilityMeasure (ν n)]
    (hMean : ∀ n (u : EuclideanSpace ℝ (Fin (k n))), (∫ z, ⟪u,z⟫_ℝ ∂ν n) = 0)
    (hCov : ∀ n (u v : EuclideanSpace ℝ (Fin (k n))),
      (∫ z, ⟪u,z⟫_ℝ * ⟪v,z⟫_ℝ ∂ν n) = ⟪u,v⟫_ℝ)
    (hCube : ∀ n, Integrable (fun z => ‖z‖^3) (ν n))
    (β : ℕ → ℝ)
    (hβ : ∀ n, (∫ z, ‖z‖^3 ∂ν n) +
      (∫ z, ‖z‖^3 ∂stdGaussian (EuclideanSpace ℝ (Fin (k n)))) ≤ β n)
    (hRate : Tendsto (fun n => (β n / Real.sqrt n) *
      ((k n : ℝ)^3 / n + 2*(k n : ℝ))) atTop (𝓝 0)) :
    ∃ π : (n : ℕ) → Measure (EuclideanSpace ℝ (Fin (k n)) × EuclideanSpace ℝ (Fin (k n))),
      (∀ n, IsProbabilityMeasure (π n)) ∧
      (∀ n, (π n).fst = seriesConvolutionPower ((ν n).map (fun z => (Real.sqrt n)⁻¹ • z)) n) ∧
      (∀ n, (π n).snd = stdGaussian (EuclideanSpace ℝ (Fin (k n)))) ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n => π n {z |
        ε ≤ Real.sqrt (Real.log (k n : ℝ)) * ‖z.1 - z.2‖}) atTop (𝓝 0) := by
  obtain ⟨C, hC, hSwap⟩ := series_exists_uniform_gaussian_smoothed_swap
  let E (n : ℕ) := EuclideanSpace ℝ (Fin (k n))
  let G (n : ℕ) := stdGaussian (E n)
  let a (n : ℕ) := (Real.sqrt n)⁻¹
  let τ (n : ℕ) := (ν n).map (fun z => a n • z)
  let : ∀ n, IsProbabilityMeasure (τ n) := fun n =>
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  let U (n : ℕ) := seriesConvolutionPower (τ n) n
  let B (n : ℕ) := C * ((β n / Real.sqrt n) * ((k n : ℝ)^3 / n + 2*(k n : ℝ)))
  let δ (n : ℕ) : ℝ≥0∞ := if 0 < n ∧ 0 < k n then ENNReal.ofReal (B n) else 1
  have hB : Tendsto B atTop (𝓝 0) := by simpa [B] using hRate.const_mul C
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have hcont := (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hB
    change Tendsto (fun n => ENNReal.ofReal (B n)) atTop (𝓝 (ENNReal.ofReal 0)) at hcont
    rw [ENNReal.ofReal_zero] at hcont
    refine hcont.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ), (tendsto_atTop.1 hk) 1] with n hn hkn
    simp [δ,hn,lt_of_lt_of_le Nat.zero_lt_one hkn]
  refine series_pairwise_coupling_of_smoothedTV hk U G hδ ?_
  intro n t ht
  let σ := (k n : ℝ)⁻¹
  let : IsProbabilityMeasure (seriesAddNoise (U n) (stdGaussian (E n)) σ) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  let : IsProbabilityMeasure (seriesAddNoise (G n) (stdGaussian (E n)) σ) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  by_cases hPos : 0 < n ∧ 0 < k n
  swap
  · change (seriesAddNoise (G n) (stdGaussian (E n)) σ) t ≤ _
    simp only [δ,ite_eq_right hPos]
    exact prob_le_one.trans (by simp)
  have hn : 0 < (n : ℝ) := by exact_mod_cast hPos.1
  have hkn : 0 < (k n : ℝ) := by exact_mod_cast hPos.2
  have hσ : 0 < σ := inv_pos.mpr hkn
  have hβn : 0 ≤ β n := (add_nonneg (integral_nonneg fun _ => by positivity)
    (integral_nonneg fun _ => by positivity)).trans (hβ n)
  have hBn : 0 ≤ B n := by dsimp [B]; positivity
  simp only [δ,ite_eq_left hPos]
  change (seriesAddNoise (G n) (stdGaussian (E n)) σ) t ≤
    (seriesAddNoise (U n) (stdGaussian (E n)) σ) t + ENNReal.ofReal (B n)
  refine series_measure_discrepancy_of_continuous_real _ _ hBn ?_ t ht
  intro F hF hF₁
  have hγ3 : Integrable (fun z : E n => ‖z‖^3) (G n) := by
    exact (IsGaussian.memLp_id _ _ (by simp)).integrable_norm_pow'
  have hν2 := series_integrable_norm_pow_of_cube (hCube n) (by decide : 2 ≤ 3)
  have hν1 : Integrable (fun z : E n => ‖z‖) (ν n) := by
    simpa using series_integrable_norm_pow_of_cube (hCube n) (by decide : 1 ≤ 3)
  have hγ2 := series_integrable_norm_pow_of_cube hγ3 (by decide : 2 ≤ 3)
  have hγ1 : Integrable (fun z : E n => ‖z‖) (G n) := by
    simpa using series_integrable_norm_pow_of_cube hγ3 (by decide : 1 ≤ 3)
  have hK (v : E n) (b : ℝ) (hb : 0 < b) := hSwap
    (hMean n) (hCov n) hν1 hν2 (hCube n)
    (series_isotropic_norm_second_moment (ν n) (hCov n) (hCube n))
    (series_standardGaussian_projection_mean_zero (k n))
    (series_standardGaussian_projection_second (k n)) hγ1 hγ2 hγ3
    (series_standardGaussian_second_moment (k n)) hF hF₁ v hb
    (inv_nonneg.mpr (Real.sqrt_nonneg (n : ℝ)))
  have hStep (v : E n) (b : ℝ) (hb : 0 < b) :
      |(∫ y, ∫ z, F (v + b • z + a n • y) ∂G n ∂ν n) -
        (∫ y, ∫ z, F (v + b • z + a n • y) ∂G n ∂G n)| ≤
        (C * β n) * (a n / b)^3 := by
    refine (hK v b hb).trans ?_
    have hp : 0 ≤ C * (a n / b)^3 := by dsimp [a]; positivity
    simpa only [mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul_of_nonneg_left (hβ n) hp
  have ha2 : (a n)^2 = (n : ℝ)⁻¹ := by
    dsimp [a]; rw [inv_pow, Real.sq_sqrt (by positivity)]
  have hTel := series_gaussian_hybrid_telescope (ν n) F hF hF₁ hStep n (σ^2) (sq_pos_of_pos hσ)
  dsimp only at hTel
  have hG : (G n) = seriesScaledStandardGaussian (k n) 1 := by
    simp [G,E,seriesScaledStandardGaussian]
  have hEq : (seriesAddNoise (G n) (stdGaussian (E n)) σ) =
      seriesScaledStandardGaussian (k n) (Real.sqrt (σ^2 + (n : ℝ)*(a n)^2)) := by
    rw [series_addNoise_eq_conv, hG, seriesScaledStandardGaussian_conv, ha2, mul_inv_cancel₀ hn.ne',
      one_pow, add_comm]
  rw [Real.sqrt_sq hσ.le, ← hEq] at hTel
  change |(∫ x, F x ∂(U n ∗ seriesScaledStandardGaussian (k n) σ)) -
    (∫ x, F x ∂seriesAddNoise (G n) (stdGaussian (E n)) σ)| ≤ _ at hTel
  rw [← series_addNoise_eq_conv] at hTel
  refine hTel.trans ?_
  have hcoef : 0 ≤ C * β n * (a n)^3 := by dsimp [a]; positivity
  have haJ (j : ℕ) : σ^2 + (j : ℝ)*(a n)^2 = σ^2 + (j : ℝ)/n := by rw [ha2,div_eq_mul_inv]
  have hs : (∑ j ∈ Finset.range n, (C * β n) * (a n / Real.sqrt (σ^2 + (j : ℝ) * (a n)^2))^3) =
      (C * β n * (a n)^3) *
        ∑ j ∈ Finset.range n, (Real.sqrt (σ^2 + (j : ℝ)/n))⁻¹ ^ 3 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [haJ, div_eq_mul_inv, mul_pow]
    ring
  rw [hs]
  refine (mul_le_mul_of_nonneg_left (series_inverse_cube_smoothing_sum n σ hσ) hcoef).trans_eq ?_
  dsimp only [σ, B]
  simp only [inv_inv, pow_succ (a n) 2, ha2]
  dsimp [a]
  ring_nf
  rw [mul_assoc (C * β n) (n : ℝ) (n : ℝ)⁻¹, mul_inv_cancel₀ hn.ne', mul_one, add_comm]

end Hansen_METRICS.Ch20
