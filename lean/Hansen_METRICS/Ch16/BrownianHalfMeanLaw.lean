import Hansen_METRICS.Ch16.GaussianCovarianceTransforms
import Hansen_METRICS.Ch16.BrownianHalfGridVariance
import Hansen_METRICS.Ch16.UnitRootLevelMeans
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

private def gridObservation {m : ℕ} (n : ℕ) (p : UnitPath m) :
    EuclideanSpace ℝ (Fin n × Fin m) :=
  WithLp.toLp 2 (fun ij => p (levelGridTime n (ij.1.val+1),ij.2))

private theorem continuous_gridObservation {m : ℕ} (n : ℕ) :
    Continuous (gridObservation (m := m) n) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin n × Fin m => ℝ)).comp
  apply continuous_pi
  intro ij
  have hL : LipschitzWith 1 (fun p : UnitPath m => p (levelGridTime n (ij.1.val+1),ij.2)) := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero (p-q) _
  exact hL.continuous

private def halfGridLinear {m : ℕ} (n : ℕ) :
    EuclideanSpace ℝ (Fin (evenGridSize n) × Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (Matrix.toEuclideanLin (gridWeightMatrix (m := m) (halfDifferenceWeights (n+1)))).toContinuousLinearMap

private def halfDifferenceGrid {m : ℕ} (n : ℕ) (p : UnitPath m) : EuclideanSpace ℝ (Fin m) :=
  halfGridLinear n (gridObservation (evenGridSize n) p)

private theorem continuous_halfDifferenceGrid {m : ℕ} (n : ℕ) :
    Continuous (halfDifferenceGrid (m := m) n) :=
  (halfGridLinear n).continuous.comp (continuous_gridObservation (evenGridSize n))

private theorem halfDifferenceGrid_eq {m : ℕ} (n : ℕ) (p : UnitPath m) :
    halfDifferenceGrid n p =
      weightedLevelGridReadout (fun _ => 1) (evenGridSize n) (n+1) (n+1) (n+1) p -
      weightedLevelGridReadout (fun _ => 1) (evenGridSize n) 0 (n+1) (n+1) p := by
  let k := n+1
  let N := evenGridSize n
  let w := halfDifferenceWeights k
  apply PiLp.ext
  intro j
  have hEval : (halfDifferenceGrid n p).ofLp j =
      ∑ i : Fin N, w i * p (levelGridTime N (i.val+1),j) := by
    change ((gridWeightMatrix w) *ᵥ (gridObservation N p).ofLp) j = _
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, gridWeightMatrix, gridObservation, ite_mul]
    rfl
  rw [hEval]
  change (∑ i : Fin (k+k), w i * p (levelGridTime N (i.val+1),j)) =
    (k : ℝ)⁻¹ * (∑ i : Fin k, 1 * p (levelGridTime N (k+i.val+1),j)) -
      (k : ℝ)⁻¹ * (∑ i : Fin k, 1 * p (levelGridTime N (0+i.val+1),j))
  have hL (i : Fin k) : w (Fin.castAdd k i) = -(k : ℝ)⁻¹ := ite_eq_left i.isLt
  have hR (i : Fin k) : w (Fin.natAdd k i) = (k : ℝ)⁻¹ := by simp [w,halfDifferenceWeights]
  rw [Fin.sum_univ_add]
  simp only [hL,hR,Fin.val_castAdd,Fin.val_natAdd,one_mul,zero_add]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  ring

private def halfDifferenceLimit {m : ℕ} (p : UnitPath m) : EuclideanSpace ℝ (Fin m) :=
  (2 : ℝ) • (unitPathIntegral (fun _ => 1) (1/2) 1 p - unitPathIntegral (fun _ => 1) 0 (1/2) p)

private theorem halfDifferenceGrid_tendsto {m : ℕ} (p : UnitPath m)
    (hp : ∀ j : Fin m, Continuous (fun t : UnitTime => p (t,j))) :
    Tendsto (fun n => halfDifferenceGrid n p) atTop (𝓝 (halfDifferenceLimit p)) := by
  have h0 : (0 : ℝ) ∈ UnitTime := by norm_num [UnitTime]
  have hhalf : (1/2 : ℝ) ∈ UnitTime := by norm_num [UnitTime]
  have h1 : (1 : ℝ) ∈ UnitTime := by norm_num [UnitTime]
  have hzero : Tendsto (fun n : ℕ => ((0 : ℕ) : ℝ) / n) atTop (𝓝 0) := by simp
  have hGridL (n : ℕ) : 0 + n/2 ≤ n := by simp only [zero_add, Nat.div_le_self]
  have hGridR (n : ℕ) : n/2 + (n-n/2) = n := Nat.add_sub_of_le (Nat.div_le_self n 2)
  have hL := weightedLevelGridReadout_tendsto (continuous_const (y := (1 : ℝ)))
    (fun _ => 0) (fun n => n/2) (fun n => n/2) hGridL h0 hhalf (by norm_num) (γ := 1/2)
    (by norm_num) hzero (by simpa using tendsto_first_half_grid_ratio)
    tendsto_first_half_grid_ratio p hp
  have hR := weightedLevelGridReadout_tendsto (continuous_const (y := (1 : ℝ)))
    (fun n => n/2) (fun n => n-n/2) (fun n => n-n/2) (fun n => (hGridR n).le)
    hhalf h1 (by norm_num) (γ := 1/2) (by norm_num) tendsto_first_half_grid_ratio
    (by simpa only [hGridR] using tendsto_whole_grid_ratio) tendsto_second_half_grid_ratio p hp
  have h := (hR.sub hL).comp evenGridSize_tendsto
  have hInv : (1/2 : ℝ)⁻¹ = 2 := by norm_num
  rw [hInv, ← smul_sub] at h
  refine h.congr fun n => ?_
  have hEven (n : ℕ) : evenGridSize n / 2 = n+1 := by unfold evenGridSize; omega
  have hEven' (n : ℕ) : evenGridSize n - evenGridSize n / 2 = n+1 := by unfold evenGridSize; omega
  rw [halfDifferenceGrid_eq]
  change (weightedLevelGridReadout (fun _ => 1) (evenGridSize n) (evenGridSize n / 2)
      (evenGridSize n - evenGridSize n / 2) (evenGridSize n - evenGridSize n / 2) p -
    weightedLevelGridReadout (fun _ => 1) (evenGridSize n) 0 (evenGridSize n / 2) (evenGridSize n / 2) p) = _
  rw [hEven',hEven]

private theorem aemeasurable_halfDifferenceLimit {m : ℕ} {S : Matrix (Fin m) (Fin m) ℝ}
    {ν : Measure (UnitPath m)} (hB : IsVectorBrownianPathLaw S ν) :
    AEMeasurable halfDifferenceLimit ν := by
  have hW {a b : ℝ} : ∀ t ∈ Icc a b, ‖(1 : ℝ)‖ ≤ 1 := by simp
  obtain ⟨FL,⟨_, hL⟩,hEqL⟩ := exists_continuous_unitPathIntegral_extension (m := m)
    (measurable_const (a := (1 : ℝ))) (a := 0) (b := 1/2) (by norm_num) zero_le_one hW
  obtain ⟨FR,⟨_, hR⟩,hEqR⟩ := exists_continuous_unitPathIntegral_extension (m := m)
    (measurable_const (a := (1 : ℝ))) (a := 1/2) (b := 1) (by norm_num) zero_le_one hW
  have hc : Continuous (fun p => (2 : ℝ) • (FR p - FL p)) := by
    change Continuous ((2 : ℝ) • (FR - FL))
    exact (hR.continuous.sub hL.continuous).const_smul 2
  apply hc.measurable.aemeasurable.congr
  filter_upwards [hB.continuous_paths] with p hp
  have hm : p ∈ measurableUnitPaths m := fun j => (hp j).measurable
  change (2 : ℝ) • (FR p - FL p) = halfDifferenceLimit p
  rw [hEqL hm,hEqR hm]
  rfl

private theorem posSemidef_of_pos_smul {m : ℕ} {S : Matrix (Fin m) (Fin m) ℝ} {c : ℝ}
    (hc : 0 < c) (h : (c • S).PosSemidef) : S.PosSemidef := by
  have hh := h.smul (inv_nonneg.mpr hc.le)
  simpa only [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] using hh

private theorem brownianRightGridCovariance_posSemidef_imp {m n : ℕ} (hn : 0 < n)
    {S : Matrix (Fin m) (Fin m) ℝ} (h : (brownianRightGridCovariance n S).PosSemidef) :
    S.PosSemidef := by
  let e (j : Fin m) : Fin n × Fin m := (⟨0,hn⟩,j)
  let c := (levelGridTime n 1).val
  have hc : 0 < c := by
    simp only [c,levelGridTime,min_eq_right (Nat.one_le_iff_ne_zero.mpr hn.ne'),Nat.cast_one]
    positivity
  have hh := h.submatrix e
  have heq : (brownianRightGridCovariance n S).submatrix e e = c • S := by
    ext i j
    simp [brownianRightGridCovariance, e,c, Matrix.submatrix_apply]
  exact posSemidef_of_pos_smul hc (heq ▸ hh)

/-- ECON Result (16.6 sample mean and linear trend regression under a unit root).
The centered Gaussian difference of Brownian half means has covariance S/3. -/
theorem brownian_half_mean_difference_law {m : ℕ}
    {S : Matrix (Fin m) (Fin m) ℝ} {ν : Measure (UnitPath m)}
    (hB : IsVectorBrownianPathLaw S ν) :
    (ν.map (fun p => (2 : ℝ) • (unitPathIntegral (fun _ => 1) (1/2) 1 p -
       unitPathIntegral (fun _ => 1) 0 (1/2) p)) = multivariateGaussian 0 ((1/3 : ℝ) • S)) := by
  have := hB.probability
  let R (n : ℕ) := halfDifferenceGrid (m := m) n
  let L := halfDifferenceLimit (m := m)
  have hMeas (n : ℕ) : AEMeasurable (R n) ν := (continuous_halfDifferenceGrid n).measurable.aemeasurable
  have hDist : TendstoInDistribution R atTop L (fun _ => ν) ν := by
    apply tendstoInDistribution_of_ae_tendsto hMeas (aemeasurable_halfDifferenceLimit hB)
    filter_upwards [hB.continuous_paths] with p hp
    exact halfDifferenceGrid_tendsto p hp
  let laws (n : ℕ) : ProbabilityMeasure (EuclideanSpace ℝ (Fin m)) := ⟨ν.map (R n), inferInstance⟩
  let goalLaw : ProbabilityMeasure (EuclideanSpace ℝ (Fin m)) :=
    ⟨multivariateGaussian 0 ((1/3 : ℝ) • S), inferInstance⟩
  have hObs (n : ℕ) : ν.map (gridObservation (evenGridSize n)) =
      multivariateGaussian 0 (brownianRightGridCovariance (evenGridSize n) S) :=
    hB.gaussian_marginals (fun i => levelGridTime (evenGridSize n) (i.val+1))
  have hComp (n : ℕ) : ν.map (R n) =
      (multivariateGaussian 0 (brownianRightGridCovariance (evenGridSize n) S)).map
        (halfGridLinear n) := by
    rw [← hObs, Measure.map_map (halfGridLinear n).continuous.measurable (continuous_gridObservation _).measurable]
    rfl
  have hGoal : Tendsto laws atTop (𝓝 goalLaw) := by
    by_cases hS : S.PosSemidef
    · let c (n : ℕ) : ℝ := (evenGridSize n : ℝ)⁻¹ * ∑ i : Fin (evenGridSize n),
        (gridWeightTail (halfDifferenceWeights (n+1)) i)^2
      have hc (n : ℕ) : 0 ≤ c n := by dsimp [c]; positivity
      have hLaws (n : ℕ) : ν.map (R n) = multivariateGaussian 0 (c n • S) := by
        rw [hComp, halfGridLinear, multivariateGaussian_zero_map_matrix (brownianRightGridCovariance_posSemidef _ hS),
          brownianRightGridCovariance_weighted]
      have hh := tendsto_multivariateGaussian_zero_covariance
        (fun n => hS.smul (hc n)) (hS.smul (by norm_num : (0 : ℝ) ≤ 1/3))
        (tendsto_halfDifferenceGrid_variance.smul_const S)
      exact hh.congr (fun n => (Subtype.ext (hLaws n)).symm)
    · have hBad (n : ℕ) : ¬ (brownianRightGridCovariance (evenGridSize n) S).PosSemidef :=
        fun h => hS (brownianRightGridCovariance_posSemidef_imp (by simp [evenGridSize]) h)
      have hBadGoal : ¬ ((1/3 : ℝ) • S).PosSemidef :=
        fun h => hS (posSemidef_of_pos_smul (by norm_num) h)
      refine tendsto_const_nhds.congr fun n => Subtype.ext ?_
      change multivariateGaussian 0 ((1/3 : ℝ) • S) = ν.map (R n)
      rw [hComp, multivariateGaussian_of_not_posSemidef _ hBadGoal,
        multivariateGaussian_of_not_posSemidef _ (hBad n), Measure.map_dirac' (halfGridLinear n).continuous.measurable, map_zero]
  have heq : (⟨ν.map L, inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin m))) = goalLaw :=
    tendsto_nhds_unique (X := ProbabilityMeasure (EuclideanSpace ℝ (Fin m))) hDist.tendsto hGoal
  exact congrArg ProbabilityMeasure.toMeasure heq

end Hansen_METRICS.Ch16

