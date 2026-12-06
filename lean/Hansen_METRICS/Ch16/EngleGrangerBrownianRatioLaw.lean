import Hansen_METRICS.Ch16.EngleGrangerBrownianRatioRecode
import Hansen_METRICS.Ch16.EngleGrangerBrownianFWL

noncomputable section

open Filter MeasureTheory Matrix
open scoped Topology ENNReal Matrix

namespace Hansen_METRICS.Ch16

private theorem egBrownianRatio_energy_aemeasurable {m : ℕ}
    {S : Matrix (Fin (m+1)) (Fin (m+1)) ℝ} {ν : Measure (UnitPath (m+1))}
    (hB : IsVectorBrownianPathLaw S ν) (trend : Bool) :
    AEMeasurable (fun p => scalarPathSquareIntegral (engleGrangerBrownianResidualPath trend p)) ν := by
  have hR : AEMeasurable (engleGrangerBrownianResidualPath trend) ν :=
    (measurable_snd.comp_aemeasurable (engleGranger_brownian_direction_path_aemeasurable hB trend))
  let F (n : ℕ) (p : UnitPath (m+1)) :=
    engleGrangerTrimmedLevelGrid n 0 (engleGrangerBrownianResidualPath trend p)
  have hF (n : ℕ) : AEMeasurable (F n) ν := by
    have h : Continuous (engleGrangerTrimmedLevelGrid n 0) := by
      unfold engleGrangerTrimmedLevelGrid
      apply continuous_const.mul
      apply continuous_finsetSum
      intro i _
      exact (lp.evalCLM ℝ (fun _ : UnitTime × Fin 1 => ℝ) ∞ (levelGridTime n (0+i),0)).continuous.pow 2
    exact h.measurable.comp_aemeasurable hR
  apply aemeasurable_of_tendsto_metrizable_ae atTop hF
  filter_upwards [engleGranger_brownian_residual_path_continuous_ae hB trend] with p hp
  exact engleGranger_trimmed_level_grid_tendsto tendsto_id
    (by simpa only [Nat.cast_zero,zero_div] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0)))
    tendsto_const_nhds hp

theorem engleGranger_covariance_brownian_ratio_aemeasurable {m : ℕ}
    {S : Matrix (Fin (m+1)) (Fin (m+1)) ℝ} {ν : Measure (UnitPath (m+1))}
    (hB : IsVectorBrownianPathLaw S ν) (trend : Bool) :
    AEMeasurable (engleGrangerCovarianceBrownianRatio S trend) ν := by
  let H := engleGrangerBrownianDirectionPath (m := m) trend
  let L (p : UnitPath (m+1)) := (H p).1 ⬝ᵥ (S *ᵥ (H p).1)
  have hH := engleGranger_brownian_direction_path_aemeasurable hB trend
  have hL : AEMeasurable L ν := by
    have h : Continuous (fun c : Fin (m+1) → ℝ => c ⬝ᵥ (S *ᵥ c)) := by
      simp only [Matrix.mulVec,dotProduct]
      apply continuous_finsetSum
      intro i _
      exact (continuous_apply i).mul (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j))
    exact h.measurable.comp_aemeasurable (measurable_fst.comp_aemeasurable hH)
  have hEnergy := egBrownianRatio_energy_aemeasurable hB trend
  have hChange := engleGranger_path_endpoint_change_continuous.measurable.comp_aemeasurable
    (measurable_snd.comp_aemeasurable hH)
  have hNumer := (hChange.sub hL).div (aemeasurable_const (b := (2:ℝ)))
  exact hNumer.div ((Real.continuous_sqrt.measurable.comp_aemeasurable hEnergy).mul
    (Real.continuous_sqrt.measurable.comp_aemeasurable hL))

private theorem egBrownianRatio_standard {m : ℕ} (trend : Bool) (p : UnitPath (m+1))
    (hp : ∀ j, Continuous (fun t : UnitTime => p (t,j)))
    (hG : IsUnit (engleGrangerFitLimit trend p).1.det) :
    engleGrangerCovarianceBrownianRatio 1 trend p = engleGrangerBrownianLimit trend p := by
  let z := engleGrangerBrownianDirectionPath trend p
  let v := (brownianCointegratingResidual trend p).2
  let b := (brownianCointegratingResidual trend p).1
  have h := engleGranger_brownian_fit_fwl trend p hp hG
  have hR : z.2 = v := h.1
  have hQ : z.1 ⬝ᵥ ((1 : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) *ᵥ z.1) = 1+∑ j : Fin m, (b j)^2 := by
    rw [Matrix.one_mulVec,dotProduct,Fin.sum_univ_succ]
    have h0 : z.1 0 = 1 := rfl
    have hTail (j : Fin m) : z.1 j.succ = -(b j) := h.2 j
    simp only [h0,one_mul,hTail,neg_mul_neg,pow_two]
  have hE : engleGrangerPathEndpointChange v =
      (unitPathCoordinate v 0 1)^2-(unitPathCoordinate v 0 0)^2 := by
    have hOne : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num
    have hZero : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num
    simp only [engleGrangerPathEndpointChange,engleGrangerLevelAtOne,engleGrangerLevelAtZero,
      unitPathCoordinate,dite_eq_left hOne,dite_eq_left hZero]
  unfold engleGrangerCovarianceBrownianRatio engleGrangerBrownianLimit
  change ((engleGrangerPathEndpointChange z.2-(z.1 ⬝ᵥ ((1 : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) *ᵥ z.1)))/2)/
    (Real.sqrt (scalarPathSquareIntegral z.2)*
      Real.sqrt (z.1 ⬝ᵥ ((1 : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) *ᵥ z.1))) = _
  rw [hR,hQ,hE]

/-- ECON Theorem 16.20. The Brownian ratio from the original spatial
covariance has the standard Phillips-Ouliaris law. -/
theorem engleGranger_covariance_brownian_ratio_standard_law {m : ℕ}
    {S : Matrix (Fin (m+1)) (Fin (m+1)) ℝ} {ν : Measure (UnitPath (m+1))}
    (hB : IsVectorBrownianPathLaw S ν) (hS : S.PosDef) (trend : Bool) :
    ∃ ν₁ : Measure (UnitPath (m+1)), IsVectorBrownianPathLaw 1 ν₁ ∧
      ν.map (engleGrangerCovarianceBrownianRatio S trend) = ν₁.map (engleGrangerBrownianLimit trend) := by
  obtain ⟨s,hs,b,T,hT,hWhite⟩ := engleGranger_exists_design_preserving_whitener hS
  let H := engleGrangerWhiteningMatrix s b T
  let L := brownianSpatialMap H
  let ν₁ := ν.map L
  have hB₁ : IsVectorBrownianPathLaw 1 ν₁ := by
    have h := vectorBrownianPathLaw_map_matrix hS.posSemidef hB H
    rwa [show H*S*Hᵀ = 1 from hWhite] at h
  refine ⟨ν₁,hB₁,?_⟩
  have hm : AEMeasurable (engleGrangerCovarianceBrownianRatio 1 trend) ν₁ :=
    engleGranger_covariance_brownian_ratio_aemeasurable hB₁ trend
  have hEq : ν.map (engleGrangerCovarianceBrownianRatio S trend) =
      ν₁.map (engleGrangerCovarianceBrownianRatio 1 trend) := by
    unfold ν₁
    rw [AEMeasurable.map_map_of_aemeasurable hm L.continuous.measurable.aemeasurable]
    apply Measure.map_congr
    filter_upwards [hB.continuous_paths,engleGranger_fit_limit_gram_isUnit_ae trend hB hS,
      brownian_ae_no_nonzero_affine_combination hB hS] with p hp hG hNo
    exact engleGranger_covariance_brownian_ratio_whitening trend p hp ((Matrix.isUnit_iff_isUnit_det _).mp hG) hNo hs b T hT hWhite
  rw [hEq]
  apply Measure.map_congr
  have hOne : (1 : Matrix (Fin (m+1)) (Fin (m+1)) ℝ).PosDef := Matrix.PosDef.one
  filter_upwards [hB₁.continuous_paths,engleGranger_fit_limit_gram_isUnit_ae trend hB₁ hOne] with p hp hG
  exact egBrownianRatio_standard trend p hp ((Matrix.isUnit_iff_isUnit_det _).mp hG)

end Hansen_METRICS.Ch16
