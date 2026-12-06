import Hansen_METRICS.Ch07.DeltaWaldAndLeverage
import Hansen_METRICS.Ch16.JohansenBrownianSpatialScore
import Hansen_METRICS.Ch16.JohansenTraceSpatial
import Hansen_METRICS.Ch16.VARGridMoments
import Hansen_METRICS.Ch16.VARInnovationLinear

/-! Standard Brownian trace readout for the no-deterministic Johansen model. -/

noncomputable section

open Matrix Filter MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal MatrixOrder

namespace Hansen_METRICS.Ch16

private theorem johansen_path_gram_aemeasurable {m : ℕ} {nu : Measure (UnitPath m)}
    {S : Matrix (Fin m) (Fin m) ℝ} (hB : IsVectorBrownianPathLaw S nu) :
    AEMeasurable (fun w : UnitPath m => unitPathCrossMoment w w) nu :=
  (aestronglyMeasurable_of_tendsto_ae _
    (fun n => (show Continuous (vectorVARLeftGridGram (m:=m) n) from by
      apply continuous_matrix
      intro i j
      apply continuous_const.mul
      exact continuous_finsetSum _ fun t _ =>
        (lp.evalCLM ℝ (fun _ : UnitTime × Fin m => ℝ) ∞ (unitTimeGrid n t.castSucc,i)).continuous.mul
        (lp.evalCLM ℝ (fun _ : UnitTime × Fin m => ℝ) ∞ (unitTimeGrid n t.castSucc,j)).continuous
    ).measurable.aestronglyMeasurable)
    (hB.continuous_paths.mono fun w hw =>
      vectorVAR_left_grid_gram_tendsto tendsto_id tendsto_const_nhds hw)).aemeasurable

set_option maxHeartbeats 850000 in
/-- ECON Theorem 16.22. In the no-deterministic model, the integrated Gram and the projected
innovation score have the usual standard-Brownian trace law. The choice
of coordinates on the common-trend space cancels from the statistic. -/
theorem johansen_standard_projected_trace {m d : ℕ} {nu : Measure (UnitPath m)}
    {Sigma : Matrix (Fin m) (Fin m) ℝ} (hSigma : Sigma.PosDef)
    (hB : IsVectorBrownianPathLaw Sigma nu)
    (P : Matrix (Fin m) (Fin d) ℝ) (hP : P.rank = d)
    (N : Matrix (Fin d) (Fin d) ℝ) (hN : IsUnit N)
    (J : UnitPath m → Matrix (Fin m) (Fin m) ℝ)
    (hJ : TendstoInMeasure nu (fun n w => unitForwardSum n w w) atTop J) :
    let L := N*Pᵀ
    let V := Pᵀ*Sigma*P
    ∃ rho : Measure (UnitPath d), IsVectorBrownianPathLaw 1 rho ∧
      ∃ K : UnitPath d → Matrix (Fin d) (Fin d) ℝ, Measurable K ∧
        TendstoInMeasure rho (fun n w => unitForwardSum n w w) atTop K ∧
        nu.map (fun w =>
          ((L*unitPathCrossMoment w w*Lᵀ)⁻¹ * ((L*J w*P)*V⁻¹*(L*J w*P)ᵀ)).trace)
          = rho.map (fun w => ((K w)ᵀ*(unitPathCrossMoment w w)⁻¹*K w).trace) := by
  intro L V
  have hV : V.PosDef := by
    simpa only [V,Matrix.conjTranspose_eq_transpose_of_trivial] using
      hSigma.conjTranspose_mul_mul_same ((Ch07.matrix_rank_eq_iff_injective_mulVec _).mp hP)
  let F := (CFC.sqrt V)⁻¹
  have hF : IsUnit F := by
    obtain ⟨hU,_,_,_⟩ := vectorVAR_covariance_whiten hV
    exact Matrix.isUnit_nonsing_inv_iff.mpr hU
  have hFW : F*V*Fᵀ = 1 := by
    obtain ⟨_,_,_,hW⟩ := vectorVAR_covariance_whiten hV
    exact hW
  let A := F*Pᵀ
  let T := brownianSpatialMap A
  let rho := nu.map T
  obtain ⟨hR,K,hK,hKL,hKpull⟩ := johansen_brownian_forward_spatial hSigma.posSemidef hB A J hJ
  have hAR : A*Sigma*Aᵀ = 1 := by
    rw [show A*Sigma*Aᵀ = F*V*Fᵀ by
      simp only [A,V,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc],hFW]
  have hB' : IsVectorBrownianPathLaw 1 rho := hAR ▸ hR
  refine ⟨rho,hB',K,hK,hKL,?_⟩
  let readout (w : UnitPath d) := ((K w)ᵀ*(unitPathCrossMoment w w)⁻¹*K w).trace
  have hQ := johansen_path_gram_aemeasurable hB'
  have hi : Measurable (Inv.inv : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
    exact continuous_id.matrix_det.measurable.inv.mul
      (((continuous_apply j).comp (continuous_apply i)).comp continuous_id.matrix_adjugate).measurable
  have hKt := continuous_id.matrix_transpose.measurable.comp hK
  have hr := (hKt.aemeasurable.mul (hi.comp_aemeasurable hQ)).mul hK.aemeasurable
  have ht : Continuous (Matrix.trace : Matrix (Fin d) (Fin d) ℝ → ℝ) := by
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp (continuous_apply i)
  have hm : AEMeasurable readout rho := ht.measurable.comp_aemeasurable hr
  change _ = (nu.map T).map readout
  rw [AEMeasurable.map_map_of_aemeasurable hm T.continuous.measurable.aemeasurable]
  apply Measure.map_congr
  filter_upwards [hB.continuous_paths,hKpull] with w hc hKp
  let G := Pᵀ*unitPathCrossMoment w w*P
  let W := Pᵀ*J w*P
  have hLG : L*unitPathCrossMoment w w*Lᵀ = N*G*Nᵀ := by
    simp only [L,G,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]
  have hLJ : L*J w*P = N*W := by simp only [L,W,Matrix.mul_assoc]
  have hStdG : unitPathCrossMoment (T w) (T w) = F*G*Fᵀ := by
    rw [vectorVAR_path_gram_spatial A hc]
    simp only [A,G,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]
  have hStdJ : K (T w) = F*W*Fᵀ := by
    change K (T w) = A*J w*Aᵀ at hKp
    rw [hKp]
    simp only [A,W,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]
  have hLeft := johansen_trace_spatial_invariant G N V (1 : Matrix (Fin d) (Fin d) ℝ) W hN isUnit_one
  have hRight := johansen_trace_spatial_invariant G F V F W hF hF
  simp only [Matrix.transpose_one,Matrix.mul_one,Matrix.one_mul] at hLeft
  rw [hFW,inv_one,Matrix.mul_one] at hRight
  change (((L*unitPathCrossMoment w w*Lᵀ)⁻¹) * ((L*J w*P)*V⁻¹*(L*J w*P)ᵀ)).trace =
    ((K (T w))ᵀ*(unitPathCrossMoment (T w) (T w))⁻¹*K (T w)).trace
  rw [hLG,hLJ,hLeft,← hRight,hStdG,hStdJ]
  simpa only [Matrix.mul_assoc] using Matrix.trace_mul_cycle' ((F*G*Fᵀ)⁻¹) (F*W*Fᵀ) (F*W*Fᵀ)ᵀ

end Hansen_METRICS.Ch16
