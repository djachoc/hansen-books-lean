import Hansen_METRICS.Ch16.EngleGrangerFittedScoreVarianceTransfer
import Hansen_METRICS.Ch16.EngleGrangerFittedMeasurability
import Hansen_METRICS.Ch16.EngleGrangerScoreStatisticReadout
import Hansen_METRICS.Ch16.EngleGrangerProjectionRate
import Hansen_METRICS.Ch16.EngleGrangerSampleScaling
import Hansen_METRICS.Ch16.EngleGrangerSchurWeakTransfer
import Hansen_METRICS.Ch16.EngleGrangerSieveLimit
import Hansen_METRICS.Ch16.EngleGrangerDirectionalWeightedLag

noncomputable section

open Filter MeasureTheory Matrix
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Topology ENNReal Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

set_option maxHeartbeats 4000000 in
/-- ECON Theorem 16.20. The actual residual ADF statistic with increasing
lag order has the standard Phillips-Ouliaris law. -/
theorem theorem_16_20 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (Y u : VectorSeries Ω (m+1)) (trend : Bool)
    (drift : EuclideanSpace ℝ (Fin (m+1))) {r : ℝ}
    (hM : StationaryMixingIncrements P u r) (hY : ∀ t, Measurable (Y t))
    (hDrift : trend = false → drift = 0)
    (hInc : ∀ t, ∀ᵐ ω ∂P, Y t ω - Y (t-1) ω = drift + u t ω)
    (hOmega : (seriesLongRunCovariance P u).PosDef)
    (U E : ℤ → TimeSeriesL2 P (m+1)) (theta : ℕ → Matrix (Fin (m+1)) (Fin (m+1)) ℝ)
    (hW : Assumption16_1 U E theta) (hU : ∀ t, U t =ᵐ[P] u t)
    (hAbs : Summable (fun j : ℕ => (j+1 : ℝ)^2 * ‖theta j‖))
    (hStable : ∀ z : ℂ, ‖z‖ ≤ 1 → IsUnit (∑' j, z^j • (theta j).map Complex.ofReal))
    (p : ℕ → ℕ) (hp : Tendsto p atTop atTop)
    (hOrder : Tendsto (fun (n : ℕ) => (p n : ℝ)^3/n) atTop (𝓝 0)) :
    ∃ ν : Measure (UnitPath (m+1)), IsVectorBrownianPathLaw 1 ν ∧
      WeakConvergesOuter (fun _ => P)
        (fun (n : ℕ) ω => adfStatistic (p n-1) (n-(p n-1)) .none
          (cointegratingResidual n trend (fun t => Y t ω)))
        (ν.map (engleGrangerBrownianLimit trend)) := by
  let q (n : ℕ) := p n-1
  let N (n : ℕ) := n-q n
  have hq : Tendsto q atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [hp.eventually_ge_atTop (k+1)] with n hn
    change k ≤ p n-1
    omega
  have hRate : Tendsto (fun n : ℕ => (q n:ℝ)^3/n) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => by positivity) _ hOrder
    intro n
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (Nat.sub_le _ _)) 3) (Nat.cast_nonneg _)
  have hQ := engleGranger_order_div_tendsto q hq hRate
  have hN : Tendsto N atTop atTop := engleGranger_trimmed_sample_tendsto_atTop q hQ
  let Z (t : ℤ) (ω : Ω) := Y t ω-(t:ℝ) • drift
  let c (n : ℕ) (ω : Ω) := engleGrangerFitResidualDirection
    (engleGrangerFitSolve (engleGrangerFitMoments Z trend n ω))
  let γ (n : ℕ) (ω : Ω) (h : ℤ) := engleGrangerDirectionAutocovariance P u (c n ω) h.natAbs
  let a (n : ℕ) (ω : Ω) := engleGrangerFinitePredictor (γ n ω) (q n)
  let F (n : ℕ) (ω : Ω) := 1-∑ j : Fin (q n), a n ω j
  let R (n : ℕ) (ω : Ω) := cointegratingResidual n trend (fun t => Y t ω)
  let s (n : ℕ) := ((n+1:ℕ):ℝ)⁻¹
  let X (n : ℕ) (ω : Ω) := adfLagMatrix (q n) (N n) (R n ω)
  let y (n : ℕ) (ω : Ω) := adfResponse (q n) (N n) (R n ω)
  let A (n : ℕ) (ω : Ω) := (X n ω)ᵀ*(X n ω)
  let aF (n : ℕ) (ω : Ω) := ((A n ω)⁻¹) *ᵥ ((X n ω)ᵀ *ᵥ y n ω)
  let S (n : ℕ) (ω : Ω) := engleGrangerIntegratedScore (q n) (N n) (s n) (R n ω)
  let v (n : ℕ) (ω : Ω) (j : Fin (q n)) := S n ω (j.val+1)
  let L (n : ℕ) (ω : Ω) := ∑' h : ℤ, γ n ω h
  let D (n : ℕ) (ω : Ω) := (n:ℝ)⁻¹*((R n ω n)^2-(R n ω 0)^2)
  let E₀ (n : ℕ) (ω : Ω) := (n:ℝ)⁻¹^2*(∑ t ∈ Finset.range (N n), (R n ω ((q n:ℤ)+t))^2)
  let M₀ (n : ℕ) (ω : Ω) := engleGrangerScalarMoments (n := N n) (q := q n) (R n ω) (s n)
  let W (n : ℕ) (ω : Ω) := ((M₀ n ω).1,(M₀ n ω).2.1/(F n ω),(M₀ n ω).2.2/(F n ω)^2)
  let V (n : ℕ) (ω : Ω) :=
    (s n*(y n ω ⬝ᵥ y n ω)-s n*(((X n ω)ᵀ *ᵥ y n ω) ⬝ᵥ aF n ω))/(F n ω)^2
  let C (n : ℕ) (ω : Ω) := (S n ω 0-∑ j : Fin (q n), aF n ω j*v n ω j)/(F n ω)
  let B (n : ℕ) (ω : Ω) := Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (q n+1) => |S n ω j.val|)
  let ρ (n : ℕ) := (n:ℝ)*s n
  let τ (n : ℕ) := (N n:ℝ)⁻¹*(s n)⁻¹
  have hρ : Tendsto ρ atTop (𝓝 1) := engleGranger_sample_ratio_tendsto_one
  have hτ : Tendsto τ atTop (𝓝 1) := by
    convert engleGranger_trimmed_sample_ratio_tendsto_one q hQ using 1
    funext n
    simp only [τ,N,s,inv_inv,div_eq_mul_inv,mul_comm]
  have hs (n : ℕ) : 0 < s n := by dsimp [s]; positivity
  have hWΓ := engleGranger_wold_lag_covariance_weighted u U E theta hW hU hAbs
  have hL (n : ℕ) (ω : Ω) :
      L n ω = engleGrangerDirectionLongRun (seriesLongRunCovariance P u) (c n ω) :=
    engleGranger_direction_autocovariance_tsum_eq_longRun hM hWΓ (c n ω)
  have hGain := engleGranger_fitted_population_gain_guard Y u trend drift hM hY hInc hOmega
    U E theta hW hU hAbs hStable q hq
  have hF (n : ℕ) (ω : Ω) : 0 < F n ω := hGain.1 n ω
  obtain ⟨ν,hB,hBMe,hObs⟩ :=
    engleGranger_fitted_level_moments_weak Y u trend drift hM hY hDrift hInc hOmega q hQ
  let _ : IsProbabilityMeasure ν := hB.probability
  let J := engleGrangerBrownianLevelMoments (m := m) trend
  let _ : IsProbabilityMeasure (ν.map J) := (Measure.isProbabilityMeasure_map_iff hBMe).2 inferInstance
  let g (z : (Fin (m+1) → ℝ) × ℝ × ℝ) :=
    let L := engleGrangerDirectionLongRun (seriesLongRunCovariance P u) z.1
    (z.2.2,(z.2.1-L)/2,L)
  have hCg : Continuous g := by
    have hL' : Continuous (fun z : (Fin (m+1) → ℝ) × ℝ × ℝ =>
        engleGrangerDirectionLongRun (seriesLongRunCovariance P u) z.1) :=
      (engleGranger_direction_longRun_continuous (seriesLongRunCovariance P u)).comp continuous_fst
    exact continuous_snd.snd.prodMk (((continuous_snd.fst.sub hL').div_const 2).prodMk hL')
  have hMeL : AEMeasurable (engleGrangerCovarianceSchurMoments (seriesLongRunCovariance P u) trend) ν :=
    hCg.measurable.comp_aemeasurable hBMe
  have hEqLaw : (ν.map J).map g = ν.map (engleGrangerCovarianceSchurMoments (seriesLongRunCovariance P u) trend) := by
    rw [AEMeasurable.map_map_of_aemeasurable hCg.measurable.aemeasurable hBMe]
    rfl
  have hApprox : WeakConvergesOuter (fun _ => P) (fun n ω => (E₀ n ω,(D n ω-L n ω)/2,L n ω))
      (ν.map (engleGrangerCovarianceSchurMoments (seriesLongRunCovariance P u) trend)) := by
    have h := hObs.map g hCg hCg.measurable.aemeasurable
    rw [hEqLaw] at h
    change WeakConvergesOuter (fun _ => P) (fun n ω => g (c n ω,D n ω,E₀ n ω)) _ at h
    simpa only [g,hL] using h
  let _ : IsProbabilityMeasure (ν.map (engleGrangerCovarianceSchurMoments
      (seriesLongRunCovariance P u) trend)) := (Measure.isProbabilityMeasure_map_iff hMeL).2 inferInstance
  have hD : ADFBoundedInProb P D := johansen_bounded_of_outer_weak
    (hObs.map (fun z : (Fin (m+1) → ℝ) × ℝ × ℝ => z.2.1) continuous_snd.fst
      continuous_snd.fst.measurable.aemeasurable)
  have hE₀ : ADFBoundedInProb P E₀ := johansen_bounded_of_outer_weak
    (hObs.map (fun z : (Fin (m+1) → ℝ) × ℝ × ℝ => z.2.2) continuous_snd.snd
      continuous_snd.snd.measurable.aemeasurable)
  have hLbound : ADFBoundedInProb P L := johansen_bounded_of_outer_weak
    (hApprox.map (fun z : ℝ × ℝ × ℝ => z.2.2) continuous_snd.snd
      continuous_snd.snd.measurable.aemeasurable)
  have hCons := engleGranger_fitted_gain_adjusted_score_variance_consistent (P := P) (m := m)
    Y u trend drift hM hY hDrift hInc hOmega
    U E theta hW hU hAbs hStable q hq hRate
  have hBcap : ADFBoundedInProb P B := hCons.2.2
  have hInv := engleGranger_fitted_lag_inverse_boundedInProb (P := P) (m := m)
    Y u trend drift hM hY hDrift hInc hOmega
    U E theta hW hU hAbs hStable q hq hRate
  change ADFBoundedInProb P (fun n ω => ‖((n:ℝ)⁻¹ • A n ω)⁻¹‖) at hInv
  have hVcap (n : ℕ) (ω : Ω) (j : Fin (q n)) : |v n ω j| ≤ B n ω := by
    change |S n ω j.succ.val| ≤ (Finset.univ : Finset (Fin (q n+1))).sup'
      Finset.univ_nonempty (fun i : Fin (q n+1) => |S n ω i.val|)
    exact Finset.le_sup' (s := Finset.univ) (fun i : Fin (q n+1) => |S n ω i.val|)
      (Finset.mem_univ j.succ)
  have hProj := engleGranger_lag_level_projection_tendstoInMeasure (P := P) (q := q) A v B hQ hInv hBcap hVcap
  have hReadout (n : ℕ) (ω : Ω) :
      M₀ n ω =
        ((s n)^2*(∑ t ∈ Finset.range (N n), (R n ω ((q n:ℤ)+t))^2)-v n ω ⬝ᵥ ((A n ω)⁻¹ *ᵥ v n ω),
          S n ω 0-∑ j : Fin (q n), aF n ω j*v n ω j,
          τ n*(s n*(y n ω ⬝ᵥ y n ω)-s n*(((X n ω)ᵀ *ᵥ y n ω) ⬝ᵥ aF n ω))) :=
    engleGranger_schur_integrated_score_readout (q := q n) (N := N n) (s := s n) (R n ω) (hs n).ne'
  have h₁ : TendstoInMeasure P (fun n ω => (W n ω).1-E₀ n ω) atTop (fun _ => 0) := by
    have hscale := engleGranger_tendstoInMeasure_one_scale_error (fun n => (ρ n)^2)
      (by simpa only [one_pow] using hρ.pow 2) E₀ hE₀
    have h := adf_tendstoInMeasure_zero_add hscale
      (adf_tendstoInMeasure_zero_mul (adf_boundedInProb_const (-1)) hProj)
    refine TendstoInMeasure.congr' ?_ EventuallyEq.rfl h
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    refine ae_of_all _ fun ω => ?_
    have he : (ρ n)^2 * E₀ n ω = (s n)^2 * ∑ t ∈ Finset.range (N n), (R n ω ((q n:ℤ)+t))^2 := by
      unfold ρ E₀
      rw [mul_pow,← mul_assoc]
      rw [show (n:ℝ)^2*(s n)^2*((n:ℝ)⁻¹)^2 = (s n)^2 by
        rw [mul_right_comm,← mul_pow,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'),one_pow,one_mul]]
    change (ρ n)^2*E₀ n ω-E₀ n ω+(-1)*(v n ω ⬝ᵥ ((A n ω)⁻¹ *ᵥ v n ω)) =
      (M₀ n ω).1-E₀ n ω
    rw [he,hReadout]
    dsimp only
    ring
  have h₂ : TendstoInMeasure P (fun n ω => (W n ω).2.1-(D n ω-L n ω)/2) atTop (fun _ => 0) := by
    have hScale := engleGranger_tendstoInMeasure_one_scale_error ρ hρ D hD
    have h := adf_tendstoInMeasure_zero_add hCons.1
      (adf_tendstoInMeasure_zero_mul (adf_boundedInProb_const (1/2)) hScale)
    refine TendstoInMeasure.congr' ?_ EventuallyEq.rfl h
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    refine ae_of_all _ fun ω => ?_
    have he : ρ n*D n ω = s n*((R n ω n)^2-(R n ω 0)^2) := by
      unfold ρ D
      rw [← mul_assoc,mul_right_comm (n:ℝ),mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'),one_mul]
    change C n ω-(s n*((R n ω n)^2-(R n ω 0)^2)-L n ω)/2 + (1/2)*(ρ n*D n ω-D n ω) =
      (M₀ n ω).2.1/(F n ω)-(D n ω-L n ω)/2
    rw [he,hReadout]
    dsimp only [C,v]
    ring
  have h₃ : TendstoInMeasure P (fun n ω => (W n ω).2.2-L n ω) atTop (fun _ => 0) := by
    have hV : ADFBoundedInProb P V := by
      apply ((adf_boundedInProb_of_tendstoInMeasure hCons.2.1).add hLbound).mono
      refine Eventually.of_forall fun n => ae_of_all _ fun ω => ?_
      have h : V n ω-L n ω+L n ω = V n ω := sub_add_cancel _ _
      rw [h]
    have hScale := engleGranger_tendstoInMeasure_one_scale_error τ hτ V hV
    have h := adf_tendstoInMeasure_zero_add hCons.2.1 hScale
    refine TendstoInMeasure.congr (fun n => ae_of_all _ fun ω => ?_) EventuallyEq.rfl h
    change V n ω-L n ω+(τ n*V n ω-V n ω) = (M₀ n ω).2.2/(F n ω)^2-L n ω
    rw [hReadout]
    dsimp only [V]
    ring
  have hJoint : WeakConvergesOuter (fun _ => P) W
      (ν.map (engleGrangerCovarianceSchurMoments (seriesLongRunCovariance P u) trend)) :=
    engleGranger_joint_schur_outer_weak_transfer hApprox h₁ h₂ h₃
  have hWread (n : ℕ) : Measurable (W n) := by
    have hZ (t : ℤ) : Measurable (Z t) := (hY t).sub measurable_const
    have hc : Measurable (c n) := measurable_fst.comp
      (engleGranger_sample_direction_path_measurable Z trend hZ n)
    have hγ (h : ℤ) : Measurable (fun ω => γ n ω h) :=
      (engleGranger_direction_autocovariance_measurable u hM.measurable h.natAbs).comp hc
    have ha := engleGranger_finite_predictor_measurable (γ n) hγ (q n)
    have hF' : Measurable (F n) := measurable_const.sub (Finset.measurable_sum _ fun j _ =>
      (measurable_pi_apply j).comp ha)
    have hM₀ := engleGranger_sample_schur_measurable (R n)
      (fun t => engleGranger_cointegrating_residual_measurable Y hY trend n t) (N n) (q n) (s n)
    exact hM₀.fst.prodMk ((hM₀.snd.fst.div hF').prodMk (hM₀.snd.snd.div (hF'.pow_const 2)))
  have hRank := engleGranger_fitted_lag_rank_tendsto Y u trend drift hM hY hDrift hInc hOmega U E theta
    hW hU hAbs hStable q hq hRate
  exact engleGranger_adf_weak_of_covariance_schur_moments hB hOmega trend R q N hN s hs F hF
    hRank hMeL hWread hJoint

end Hansen_METRICS.Ch16
