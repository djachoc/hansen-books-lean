import Hansen_METRICS.Ch16.EngleGrangerP1Sample
import Hansen_METRICS.Ch16.ForwardProbabilityTransfer
import Hansen_METRICS.Ch16.CointegratingVaryingReadout
import Hansen_METRICS.Ch16.ADFProbabilityTools

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Matrix
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace Hansen_METRICS.Ch16

abbrev EngleGrangerP1PathInput (m : ℕ) := (Fin m → ℝ) × ℝ × ℝ × ℝ

private abbrev P1Input (m : ℕ) := EngleGrangerP1PathInput m × (Matrix (Fin (m+1)) (Fin (m+1)) ℝ × ℝ)

private def P1Q {m : ℕ} (z : P1Input m) := engleGrangerP1Variance z.1.1 z.2.1
private def P1S {m : ℕ} (z : P1Input m) := (z.1.2.2.1^2-z.1.2.1^2-P1Q z)/2
private def P1D {m : ℕ} (z : P1Input m) := P1Q z*z.1.2.2.2-z.2.2*(P1S z)^2
private def P1R {m : ℕ} (z : P1Input m) := P1S z / Real.sqrt (P1D z)

private theorem P1Q_continuous {m : ℕ} : Continuous (P1Q (m := m)) :=
  continuous_engleGrangerP1_variance.comp
    ((continuous_fst.fst : Continuous (fun z : P1Input m => z.1.1)).prodMk continuous_snd.fst)

private theorem P1S_continuous {m : ℕ} : Continuous (P1S (m := m)) :=
  (((continuous_fst.snd.snd.fst.pow 2).sub (continuous_fst.snd.fst.pow 2)).sub P1Q_continuous).div_const 2

private theorem P1D_continuous {m : ℕ} : Continuous (P1D (m := m)) :=
  (P1Q_continuous.mul continuous_fst.snd.snd.snd).sub
    (continuous_snd.snd.mul (P1S_continuous.pow 2))

private theorem P1R_measurable {m : ℕ} : Measurable (P1R (m := m)) :=
  P1S_continuous.measurable.div (Real.continuous_sqrt.measurable.comp P1D_continuous.measurable)

private theorem engleGrangerP1_joint_limit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ}
    (ν : Measure (UnitPath (m+1))) [IsProbabilityMeasure ν]
    (Z : ℕ → Ω → EngleGrangerP1PathInput m) (L : UnitPath (m+1) → EngleGrangerP1PathInput m)
    (hL : AEMeasurable L ν) (hZ : WeakConvergesOuter (fun _ => P) Z (ν.map L))
    (G : ℕ → Ω → Matrix (Fin (m+1)) (Fin (m+1)) ℝ × ℝ)
    (c : Matrix (Fin (m+1)) (Fin (m+1)) ℝ × ℝ)
    (hG : TendstoInMeasure P G atTop (fun _ => c)) :
    WeakConvergesOuter (fun _ => P) (fun n ω => ((Z n ω,G n ω) : P1Input m))
      (ν.map (fun p => ((L p,c) : P1Input m))) := by
  let : IsProbabilityMeasure (ν.map L) := (Measure.isProbabilityMeasure_map_iff hL).2 inferInstance
  have hEmbed : Measurable (fun z : EngleGrangerP1PathInput m => (z,c)) := measurable_id.prodMk measurable_const
  have h := forward_append_inMeasure hZ hG
  rw [AEMeasurable.map_map_of_aemeasurable hEmbed.aemeasurable hL] at h
  exact h
set_option maxHeartbeats 2500000 in
/-- ECON Theorem 16.20. For p=1, the fitted intercept-only residual moments and the contemporaneous
covariance determine the limiting Engle-Granger statistic. -/
theorem engleGrangerP1_limit_from_path_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (Y u : VectorSeries Ω (m+1)) {r : ℝ}
    (hM : StationaryMixingIncrements P u r)
    (hInc : ∀ t, ∀ᵐ ω ∂P, Y t ω-Y (t-1) ω = u t ω)
    (hCov : seriesLagCovariance P u 0 = 1)
    (ν : Measure (UnitPath (m+1))) [IsProbabilityMeasure ν]
    (Z : ℕ → Ω → EngleGrangerP1PathInput m) (L : UnitPath (m+1) → EngleGrangerP1PathInput m)
    (hL : AEMeasurable L ν)
    (hPos : ∀ᵐ p ∂ν, 0 < (L p).2.2.2)
    (hZ : WeakConvergesOuter (fun _ => P) Z (ν.map L))
    (hZsample : ∀ n ω,
      let R := cointegratingResidual n false (fun t => Y t ω)
      Z n ω = (fun j => cointegratingCoefficient n false (fun t => Y t ω) (Sum.inr j),
        (Real.sqrt n)⁻¹*R 0, (Real.sqrt n)⁻¹*R n, ((n : ℝ)^2)⁻¹*∑ i : Fin n, (R i.val)^2))
    (hLBrownian : ∀ p,
      let (b,v) := brownianCointegratingResidual false p
      L p = (b, unitPathCoordinate v 0 0, unitPathCoordinate v 0 1, scalarPathSquareIntegral v))
    (hStatMeas : ∀ n, Measurable (fun ω => adfStatistic 0 n .none
      (cointegratingResidual n false (fun t => Y t ω)))) :
    WeakConvergesOuter (fun _ => P)
      (fun n ω => adfStatistic 0 n .none (cointegratingResidual n false (fun t => Y t ω)))
      (ν.map (engleGrangerBrownianLimit false)) := by
  let c : Matrix (Fin (m+1)) (Fin (m+1)) ℝ × ℝ := (1,0)
  let G (n : ℕ) (ω : Ω) : Matrix (Fin (m+1)) (Fin (m+1)) ℝ × ℝ :=
    (cointegratingContemporaryProduct u n ω,(n : ℝ)⁻¹)
  let K (p : UnitPath (m+1)) : P1Input m := (L p,c)
  let X (n : ℕ) (ω : Ω) : P1Input m := (Z n ω,G n ω)
  have hInv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero : Tendsto (fun s : ℝ => s⁻¹) atTop (𝓝 0)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hnProb : TendstoInMeasure P (fun (n : ℕ) (_ : Ω) => (n : ℝ)⁻¹) atTop (fun _ => 0) :=
    tendstoInMeasure_of_tendsto_ae (fun _ => measurable_const.aestronglyMeasurable) (Eventually.of_forall fun _ => hInv)
  have hMean := cointegrating_contemporary_product_tendsto hM
  rw [hCov] at hMean
  have hG : TendstoInMeasure P G atTop (fun _ => c) :=
    adf_tendstoInMeasure_prod hMean hnProb
  have hK : AEMeasurable K ν := hL.prodMk aemeasurable_const
  let : IsProbabilityMeasure (ν.map K) := (Measure.isProbabilityMeasure_map_iff hK).2 inferInstance
  have hX : WeakConvergesOuter (fun _ => P) X (ν.map K) :=
    engleGrangerP1_joint_limit ν Z L hL hZ G c hG
  have hDpos : ∀ᵐ z ∂ν.map K, 0 < P1D z := by
    apply (ae_map_iff hK (measurableSet_lt measurable_const P1D_continuous.measurable)).2
    filter_upwards [hPos] with p hp
    have hQpos : 0 < 1 + ∑ j : Fin m, ((L p).1 j)^2 := by positivity
    simpa only [P1D,P1Q,K,c,engleGrangerP1_variance_identity, zero_mul, sub_zero] using mul_pos hQpos hp
  have hCont : ∀ᵐ z ∂ν.map K, ContinuousAt P1R z := by
    filter_upwards [hDpos] with z hz
    exact P1S_continuous.continuousAt.div
      (Real.continuous_sqrt.continuousAt.comp P1D_continuous.continuousAt) (Real.sqrt_pos.2 hz).ne'
  have hSample : ∀ᶠ n in atTop,
      (fun ω => adfStatistic 0 n .none (cointegratingResidual n false (fun t => Y t ω)))
        =ᵐ[P] P1R ∘ X n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    filter_upwards [ae_all_iff.mpr hInc] with ω hω
    let R := cointegratingResidual n false (fun t => Y t ω)
    have hE := engleGrangerP1_residual_increment_mean n Y u ω hω
    change adfStatistic 0 n .none R = P1R (Z n ω,G n ω)
    rw [engleGrangerP1_statistic_readout hn, hZsample n ω]
    change _ = engleGrangerP1Readout _ _ _ _ _
    rw [hE]
    rfl
  have hWeak := outer_weakConverges_varying_readout hX P1R_measurable.aemeasurable hStatMeas hSample (by
    filter_upwards [hCont] with z hz
    intro n x hn hx
    exact hz.tendsto.comp hx)
  rw [AEMeasurable.map_map_of_aemeasurable P1R_measurable.aemeasurable hK] at hWeak
  have hLimit : ν.map (P1R ∘ K) = ν.map (engleGrangerBrownianLimit false) := by
    apply Measure.map_congr
    filter_upwards with p
    let b := (brownianCointegratingResidual false p).1
    let v := (brownianCointegratingResidual false p).2
    have hLb : L p = (b, unitPathCoordinate v 0 0, unitPathCoordinate v 0 1, scalarPathSquareIntegral v) :=
      hLBrownian p
    have hN : 0 ≤ 1 + ∑ j : Fin m, (b j)^2 := by positivity
    change P1R (L p,c) = _
    rw [hLb]
    change engleGrangerP1Readout _ _ _ (engleGrangerP1Variance b 1) 0 = _
    rw [engleGrangerP1_variance_identity]
    simp only [engleGrangerP1Readout,zero_mul,sub_zero,engleGrangerBrownianLimit,b,v]
    rw [Real.sqrt_mul hN,mul_comm (Real.sqrt (1+_))]
  rwa [hLimit] at hWeak

/-- ECON Theorem 16.20. In the standardized white-increment benchmark, the long-run and
contemporaneous covariance matrices both equal the identity. -/
theorem engleGrangerP1_longRunCovariance_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℕ} (u : VectorSeries Ω m)
    (hZero : seriesLagCovariance P u 0 = 1)
    (hWhite : ∀ t : ℤ, t ≠ 0 → seriesLagCovariance P u t = 0) :
    seriesLongRunCovariance P u = 1 := by
  unfold seriesLongRunCovariance
  rw [tsum_eq_single 0 hWhite, hZero]
end Hansen_METRICS.Ch16
