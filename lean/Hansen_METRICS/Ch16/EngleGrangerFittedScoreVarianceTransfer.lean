import Hansen_METRICS.Ch16.EngleGrangerFittedIntegratedScore
import Hansen_METRICS.Ch16.EngleGrangerFittedLevelMoments
import Hansen_METRICS.Ch16.EngleGrangerFittedFeasiblePredictorL1
import Hansen_METRICS.Ch16.EngleGrangerFittedGainGuard
import Hansen_METRICS.Ch16.EngleGrangerFiniteFilterScore
import Hansen_METRICS.Ch16.EngleGrangerGainMomentTransfer
import Hansen_METRICS.Ch16.JohansenMixedTightness

noncomputable section

open Filter MeasureTheory Matrix
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Topology ENNReal Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

set_option maxHeartbeats 3000000 in
/-- ECON Theorem 16.20. The actual fitted sieve score and its innovation
variance, divided by the population finite-predictor gain and its square,
have the endpoint and directional long-run covariance approximations. -/
theorem engleGranger_fitted_gain_adjusted_score_variance_consistent {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ}
    (Y u : VectorSeries Ω (m+1)) (trend : Bool)
    (drift : EuclideanSpace ℝ (Fin (m+1))) {r : ℝ}
    (hM : StationaryMixingIncrements P u r) (hY : ∀ t, Measurable (Y t))
    (hDrift : trend = false → drift = 0)
    (hInc : ∀ t, ∀ᵐ ω ∂P, Y t ω-Y (t-1) ω = drift+u t ω)
    (hΩ : (seriesLongRunCovariance P u).PosDef)
    (U E : ℤ → TimeSeriesL2 P (m+1)) (θ : ℕ → Matrix (Fin (m+1)) (Fin (m+1)) ℝ)
    (hW : Assumption16_1 U E θ) (hU : ∀ t, U t =ᵐ[P] u t)
    (hAbs : Summable (fun j : ℕ => (j+1:ℝ)^2*‖θ j‖))
    (hStable : ∀ z : ℂ, ‖z‖ ≤ 1 → IsUnit (∑' j, z^j • (θ j).map Complex.ofReal))
    (q : ℕ → ℕ) (hq : Tendsto q atTop atTop)
    (hRate : Tendsto (fun n : ℕ => (q n:ℝ)^3/n) atTop (𝓝 0)) :
    let Z (t : ℤ) (ω : Ω) := Y t ω-(t:ℝ) • drift
    let c (n : ℕ) (ω : Ω) := engleGrangerFitResidualDirection
      (engleGrangerFitSolve (engleGrangerFitMoments Z trend n ω))
    let γ (n : ℕ) (ω : Ω) (h : ℤ) := engleGrangerDirectionAutocovariance P u (c n ω) h.natAbs
    let a (n : ℕ) (ω : Ω) := engleGrangerFinitePredictor (γ n ω) (q n)
    let F (n : ℕ) (ω : Ω) := 1-∑ j : Fin (q n), a n ω j
    let R (n : ℕ) (ω : Ω) := cointegratingResidual n trend (fun t => Y t ω)
    let s (n : ℕ) := ((n+1:ℕ):ℝ)⁻¹
    let X (n : ℕ) (ω : Ω) := adfLagMatrix (q n) (n-q n) (R n ω)
    let y (n : ℕ) (ω : Ω) := adfResponse (q n) (n-q n) (R n ω)
    let aF (n : ℕ) (ω : Ω) := (((X n ω)ᵀ*(X n ω))⁻¹) *ᵥ ((X n ω)ᵀ *ᵥ y n ω)
    let L (n : ℕ) (ω : Ω) := ∑' h : ℤ, γ n ω h
    let S (n : ℕ) (ω : Ω) := engleGrangerIntegratedScore (q n) (n-q n) (s n) (R n ω)
    TendstoInMeasure P (fun n ω =>
      (S n ω 0-∑ j : Fin (q n), aF n ω j*S n ω (j.val+1))/(F n ω) -
        (s n*((R n ω n)^2-(R n ω 0)^2)-L n ω)/2) atTop (fun _ => 0) ∧
    TendstoInMeasure P (fun n ω =>
      (s n*(y n ω ⬝ᵥ y n ω)-s n*(((X n ω)ᵀ *ᵥ y n ω) ⬝ᵥ aF n ω))/(F n ω)^2 -
        L n ω) atTop (fun _ => 0) ∧
    ADFBoundedInProb P (fun n ω => Finset.univ.sup' Finset.univ_nonempty
      (fun j : Fin (q n+1) => |S n ω j.val|)) := by
  intro Z c γ a F R s X y aF L S
  let D (n : ℕ) (ω : Ω) := s n*((R n ω n)^2-(R n ω 0)^2)
  let b (n : ℕ) (ω : Ω) := (D n ω-γ n ω 0)/2
  let T (n : ℕ) (ω : Ω) (j : ℕ) := b n ω+∑ k ∈ Finset.range j, γ n ω (k:ℤ)
  let H (n : ℕ) (ω : Ω) := Finset.univ.sup' Finset.univ_nonempty
    (fun j : Fin (q n+1) => |S n ω j.val-T n ω j.val|)
  let V (n : ℕ) (ω : Ω) := γ n ω 0-∑ j : Fin (q n), a n ω j*γ n ω ((j.val:ℤ)+1)
  let f (n : ℕ) (ω : Ω) := engleGrangerBilateralFiniteFilter (a n ω)
  have hH : TendstoInMeasure P H atTop (fun _ => 0) := by
    have h := engleGranger_fitted_integrated_score_uniform (P := P) (m := m) Y u trend drift
      hM hY hDrift hInc hΩ q hq hRate
    change TendstoInMeasure P H atTop (fun _ => 0) at h
    exact h
  have hHerr (n : ℕ) (ω : Ω) (j : Fin (q n+1)) :
      |S n ω j.val-T n ω j.val| ≤ H n ω := by
    change |S n ω j.val-T n ω j.val| ≤ (Finset.univ : Finset (Fin (q n+1))).sup'
      Finset.univ_nonempty (fun i : Fin (q n+1) => |S n ω i.val-T n ω i.val|)
    exact Finset.le_sup' (s := Finset.univ) (fun i : Fin (q n+1) => |S n ω i.val-T n ω i.val|)
      (Finset.mem_univ j)
  have hCdiff := engleGranger_fitted_residual_predictor_l1_consistent (P := P) (m := m)
    Y u trend drift hM hY hDrift hInc hΩ U E θ hW hU hAbs hStable q hq hRate
  change TendstoInMeasure P (fun n ω => ∑ j, |aF n ω j-a n ω j|) atTop (fun _ => 0) at hCdiff
  have hGain := engleGranger_fitted_population_gain_guard (P := P) (m := m) Y u trend drift
    hM hY hInc hΩ U E θ hW hU hAbs hStable q hq
  change (∀ n ω, 0 < F n ω) ∧ ADFBoundedInProb P (fun n ω => (F n ω)⁻¹) ∧
    TendstoInMeasure P (fun n ω => V n ω-(F n ω)^2*L n ω) atTop (fun _ => 0) at hGain
  have hTail := engleGranger_fitted_filter_covariance_tail_and_l1 Y u trend drift hM hY hInc hΩ
    U E θ hW hU hAbs hStable q hq
  have hFeas : ADFBoundedInProb P (fun n ω => ∑ j, |aF n ω j|) := by
    have hh := hTail.2.add (adf_boundedInProb_of_tendstoInMeasure hCdiff)
    apply hh.mono
    refine Eventually.of_forall fun n => ae_of_all _ fun ω => ?_
    have he : (∑' j : ℤ, |f n ω j|) = 1+∑ j : Fin (q n), |a n ω j| := by
      simpa only [f,mul_one,abs_one] using (engleGranger_bilateral_finite_filter_sum (a n ω) (fun _ => 1)).2.2
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _),he]
    refine le_trans ?_ (le_abs_self _)
    calc
      _ ≤ ∑ j, (|a n ω j|+|aF n ω j-a n ω j|) := by
        apply Finset.sum_le_sum
        intro j _
        calc
          |aF n ω j| = |a n ω j+(aF n ω j-a n ω j)| := congrArg abs (by ring)
          _ ≤ _ := abs_add_le (a n ω j) (aF n ω j-a n ω j)
      _ ≤ _ := by rw [Finset.sum_add_distrib]; linarith
  have hWΓ := engleGranger_wold_lag_covariance_weighted u U E θ hW hU hAbs
  obtain ⟨K,hK,hΓ⟩ := engleGranger_direction_weighted_autocovariances hM hWΓ
  let C (n : ℕ) (ω : Ω) := ∑' j : ℤ, |γ n ω j|
  have hΓabs (n : ℕ) (ω : Ω) : Summable (fun j : ℤ => |γ n ω j|) := (hΓ (c n ω)).1
  have hΓpt (n : ℕ) (ω : Ω) (j : ℤ) : |γ n ω j| ≤ C n ω :=
    (hΓabs n ω).le_tsum j (fun _ _ => abs_nonneg _)
  have hC : ADFBoundedInProb P C := by
    obtain ⟨ν,hν,hPath⟩ := engleGranger_drift_free_path_FCLT Y u drift hM hY hInc
    have hZ (t : ℤ) : Measurable (Z t) := (hY t).sub measurable_const
    have hβ := (engleGranger_fit_guard_and_tightness Z trend hZ hν hΩ hPath).2
    have hc (j : Fin (m+1)) : ADFBoundedInProb P (fun n ω => c n ω j) := by
      refine Fin.cases ?_ (fun j => ?_) j
      · exact adf_boundedInProb_const 1
      · exact (hβ (Sum.inr j)).mono (Eventually.of_forall fun n => ae_of_all _ fun ω => by
          change |-engleGrangerFitSolve (engleGrangerFitMoments Z trend n ω) (Sum.inr j)| ≤
            |engleGrangerFitSolve (engleGrangerFitMoments Z trend n ω) (Sum.inr j)|
          rw [abs_neg])
    let B (n : ℕ) (ω : Ω) := ∑ j, |c n ω j|
    have hB : ADFBoundedInProb P B := adf_boundedInProb_sum Finset.univ _ (fun j _ =>
      (hc j).mono (Eventually.of_forall fun n => ae_of_all _ fun ω => by rw [abs_abs]))
    apply ((adf_boundedInProb_const K).mul (hB.mul hB)).mono
    refine Eventually.of_forall fun n => ae_of_all _ fun ω => ?_
    rw [abs_of_nonneg (tsum_nonneg fun _ => abs_nonneg _)]
    simpa only [pow_two] using ((hΓ (c n ω)).2.2.1).trans (le_abs_self _)
  have hD : ADFBoundedInProb P D := by
    obtain ⟨ν,hν,hMe,hW⟩ :=
      engleGranger_fitted_level_moments_weak Y u trend drift hM hY hDrift hInc hΩ q
        (engleGranger_order_div_tendsto q hq hRate)
    let _ : IsProbabilityMeasure ν := hν.probability
    let _ : IsProbabilityMeasure (ν.map (engleGrangerBrownianLevelMoments trend)) :=
      (Measure.isProbabilityMeasure_map_iff hMe).2 inferInstance
    let g (z : (Fin (m+1) → ℝ) × ℝ × ℝ) := z.2.1
    have hg : Continuous g := continuous_snd.fst
    have hh := johansen_bounded_of_outer_weak (hW.map g hg hg.measurable.aemeasurable)
    apply hh.mono
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    refine ae_of_all _ fun ω => ?_
    let J := (R n ω n)^2-(R n ω 0)^2
    change |s n*J| ≤ |(n:ℝ)⁻¹*J|
    have hs : 0 ≤ s n := inv_nonneg.mpr (Nat.cast_nonneg (n+1))
    have ht : 0 ≤ (n:ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
    simp only [abs_mul,abs_of_nonneg hs,abs_of_nonneg ht]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    change ((n+1:ℕ):ℝ)⁻¹ ≤ (n:ℝ)⁻¹
    exact inv_anti₀ (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr (Nat.le_succ n))
  let M (n : ℕ) (ω : Ω) := |D n ω|+2*C n ω
  have hMscore : ADFBoundedInProb P M := by
    apply ADFBoundedInProb.add
    · exact hD.mono (Eventually.of_forall fun n => ae_of_all _ fun ω => by rw [abs_abs])
    · exact (adf_boundedInProb_const 2).mul hC
  have hTcap (n : ℕ) (ω : Ω) (j : ℕ) : |T n ω j| ≤ M n ω := by
    have hsum : |∑ k ∈ Finset.range j, γ n ω (k:ℤ)| ≤ C n ω := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      have hh := tsum_comp_le_tsum_of_inj (hΓabs n ω) (fun _ => abs_nonneg _)
        (i := fun k : ℕ => (k:ℤ)) Int.ofNat_injective
      apply le_trans _ hh
      exact ((hΓabs n ω).comp_injective Int.ofNat_injective).sum_le_tsum _ (fun _ _ => abs_nonneg _)
    have h0 : |b n ω| ≤ (|D n ω|+C n ω)/2 := by
      unfold b
      rw [abs_div,abs_of_pos (by norm_num : 0 < (2:ℝ))]
      exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add (le_refl _) (hΓpt n ω 0))) (by norm_num)
    have h := (abs_add_le _ _).trans (add_le_add h0 hsum)
    exact h.trans (by unfold M; linarith [abs_nonneg (D n ω),show 0 ≤ C n ω from tsum_nonneg fun _ => abs_nonneg _])
  have hFirst : TendstoInMeasure P (fun n ω => S n ω 0-b n ω) atTop (fun _ => 0) := by
    apply adf_tendstoInMeasure_zero_of_abs_le hH
    refine Eventually.of_forall fun n => ae_of_all _ fun ω => ?_
    have h := hHerr n ω 0
    exact (by simpa only [Fin.val_zero,T,Finset.range_zero,Finset.sum_empty,add_zero] using h :
      |S n ω 0-b n ω| ≤ H n ω).trans (le_abs_self _)
  have hScoreErr := engleGranger_sieve_moment_perturbation_tendstoInMeasure q
    (fun n ω => S n ω 0) b (fun n ω j => S n ω (j.val+1)) (fun n ω j => T n ω (j.val+1)) aF a H M
    hH hMscore (fun n ω j => hHerr n ω j.succ) (fun n ω j => hTcap n ω (j.val+1)) hFirst hCdiff hFeas
  have hPopScore : TendstoInMeasure P (fun n ω =>
      (b n ω-∑ j : Fin (q n), a n ω j*T n ω (j.val+1))-F n ω*((D n ω-L n ω)/2)) atTop (fun _ => 0) := by
    apply adf_tendstoInMeasure_zero_of_abs_le hTail.1
    refine Eventually.of_forall fun n => ae_of_all _ fun ω => ?_
    have h := engleGranger_finite_filter_score_error (a n ω) (γ n ω) (hΓabs n ω)
      (fun k => by simp only [γ,Int.natAbs_neg]) (D n ω)
    exact (by simpa only [b,T,F,L,mul_div_assoc] using h :
      |(b n ω-∑ j : Fin (q n), a n ω j*T n ω (j.val+1))-F n ω*((D n ω-L n ω)/2)| ≤
        ∑' k : ℕ, |∑' j : ℤ, f n ω j*γ n ω ((k:ℤ)+1-j)|).trans (le_abs_self _)
  have hSieveScore : TendstoInMeasure P (fun n ω =>
      (S n ω 0-∑ j : Fin (q n), aF n ω j*S n ω (j.val+1))-F n ω*((D n ω-L n ω)/2))
        atTop (fun _ => 0) := by
    have h := adf_tendstoInMeasure_zero_add hScoreErr hPopScore
    refine TendstoInMeasure.congr (fun n => ae_of_all _ fun ω => ?_) EventuallyEq.rfl h
    ring
  let G (n : ℕ) (ω : Ω) := (X n ω)ᵀ *ᵥ y n ω
  let d (n : ℕ) (ω : Ω) := s n*(y n ω ⬝ᵥ y n ω)
  let A (n : ℕ) (ω : Ω) :=
    |d n ω-γ n ω 0|+∑ j : Fin (q n), |s n*G n ω j-γ n ω ((j.val:ℤ)+1)|
  have hA : TendstoInMeasure P A atTop (fun _ => 0) :=
    engleGranger_fitted_residual_lag_response_l1_consistent Y u trend drift hM hY hDrift hInc hΩ q hq hRate
  have hA0 : TendstoInMeasure P (fun n ω => d n ω-γ n ω 0) atTop (fun _ => 0) := by
    apply adf_tendstoInMeasure_zero_of_abs_le hA
    refine Eventually.of_forall fun n => ae_of_all _ fun ω => ?_
    exact (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)).trans (le_abs_self (A n ω))
  have hAR (n : ℕ) (ω : Ω) (j : Fin (q n)) : |s n*G n ω j-γ n ω ((j.val:ℤ)+1)| ≤ A n ω := by
    let g (i : Fin (q n)) := |s n*G n ω i-γ n ω ((i.val:ℤ)+1)|
    change g j ≤ |d n ω-γ n ω 0| + ∑ i, g i
    exact (Finset.single_le_sum (f := g) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_left (abs_nonneg (d n ω-γ n ω 0)))
  have hEnergy := engleGranger_sieve_moment_perturbation_tendstoInMeasure q
    d (fun n ω => γ n ω 0) (fun n ω j => s n*G n ω j) (fun n ω j => γ n ω ((j.val:ℤ)+1))
    aF a A C hA hC hAR (fun n ω j => hΓpt n ω _) hA0 hCdiff hFeas
  have hEnergy' : TendstoInMeasure P (fun n ω =>
      (s n*(y n ω ⬝ᵥ y n ω)-s n*(G n ω ⬝ᵥ aF n ω))-(F n ω)^2*L n ω)
      atTop (fun _ => 0) := by
    have h := adf_tendstoInMeasure_zero_add hEnergy hGain.2.2
    refine TendstoInMeasure.congr (fun n => ae_of_all _ fun ω => ?_) EventuallyEq.rfl h
    change (d n ω-∑ j, aF n ω j*(s n*G n ω j))-V n ω+(V n ω-(F n ω)^2*L n ω) =
      (d n ω-s n*(G n ω ⬝ᵥ aF n ω))-(F n ω)^2*L n ω
    simp only [dotProduct,Finset.mul_sum]
    have he : (∑ j : Fin (q n), aF n ω j*(s n*G n ω j)) =
        ∑ j : Fin (q n), s n*(G n ω j*aF n ω j) := Finset.sum_congr rfl fun j _ => by ring
    rw [he]
    ring
  constructor
  · have h := engleGranger_gain_normalize_tendstoInMeasure
      (fun n ω => S n ω 0-∑ j, aF n ω j*S n ω (j.val+1)) (fun n ω => (D n ω-L n ω)/2)
      F 1 (fun n ω => (hGain.1 n ω).ne') (by simpa only [pow_one] using hGain.2.1)
      (by simpa only [pow_one] using hSieveScore)
    simpa only [pow_one] using h
  · constructor
    · have hInv : ADFBoundedInProb P (fun n ω => ((F n ω)^2)⁻¹) := by
        simpa only [pow_two,_root_.mul_inv_rev] using hGain.2.1.mul hGain.2.1
      exact engleGranger_gain_normalize_tendstoInMeasure
        (fun n ω => s n*(y n ω ⬝ᵥ y n ω)-s n*(G n ω ⬝ᵥ aF n ω)) L F 2
        (fun n ω => (hGain.1 n ω).ne') hInv hEnergy'
    · apply ((adf_boundedInProb_of_tendstoInMeasure hH).add hMscore).mono
      refine Eventually.of_forall fun n => ae_of_all _ fun ω => ?_
      obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun j : Fin (q n+1) => |S n ω j.val|)
      rw [hj,abs_abs]
      calc
        _ ≤ |S n ω j.val-T n ω j.val|+|T n ω j.val| := by
          have h := abs_sub_le (S n ω j.val) (T n ω j.val) 0
          simpa only [sub_zero] using h
        _ ≤ H n ω+M n ω := add_le_add (hHerr n ω j) (hTcap n ω j.val)
        _ ≤ _ := le_abs_self _

end Hansen_METRICS.Ch16
