import Hansen_METRICS.Ch16.EngleGrangerFittedLagRank
import Hansen_METRICS.Ch16.EngleGrangerDirectionalWeightedLag
import Hansen_METRICS.Ch16.EngleGrangerWoldWeightedLag
import Hansen_METRICS.Ch16.EngleGrangerFiniteFilterRate

noncomputable section

open Filter MeasureTheory Matrix
open scoped Topology ENNReal Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

set_option maxHeartbeats 900000 in
/-- ECON Theorem 16.20. The unexplained one-sided covariances of the
growing-order finite population predictor in the fitted direction vanish
in probability under the original Wold and mixing assumptions. -/
theorem engleGranger_fitted_filter_covariance_tail_and_l1 {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ}
    (Y u : VectorSeries Ω (m+1)) (trend : Bool)
    (drift : EuclideanSpace ℝ (Fin (m+1))) {r : ℝ}
    (hM : StationaryMixingIncrements P u r) (hY : ∀ t, Measurable (Y t))
    (hInc : ∀ t, ∀ᵐ ω ∂P, Y t ω-Y (t-1) ω = drift+u t ω)
    (hΩ : (seriesLongRunCovariance P u).PosDef)
    (U E : ℤ → TimeSeriesL2 P (m+1)) (θ : ℕ → Matrix (Fin (m+1)) (Fin (m+1)) ℝ)
    (hW : Assumption16_1 U E θ) (hU : ∀ t, U t =ᵐ[P] u t)
    (hAbs : Summable (fun j : ℕ => (j+1:ℝ)^2*‖θ j‖))
    (hStable : ∀ z : ℂ, ‖z‖ ≤ 1 → IsUnit (∑' j, z^j • (θ j).map Complex.ofReal))
    (q : ℕ → ℕ) (hq : Tendsto q atTop atTop) :
    let Z (t : ℤ) (ω : Ω) := Y t ω-(t:ℝ) • drift
    let c (n : ℕ) (ω : Ω) := engleGrangerFitResidualDirection
      (engleGrangerFitSolve (engleGrangerFitMoments Z trend n ω))
    let γ (n : ℕ) (ω : Ω) (h : ℤ) := engleGrangerDirectionAutocovariance P u (c n ω) h.natAbs
    let a (n : ℕ) (ω : Ω) := engleGrangerFinitePredictor (γ n ω) (q n)
    TendstoInMeasure P (fun n ω =>
      ∑' k : ℕ, |∑' j : ℤ, engleGrangerBilateralFiniteFilter (a n ω) j*γ n ω ((k:ℤ)+1-j)|)
      atTop (fun _ => 0) ∧
    ADFBoundedInProb P (fun n ω => ∑' j : ℤ, |engleGrangerBilateralFiniteFilter (a n ω) j|) := by
  intro Z c γ a
  obtain ⟨B,hB,hInvert⟩ := engleGranger_wold_lag_gram_inverse_bounded u U E θ hW hU hM.measurable
    (stationaryMixingIncrements_strictlyStationary hM) hAbs hStable hΩ
  have hWΓ := engleGranger_wold_lag_covariance_weighted u U E θ hW hU hAbs
  obtain ⟨K,hK,hΓ⟩ := engleGranger_direction_weighted_autocovariances hM hWΓ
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
  let A (n : ℕ) (ω : Ω) := ∑ j, |c n ω j|
  let C (n : ℕ) (ω : Ω) := K*(A n ω)^2
  let M (n : ℕ) (ω : Ω) := B*(C n ω+C n ω*(B*C n ω))
  have hA : ADFBoundedInProb P A := adf_boundedInProb_sum Finset.univ _ (fun j _ =>
    (hc j).mono (Eventually.of_forall fun n => ae_of_all _ fun ω => by rw [abs_abs]))
  have hC : ADFBoundedInProb P C := by
    simpa only [C,pow_two] using (adf_boundedInProb_const K).mul (hA.mul hA)
  have hM₀ : ADFBoundedInProb P M := (adf_boundedInProb_const B).mul
    (hC.add (hC.mul ((adf_boundedInProb_const B).mul hC)))
  have hC₀ (n : ℕ) (ω : Ω) : 0 ≤ C n ω := by unfold C; positivity
  have hMpos (n : ℕ) (ω : Ω) : 0 ≤ M n ω := by unfold M; positivity
  have hZer (n : ℕ) (ω : Ω) (p : ℕ) :
      IsUnit (engleGrangerPopulationLagGram (γ n ω) p).det ∧
      ‖(engleGrangerPopulationLagGram (γ n ω) p)⁻¹‖ ≤ B := hInvert p (c n ω) rfl
  have hAweight (n : ℕ) (ω : Ω) :
      ∑ j : Fin (q n), (((j.val:ℝ)+1)*a n ω j)^2 ≤ (M n ω)^2 := by
    obtain ⟨hC',hW',hCbd,hWbd⟩ := hΓ (c n ω)
    have H := engleGranger_population_predictor_weighted_bound_explicit (γ n ω) hC' hW' hB.le (hZer n ω)
    let C₀ := ∑' h : ℤ, |γ n ω h|
    let C₁ := ∑' h : ℤ, |(h:ℝ)*γ n ω h|
    let M₀ := B*(C₁+C₁*(B*C₀))
    have hM₁ : M₀ ≤ M n ω := by
      unfold M₀ M
      have h0 : 0 ≤ C₀ := tsum_nonneg fun _ => abs_nonneg _
      apply mul_le_mul_of_nonneg_left _ hB.le
      apply add_le_add hWbd
      exact mul_le_mul hWbd (mul_le_mul_of_nonneg_left hCbd hB.le)
        (mul_nonneg hB.le h0) (hC₀ n ω)
    exact (H.2 (q n)).trans (pow_le_pow_left₀ H.1 hM₁ 2)
  constructor
  · exact engleGranger_finite_filter_covariance_tail_tendstoInMeasure q hq γ a C M hC hM₀
      hC₀ hMpos (fun n ω => (hΓ (c n ω)).1) (fun n ω => (hΓ (c n ω)).2.1)
      (fun n ω => (hΓ (c n ω)).2.2.1) (fun n ω => (hΓ (c n ω)).2.2.2)
      (fun n ω h hpos hle => engleGranger_finite_predictor_cross_covariance_zero
        (γ n ω) (hZer n ω (q n)).1 hpos hle) hAweight
  · let L (n : ℕ) (ω : Ω) := 1+M n ω*engleGrangerPredictorTailDecay 0
    have hL : ADFBoundedInProb P L :=
      (adf_boundedInProb_const 1).add (hM₀.mul (adf_boundedInProb_const _))
    apply hL.mono
    refine Eventually.of_forall fun n => ae_of_all _ fun ω => ?_
    have he : (∑' j : ℤ, |engleGrangerBilateralFiniteFilter (a n ω) j|) =
        1+∑ j : Fin (q n), |a n ω j| := by
      simpa only [mul_one,abs_one] using
        (engleGranger_bilateral_finite_filter_sum (a n ω) (fun _ => 1)).2.2
    rw [abs_of_nonneg (tsum_nonneg fun _ => abs_nonneg _),he]
    refine le_trans ?_ (le_abs_self (L n ω))
    apply add_le_add (le_refl 1)
    simpa only [Finset.filter_true_of_mem (fun _ _ => Nat.zero_le _)] using
      engleGranger_weighted_predictor_l1_tails_explicit (hMpos n ω) (q n) 0 (a n ω) (hAweight n ω)

theorem engleGranger_fitted_filter_covariance_tail_tendstoInMeasure {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ}
    (Y u : VectorSeries Ω (m+1)) (trend : Bool)
    (drift : EuclideanSpace ℝ (Fin (m+1))) {r : ℝ}
    (hM : StationaryMixingIncrements P u r) (hY : ∀ t, Measurable (Y t))
    (hInc : ∀ t, ∀ᵐ ω ∂P, Y t ω-Y (t-1) ω = drift+u t ω)
    (hΩ : (seriesLongRunCovariance P u).PosDef)
    (U E : ℤ → TimeSeriesL2 P (m+1)) (θ : ℕ → Matrix (Fin (m+1)) (Fin (m+1)) ℝ)
    (hW : Assumption16_1 U E θ) (hU : ∀ t, U t =ᵐ[P] u t)
    (hAbs : Summable (fun j : ℕ => (j+1:ℝ)^2*‖θ j‖))
    (hStable : ∀ z : ℂ, ‖z‖ ≤ 1 → IsUnit (∑' j, z^j • (θ j).map Complex.ofReal))
    (q : ℕ → ℕ) (hq : Tendsto q atTop atTop) :
    let Z (t : ℤ) (ω : Ω) := Y t ω-(t:ℝ) • drift
    let c (n : ℕ) (ω : Ω) := engleGrangerFitResidualDirection
      (engleGrangerFitSolve (engleGrangerFitMoments Z trend n ω))
    let γ (n : ℕ) (ω : Ω) (h : ℤ) := engleGrangerDirectionAutocovariance P u (c n ω) h.natAbs
    let a (n : ℕ) (ω : Ω) := engleGrangerFinitePredictor (γ n ω) (q n)
    TendstoInMeasure P (fun n ω =>
      ∑' k : ℕ, |∑' j : ℤ, engleGrangerBilateralFiniteFilter (a n ω) j*γ n ω ((k:ℤ)+1-j)|)
      atTop (fun _ => 0) := by
  exact (engleGranger_fitted_filter_covariance_tail_and_l1 Y u trend drift hM hY hInc hΩ
    U E θ hW hU hAbs hStable q hq).1

end Hansen_METRICS.Ch16
