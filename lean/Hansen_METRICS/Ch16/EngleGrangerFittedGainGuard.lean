import Hansen_METRICS.Ch16.EngleGrangerFittedFilterTail
import Hansen_METRICS.Ch16.EngleGrangerFiniteFilterVariance
import Hansen_METRICS.Ch16.EngleGrangerFiniteGainGuard

noncomputable section

open Filter MeasureTheory Matrix
open scoped Topology ENNReal Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

set_option maxHeartbeats 1200000 in
/-- ECON Theorem 16.20. The finite population filter gain is positive in
every fitted direction. Its inverse is bounded in probability, and its
prediction variance tracks the gain-scaled directional long-run variance. -/
theorem engleGranger_fitted_population_gain_guard {Ω : Type*}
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
    let F (n : ℕ) (ω : Ω) := 1-∑ j : Fin (q n), a n ω j
    let V (n : ℕ) (ω : Ω) := γ n ω 0-∑ j : Fin (q n), a n ω j*γ n ω ((j.val:ℤ)+1)
    (∀ n ω, 0 < F n ω) ∧ ADFBoundedInProb P (fun n ω => (F n ω)⁻¹) ∧
      TendstoInMeasure P (fun n ω => V n ω-(F n ω)^2*(∑' h : ℤ, γ n ω h)) atTop (fun _ => 0) := by
  intro Z c γ a F V
  let L (n : ℕ) (ω : Ω) := ∑' h : ℤ, γ n ω h
  let f (n : ℕ) (ω : Ω) := engleGrangerBilateralFiniteFilter (a n ω)
  have hTail := engleGranger_fitted_filter_covariance_tail_and_l1 Y u trend drift hM hY hInc hΩ U E θ
    hW hU hAbs hStable q hq
  have hWΓ := engleGranger_wold_lag_covariance_weighted u U E θ hW hU hAbs
  obtain ⟨K,hK,hΓ⟩ := engleGranger_direction_weighted_autocovariances hM hWΓ
  obtain ⟨d,hd,hCo⟩ := engleGranger_wold_lag_gram_coercive u U E θ hW hU hM.measurable
    (stationaryMixingIncrements_strictlyStationary hM) hAbs hStable hΩ
  have hPosMat (n : ℕ) (ω : Ω) (q₀ : ℕ) :
      (engleGrangerPopulationLagGram (γ n ω) q₀).PosDef := by
    have h := hCo q₀ (c n ω) rfl
    change (engleGrangerDirectionPopulationGram P u q₀ (c n ω)).PosDef
    apply Matrix.PosDef.of_dotProduct_mulVec_pos h.1
    intro v hv
    let x := WithLp.toLp 2 v
    have hx : x ≠ 0 := fun he => hv (WithLp.toLp_injective 2 he)
    have hPrime := (mul_pos hd (sq_pos_of_pos (norm_pos_iff.mpr hx))).trans_le (h.2 x)
    simpa only [x,WithLp.ofLp_toLp,star_trivial] using hPrime
  have hLower (n : ℕ) (ω : Ω) (q₀ : ℕ) (v : Fin q₀ → ℝ) :
      d*(∑ j, (v j)^2) ≤ v ⬝ᵥ (engleGrangerPopulationLagGram (γ n ω) q₀ *ᵥ v) := by
    have h := (hCo q₀ (c n ω) rfl).2 (WithLp.toLp 2 v)
    rw [EuclideanSpace.norm_sq_eq] at h
    change d*(∑ j, (v j)^2) ≤ v ⬝ᵥ (engleGrangerDirectionPopulationGram P u q₀ (c n ω) *ᵥ v)
    simpa only [WithLp.ofLp_toLp,Real.norm_eq_abs,sq_abs] using h
  have hRank (n : ℕ) (ω : Ω) :
      IsUnit (engleGrangerPopulationLagGram (γ n ω) (q n)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hPosMat n ω (q n)).isUnit
  have hSym (n : ℕ) (ω : Ω) (j : ℤ) : γ n ω (-j) = γ n ω j := by
    simp only [γ,Int.natAbs_neg]
  have hV (n : ℕ) (ω : Ω) : 0 < F n ω ∧ d ≤ V n ω := by
    have h := engleGranger_finite_predictor_sign_variance (γ n ω) (hSym n ω) (q n) (hRank n ω) hd
      (hPosMat n ω (q n+1)) (hLower n ω (q n+1))
    simpa only [F,V,a,mul_comm] using h
  have hScale (n : ℕ) (ω : Ω) :
      (∑' j : ℤ, f n ω j) = F n ω := by
    simpa only [F,f,mul_one] using (engleGranger_bilateral_finite_filter_sum (a n ω) (fun _ => 1)).2.1
  have hDiag (n : ℕ) (ω : Ω) :
      (∑' j : ℤ, f n ω j*γ n ω (0-j)) = V n ω := by
    simpa only [f,V,zero_sub,neg_zero,hSym n ω] using
      (engleGranger_bilateral_finite_filter_sum (a n ω) (fun j => γ n ω (0-j))).2.1
  have hErr : TendstoInMeasure P (fun n ω => V n ω-(F n ω)^2*L n ω) atTop (fun _ => 0) := by
    apply adf_tendstoInMeasure_zero_of_abs_le
      (adf_tendstoInMeasure_zero_mul ((adf_boundedInProb_const 2).mul hTail.2) hTail.1)
    refine Eventually.of_forall fun n => ae_of_all _ fun ω => ?_
    have hf : Summable (fun j : ℤ => |f n ω j|) := by
      simpa only [f,mul_one] using (engleGranger_bilateral_finite_filter_sum (a n ω) (fun _ => 1)).1
    have h := engleGranger_finite_filter_longRun_error (q := q n) hf (hΓ (c n ω)).1
      (engleGranger_bilateral_finite_filter_zero _)
      (fun j hj => engleGranger_bilateral_finite_filter_neg _ hj)
      (fun j hj => engleGranger_bilateral_finite_filter_tail _ hj) (hSym n ω)
      (fun j hpos hle => engleGranger_finite_predictor_cross_covariance_zero
        (γ n ω) (hRank n ω) hpos hle)
    dsimp only at h
    rw [hScale,hDiag] at h
    exact h.trans (le_abs_self _)
  have hL : ADFBoundedInProb P L := by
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
    have h := norm_tsum_le_tsum_norm (f := γ n ω) (by simpa only [Real.norm_eq_abs] using (hΓ (c n ω)).1)
    rw [Real.norm_eq_abs] at h
    have hPrime : |L n ω| ≤ K*(B n ω)^2 := h.trans (by
      simpa only [Real.norm_eq_abs] using (hΓ (c n ω)).2.2.1)
    simpa only [pow_two] using hPrime.trans (le_abs_self (K*(B n ω)^2))
  exact ⟨fun n ω => (hV n ω).1,
    engleGranger_finite_gain_inv_boundedInProb F V L hd (fun n ω => (hV n ω).1)
      (fun n ω => (hV n ω).2) hL hErr,hErr⟩

end Hansen_METRICS.Ch16
