import Hansen_METRICS.Ch16.EngleGrangerFittedLagResponseL1
import Hansen_METRICS.Ch16.EngleGrangerDirectionalWeightedLag
import Hansen_METRICS.Ch16.EngleGrangerWoldWeightedLag
import Hansen_METRICS.Ch16.EngleGrangerFittedLagRank
import Hansen_METRICS.Ch16.EngleGrangerToeplitzInverseL1
import Hansen_METRICS.Ch16.EngleGrangerFeasiblePredictorL1
import Hansen_METRICS.Ch16.EngleGrangerFinitePredictor

noncomputable section

open Filter MeasureTheory Matrix
open scoped ENNReal Topology Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. Feasible finite predictor coefficients of the
actual fitted first-stage residuals converge in ℓ¹ to the corresponding
population finite predictor in their estimated direction. -/
theorem engleGranger_fitted_residual_predictor_l1_consistent {Ω : Type*}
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
    let β (n : ℕ) (ω : Ω) := engleGrangerFitSolve (engleGrangerFitMoments Z trend n ω)
    let c (n : ℕ) (ω : Ω) := engleGrangerFitResidualDirection (β n ω)
    TendstoInMeasure P (fun n ω =>
      let R := cointegratingResidual n trend (fun t => Y t ω)
      let X := adfLagMatrix (q n) (n-q n) R
      let y := adfResponse (q n) (n-q n) R
      let γ (h : ℤ) := engleGrangerDirectionAutocovariance P u (c n ω) h.natAbs
      ∑ j : Fin (q n), |(((Xᵀ*X)⁻¹) *ᵥ (Xᵀ *ᵥ y)) j-engleGrangerFinitePredictor γ (q n) j|)
      atTop (fun _ => 0) := by
  intro Z β c
  let R (n : ℕ) (ω : Ω) := cointegratingResidual n trend (fun t => Y t ω)
  let X (n : ℕ) (ω : Ω) := adfLagMatrix (q n) (n-q n) (R n ω)
  let Y₀ (n : ℕ) (ω : Ω) := adfResponse (q n) (n-q n) (R n ω)
  let W₀ (n : ℕ) (ω : Ω) := adfLagMatrix (q n+1) (n-q n) (R n ω)
  let s (n : ℕ) : ℝ := ((n+1:ℕ):ℝ)⁻¹
  let A (n : ℕ) (ω : Ω) := s n • ((X n ω)ᵀ*X n ω)
  let a (n : ℕ) (ω : Ω) := s n • ((X n ω)ᵀ *ᵥ Y₀ n ω)
  let γ (n : ℕ) (ω : Ω) (h : ℤ) := engleGrangerDirectionAutocovariance P u (c n ω) h.natAbs
  let G (n : ℕ) (ω : Ω) := engleGrangerPopulationLagGram (γ n ω) (q n)
  let b (n : ℕ) (ω : Ω) (j : Fin (q n)) := γ n ω ((j.val:ℤ)+1)
  let G₀ (n : ℕ) (ω : Ω) := engleGrangerPopulationLagGram (γ n ω) (q n+1)
  let F (n : ℕ) (ω : Ω) := s n • ((W₀ n ω)ᵀ*W₀ n ω)-G₀ n ω
  let D (n : ℕ) (ω : Ω) := engleGrangerLagColumnNorm (F n ω)
  obtain ⟨L,hL,hLInv⟩ := engleGranger_wold_lag_gram_inverse_bounded u U E θ hW hU hM.measurable
    (stationaryMixingIncrements_strictlyStationary hM) hAbs hStable hΩ
  have hWΓ := engleGranger_wold_lag_covariance_weighted u U E θ hW hU hAbs
  obtain ⟨K,hK,hΓ⟩ := engleGranger_direction_weighted_autocovariances hM hWΓ
  obtain ⟨ν,hν,hPath⟩ := engleGranger_drift_free_path_FCLT Y u drift hM hY hInc
  have hZ (t : ℤ) : Measurable (Z t) := (hY t).sub measurable_const
  have hβ (j : EngleGrangerFitIndex m trend) : ADFBoundedInProb P (fun n ω => β n ω j) :=
    (engleGranger_fit_guard_and_tightness Z trend hZ hν hΩ hPath).2 j
  have hc (j : Fin (m+1)) : ADFBoundedInProb P (fun n ω => c n ω j) := by
    refine Fin.cases ?_ (fun j => ?_) j
    · exact adf_boundedInProb_const 1
    · exact (hβ (Sum.inr j)).mono (Eventually.of_forall fun n => ae_of_all _ fun ω => by
        change |-β n ω (Sum.inr j)| ≤ |β n ω (Sum.inr j)|; rw [abs_neg])
  let V (n : ℕ) (ω : Ω) := ∑ i, |c n ω i|
  let M (n : ℕ) (ω : Ω) := K*(V n ω)^2
  let J : ℝ := √(2*(∑' h : ℤ, engleGrangerLagColumnWeight h ^ 2))
  let B (n : ℕ) (ω : Ω) := J*(L+L^2*M n ω)
  let C (n : ℕ) (ω : Ω) := B n ω*M n ω
  have hV : ADFBoundedInProb P V := adf_boundedInProb_sum Finset.univ _ (fun i _ =>
    (hc i).mono (Eventually.of_forall fun n => ae_of_all _ fun ω => by rw [abs_abs]))
  have hMB : ADFBoundedInProb P M := by
    simpa only [M,pow_two] using (adf_boundedInProb_const K).mul (hV.mul hV)
  have hB : ADFBoundedInProb P B := (adf_boundedInProb_const J).mul
    ((adf_boundedInProb_const L).add ((adf_boundedInProb_const (L^2)).mul hMB))
  have hC : ADFBoundedInProb P C := hB.mul hMB
  have hG (n : ℕ) (ω : Ω) : IsUnit (G n ω).det ∧ ‖(G n ω)⁻¹‖ ≤ L :=
    hLInv (q n) (c n ω) rfl
  have hCol (n : ℕ) (ω : Ω) (j : Fin (q n)) : ∑ i, |(G n ω)⁻¹ i j| ≤ B n ω := by
    obtain ⟨_,hWeight,_,hTotal⟩ := hΓ (c n ω)
    obtain ⟨l,_,hl,hInv⟩ := engleGranger_toeplitz_inverse_l1_column_bound (γ n ω) hWeight hL.le (G n ω)
      (fun _ _ => rfl) (hG n ω).1 (hG n ω).2
    refine (hInv j).trans ?_
    rw [hl]
    exact mul_le_mul_of_nonneg_left (add_le_add_right
      (mul_le_mul_of_nonneg_left hTotal (sq_nonneg L)) _) (Real.sqrt_nonneg _)
  have hBpos (n : ℕ) (ω : Ω) : 0 ≤ B n ω := by dsimp [B,J,M]; positivity
  have hPop (n : ℕ) (ω : Ω) : ∑ j, |((G n ω)⁻¹ *ᵥ b n ω) j| ≤ C n ω := by
    apply (engleGranger_mulVec_l1_le _ _ (hCol n ω)).trans
    apply mul_le_mul_of_nonneg_left _ (hBpos n ω)
    let e (j : Fin (q n)) : ℤ := (j.val:ℤ)+1
    have he : Function.Injective e := by intro i j h; apply Fin.ext; dsimp [e] at h; omega
    have h' := hΓ (c n ω)
    exact (by simpa only [b,e,Function.comp_def,tsum_fintype] using
      tsum_comp_le_tsum_of_inj h'.1 (fun _ => abs_nonneg _) he : ∑ j, |b n ω j| ≤ ∑' h, |γ n ω h|).trans h'.2.2.1
  have hD : TendstoInMeasure P D atTop (fun _ => 0) := by
    let q' (n : ℕ) := q n+1
    have hq' : Tendsto q' atTop atTop := (tendsto_add_atTop_nat 1).comp hq
    have hR' : Tendsto (fun n : ℕ => (q' n:ℝ)^3/n) atTop (𝓝 0) := by
      have H := hRate.const_mul 8
      rw [mul_zero] at H
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
        (Eventually.of_forall fun _ => by positivity) ?_
      filter_upwards [hq.eventually_ge_atTop 1] with n hn
      have hq₁ : (1:ℝ) ≤ q n := by exact_mod_cast hn
      have hq₂ : (q' n:ℝ) ≤ 2*(q n:ℝ) := by dsimp [q']; push_cast; linarith
      calc
        _ ≤ (2*(q n:ℝ))^3/n := div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hq₂ 3) (Nat.cast_nonneg _)
        _ = _ := by ring
    have h := engleGranger_fitted_residual_augmented_lag_gram_l1_consistent Y u trend drift hM hY hDrift hInc hΩ q' hq' hR'
    refine h.congr (fun n => ae_of_all _ fun ω => ?_) Filter.EventuallyEq.rfl
    dsimp only [q']
    rw [show n+1-(q n+1) = n-q n by omega]
    rfl
  have hLag : TendstoInMeasure P (fun n ω => ∑ j, |a n ω j-b n ω j|) atTop (fun _ => 0) := by
    apply adf_tendstoInMeasure_zero_of_abs_le
      (engleGranger_fitted_residual_lag_response_l1_consistent Y u trend drift hM hY hDrift hInc hΩ q hq hRate)
    refine Eventually.of_forall fun n => ae_of_all _ fun ω => ?_
    have h0 : 0 ≤ ∑ j, |a n ω j-b n ω j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hb' (j : Fin (q n)) : b n ω j = engleGrangerDirectionAutocovariance P u (c n ω) (j.val+1) := by
      dsimp [b,γ]
      rw [show (j.val:ℤ)+1 = ((j.val+1:ℕ):ℤ) by push_cast; ring,Int.natAbs_natCast]
    rw [abs_of_nonneg h0]
    simp only [a,Pi.smul_apply,smul_eq_mul,hb']
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans (le_abs_self _)
  have hAraw := engleGranger_fitted_lag_rank_tendsto Y u trend drift hM hY hDrift hInc hΩ U E θ hW hU hAbs hStable q hq hRate
  have hRank : Tendsto (fun n => P {ω | ¬IsUnit (A n ω).det}) atTop (𝓝 0) := by
    have H := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hAraw
    rw [ENNReal.ofReal_zero] at H
    refine H.congr fun n => ?_
    rw [Function.comp_apply,ofReal_measureReal]
    congr 1
    ext ω
    let W := engleGrangerLagDesign (q n) (n-q n) (R n ω)
    change (¬IsUnit (Wᵀ*W).det) ↔ ¬IsUnit (s n • ((X n ω)ᵀ*X n ω)).det
    rw [show W = X n ω from engleGranger_lagDesign_eq_adfLagMatrix _ _ _]
    rw [Matrix.det_smul]
    have hu : IsUnit (s n ^ Fintype.card (Fin (q n))) :=
      (isUnit_iff_ne_zero.mpr (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)))).pow _
    exact (hu.mul_left_iff).not.symm
  have hACol (n : ℕ) (ω : Ω) (j : Fin (q n)) : ∑ i, |(G n ω-A n ω) i j| ≤ D n ω := by
    have hY (i j : Fin (q n)) : (G n ω-A n ω) i j = -F n ω i.succ j.succ := by
      have hG' : G₀ n ω i.succ j.succ = G n ω i j := by
        change γ n ω ((i.succ.val:ℤ)-j.succ.val) = γ n ω ((i.val:ℤ)-j.val)
        congr 1
        simp only [Fin.val_succ,Nat.cast_succ]
        ring
      have hW (k : Fin (n-q n)) (l : Fin (q n)) : W₀ n ω k l.succ = X n ω k l :=
        (engleGranger_augmented_lag_column_apply (R n ω) k).2 l
      change G n ω i j-s n*(∑ k, X n ω k i*X n ω k j) =
        -(s n*(∑ k, W₀ n ω k i.succ*W₀ n ω k j.succ)-G₀ n ω i.succ j.succ)
      simp only [hG',hW]
      ring
    simp only [hY,abs_neg]
    apply le_trans ?_ (engleGranger_lag_column_le (F n ω) j.succ)
    rw [Fin.sum_univ_succ]
    exact le_add_of_nonneg_left (abs_nonneg _)
  have hAss (n : ℕ) (ω : Ω) : 0 ≤ B n ω ∧ 0 ≤ D n ω ∧ IsUnit (G n ω).det ∧
      (∀ j, ∑ i, |(G n ω)⁻¹ i j| ≤ B n ω) ∧ (∀ j, ∑ i, |(G n ω-A n ω) i j| ≤ D n ω) ∧
      (∑ i, |((G n ω)⁻¹ *ᵥ b n ω) i|) ≤ C n ω :=
    ⟨hBpos n ω,by unfold D engleGrangerLagColumnNorm; positivity,(hG n ω).1,hCol n ω,hACol n ω,hPop n ω⟩
  have h := engleGranger_yuleWalker_sample_l1_consistent A G a b B D C hB hC hD hLag hAss hRank
  refine h.congr (fun n => ae_of_all _ fun ω => ?_) Filter.EventuallyEq.rfl
  by_cases hX : IsUnit ((X n ω)ᵀ*X n ω).det
  · have hu : IsUnit (A n ω).det := by
      dsimp only [A]
      rw [Matrix.det_smul]
      have hs : IsUnit (s n ^ Fintype.card (Fin (q n))) :=
        (isUnit_iff_ne_zero.mpr (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)))).pow _
      exact hs.mul hX
    have he : A n ω *ᵥ (((X n ω)ᵀ*X n ω)⁻¹ *ᵥ ((X n ω)ᵀ *ᵥ Y₀ n ω)) = a n ω := by
      dsimp only [A,a]
      rw [Matrix.smul_mulVec,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hX,Matrix.one_mulVec]
    have hv : (A n ω)⁻¹ *ᵥ a n ω = ((X n ω)ᵀ*X n ω)⁻¹ *ᵥ ((X n ω)ᵀ *ᵥ Y₀ n ω) := by
      rw [← he,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hu,Matrix.one_mulVec]
    simp only [hv]
    rfl
  · have hu : ¬IsUnit (A n ω).det := by
      dsimp only [A]
      rw [Matrix.det_smul]
      exact fun hh => hX (isUnit_of_mul_isUnit_right hh)
    have hZ : (A n ω)⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit _ hu
    have hZ' : ((X n ω)ᵀ * X n ω)⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit _ hX
    change (∑ i, |((A n ω)⁻¹ *ᵥ a n ω) i-((G n ω)⁻¹ *ᵥ b n ω) i|) =
      ∑ i, |(((X n ω)ᵀ*X n ω)⁻¹ *ᵥ ((X n ω)ᵀ *ᵥ Y₀ n ω)) i-((G n ω)⁻¹ *ᵥ b n ω) i|
    rw [hZ,hZ',Matrix.zero_mulVec,Matrix.zero_mulVec]

end Hansen_METRICS.Ch16
