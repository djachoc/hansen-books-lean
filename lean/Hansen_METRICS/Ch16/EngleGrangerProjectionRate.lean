import Hansen_METRICS.Ch16.EngleGrangerFittedLagRank
import Hansen_METRICS.Ch16.EngleGrangerSchurScoreStability

noncomputable section

open Filter MeasureTheory Matrix
open scoped Topology ENNReal Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

private theorem egLagInverse_rescale {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) {d : ℝ} (hd : d ≠ 0) :
    (d • A)⁻¹ = d⁻¹ • A⁻¹ := by
  by_cases hA : IsUnit A.det
  · simpa only [Units.smul_def,Units.val_mk0,Units.val_inv_eq_inv_val] using Matrix.inv_smul' A (Units.mk0 d hd) hA
  · have hB : ¬IsUnit (d • A).det := by
      rw [Matrix.det_smul]
      exact ((isUnit_iff_ne_zero.mpr hd).pow _).mul_left_iff.not.mpr hA
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hA,Matrix.nonsing_inv_apply_not_isUnit _ hB,smul_zero]

/-- ECON Theorem 16.20. The actual Schur projection of the normalized
integrated levels on the difference lags has negligible squared energy. -/
theorem engleGranger_lag_level_projection_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {q : ℕ → ℕ}
    (A : (n : ℕ) → Ω → Matrix (Fin (q n)) (Fin (q n)) ℝ)
    (v : (n : ℕ) → Ω → Fin (q n) → ℝ) (M : ℕ → Ω → ℝ)
    (hQ : Tendsto (fun n : ℕ => (q n:ℝ)/n) atTop (𝓝 0))
    (hInv : ADFBoundedInProb P (fun n ω => ‖((n:ℝ)⁻¹ • A n ω)⁻¹‖))
    (hM : ADFBoundedInProb P M) (hV : ∀ n ω j, |v n ω j| ≤ M n ω) :
    TendstoInMeasure P (fun n ω => v n ω ⬝ᵥ ((A n ω)⁻¹ *ᵥ v n ω)) atTop (fun _ => 0) := by
  have hDet : TendstoInMeasure P (fun (n : ℕ) (_ : Ω) => (q n:ℝ)/n) atTop (fun _ => 0) := by
    rw [adf_tendstoInMeasure_zero_iff]
    intro ε hε η hη
    filter_upwards [Metric.tendsto_nhds.mp hQ ε hε] with n hn
    rw [Real.dist_eq,sub_zero] at hn
    have he : {ω : Ω | ε ≤ |(q n:ℝ)/n|} = ∅ := by ext ω; simp [hn.not_ge]
    rw [he,measure_empty]
    exact bot_le
  have hBound := adf_tendstoInMeasure_zero_mul (hInv.mul (hM.mul hM)) hDet
  apply adf_tendstoInMeasure_zero_of_abs_le hBound
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  refine ae_of_all _ fun ω => ?_
  have hRes := egLagInverse_rescale (A n ω) (inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne'))
  have hNorm : ‖(A n ω)⁻¹‖ = (n:ℝ)⁻¹ * ‖((n:ℝ)⁻¹ • A n ω)⁻¹‖ := by
    rw [hRes,inv_inv,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _),← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'),one_mul]
  have hProj := engleGranger_level_schur_projection_bound (A n ω)⁻¹ (v n ω) (hV n ω)
  rw [hNorm] at hProj
  refine hProj.trans ?_
  have he : (n:ℝ)⁻¹*‖((n:ℝ)⁻¹ • A n ω)⁻¹‖*(q n:ℝ)*(M n ω)^2 =
      ‖((n:ℝ)⁻¹ • A n ω)⁻¹‖*(M n ω*M n ω)*((q n:ℝ)/n) := by rw [div_eq_mul_inv]; ring
  rw [he]
  exact le_abs_self _

/-- ECON Theorem 16.20. Under the original Wold, mixing, and lag growth
conditions, the scaled actual fitted lag Gram inverse is bounded in probability. -/
theorem engleGranger_fitted_lag_inverse_boundedInProb {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ}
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
    ADFBoundedInProb P (fun (n : ℕ) ω =>
      let X := adfLagMatrix (q n) (n-q n) (cointegratingResidual n trend (fun t => Y t ω))
      ‖((n:ℝ)⁻¹ • (Xᵀ*X))⁻¹‖) := by
  let Z (t : ℤ) (ω : Ω) := Y t ω-(t:ℝ) • drift
  let c (n : ℕ) (ω : Ω) := engleGrangerFitResidualDirection
    (engleGrangerFitSolve (engleGrangerFitMoments Z trend n ω))
  let X (n : ℕ) (ω : Ω) := adfLagMatrix (q n) (n-q n) (cointegratingResidual n trend (fun t => Y t ω))
  let A (n : ℕ) (ω : Ω) := (n:ℝ)⁻¹ • ((X n ω)ᵀ * X n ω)
  let G (n : ℕ) (ω : Ω) := engleGrangerDirectionPopulationGram P u (q n) (c n ω)
  obtain ⟨C,hC,hB⟩ := engleGranger_wold_lag_gram_inverse_bounded u U E θ hW hU
    hM.measurable (stationaryMixingIncrements_strictlyStationary hM) hAbs hStable hΩ
  have hCoercive (n : ℕ) (ω : Ω) : IsUnit (G n ω).det ∧ ‖(G n ω)⁻¹‖ ≤ C :=
    hB (q n) (c n ω) rfl
  have hAG : TendstoInMeasure P (fun n ω => ‖G n ω-A n ω‖) atTop (fun _ => 0) := by
    simp_rw [norm_sub_rev (G _ _) (A _ _)]
    exact engleGranger_fitted_residual_lag_gram_consistent Y u trend drift hM hY hDrift hInc hΩ q hq hRate
  have hNear := (engleGranger_lag_inverse_in_probability A G hC hCoercive hAG).2
  apply ((adf_boundedInProb_of_tendstoInMeasure hNear).add (adf_boundedInProb_const C)).mono
  refine Eventually.of_forall fun n => ae_of_all _ fun ω => ?_
  change |‖(A n ω)⁻¹‖| ≤ |‖(A n ω)⁻¹-(G n ω)⁻¹‖+C|
  rw [abs_of_nonneg (norm_nonneg _)]
  refine le_trans ?_ (le_abs_self _)
  calc
    _ = ‖((A n ω)⁻¹-(G n ω)⁻¹)+(G n ω)⁻¹‖ := by rw [sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (le_refl _) (hCoercive n ω).2)

end Hansen_METRICS.Ch16
