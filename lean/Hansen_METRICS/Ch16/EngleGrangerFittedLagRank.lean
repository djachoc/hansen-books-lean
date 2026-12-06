import Hansen_METRICS.Ch16.EngleGrangerWoldLagCoercivity
import Hansen_METRICS.Ch16.EngleGrangerFittedLagGram
import Hansen_METRICS.Ch16.EngleGrangerNormalInputs

noncomputable section

open Filter MeasureTheory Matrix
open scoped Topology ENNReal Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. Approximation in operator norm to a uniformly
invertible population lag Gram gives asymptotic sample rank and inverse consistency. -/
theorem engleGranger_lag_inverse_in_probability {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {q : ℕ → ℕ}
    (A G : (n : ℕ) → Ω → Matrix (Fin (q n)) (Fin (q n)) ℝ) {C : ℝ} (hC : 0 < C)
    (hG : ∀ n ω, IsUnit (G n ω).det ∧ ‖(G n ω)⁻¹‖ ≤ C)
    (hAG : TendstoInMeasure P (fun n ω => ‖G n ω-A n ω‖) atTop (fun _ => 0)) :
    Tendsto (fun n => P {ω | ¬IsUnit (A n ω).det}) atTop (𝓝 0) ∧
      TendstoInMeasure P (fun n ω => ‖(A n ω)⁻¹-(G n ω)⁻¹‖) atTop (fun _ => 0) := by
  rw [adf_tendstoInMeasure_zero_iff] at hAG
  have ha : 0 < (2*C)⁻¹ := inv_pos.mpr (by positivity)
  have hNear (n : ℕ) (ω : Ω) (h : ‖G n ω-A n ω‖ < (2*C)⁻¹) :
      IsUnit (A n ω).det ∧ ‖(A n ω)⁻¹-(G n ω)⁻¹‖ ≤ 2*C^2*‖G n ω-A n ω‖ := by
    have he : (2*C)⁻¹ * C = 1/2 := by field_simp [hC.ne']
    have hd : ‖G n ω-A n ω‖*C ≤ 1/2 := (mul_le_mul_of_nonneg_right h.le hC.le).trans_eq he
    have h := engleGranger_lag_gram_inverse_perturbation (G n ω) (A n ω) (hG n ω).1 (hG n ω).2 hd
    exact ⟨h.1,h.2.2⟩
  constructor
  · refine ENNReal.tendsto_nhds_zero.2 (fun η hη => ?_)
    by_cases ht : η = ⊤
    · subst η
      exact Eventually.of_forall fun _ => le_top
    have hη' : 0 < η.toReal := ENNReal.toReal_pos hη.ne' ht
    filter_upwards [hAG (2*C)⁻¹ ha η.toReal hη'] with n hn
    have hSub : {ω | ¬IsUnit (A n ω).det} ⊆ {ω | (2*C)⁻¹ ≤ |‖G n ω-A n ω‖|} := by
      intro ω ho
      change ¬IsUnit (A n ω).det at ho
      change (2*C)⁻¹ ≤ |‖G n ω-A n ω‖|
      rw [abs_of_nonneg (norm_nonneg _)]
      exact not_lt.mp (fun h => ho (hNear n ω h).1)
    refine (measure_mono hSub).trans ?_
    rwa [ENNReal.ofReal_toReal ht] at hn
  · rw [adf_tendstoInMeasure_zero_iff]
    intro ε hε η hη
    let δ := min (2*C)⁻¹ (ε/(2*C^2))
    have hd : 0 < δ := lt_min ha (div_pos hε (by positivity))
    filter_upwards [hAG δ hd η hη] with n hn
    refine (measure_mono ?_).trans hn
    intro ω hw
    change ε ≤ |‖(A n ω)⁻¹-(G n ω)⁻¹‖| at hw
    rw [abs_of_nonneg (norm_nonneg _)] at hw
    change δ ≤ |‖G n ω-A n ω‖|
    rw [abs_of_nonneg (norm_nonneg _)]
    by_contra! h
    have hSmall := h.trans_le (min_le_left _ _)
    have hInvSmall : 2*C^2*‖G n ω-A n ω‖ < ε := by
      rw [mul_comm]
      exact (lt_div_iff₀ (by positivity : 0 < 2*C^2)).mp (h.trans_le (min_le_right _ _))
    exact (not_lt_of_ge hw) ((hNear n ω hSmall).2.trans_lt hInvSmall)

end Hansen_METRICS.Ch16

noncomputable section

open Filter MeasureTheory Matrix
open scoped ENNReal Topology Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. The two equivalent presentations of the actual finite residual ADF lag design. -/
theorem engleGranger_lagDesign_eq_adfLagMatrix (q n : ℕ) (R : ℤ → ℝ) :
    engleGrangerLagDesign q n R = adfLagMatrix q n R := by
  ext i j
  simp only [engleGrangerLagDesign,adfLagMatrix,Nat.cast_succ]
  rw [show (i.val:ℤ)+q+1-((j.val:ℤ)+1) = (i.val:ℤ)+q-j.val by ring]

/-- ECON Theorem 16.20. Under the original Wold invertibility and low-moment
mixing assumptions, rank failure of the actual fitted residual lag design
has probability tending to zero. -/
theorem engleGranger_fitted_lag_rank_tendsto {Ω : Type*} [MeasurableSpace Ω]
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
    Tendsto (fun n => P.real {ω |
      let X := engleGrangerLagDesign (q n) (n-q n) (cointegratingResidual n trend (fun t => Y t ω))
      ¬ IsUnit (Xᵀ * X).det}) atTop (𝓝 0) := by
  let Z (t : ℤ) (ω : Ω) := Y t ω-(t:ℝ) • drift
  let β (n : ℕ) (ω : Ω) := engleGrangerFitSolve (engleGrangerFitMoments Z trend n ω)
  let c (n : ℕ) (ω : Ω) := engleGrangerFitResidualDirection (β n ω)
  let X (n : ℕ) (ω : Ω) := adfLagMatrix (q n) (n-q n) (cointegratingResidual n trend (fun t => Y t ω))
  let A (n : ℕ) (ω : Ω) := (n:ℝ)⁻¹ • ((X n ω)ᵀ * X n ω)
  let G (n : ℕ) (ω : Ω) := engleGrangerDirectionPopulationGram P u (q n) (c n ω)
  obtain ⟨C,hC,hB⟩ := engleGranger_wold_lag_gram_inverse_bounded u U E θ hW hU
    hM.measurable (stationaryMixingIncrements_strictlyStationary hM) hAbs hStable hΩ
  have hCoercive (n : ℕ) (ω : Ω) : IsUnit (G n ω).det ∧ ‖(G n ω)⁻¹‖ ≤ C :=
    hB (q n) (c n ω) (by rfl)
  have h := engleGranger_fitted_residual_lag_gram_consistent Y u trend drift hM hY hDrift hInc hΩ q hq hRate
  have hAG : TendstoInMeasure P (fun n ω => ‖G n ω-A n ω‖) atTop (fun _ => 0) := by
    simp_rw [norm_sub_rev (G _ _) (A _ _)]
    exact h
  have hRank := (engleGranger_lag_inverse_in_probability A G hC hCoercive hAG).1
  let B (n : ℕ) := P {ω | ¬IsUnit ((X n ω)ᵀ * X n ω).det}
  have hEq : ∀ᶠ n in atTop, P {ω | ¬IsUnit (A n ω).det} = B n := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    congr 1
    ext ω
    change (¬IsUnit ((n:ℝ)⁻¹ • ((X n ω)ᵀ * X n ω)).det) ↔ ¬IsUnit ((X n ω)ᵀ * X n ω).det
    rw [Matrix.det_smul]
    have h1 : IsUnit ((n:ℝ)⁻¹ ^ Fintype.card (Fin (q n))) :=
      (isUnit_iff_ne_zero.mpr (inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne'))).pow _
    exact (h1.mul_left_iff).not
  have hBlim : Tendsto B atTop (𝓝 0) := hRank.congr' hEq
  have hReal := (ENNReal.continuousAt_toReal (by norm_num : (0:ℝ≥0∞) ≠ ⊤)).tendsto.comp hBlim
  change Tendsto (fun n => P.real {ω | ¬IsUnit ((engleGrangerLagDesign (q n) (n-q n)
    (cointegratingResidual n trend (fun t => Y t ω)))ᵀ * engleGrangerLagDesign (q n) (n-q n)
    (cointegratingResidual n trend (fun t => Y t ω))).det}) atTop (𝓝 0)
  simp_rw [engleGranger_lagDesign_eq_adfLagMatrix]
  exact hReal

end Hansen_METRICS.Ch16
