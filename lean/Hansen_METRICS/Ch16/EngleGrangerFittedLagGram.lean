import Hansen_METRICS.Ch16.EngleGrangerFittedFirstStage
import Hansen_METRICS.Ch16.EngleGrangerDriftResidual
import Hansen_METRICS.Ch16.ADFLagMoments
import Hansen_METRICS.Ch16.EngleGrangerGramComparison
import Hansen_METRICS.AppB.AlgebraicAndMomentInequalities

noncomputable section

open Filter MeasureTheory Matrix
open scoped Topology Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. Subtracting a fitted affine term shifts every
lagged difference by exactly the fitted time coefficient. -/
theorem engleGranger_affine_lag_design {q N : ℕ} (Y : ℤ → ℝ) (a b : ℝ) :
    adfLagMatrix q N (fun t => Y t-a-(t:ℝ)*b) =
      adfLagMatrix q N Y + (show Matrix (Fin N) (Fin q) ℝ from fun _ _ => -b) := by
  ext i j
  let t : ℤ := (i.val:ℤ)+q+1-((j.val+1:ℕ):ℤ)
  change Y t-a-(t:ℝ)*b-(Y (t-1)-a-((t-1:ℤ):ℝ)*b) = Y t-Y (t-1)+(-b)
  rw [show ((t-1:ℤ):ℝ) = (t:ℝ)-1 by simp only [Int.cast_sub,Int.cast_one]]
  ring

private theorem egGram_scaled {m d : Type*} [Fintype m] [Fintype d] (A : Matrix m d ℝ) (n : ℕ) :
    ((Real.sqrt n)⁻¹ • A)ᴴ * ((Real.sqrt n)⁻¹ • A) = (n:ℝ)⁻¹ • (Aᵀ * A) := by
  have hpow : (Real.sqrt (n:ℝ))⁻¹ * (Real.sqrt (n:ℝ))⁻¹ = (n:ℝ)⁻¹ := by
    rw [← mul_inv,← pow_two,Real.sq_sqrt (Nat.cast_nonneg _)]
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.transpose_smul,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,hpow]

private theorem egConstantGram_norm_le (m d : ℕ) (b : ℝ) :
    ‖(show Matrix (Fin m) (Fin d) ℝ from fun _ _ => b)ᴴ *
      (show Matrix (Fin m) (Fin d) ℝ from fun _ _ => b)‖ ≤ (m:ℝ)*(d:ℝ)*b^2 := by
  let C : Matrix (Fin m) (Fin d) ℝ := fun _ _ => b
  have hN := (Hansen_METRICS.AppB.result_norm_equivalence_b_20 C).1
  change ‖C‖ ≤ @Norm.norm _ Matrix.frobeniusNormedAddCommGroup.toNorm C at hN
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow] at hN
  simp only [Real.rpow_two,Real.norm_eq_abs,sq_abs,C,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at hN
  rw [Matrix.l2_opNorm_conjTranspose_mul_self,← sq]
  have h0 : 0 ≤ (m:ℝ)*((d:ℝ)*b^2) := by positivity
  calc
    _ ≤ (Real.sqrt ((m:ℝ)*((d:ℝ)*b^2)))^2 := pow_le_pow_left₀ (norm_nonneg C) hN 2
    _ = _ := by rw [Real.sq_sqrt h0]; ring

/-- ECON Theorem 16.20. The normalized Gram is insensitive to an affine
fit whose sqrt-n scaled slope is bounded in probability. -/
theorem engleGranger_lag_gram_affine_perturbation {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (q : ℕ → ℕ) (Y : ℕ → Ω → ℤ → ℝ) (a b : ℕ → Ω → ℝ)
    (hq : Tendsto (fun n : ℕ => (q n:ℝ)/n) atTop (𝓝 0))
    (hB : ADFBoundedInProb P (fun n ω => Real.sqrt n * b n ω))
    (hA : ADFBoundedInProb P (fun n ω =>
      let A := adfLagMatrix (q n) (n-q n) (Y n ω)
      ‖(n:ℝ)⁻¹ • (Aᵀ * A)‖)) :
    TendstoInMeasure P (fun n ω =>
      let A := adfLagMatrix (q n) (n-q n) (Y n ω)
      let R := adfLagMatrix (q n) (n-q n) (fun t => Y n ω t-a n ω-(t:ℝ)*b n ω)
      ‖(n:ℝ)⁻¹ • (Rᵀ * R - Aᵀ * A)‖) atTop (fun _ => 0) := by
  let A (n : ℕ) (ω : Ω) := adfLagMatrix (q n) (n-q n) (Y n ω)
  let A' (n : ℕ) (ω : Ω) := (Real.sqrt n)⁻¹ • A n ω
  let U (n : ℕ) (ω : Ω) : Matrix (Fin (n-q n)) (Fin (q n)) ℝ := fun _ _ => -b n ω
  let U' (n : ℕ) (ω : Ω) := (Real.sqrt n)⁻¹ • U n ω
  have hA' : ADFBoundedInProb P (fun n ω => ‖(A' n ω)ᴴ * A' n ω‖) := by
    simpa only [A',egGram_scaled] using hA
  have h0 : TendstoInMeasure P (fun (n:ℕ) ω => (Real.sqrt n*b n ω)^2 * ((q n:ℝ)/n))
      atTop (fun _ => 0) := by
    simpa only [pow_two] using adf_tendstoInMeasure_zero_mul (hB.mul hB)
      (adf_tendstoInMeasure_seq_zero hq)
  have hU : TendstoInMeasure P (fun n ω => ‖(U' n ω)ᴴ * U' n ω‖) atTop (fun _ => 0) := by
    apply adf_tendstoInMeasure_zero_of_abs_le h0
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    refine ae_of_all _ fun ω => ?_
    have hnR : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
    rw [abs_of_nonneg (norm_nonneg _),abs_of_nonneg (mul_nonneg (sq_nonneg _) (by positivity))]
    have hNorm := egConstantGram_norm_le (n-q n) (q n) ((Real.sqrt n)⁻¹ * -b n ω)
    change ‖(U' n ω)ᴴ * U' n ω‖ ≤ _ at hNorm
    refine hNorm.trans ?_
    have he : ((Real.sqrt n)⁻¹ * -b n ω)^2 = (b n ω)^2/n := by
      rw [mul_pow,inv_pow,Real.sq_sqrt hnR.le,neg_sq,div_eq_mul_inv,mul_comm]
    have hR : (Real.sqrt n*b n ω)^2 * ((q n:ℝ)/n) = (q n:ℝ)*(b n ω)^2 := by
      rw [mul_pow,Real.sq_sqrt hnR.le]
      field_simp
    rw [he,hR]
    calc
      _ ≤ (n:ℝ)*(q n:ℝ)*((b n ω)^2/n) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n (q n)) (Nat.cast_nonneg _))
          (div_nonneg (sq_nonneg _) hnR.le)
      _ = _ := by field_simp
  have h := engleGranger_gram_tail_tendstoInMeasure A' U' hA' hU
  refine h.congr (fun n => ae_of_all _ fun ω => ?_) Filter.EventuallyEq.rfl
  have hAdd : A' n ω + U' n ω = (Real.sqrt n)⁻¹ • (A n ω + U n ω) :=
    (smul_add _ _ _).symm
  rw [hAdd]
  dsimp only [A']
  rw [egGram_scaled,egGram_scaled,← smul_sub]
  rw [engleGranger_affine_lag_design]

end Hansen_METRICS.Ch16

noncomputable section

open Filter MeasureTheory Matrix
open scoped Topology ENNReal Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

private theorem eg_lag_gram_guard_congr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : ℕ → Ω → ℝ} {A : ℕ → Set Ω}
    (hX : TendstoInMeasure P X atTop (fun _ => 0))
    (hA : Tendsto (fun n => P (A n)) atTop (𝓝 0))
    (hEq : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, ω ∉ A n → X n ω = Y n ω) :
    TendstoInMeasure P Y atTop (fun _ => 0) := by
  rw [adf_tendstoInMeasure_zero_iff] at hX ⊢
  intro ε hε η hη
  have hη' : 0 < η/2 := by positivity
  have hAb := ENNReal.tendsto_nhds_zero.1 hA (ENNReal.ofReal (η/2)) (ENNReal.ofReal_pos.mpr hη')
  filter_upwards [hX ε hε (η/2) hη',hAb,hEq] with n hXn hAn hEqn
  have hsub : {ω | ε ≤ |Y n ω|} ≤ᵐ[P] {ω | ε ≤ |X n ω|} ∪ A n := by
    filter_upwards [hEqn] with ω hω hw
    change ε ≤ |Y n ω| at hw
    by_cases ha : ω ∈ A n
    · exact Or.inr ha
    · exact Or.inl (show ε ≤ |X n ω| from (hω ha).symm ▸ hw)
  calc
    _ ≤ P ({ω | ε ≤ |X n ω|} ∪ A n) := measure_mono_ae hsub
    _ ≤ P {ω | ε ≤ |X n ω|} + P (A n) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (η/2) + ENNReal.ofReal (η/2) := add_le_add hXn hAn
    _ = _ := by rw [← ENNReal.ofReal_add hη'.le hη'.le,add_halves]

/-- ECON Theorem 16.20. The actual fitted-residual lag Gram is consistent
in operator norm for the population lag Gram in the first-stage direction.
The conclusion includes both the intercept and intercept-plus-trend models. -/
theorem engleGranger_fitted_residual_lag_gram_consistent {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ}
    (Y u : VectorSeries Ω (m+1)) (trend : Bool)
    (drift : EuclideanSpace ℝ (Fin (m+1))) {r : ℝ}
    (hM : StationaryMixingIncrements P u r) (hY : ∀ t, Measurable (Y t))
    (hDrift : trend = false → drift = 0)
    (hInc : ∀ t, ∀ᵐ ω ∂P, Y t ω-Y (t-1) ω = drift+u t ω)
    (hΩ : (seriesLongRunCovariance P u).PosDef)
    (q : ℕ → ℕ) (hq : Tendsto q atTop atTop)
    (hRate : Tendsto (fun n : ℕ => (q n:ℝ)^3/n) atTop (𝓝 0)) :
    let Z (t : ℤ) (ω : Ω) := Y t ω-(t:ℝ) • drift
    let β (n : ℕ) (ω : Ω) := engleGrangerFitSolve (engleGrangerFitMoments Z trend n ω)
    let c (n : ℕ) (ω : Ω) := engleGrangerFitResidualDirection (β n ω)
    TendstoInMeasure P (fun n ω =>
      let A := adfLagMatrix (q n) (n-q n) (cointegratingResidual n trend (fun t => Y t ω))
      ‖(n:ℝ)⁻¹ • (Aᵀ * A) - engleGrangerDirectionPopulationGram P u (q n) (c n ω)‖)
      atTop (fun _ => 0) := by
  intro Z β c
  have hZ (t : ℤ) : Measurable (Z t) := (hY t).sub measurable_const
  have hΔ (t : ℤ) : ∀ᵐ ω ∂P, Z t ω-Z (t-1) ω = u t ω := by
    filter_upwards [hInc t] with ω hw
    change (Y t ω-(t:ℝ) • drift)-(Y (t-1) ω-((t-1:ℤ):ℝ) • drift) = _
    rw [show ((t-1:ℤ):ℝ) = (t:ℝ)-1 by simp only [Int.cast_sub,Int.cast_one],sub_smul,one_smul]
    calc
      _ = (Y t ω-Y (t-1) ω)-drift := by abel
      _ = _ := by rw [hw]; abel
  obtain ⟨ν,hν,hPath⟩ := engleGranger_drift_free_path_FCLT Y u drift hM hY hInc
  have hGuard := engleGranger_fit_guard_and_tightness Z trend hZ hν hΩ hPath
  have hBad := hGuard.1
  have hβ (j : EngleGrangerFitIndex m trend) : ADFBoundedInProb P (fun n ω => β n ω j) := hGuard.2 j
  have hc (j : Fin (m+1)) : ADFBoundedInProb P (fun n ω => c n ω j) := by
    refine Fin.cases ?_ (fun j => ?_) j
    · exact adf_boundedInProb_const 1
    · apply (hβ (Sum.inr j)).mono
      exact Eventually.of_forall fun n => ae_of_all _ fun ω => by
        change |-β n ω (Sum.inr j)| ≤ |β n ω (Sum.inr j)|
        rw [abs_neg]
  let W (n : ℕ) (ω : Ω) (t : ℤ) := engleGrangerDirection (c n ω) (Z t ω)
  let a (n : ℕ) (ω : Ω) := Real.sqrt n * β n ω (Sum.inl 0)
  let b (n : ℕ) (ω : Ω) := (Real.sqrt n)⁻¹ * engleGrangerFitTime (β n ω)
  let V (n : ℕ) (ω : Ω) (t : ℤ) := W n ω t-a n ω-(t:ℝ)*b n ω
  let A (n : ℕ) (ω : Ω) := adfLagMatrix (q n) (n-q n) (W n ω)
  let B (n : ℕ) (ω : Ω) := adfLagMatrix (q n) (n-q n) (V n ω)
  let G (n : ℕ) (ω : Ω) := engleGrangerDirectionPopulationGram P u (q n) (c n ω)
  have hb₀ : ADFBoundedInProb P (fun n ω => engleGrangerFitTime (β n ω)) := by
    cases trend
    · simpa [engleGrangerFitTime] using (adf_boundedInProb_const (P := P) 0)
    · simpa [engleGrangerFitTime] using hβ (Sum.inl (1:Fin 2))
  have hb : ADFBoundedInProb P (fun n ω => Real.sqrt n*b n ω) := by
    apply hb₀.mono
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    refine ae_of_all _ fun ω => ?_
    dsimp only [b]
    rw [← mul_assoc,mul_inv_cancel₀ ((Real.sqrt_pos.2 (Nat.cast_pos.mpr hn)).ne'),one_mul]
  have hA := engleGranger_random_direction_sample_gram_bounded hM hΔ q hq hRate c hc
  have hDiff := engleGranger_lag_gram_affine_perturbation q W a b
      (engleGranger_order_div_tendsto q hq hRate) hb hA
  have hRaw := engleGranger_random_direction_gram_consistent hM hΔ q hq hRate c hc
  have hh := adf_tendstoInMeasure_zero_add hDiff hRaw
  have hApprox : TendstoInMeasure P (fun (n : ℕ) ω => ‖(n:ℝ)⁻¹ • ((B n ω)ᵀ * B n ω)-G n ω‖)
      atTop (fun _ => 0) := by
    apply adf_tendstoInMeasure_zero_of_abs_le hh
    refine Eventually.of_forall fun n => ae_of_all _ fun ω => ?_
    let L := (n:ℝ)⁻¹ • ((B n ω)ᵀ * B n ω - (A n ω)ᵀ * A n ω)
    let D := (n:ℝ)⁻¹ • ((A n ω)ᵀ * A n ω) - G n ω
    let E := (n:ℝ)⁻¹ • ((B n ω)ᵀ * B n ω) - G n ω
    change |‖E‖| ≤ |‖L‖+‖D‖|
    have he : L+D = E := by dsimp only [L,D,E]; rw [smul_sub]; abel
    rw [abs_of_nonneg (norm_nonneg E), abs_of_nonneg (add_nonneg (norm_nonneg L) (norm_nonneg D)),← he]
    exact norm_add_le L D
  refine eg_lag_gram_guard_congr hApprox hBad ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  refine ae_of_all _ fun ω hω => ?_
  have hR : IsUnit (engleGrangerFitMoments Z trend n ω).1.det := not_not.mp hω
  have hYin := engleGranger_residual_remove_drift (n := n) trend (fun t => Y t ω) drift hDrift
    (engleGranger_fit_sample_scaling hn Z trend ω hR).1
  have hZin : cointegratingResidual n trend (fun t => Z t ω) = V n ω := by
    funext t
    exact engleGranger_fit_residual_on_rank hn Z trend ω hR t
  rw [hYin,hZin]

end Hansen_METRICS.Ch16
