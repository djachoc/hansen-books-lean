import Hansen_METRICS.Ch16.EngleGrangerFittedFirstStage
import Hansen_METRICS.Ch16.EngleGrangerDriftResidual
import Hansen_METRICS.Ch16.EngleGrangerVectorInteriorLagL1
import Hansen_METRICS.Ch16.EngleGrangerFittedTrendL1

noncomputable section

open Filter MeasureTheory Matrix Set
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Topology ENNReal Matrix

namespace Hansen_METRICS.Ch16

private theorem egColumnNorm0 {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) :
    0 ≤ engleGrangerLagColumnNorm A := by unfold engleGrangerLagColumnNorm; positivity

private theorem eg_lag_l1_gram_guard_congr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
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

/-- ECON Theorem 16.20. The actual residual ADF lag Gram is consistent in
the induced ℓ¹ column norm under the original assumptions, including the
estimated first-stage direction and either deterministic specification. -/
theorem engleGranger_fitted_residual_lag_gram_l1_consistent {Ω : Type*} [MeasurableSpace Ω]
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
      engleGrangerLagColumnNorm ((n:ℝ)⁻¹ • (Aᵀ * A) - engleGrangerDirectionPopulationGram P u (q n) (c n ω)))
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
  let C (n : ℕ) (ω : Ω) := ∑ j, |c n ω j|
  let M (n : ℕ) (ω : Ω) := 2*C n ω*‖normalizedLevelPath Z n ω‖
  have hC : ADFBoundedInProb P C := by
    apply adf_boundedInProb_sum
    intro j _
    exact (hc j).mono (Eventually.of_forall fun n => ae_of_all _ fun ω => by rw [abs_abs])
  have hP := engleGranger_level_path_norm_bounded Z hν hPath
  have hMnorm : ADFBoundedInProb P M := ((adf_boundedInProb_const 2).mul hC).mul hP
  have hOrder := engleGranger_order_div_tendsto q hq hRate
  have hEnds : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, ∀ j : Fin (q n), let s := (q n:ℤ)-j.val-1;
      |W n ω (s+(n-q n:ℕ))-W n ω s| ≤ Real.sqrt n* |M n ω| := by
    filter_upwards [eventually_gt_atTop (0:ℕ),hOrder.eventually (Iio_mem_nhds zero_lt_one)] with n hn hqn
    refine ae_of_all _ fun ω j => ?_
    let s : ℤ := (q n:ℤ)-j.val-1
    have hj := j.isLt
    have hq' : q n ≤ n := by
      have h := (div_lt_one (Nat.cast_pos.mpr hn)).mp (show (q n:ℝ)/n < 1 from hqn)
      exact (Nat.cast_lt.mp h).le
    have hPoint (t : ℤ) (ht₁ : 0 ≤ t) (ht₂ : t ≤ n) :
        |W n ω t| ≤ Real.sqrt n*C n ω*‖normalizedLevelPath Z n ω‖ := by
      let k := t.toNat
      have hk : (k:ℤ) = t := Int.toNat_of_nonneg ht₁
      have hk' : k ≤ n := by omega
      have hcZ (j : Fin (m+1)) : |(Z t ω).ofLp j| ≤ Real.sqrt n*‖normalizedLevelPath Z n ω‖ := by
        have he : normalizedLevelPath Z n ω (levelGridTime n k,j) =
            (Real.sqrt n)⁻¹*(Z t ω).ofLp j := by
          change ((Real.sqrt n)⁻¹ • Z ((seriesGridIndex n (levelGridTime n k)).val:ℤ) ω).ofLp j = _
          rw [seriesGridIndex_levelGridTime,min_eq_right hk',hk]
          rfl
        have hb := lp.norm_apply_le_norm ENNReal.top_ne_zero (normalizedLevelPath Z n ω) (levelGridTime n k,j)
        rw [he,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt (n:ℝ))⁻¹)] at hb
        have h := mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg n)
        rwa [← mul_assoc,mul_inv_cancel₀ (Real.sqrt_pos.2 (Nat.cast_pos.mpr hn)).ne',one_mul] at h
      calc
        _ ≤ ∑ j, |c n ω j * (Z t ω).ofLp j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, |c n ω j| * (Real.sqrt n*‖normalizedLevelPath Z n ω‖) := by
          simp only [abs_mul]
          exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hcZ j) (abs_nonneg _)
        _ = _ := by rw [← Finset.sum_mul]; dsimp [C]; ring
    have hs₀ : 0 ≤ s := by dsimp [s]; omega
    have hs : s ≤ n := by dsimp [s]; omega
    have ht₀ : 0 ≤ s+((n-q n:ℕ):ℤ) := by positivity
    have ht : s+((n-q n:ℕ):ℤ) ≤ n := by dsimp [s]; omega
    change |W n ω (s+((n-q n:ℕ):ℤ))-W n ω s| ≤ Real.sqrt n* |M n ω|
    refine (abs_sub _ _).trans ?_
    have h := add_le_add (hPoint _ ht₀ ht) (hPoint _ hs₀ hs)
    exact h.trans_eq (by
      have hM0 : 0 ≤ M n ω := by dsimp [M]; apply mul_nonneg ?_ (norm_nonneg _); dsimp [C]; positivity
      rw [abs_of_nonneg hM0]
      dsimp only [M]
      ring)
  have hDiff := engleGranger_lag_gram_affine_l1_perturbation q W a b M hOrder hb hMnorm hEnds
  have hRaw := engleGranger_random_direction_interior_lag_l1_consistent hM hΔ q hq hRate c hc
  have hh := adf_tendstoInMeasure_zero_add hDiff hRaw
  have hApprox : TendstoInMeasure P (fun (n : ℕ) ω => engleGrangerLagColumnNorm ((n:ℝ)⁻¹ • ((B n ω)ᵀ * B n ω)-G n ω))
      atTop (fun _ => 0) := by
    apply adf_tendstoInMeasure_zero_of_abs_le hh
    refine Eventually.of_forall fun n => ae_of_all _ fun ω => ?_
    let L := (n:ℝ)⁻¹ • ((B n ω)ᵀ * B n ω - (A n ω)ᵀ * A n ω)
    let D := (n:ℝ)⁻¹ • ((A n ω)ᵀ * A n ω) - G n ω
    let E := (n:ℝ)⁻¹ • ((B n ω)ᵀ * B n ω) - G n ω
    change |engleGrangerLagColumnNorm E| ≤ |engleGrangerLagColumnNorm L+engleGrangerLagColumnNorm D|
    have he : L+D = E := by dsimp only [L,D,E]; rw [smul_sub]; abel
    rw [abs_of_nonneg (egColumnNorm0 E),abs_of_nonneg (add_nonneg (egColumnNorm0 L) (egColumnNorm0 D)),← he]
    exact engleGranger_lag_column_norm_add_le L D
  refine eg_lag_l1_gram_guard_congr hApprox hBad ?_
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
