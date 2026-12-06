import Hansen_METRICS.Ch16.GrangerStationaryCovariance
import Hansen_METRICS.Ch16.GrangerVECMRecurrence

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Matrix Filter MeasureTheory ProbabilityTheory Function
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace Hansen_METRICS.Ch16

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}

theorem granger_matrix_abs_of_summable {A : ℕ → Matrix (Fin m) (Fin m) ℝ} (hA : Summable A) :
    Summable (fun n => ‖A n‖) := by
  apply granger_abs_summable_of_entries
  intro i j
  have h := ((Pi.hasSum.mp ((Pi.hasSum.mp hA.hasSum) i)) j).summable
  exact summable_norm_iff.mpr h

theorem granger_wold_integral (A : Matrix (Fin m) (Fin m) ℝ) (U : TimeSeriesL2 P m)
    [IsFiniteMeasure P] :
    (∫ ω, woldApply A U ω ∂P) = (Matrix.toEuclideanCLM (𝕜 := ℝ) A) (∫ ω, U ω ∂P) := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  exact (integral_congr_ae (L.coeFn_compLp U)).trans
    (L.integral_comp_comm ((Lp.memLp U).integrable (by norm_num)))

theorem granger_integral_constant [IsProbabilityMeasure P] (a : EuclideanSpace ℝ (Fin m)) :
    (∫ ω, constantTimeSeriesL2 P a ω ∂P) = a := by
  unfold constantTimeSeriesL2
  rw [integral_congr_ae (memLp_const (μ := P) (p := 2) a).coeFn_toLp, integral_const,
    probReal_univ, one_smul]

theorem granger_constant_zero [IsFiniteMeasure P] :
    constantTimeSeriesL2 P (0 : EuclideanSpace ℝ (Fin m)) = 0 := by
  apply Lp.ext
  filter_upwards [(memLp_const (μ := P) (p := 2) (0 : EuclideanSpace ℝ (Fin m))).coeFn_toLp,
    Lp.coeFn_zero (E := EuclideanSpace ℝ (Fin m)) (p := 2) (μ := P)] with ω h₁ h₂
  exact h₁.trans h₂.symm

theorem granger_constant_neg [IsFiniteMeasure P] (a : EuclideanSpace ℝ (Fin m)) :
    constantTimeSeriesL2 P (-a) = -(constantTimeSeriesL2 P a) := by
  have h := granger_wold_constant_sub (P := P) 0 a
  rwa [granger_constant_zero, zero_sub, zero_sub, eq_comm] at h

theorem granger_constant_add [IsFiniteMeasure P] (a b : EuclideanSpace ℝ (Fin m)) :
    constantTimeSeriesL2 P (a+b) = constantTimeSeriesL2 P a + constantTimeSeriesL2 P b := by
  have h := granger_wold_constant_sub (P := P) a (-b)
  rwa [granger_constant_neg, sub_neg_eq_add, sub_neg_eq_add, eq_comm] at h

theorem granger_integral_add [IsFiniteMeasure P] (U V : TimeSeriesL2 P m) :
    (∫ ω, (U+V) ω ∂P) = (∫ ω, U ω ∂P) + ∫ ω, V ω ∂P := by
  rw [integral_congr_ae (Lp.coeFn_add U V)]
  exact integral_add ((Lp.memLp U).integrable (by norm_num)) ((Lp.memLp V).integrable (by norm_num))

theorem granger_integral_sub [IsFiniteMeasure P] (U V : TimeSeriesL2 P m) :
    (∫ ω, (U-V) ω ∂P) = (∫ ω, U ω ∂P) - ∫ ω, V ω ∂P := by
  rw [integral_congr_ae (Lp.coeFn_sub U V)]
  exact integral_sub ((Lp.memLp U).integrable (by norm_num)) ((Lp.memLp V).integrable (by norm_num))

theorem granger_cross_absolute_transform (A : Matrix (Fin m) (Fin m) ℝ)
    (U : ℤ → TimeSeriesL2 P m)
    (h : Summable (fun h : ℤ => ‖innovationCrossMoment (U 0) (U (-h))‖)) :
    Summable (fun h : ℤ =>
      ‖innovationCrossMoment (woldApply A (U 0)) (woldApply A (U (-h)))‖) := by
  refine ((h.mul_left ‖A‖).mul_right ‖Aᵀ‖).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro h
  rw [innovationCrossMoment_woldApply]
  exact (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))

/-- ECON Theorem 16.17. If two short-memory series have a common time-independent difference,
their random fluctuations coincide. -/
theorem granger_constant_difference_zero (V W : ℤ → TimeSeriesL2 P m)
    (hV : StrictStationaryL2 V) (hW : StrictStationaryL2 W)
    (hVsum : Summable (fun h : ℤ => ‖innovationCrossMoment (V 0) (V (-h))‖))
    (hWsum : Summable (fun h : ℤ => ‖innovationCrossMoment (W 0) (W (-h))‖))
    (hDelta : ∀ t : ℤ, V t - V (t-1) = W t - W (t-1)) : ∀ t, V t = W t := by
  let d := V 0 - W 0
  have hDiff (t : ℤ) : V t - W t = V (t-1) - W (t-1) := by
    calc
      _ = (V t - V (t-1)) + (V (t-1) - W (t-1)) - (W t - W (t-1)) := by abel
      _ = _ := by rw [hDelta]; abel
  have hs (t : ℤ) : V t - W t = d := by
    induction t using Int.induction_on with
    | zero => rfl
    | succ t ih =>
      rw [hDiff, show (t : ℤ)+1-1=(t : ℤ) by omega]
      exact ih
    | pred t ih =>
      exact (hDiff (-(t : ℤ))).symm.trans ih
  have hCoords (i : Fin m) : grangerCoordinate i d = 0 := by
    have hv := granger_average_coordinate_zero V hV hVsum i
    have hw := granger_average_coordinate_zero W hW hWsum i
    have h0 := hv.sub hw
    rw [sub_zero] at h0
    have hconst : Tendsto (fun _ : ℕ => grangerCoordinate i d) atTop (𝓝 0) :=
      h0.congr' (by
        filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
        simp only [← smul_sub, ← Finset.sum_sub_distrib, ← map_sub, hs, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin]
        rw [← Nat.cast_smul_eq_nsmul ℝ]
        rw [smul_smul, inv_mul_cancel₀ (show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne'), one_smul])
    exact tendsto_nhds_unique tendsto_const_nhds hconst
  have hd : d = 0 := by
    apply Lp.ext
    have hae := ae_all_iff.mpr fun i => granger_coordinate_ae i d
    filter_upwards [hae, Lp.coeFn_zero (E := EuclideanSpace ℝ (Fin m)) (p := 2) (μ := P),
      Lp.coeFn_zero (E := ℝ) (p := 2) (μ := P)] with ω hh h0 hz
    change d ω = (0 : TimeSeriesL2 P m) ω
    rw [h0]
    apply PiLp.ext
    intro i
    rw [← hh i, hCoords i, hz]
    rfl
  intro t
  exact sub_eq_zero.mp ((hs t).trans hd)

theorem granger_wold_hasSum_left (B : Matrix (Fin m) (Fin m) ℝ)
    {e : ℤ → TimeSeriesL2 P m} {t : ℤ}
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {x : TimeSeriesL2 P m}
    (h : HasSum (fun n : ℕ => woldApply (A n) (e (t-n))) x) :
    HasSum (fun n : ℕ => woldApply (B * A n) (e (t-n))) (woldApply B x) := by
  have hh := h.mapL (grangerWoldCLM (P := P) B)
  change HasSum (fun n : ℕ => woldApply B (woldApply (A n) (e (t-n)))) (woldApply B x) at hh
  simpa only [granger_wold_mul] using hh

theorem granger_wold_abs_left (B : Matrix (Fin m) (Fin m) ℝ)
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ} (hA : Summable (fun n => ‖A n‖)) :
    Summable (fun n => ‖B * A n‖) :=
  (hA.mul_left ‖B‖).of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_mul_le _ _)

theorem granger_zero_covariance_factor (S B : Matrix (Fin m) (Fin m) ℝ)
    (hS : S.PosDef) (h : B * S * Bᵀ = 0) : B = 0 := by
  ext i j
  have hRow : B i = 0 := by
    by_contra hne
    have hQ := hS.dotProduct_mulVec_pos hne
    simp only [star_trivial] at hQ
    have hDiag : (B * S * Bᵀ) i i = B i ⬝ᵥ S *ᵥ B i := by
      rw [Matrix.mul_assoc]
      simp [Matrix.mul_apply, dotProduct, Matrix.mulVec, Matrix.transpose_apply]
    rw [h, Matrix.zero_apply] at hDiag
    linarith
  exact congrFun hRow j

set_option maxHeartbeats 1500000 in
/-- ECON Theorem 16.17. The level component of a stationary, short-memory block has no drift
or permanent innovation loadings. -/
theorem granger_no_permanent_cointegration [IsProbabilityMeasure P]
    (Y D e X : ℤ → TimeSeriesL2 P m) (J : Matrix (Fin m) (Fin m) ℝ)
    (a : EuclideanSpace ℝ (Fin m)) (theta : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (hW : Assumption16_1 D e theta) (hS : (innovationCrossMoment (e 0) (e 0)).PosDef)
    (hDiff : ∀ t, Y t - Y (t-1) = constantTimeSeriesL2 P a + D t)
    (hX : StrictStationaryL2 X)
    (hAbs : Summable (fun h : ℤ => ‖innovationCrossMoment (X 0) (X (-h))‖))
    (hRead : ∀ t, X t - X (t-1) = woldApply J (Y t - Y (t-1))) :
    J * (∑' n, theta n) = 0 ∧ (Matrix.toEuclideanCLM (𝕜 := ℝ) J) a = 0 := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) J
  have hDrift : L a = 0 := by
    have h := congrArg (fun U : TimeSeriesL2 P m => ∫ ω, U ω ∂P) (hRead 1)
    rw [hDiff, granger_wold_map_add, granger_wold_constant] at h
    have hsub : (∫ ω, (X 1 - X (1-1)) ω ∂P) = 0 := by
      rw [granger_integral_sub, granger_stationary_mean X hX 1,
        show (1 : ℤ) - 1 = 0 by omega, sub_self]
    have hadd : (∫ ω, (constantTimeSeriesL2 P (L a) + woldApply J (D 1)) ω ∂P) = L a := by
      rw [granger_integral_add,
        granger_integral_constant, granger_wold_integral, hW.centered, map_zero, add_zero]
    change _ = (∫ ω, (constantTimeSeriesL2 P (L a) + woldApply J (D 1)) ω ∂P) at h
    rw [hsub, hadd] at h
    exact h.symm
  refine ⟨?_, hDrift⟩
  have hDW (t : ℤ) : X t - X (t-1) = woldApply J (D t) := by
    rw [hRead t, hDiff, granger_wold_map_add, granger_wold_constant, hDrift,
      granger_constant_zero, zero_add]
  let M := fun n => J * theta n
  let V := fun t => woldApply J (D t)
  have hM := granger_wold_abs_left J (granger_matrix_abs_of_summable hW.coefficient_series)
  have hRep (t : ℤ) : HasSum (fun n : ℕ => woldApply (M n) (e (t-n))) (V t) :=
    granger_wold_hasSum_left J (hW.wold_representation t)
  have hCov := (movingAverage_longRunCovariance (fun t ω => V t ω) V e M
    (fun _ => EventuallyEq.rfl) hW.white_noise hM hRep).2
  have hSum : (∑' n, M n) = J * ∑' n, theta n := hW.coefficient_series.tsum_mul_left J
  have hZero : seriesLongRunCovariance P (fun t ω => V t ω) = 0 := by
    have hz := granger_difference_covariance_zero X hX hAbs
    have hh : X 0 - X (-1) = woldApply J (D 0) := by simpa using hDW 0
    unfold seriesLongRunCovariance
    simp only [hh, hDW] at hz
    exact hz
  rw [hZero, hSum] at hCov
  exact granger_zero_covariance_factor _ _ hS hCov.symm

end Hansen_METRICS.Ch16
