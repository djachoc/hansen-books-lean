import Hansen_METRICS.Ch16.GrangerCointegration

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace Hansen_METRICS.Ch16

set_option maxHeartbeats 4000000 in
/-- ECON Theorem 16.17. The stationary rotation of cointegrated levels has the moving-average
transfer obtained by removing the unit-root factor on the cointegrating span. -/
theorem granger_levels_stationary_state {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m r : ℕ} (hr : r ≤ m)
    (Y D e U : ℤ → TimeSeriesL2 P m) (drift : EuclideanSpace ℝ (Fin m))
    (B : Matrix (Fin m) (Fin r) ℝ) (Bp : Matrix (Fin m) (Fin (m-r)) ℝ)
    (hB : B.rank = r) (hBp : Bp.rank = m-r) (hOrth : Bᵀ * Bp = 0)
    (hCoint : fullRankShortMemory P (cointegrationBlocks hr B Bp (fun t ω => Y t ω)))
    (theta : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (hW : Assumption16_1 D e theta) (hS : (innovationCrossMoment (e 0) (e 0)).PosDef)
    (hDiff : ∀ t, Y t - Y (t-1) = constantTimeSeriesL2 P drift + D t)
    (hU : StrictStationaryL2 U)
    (hRep : ∀ t : ℤ, HasSum (fun j : ℕ => woldApply (beveridgeNelsonCoefficient theta j)
      (e (t-j))) (U t))
    (hBN : ∀ t : ℤ, D t = woldApply (∑' n, theta n) (e t) + U t - U (t-1)) :
    let J := grangerProjection B
    let Jp := grangerProjection Bp
    let T := ∑' j, theta j
    let K := fun j => J * beveridgeNelsonCoefficient theta j + Jp * theta j
    let V := grangerRotatedState J Jp Y
    J*T = 0 ∧
    (Matrix.toEuclideanCLM (𝕜 := ℝ) J) drift = 0 ∧
    IsUnit (∑' j, K j) ∧
    ∃ b : EuclideanSpace ℝ (Fin m),
      (∀ t, HasSum (fun j : ℕ => woldApply (K j) (e (t-j)))
        (V t - constantTimeSeriesL2 P b)) ∧
      (drift = 0 → b = (Matrix.toEuclideanCLM (𝕜 := ℝ) J) (∫ ω, Y 0 ω ∂P)) := by
  intro J Jp T K V
  let F := grangerRowStack hr B Bp
  let Z := cointegrationBlocks hr B Bp (fun t ω => Y t ω)
  let X := fun t => woldApply F (V t)
  let x := ∫ ω, X 0 ω ∂P
  let Xc := fun t => X t - constantTimeSeriesL2 P x
  have hf : IsUnit F := granger_rowStack_isUnit hr B Bp hB hBp hOrth
  have hfdet : IsUnit F.det := (Matrix.isUnit_iff_isUnit_det _).mp hf
  have hXae (t : ℤ) : X t =ᵐ[P] Z t := granger_rotated_state_ae hr B Bp hB hBp hOrth Y t
  have hXstat : StrictStationaryL2 X := granger_path_to_finite X Z hXae hCoint.2.1
  have hXcae (t : ℤ) : Xc t =ᵐ[P] (fun ω => Z t ω - ∫ w, Z t w ∂P) := by
    have hm : (∫ w, Z t w ∂P) = x := by
      rw [← integral_congr_ae (hXae t)]
      exact granger_stationary_mean X hXstat t
    filter_upwards [hXae t, Lp.coeFn_sub (X t) (constantTimeSeriesL2 P x),
      (memLp_const (μ := P) (p := 2) x).coeFn_toLp] with ω h₁ h₂ h₃
    simp only [Xc, hm]
    exact h₂.trans (congrArg₂ (·-·) h₁ h₃)
  have hXcstat : StrictStationaryL2 Xc := granger_stationary_affine X hXstat (1 : Matrix (Fin m) (Fin m) ℝ) (-x)
    Xc (fun t => by rw [granger_wold_one, granger_constant_neg]; exact sub_eq_add_neg _ _)
  have hXcabs : Summable (fun h : ℤ => ‖innovationCrossMoment (Xc 0) (Xc (-h))‖) := by
    simpa only [granger_lag_covariance_of_l2 Xc _ hXcae] using hCoint.2.2.1
  let L := J * F⁻¹
  let E := fun t => woldApply L (Xc t)
  let c := (Matrix.toEuclideanCLM (𝕜 := ℝ) L) x
  have hEstate (t : ℤ) : E t = woldApply J (Y t) - constantTimeSeriesL2 P c := by
    have hJv : woldApply J (V t) = woldApply J (Y t) := by
      dsimp only [V, grangerRotatedState]
      rw [granger_wold_map_add, ← granger_wold_mul, ← granger_wold_mul]
      rw [show J*J=J from granger_proj_idem B hB, show J*Jp=0 from
        granger_proj_orthogonal B Bp hOrth, granger_wold_zero, add_zero]
    dsimp only [E, Xc, X]
    rw [granger_wold_map_sub, ← granger_wold_mul, granger_wold_constant]
    have hLF : L * F = J := by
      dsimp only [L]
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hfdet, Matrix.mul_one]
    rw [hLF, hJv]
  have hEstat : StrictStationaryL2 E := granger_stationary_affine Xc hXcstat L 0 E (fun t => by
    rw [show constantTimeSeriesL2 P (0 : EuclideanSpace ℝ (Fin m)) = 0 from granger_constant_zero,
      add_zero])
  have hEabs := granger_cross_absolute_transform L Xc hXcabs
  have hEread (t : ℤ) : E t - E (t-1) = woldApply J (Y t - Y (t-1)) := by
    rw [hEstate, hEstate, granger_wold_map_sub]
    abel
  obtain ⟨hPermanent, hJd⟩ := granger_no_permanent_cointegration Y D e E J drift theta
    hW hS hDiff hEstat hEabs hEread
  let UJ := fun t => woldApply J (U t)
  have hUJstat : StrictStationaryL2 UJ := granger_stationary_affine U hU J 0 UJ (fun t => by
    rw [show constantTimeSeriesL2 P (0 : EuclideanSpace ℝ (Fin m)) = 0 from granger_constant_zero,
      add_zero])
  have hUJrep (t : ℤ) : HasSum (fun j : ℕ => woldApply
      (J * beveridgeNelsonCoefficient theta j) (e (t-j))) (UJ t) :=
    granger_wold_hasSum_left J (hRep t)
  have hCb := beveridgeNelson_coefficient_summable hW.tail_norm_series
  have hUJabs := (movingAverage_longRunCovariance (fun t ω => UJ t ω) UJ e _ (fun _ => EventuallyEq.rfl)
    hW.white_noise (granger_wold_abs_left J hCb) hUJrep).1
  have hUJdiff (t : ℤ) : E t - E (t-1) = UJ t - UJ (t-1) := by
    rw [hEread, hDiff, granger_wold_map_add, granger_wold_constant, hJd, granger_constant_zero, zero_add,
      hBN, granger_wold_map_sub, granger_wold_map_add, ← granger_wold_mul]
    change woldApply (J*T) (e t) + UJ t - UJ (t-1) = _
    rw [hPermanent, granger_wold_zero, zero_add]
  have hAgree := granger_constant_difference_zero E UJ hEstat hUJstat hEabs hUJabs hUJdiff
  have hJPQ : J + Jp = 1 := granger_complement_resolution hr B Bp hB hBp hOrth
  have hTrend : woldApply Jp (constantTimeSeriesL2 P drift) = constantTimeSeriesL2 P drift := by
    have hzero : woldApply J (constantTimeSeriesL2 P drift) = 0 := by
      rw [granger_wold_constant, hJd, granger_constant_zero]
    have h := woldApply_add J Jp (constantTimeSeriesL2 P drift)
    rwa [hJPQ, granger_wold_one, hzero, zero_add, eq_comm] at h
  let b := c+drift
  let W := fun t => V t - constantTimeSeriesL2 P b
  have hWrep (t : ℤ) : HasSum (fun n : ℕ => woldApply (K n) (e (t-n))) (W t) := by
    have hx := hAgree t
    rw [hEstate] at hx
    have hv : W t = UJ t + woldApply Jp (D t) := by
      dsimp only [W, V, grangerRotatedState]
      rw [hDiff, granger_wold_map_add, hTrend]
      change _ - constantTimeSeriesL2 P (c + drift) = _
      rw [granger_constant_add]
      calc
        _ = (woldApply J (Y t) - constantTimeSeriesL2 P c) + woldApply Jp (D t) := by abel
        _ = _ := by rw [hx]
    rw [hv]
    simpa only [K, woldApply_add] using
      (hUJrep t).add (granger_wold_hasSum_left Jp (hW.wold_representation t))
  have hW0 := granger_filter_mean_zero hW.innovations_centered hWrep
  have hWX (t : ℤ) : woldApply F (W t) = Xc t := by
    have ht (s : ℤ) : V s = W s + constantTimeSeriesL2 P b := by dsimp only [W]; abel
    have hn : (Matrix.toEuclideanCLM (𝕜 := ℝ) F) b = x := by
      have hm := congrArg (fun A : TimeSeriesL2 P m => ∫ ω, woldApply F A ω ∂P) (ht 0)
      rw [granger_wold_map_add, granger_integral_add, granger_wold_integral F (W 0), hW0 0,
        map_zero, zero_add, granger_wold_constant, granger_integral_constant] at hm
      exact hm.symm
    dsimp only [W, Xc, X]
    rw [granger_wold_map_sub, granger_wold_constant, hn]
  let M := fun n => F * K n
  have hMrep (t : ℤ) : HasSum (fun n : ℕ => woldApply (M n) (e (t-n))) (Xc t) := by
    rw [← hWX]
    exact granger_wold_hasSum_left F (hWrep t)
  have hK : Summable (fun n => ‖K n‖) :=
    ((granger_wold_abs_left J hCb).add
      (granger_wold_abs_left Jp (granger_matrix_abs_of_summable hW.coefficient_series))).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun _ => norm_add_le _ _)
  have hCov := (movingAverage_longRunCovariance _ Xc e M hXcae hW.white_noise
    (granger_wold_abs_left F hK) hMrep).2
  have hSum : (∑' n, M n) = F * ∑' n, K n := hK.of_norm.tsum_mul_left F
  have hFull := hCoint.2.2.2
  rw [hCov, hSum] at hFull
  have hUnit : IsUnit (∑' n, K n) := by
    have hProd := hFull.isUnit
    exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hProd))
  refine ⟨hPermanent, hJd, hUnit, b, hWrep, ?_⟩
  intro hdz
  change c+drift = _
  rw [hdz, add_zero]
  have hc : (∫ ω, E 0 ω ∂P) = 0 := by
    rw [hAgree 0]
    dsimp only [UJ]
    rw [granger_wold_integral, granger_filter_mean_zero hW.innovations_centered hRep, map_zero]
  rw [hEstate, granger_integral_sub, granger_wold_integral, granger_integral_constant] at hc
  exact (sub_eq_zero.mp hc).symm

end Hansen_METRICS.Ch16
