import Hansen_METRICS.Ch16.GrangerStationary

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Matrix Filter MeasureTheory ProbabilityTheory Function
open scoped Matrix Matrix.Norms.L2Operator Topology RealInnerProductSpace ENNReal

namespace Hansen_METRICS.Ch16

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}

def grangerCoordinate (i : Fin m) : TimeSeriesL2 P m →L[ℝ] Lp ℝ 2 P :=
  (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin m => ℝ) i).compLpL 2 P

theorem granger_coordinate_ae (i : Fin m) (U : TimeSeriesL2 P m) :
    ∀ᵐ ω ∂P, grangerCoordinate i U ω = (U ω).ofLp i :=
  ContinuousLinearMap.coeFn_compLpL _ _

theorem granger_cross_inner (X Y : TimeSeriesL2 P m) (i j : Fin m) :
    innovationCrossMoment X Y i j = ⟪grangerCoordinate i X, grangerCoordinate j Y⟫ := by
  rw [MeasureTheory.L2.inner_def]
  unfold innovationCrossMoment
  apply integral_congr_ae
  filter_upwards [granger_coordinate_ae i X, granger_coordinate_ae j Y] with ω hX hY
  simp only [Real.inner_apply, hX, hY]

theorem granger_cross_sub (X Y U V : TimeSeriesL2 P m) :
    innovationCrossMoment (X-Y) (U-V) =
      innovationCrossMoment X U - innovationCrossMoment X V -
      innovationCrossMoment Y U + innovationCrossMoment Y V := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, granger_cross_inner, map_sub, inner_sub_left,
    inner_sub_right]
  ring

theorem granger_lag_covariance_of_l2 (U : ℤ → TimeSeriesL2 P m)
    (Z : VectorSeries Ω m) (hZ : ∀ t, U t =ᵐ[P] Z t) (h : ℤ) :
    innovationCrossMoment (U 0) (U (-h)) = seriesLagCovariance P Z h := by
  ext i j
  unfold innovationCrossMoment seriesLagCovariance
  apply integral_congr_ae
  filter_upwards [hZ 0, hZ (-h)] with ω h₁ h₂
  rw [h₁, h₂]

/-- ECON Theorem 16.18. An absolutely summable covariance sequence gives zero long-run
covariance after first differencing a stationary process. -/
theorem granger_difference_covariance_zero (U : ℤ → TimeSeriesL2 P m)
    (hU : StrictStationaryL2 U)
    (hAbs : Summable (fun h : ℤ => ‖innovationCrossMoment (U 0) (U (-h))‖)) :
    (∑' h : ℤ, innovationCrossMoment (U 0 - U (-1)) (U (-h) - U (-h-1))) = 0 := by
  let G := fun h : ℤ => innovationCrossMoment (U 0) (U (-h))
  let R := fun h : ℤ => G (h+1)
  let L := fun h : ℤ => G (h-1)
  have hG : Summable G := hAbs.of_norm
  let shift : ℤ ≃ ℤ := Equiv.addRight 1
  have hR₀ : Summable R := shift.summable_iff.mpr hG
  have hL₀ : Summable L := shift.symm.summable_iff.mpr hG
  have hR : (∑' h, R h) = ∑' h, G h := shift.tsum_eq G
  have hL : (∑' h, L h) = ∑' h, G h := shift.symm.tsum_eq G
  have heq (h : ℤ) :
      innovationCrossMoment (U 0 - U (-1)) (U (-h) - U (-h-1)) =
        G h - R h - L h + G h := by
    have h₁ := granger_stationary_crossMoment U hU 0 (-h+1) (-1)
    have h₂ := granger_stationary_crossMoment U hU 0 (-h) (-1)
    simp only [zero_add] at h₁ h₂
    rw [show -h + 1 + -1 = -h by omega] at h₁
    rw [granger_cross_sub, h₁, show -h - 1 = -h + -1 by omega, h₂]
    simp only [R, L, G, show -h + -1 = -(h+1) by omega, show -h+1 = -(h-1) by omega]
  simp_rw [heq]
  rw [(hG.sub hR₀ |>.sub hL₀).tsum_add hG, (hG.sub hR₀).tsum_sub hL₀,
    hG.tsum_sub hR₀, hR, hL]
  abel

set_option maxHeartbeats 1100000 in
/-- ECON Theorem 16.18. The time average of each coordinate converges to zero in L² when the
uncentered second moments are absolutely summable. -/
theorem granger_average_coordinate_zero (U : ℤ → TimeSeriesL2 P m)
    (hU : StrictStationaryL2 U)
    (hAbs : Summable (fun h : ℤ => ‖innovationCrossMoment (U 0) (U (-h))‖)) (k : Fin m) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ i : Fin n, grangerCoordinate k (U (i : ℕ)))
      atTop (𝓝 0) := by
  let Γ := fun h : ℤ => ‖innovationCrossMoment (U 0) (U (-h))‖
  let C := ∑' h : ℤ, Γ h
  let X := fun t : ℤ => grangerCoordinate k (U t)
  have hLag (s t : ℤ) : ⟪X s, X t⟫ ≤ Γ (s-t) := by
    have h := granger_stationary_crossMoment U hU s t (-s)
    rw [show s + -s = 0 by omega, show t + -s = -(s-t) by omega] at h
    rw [← granger_cross_inner, ← h]
    apply (le_abs_self _).trans
    simpa only [Γ, Real.norm_eq_abs] using
      granger_norm_entry_le (innovationCrossMoment (U 0) (U (-(s-t)))) k k
  have hSum (n : ℕ) :
      ‖∑ i : Fin n, X (i : ℕ)‖ ^ 2 ≤ (n : ℝ) * C := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [sum_inner, inner_sum]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, Γ ((i : ℕ) - (j : ℕ)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hLag i j
      _ ≤ ∑ i : Fin n, C := by
        apply Finset.sum_le_sum
        intro i _
        let g (j : Fin n) : ℤ := ((i : ℕ) : ℤ) - (j : ℕ)
        have hInjective : Injective g := fun j j' h => Fin.ext (by dsimp [g] at h; omega)
        have hg : ∑ j : Fin n, Γ (g j) = ∑ h ∈ Finset.univ.image g, Γ h :=
          (Finset.sum_image (fun _ _ _ _ hij => hInjective hij)).symm
        change ∑ j : Fin n, Γ (g j) ≤ C
        rw [hg]
        exact hAbs.sum_le_tsum _ (fun _ _ => norm_nonneg _)
      _ = (n : ℝ) * C := by simp
  let avg (n : ℕ) := (n : ℝ)⁻¹ • ∑ i : Fin n, X (i : ℕ)
  have hBound : ∀ᶠ n in atTop, ‖avg n‖^2 ≤ C / (n : ℝ) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    dsimp only [avg]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn'.le), mul_pow]
    calc
      _ ≤ ((n : ℝ)⁻¹)^2 * ((n : ℝ) * C) :=
        mul_le_mul_of_nonneg_left (hSum n) (sq_nonneg _)
      _ = _ := by field_simp
  have hRate := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul C
  have hRate' : Tendsto (fun n : ℕ => C / (n : ℝ)) atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => C * ((n : ℝ)⁻¹)) atTop (𝓝 (C * 0)) at hRate
    simpa only [div_eq_mul_inv, mul_zero] using hRate
  have hLim : Tendsto (fun n : ℕ => ‖avg n‖^2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hRate'
      (Eventually.of_forall fun _ => sq_nonneg _) hBound
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hs := (Real.continuous_sqrt.tendsto 0).comp hLim
  change Tendsto (fun n : ℕ => Real.sqrt (‖avg n‖^2)) atTop (𝓝 (Real.sqrt 0)) at hs
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs

end Hansen_METRICS.Ch16
