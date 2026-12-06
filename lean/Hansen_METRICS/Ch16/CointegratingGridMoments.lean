import Hansen_METRICS.Ch16.ForwardGridTimeWeights
import Hansen_METRICS.Ch16.UnitRootLinearTrend
import Hansen_METRICS.Ch16.CointegratingGramRank

noncomputable section

open Filter MeasureTheory Set Matrix
open scoped Matrix Matrix.Norms.L2Operator ENNReal NNReal Topology

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.19. The common observation grid, evaluated at its right endpoint. -/
def cointegratingGridTime (n : ℕ) (t : Fin n) : UnitTime :=
  levelGridTime n (t.val + 1)

/-- ECON Theorem 16.19. The right endpoint represents the observation date divided by the sample size. -/
theorem cointegratingGridTime_val (n : ℕ) (t : Fin n) :
    (cointegratingGridTime n t : ℝ) = ((t.val + 1 : ℕ) : ℝ) / n := by
  simp [cointegratingGridTime, levelGridTime, Nat.succ_le_of_lt t.isLt]

/-- ECON Theorem 16.19. The observation and forward-product grids have the same right endpoints. -/
theorem cointegratingGridTime_eq_unitTimeGrid (n : ℕ) (t : Fin n) :
    cointegratingGridTime n t = unitTimeGrid n t.succ := by
  apply Subtype.ext
  simp [cointegratingGridTime_val, unitTimeGrid]

/-- ECON Theorem 16.19. Averaging over the right grid also converges along
uniformly varying paths and arbitrary deterministic subsequences of sample sizes. -/
theorem cointegrating_grid_mean_tendsto {m : ℕ} {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {p : UnitPath m} {q : ℕ → UnitPath m} (hq : Tendsto q atTop (𝓝 p))
    (hp : ∀ j, Continuous (fun t : UnitTime => p (t,j))) {w : ℝ → ℝ}
    (hw : Continuous w) {W : ℝ≥0} (hW : ∀ x ∈ UnitTime, ‖w x‖ ≤ (W : ℝ)) :
    Tendsto (fun j => weightedLevelGridReadout w (k j) 0 (k j) (k j) (q j)) atTop
      (𝓝 (unitPathIntegral w 0 1 p)) := by
  have h := (weightedLevelGridReadout_tendsto hw (fun _ => 0) id id (by simp)
    (by norm_num [UnitTime] : (0 : ℝ) ∈ UnitTime) (by norm_num [UnitTime] : (1 : ℝ) ∈ UnitTime)
    zero_le_one one_ne_zero (by simp) (by simpa using tendsto_whole_grid_ratio)
    tendsto_whole_grid_ratio p hp)
  have hFixed : Tendsto (fun j => weightedLevelGridReadout w (k j) 0 (k j) (k j) p)
      atTop (𝓝 (unitPathIntegral w 0 1 p)) := by
    simpa only [inv_one, one_smul, id_eq, Function.comp_def] using h.comp hk
  obtain ⟨L,hL⟩ := weightedLevelGridReadout_lipschitz (m := m) hW
  have hErr : Tendsto (fun j => dist (weightedLevelGridReadout w (k j) 0 (k j) (k j) (q j))
    (weightedLevelGridReadout w (k j) 0 (k j) (k j) p)) atTop (𝓝 0) := by
    have hD : Tendsto (fun j => dist (q j) p) atTop (𝓝 0) := by
      simpa only [dist_self] using (hq.dist (tendsto_const_nhds (x := p)))
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
      (by simpa only [mul_zero] using (tendsto_const_nhds (x := (L : ℝ))).mul hD :
        Tendsto (fun j => (L : ℝ) * dist (q j) p) atTop (𝓝 0))
    exact Eventually.of_forall fun j => (hL (k j) 0 (k j) (k j) le_rfl).dist_le_mul _ _
  exact tendsto_of_tendsto_of_dist hFixed (by simpa only [dist_comm] using hErr)

/-- ECON Theorem 16.19. The sample moment vectors as rows of the affine coefficient equation. -/
def cointegratingCoefRows {m : ℕ} (a b : EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin 2) (Fin m) ℝ := fun i j => if i = 0 then a.ofLp j else b.ofLp j

private theorem continuous_cointegratingCoefRows {m : ℕ} :
    Continuous (fun z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) => cointegratingCoefRows z.1 z.2) := by
  apply continuous_matrix
  intro i j
  by_cases hi : i = 0
  · simpa [cointegratingCoefRows,hi,Function.comp_def] using (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_fst
  · simpa [cointegratingCoefRows,hi,Function.comp_def] using (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_snd

/-- ECON Theorem 16.19. Intercept and scaled time coefficient of the
projection of the normalized levels on the deterministic sample regressors. -/
def cointegratingGridAffine {m : ℕ} (n : ℕ) (trend : Bool) (p : UnitPath m) :
    Matrix (Fin 2) (Fin m) ℝ :=
  let a := weightedLevelGridReadout (fun _ => 1) n 0 n n p
  if trend then (trendGram n)⁻¹ * cointegratingCoefRows a (weightedLevelGridReadout id n 0 n n p)
  else cointegratingCoefRows a 0

/-- ECON Theorem 16.19. The limiting affine coefficients in either deterministic model. -/
def cointegratingPathAffine {m : ℕ} (trend : Bool) (p : UnitPath m) :
    Matrix (Fin 2) (Fin m) ℝ :=
  if trend then brownianTrendCoefficient p else cointegratingCoefRows (unitPathIntegral (fun _ => 1) 0 1 p) 0

/-- ECON Theorem 16.19. The sample deterministic coefficients converge to
the population affine projection along uniformly converging trajectories. -/
theorem cointegrating_grid_affine_tendsto {m : ℕ} {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {p : UnitPath m} {q : ℕ → UnitPath m} (hq : Tendsto q atTop (𝓝 p))
    (hp : ∀ j, Continuous (fun t : UnitTime => p (t,j))) (trend : Bool) :
    Tendsto (fun j => cointegratingGridAffine (k j) trend (q j)) atTop
      (𝓝 (cointegratingPathAffine trend p)) := by
  have hA := cointegrating_grid_mean_tendsto hk hq hp (w := fun _ => 1) continuous_const (W := 1)
    (by simp)
  have hB := cointegrating_grid_mean_tendsto hk hq hp (w := id) continuous_id (W := 1)
    (by intro x hx; simpa [Real.norm_eq_abs,abs_of_nonneg hx.1] using hx.2)
  cases trend
  · simpa only [cointegratingGridAffine,cointegratingPathAffine,Bool.false_eq_true,ite_false,Function.comp_def] using
      continuous_cointegratingCoefRows.continuousAt.tendsto.comp (hA.prodMk_nhds tendsto_const_nhds)
  · have hC := continuous_cointegratingCoefRows.continuousAt.tendsto.comp (hA.prodMk_nhds hB)
    let T := Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin m) ℝ
    have hm : Continuous (fun z : T => z.1*z.2) := by
      apply continuous_matrix
      intro i j
      simp only [Matrix.mul_apply]
      refine continuous_finsetSum _ fun k _ => ?_
      have h1 : Continuous (fun z : T => z.1 i k) :=
        (continuous_apply k).comp ((continuous_apply i).comp continuous_fst)
      have h2 : Continuous (fun z : T => z.2 k j) :=
        (continuous_apply j).comp ((continuous_apply k).comp continuous_snd)
      exact h1.mul h2
    have h := hm.continuousAt.tendsto.comp ((tendsto_inverse_trendGram.comp hk).prodMk_nhds hC)
    have he : limitTrendGram⁻¹ * cointegratingCoefRows (unitPathIntegral (fun _ => 1) 0 1 p)
        (unitPathIntegral id 0 1 p) = brownianTrendCoefficient p := by
      ext i j
      rw [limitTrendGram_inv]
      fin_cases i <;> simp [cointegratingCoefRows, brownianTrendCoefficient, Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg]
    simpa only [cointegratingGridAffine,cointegratingPathAffine,ite_true,Function.comp_def,he] using h

private def liftCointegratingCoefficients (m : ℕ) : (Fin m → ℝ) →L[ℝ] UnitPath m := by
  let L (a : Fin m → ℝ) : UnitPath m :=
    ⟨fun z => a z.2, memℓp_infty (⟨‖a‖, by
      rintro _ ⟨⟨t,j⟩,rfl⟩
      exact norm_le_pi_norm a j⟩)⟩
  exact LinearMap.mkContinuous
    { toFun := L
      map_add' := fun _ _ => lp.ext (funext fun _ => rfl)
      map_smul' := fun _ _ => lp.ext (funext fun _ => rfl) }
    1 (fun a => by
      rw [one_mul]
      exact lp.norm_le_of_forall_le (norm_nonneg a) fun z => norm_le_pi_norm a z.2)

/-- ECON Theorem 16.19. Affine detrending is continuous in the uniform
norm jointly in the path, intercept and trend coefficient. -/
theorem continuous_cointegrating_removeAffine {m : ℕ} :
    Continuous (fun z : UnitPath m × (Fin m → ℝ) × (Fin m → ℝ) =>
      removeAffinePath z.1 z.2.1 z.2.2) := by
  have he : (fun z : UnitPath m × (Fin m → ℝ) × (Fin m → ℝ) => removeAffinePath z.1 z.2.1 z.2.2) =
      fun z => z.1 - liftCointegratingCoefficients m z.2.1 -
        clockPath m id * liftCointegratingCoefficients m z.2.2 :=
    funext fun z => lp.ext (funext fun t => rfl)
  rw [he]
  exact (continuous_fst.sub ((liftCointegratingCoefficients m).continuous.comp continuous_snd.fst)).sub
    (continuous_const.mul ((liftCointegratingCoefficients m).continuous.comp continuous_snd.snd))

/-- ECON Theorem 16.19. Coordinate selection is continuous in the uniform path norm. -/
theorem continuous_cointegratingSelectedPath {m a : ℕ} (f : Fin a → Fin m) :
    Continuous (selectPathCoordinates f) := by
  apply (show LipschitzWith 1 (selectPathCoordinates f) from ?_).continuous
  apply LipschitzWith.of_dist_le_mul
  intro p q
  simp only [NNReal.coe_one,one_mul,dist_eq_norm]
  apply lp.norm_le_of_forall_le (norm_nonneg _)
  rintro ⟨t,j⟩
  exact lp.norm_apply_le_norm ENNReal.top_ne_zero (p-q) (t,f j)

/-- ECON Theorem 16.19. The residualized stochastic regressors on the sample grid. -/
def cointegratingGridPath {m : ℕ} (n : ℕ) (trend : Bool) (p : UnitPath (m+1)) : UnitPath m :=
  let C := cointegratingGridAffine n trend p
  selectPathCoordinates Fin.succ (removeAffinePath p (C 0) (C 1))

/-- ECON Theorem 16.19. The residualized Brownian regressors. -/
def cointegratingLimitPath {m : ℕ} (trend : Bool) (p : UnitPath (m+1)) : UnitPath m :=
  selectPathCoordinates Fin.succ (if trend then detrendedBrownianPath p else demeanedBrownianPath p)

/-- ECON Theorem 16.19. The two fitted Brownian paths share the same affine residual formula. -/
theorem cointegratingLimitPath_eq_affine {m : ℕ} (trend : Bool) (p : UnitPath (m+1)) :
    cointegratingLimitPath trend p =
      let C := cointegratingPathAffine trend p
      selectPathCoordinates Fin.succ (removeAffinePath p (C 0) (C 1)) := by
  cases trend
  · refine lp.ext (funext fun t => ?_)
    change p (t.1,t.2.succ) - _ - (t.1 : ℝ) * 0 = p (t.1,t.2.succ) -
      cointegratingCoefRows (unitPathIntegral (fun _ => 1) 0 1 p) 0 0 t.2.succ -
      (t.1 : ℝ) * cointegratingCoefRows (unitPathIntegral (fun _ => 1) 0 1 p) 0 1 t.2.succ
    simp [cointegratingCoefRows]
  · rfl

/-- ECON Theorem 16.19. The sample affine residual paths converge uniformly along convergent path inputs. -/
theorem cointegrating_grid_path_tendsto {m : ℕ} {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {p : UnitPath (m+1)} {q : ℕ → UnitPath (m+1)} (hq : Tendsto q atTop (𝓝 p))
    (hp : ∀ j, Continuous (fun t : UnitTime => p (t,j))) (trend : Bool) :
    Tendsto (fun j => cointegratingGridPath (k j) trend (q j)) atTop
      (𝓝 (cointegratingLimitPath trend p)) := by
  rw [cointegratingLimitPath_eq_affine]
  have hC := cointegrating_grid_affine_tendsto hk hq hp trend
  have hC0 := (continuous_apply (0 : Fin 2)).continuousAt.tendsto.comp hC
  have hC1 := (continuous_apply (1 : Fin 2)).continuousAt.tendsto.comp hC
  exact ((continuous_cointegratingSelectedPath Fin.succ).comp continuous_cointegrating_removeAffine).continuousAt.tendsto.comp
    (hq.prodMk_nhds (hC0.prodMk_nhds hC1))

/-- ECON Theorem 16.19. The limiting affine residual paths have continuous coordinates. -/
theorem cointegrating_limit_path_continuous {m : ℕ} {p : UnitPath (m+1)}
    (hp : ∀ j, Continuous fun t : UnitTime => p (t,j)) (trend : Bool) (j : Fin m) :
    Continuous (fun t : UnitTime => cointegratingLimitPath trend p (t,j)) := by
  rw [cointegratingLimitPath_eq_affine]
  change Continuous (fun t : UnitTime => p (t,j.succ) - cointegratingPathAffine trend p 0 j.succ -
    (t:ℝ)*cointegratingPathAffine trend p 1 j.succ)
  exact ((hp _).sub continuous_const).sub (continuous_subtype_val.mul continuous_const)

/-- ECON Theorem 16.19. The normalized fitted-regressor Gram, on the right observation grid. -/
def cointegratingGridGram {m : ℕ} (n : ℕ) (trend : Bool) (p : UnitPath (m+1)) :
    Matrix (Fin m) (Fin m) ℝ :=
  fun i j => (n:ℝ)⁻¹ * ∑ t : Fin n,
    cointegratingGridPath n trend p (cointegratingGridTime n t,i) *
    cointegratingGridPath n trend p (cointegratingGridTime n t,j)

/-- ECON Theorem 16.19. The normalized sample Gram converges to the residualized Brownian Gram. -/
theorem cointegrating_grid_gram_tendsto {m : ℕ} {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {p : UnitPath (m+1)} {q : ℕ → UnitPath (m+1)} (hq : Tendsto q atTop (𝓝 p))
    (hp : ∀ j, Continuous (fun t : UnitTime => p (t,j))) (trend : Bool) :
    Tendsto (fun j => cointegratingGridGram (k j) trend (q j)) atTop
      (𝓝 (unitPathCrossMoment (cointegratingLimitPath trend p) (cointegratingLimitPath trend p))) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  let f (w : UnitPath m) : UnitPath 1 :=
    selectPathCoordinates (fun _ => i) w * selectPathCoordinates (fun _ => j) w
  have hf : Continuous f := (continuous_cointegratingSelectedPath _).mul (continuous_cointegratingSelectedPath _)
  have ht := hf.continuousAt.tendsto.comp (cointegrating_grid_path_tendsto hk hq hp trend)
  have hc (l : Fin 1) : Continuous (fun t => f (cointegratingLimitPath trend p) (t,l)) :=
    (cointegrating_limit_path_continuous hp trend i).mul (cointegrating_limit_path_continuous hp trend j)
  have hR := cointegrating_grid_mean_tendsto hk ht hc (w := fun _ => 1) continuous_const (W := 1) (by simp)
  have hZ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.continuousAt.tendsto.comp hR
  have he : (unitPathIntegral (fun _ => 1) 0 1 (f (cointegratingLimitPath trend p))).ofLp 0 =
      unitPathCrossMoment (cointegratingLimitPath trend p) (cointegratingLimitPath trend p) i j := by
    change (∫ t in (0:ℝ)..1, 1 * unitPathCoordinate (f (cointegratingLimitPath trend p)) 0 t) = _
    simp only [one_mul,unitPathCrossMoment]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    simp only [unitPathCoordinate,dite_eq_left ht]
    rfl
  rw [← he]
  change Tendsto (fun r => (k r : ℝ)⁻¹ * ∑ t : Fin (k r),
    f (cointegratingGridPath (k r) trend (q r)) (levelGridTime (k r) (t.val + 1),0)) atTop _
  change Tendsto (fun r => (weightedLevelGridReadout (fun _ => 1) (k r) 0 (k r) (k r)
    (f (cointegratingGridPath (k r) trend (q r)))).ofLp 0) atTop
    (𝓝 ((unitPathIntegral (fun _ => 1) 0 1 (f (cointegratingLimitPath trend p))).ofLp 0)) at hZ
  simpa only [weightedLevelGridReadout,Nat.zero_add,one_mul,WithLp.ofLp_toLp] using hZ

end Hansen_METRICS.Ch16
