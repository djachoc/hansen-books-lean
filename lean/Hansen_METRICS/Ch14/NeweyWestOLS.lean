import Hansen_METRICS.Ch14.NeweyWestBartlett

/-! # ECON Theorem 14.34: score identities, weak laws and the OLS rate -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Matrix RealInnerProductSpace Matrix.Norms.Frobenius

noncomputable section
namespace Hansen_METRICS.Ch14.NeweyWestAux

/-- ECON Theorem 14.34. The lag regressor is the regressor map of the window. -/
theorem lagRegressor_eq_lagW {Ω : Type*} (Y : ℤ → Ω → ℝ) (p : ℕ) (t : ℤ) (ω : Ω) :
    lagRegressor Y p t ω = lagW (win Y p t ω) := by
  funext c
  refine Fin.cases ?_ (fun _ => ?_) c <;> rfl

/-- ECON Theorem 14.34. The current observation is the first window coordinate. -/
theorem win_zero {Ω : Type*} (Y : ℤ → Ω → ℝ) (p : ℕ) (t : ℤ) (ω : Ω) :
    win Y p t ω 0 = Y t ω := by
  simp [win]

/-- ECON Theorem 14.34. Euclidean inner products as dot products. -/
theorem inner_toLp_eq_dotProduct {k : ℕ} (v : Fin k → ℝ) (b : EuclideanSpace ℝ (Fin k)) :
    ⟪WithLp.toLp 2 v, b⟫ = dotProduct v b.ofLp := by
  rw [PiLp.inner_apply]
  unfold dotProduct
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

/-- ECON Theorem 14.34. The score coordinates of the autoregression are window
functions. -/
theorem score_eq_gU {Ω : Type*} (Y : ℤ → Ω → ℝ) (p : ℕ) (b : EuclideanSpace ℝ (Fin (p + 1)))
    (t : ℤ) (ω : Ω) (c : Fin (p + 1)) :
    ((Y t ω - dotProduct (WithLp.toLp 2 (lagRegressor Y p t ω)).ofLp b.ofLp) •
      WithLp.toLp 2 (lagRegressor Y p t ω)) c = gU b.ofLp c (win Y p t ω) := by
  rw [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp, lagRegressor_eq_lagW]
  unfold gU
  rw [win_zero]

/-- ECON Theorem 14.34. Strict stationarity with second moments gives covariance
stationarity. -/
theorem covarianceStationary_of_strict {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℤ → Ω → ℝ} (hY : ∀ t, Measurable (Y t))
    (hS : StrictlyStationary P Y) (h2 : MemLp (Y 0) 2 P) : CovarianceStationary P Y where
  measurable := hY
  memLp t := (strictlyStationary_identDistrib hY hS t).memLp_iff.mpr h2
  mean_eq t := (strictlyStationary_identDistrib hY hS t).integral_eq
  covariance_lag t k := by
    have h := strictlyStationary_covariance_lag hY hS measurable_id measurable_id t (t + k)
    simpa using h

/-- ECON Theorem 14.34. The autoregressive projection scores have mean zero at
every date. -/
theorem integral_gU_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℤ → Ω → ℝ} (hY : ∀ t, Measurable (Y t))
    (hS : StrictlyStationary P Y) (h2 : MemLp (Y 0) 2 P)
    (hInnov : PositiveLinearInnovations P Y) (p : ℕ) (t : ℤ) (c : Fin (p + 1)) :
    ∫ ω, gU (Ch07.projCoef P (Y 0) (fun ω => WithLp.toLp 2 (lagRegressor Y p 0 ω))).ofLp c
      (win Y p t ω) ∂P = 0 := by
  set b := Ch07.projCoef P (Y 0) (fun ω => WithLp.toLp 2 (lagRegressor Y p 0 ω))
  have hW := measurable_win hY p
  have hid := (strictlyStationary_identDistrib hW (strictlyStationary_win hY hS p) t).comp
    (continuous_gU b.ofLp c).measurable
  rw [show (∫ ω, gU b.ofLp c (win Y p t ω) ∂P) = ∫ ω, gU b.ofLp c (win Y p 0 ω) ∂P from
    hid.integral_eq]
  have hCS := covarianceStationary_of_strict hY hS h2
  let X : ℕ → Ω → EuclideanSpace ℝ (Fin (p + 1)) := fun n ω =>
    WithLp.toLp 2 (lagRegressor Y p n ω)
  have hX2 : MemLp (X 0) 2 P := by
    apply memLp_piLp_iff.mpr
    intro j
    exact Fin.cases (memLp_const 1) (fun _ => hCS.memLp _) j
  have hQ : (Ch07.popGram P (X 0)).PosDef := (theorem_14_27 hCS hInnov p 0).1
  have h := Ch07.popCross_obsError_eq_zero (Y := fun n : ℕ => Y n) (X := X) (hCS.memLp 0) hX2 hQ
  have hc := congrFun (congrArg WithLp.ofLp h) c
  have hc' : (∫ ω, X 0 ω c * (Y 0 ω - ⟪X 0 ω, b⟫) ∂P) = 0 := hc
  rw [← hc']
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  change gU b.ofLp c (win Y p 0 ω) =
    (WithLp.toLp 2 (lagRegressor Y p 0 ω)) c *
      (Y 0 ω - ⟪WithLp.toLp 2 (lagRegressor Y p 0 ω), b⟫)
  rw [inner_toLp_eq_dotProduct, lagRegressor_eq_lagW, PiLp.toLp_apply]
  unfold gU
  rw [win_zero, mul_comm]

/-- ECON Theorem 14.34. Frobenius norms are dominated by sums of absolute entries. -/
theorem frobenius_le_sum_abs {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    @Norm.norm _ Matrix.frobeniusNormedAddCommGroup.toNorm A ≤ ∑ a, ∑ b, |A a b| := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp_rw [Real.rpow_two, Real.norm_eq_abs]
  rw [Real.sqrt_le_left (by positivity)]
  calc ∑ a, ∑ b, |A a b| ^ 2 ≤ ∑ a, (∑ b, |A a b|) ^ 2 :=
        Finset.sum_le_sum fun a _ =>
          Finset.sum_sq_le_sq_sum_of_nonneg fun b _ => abs_nonneg _
    _ ≤ (∑ a, ∑ b, |A a b|) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun a _ =>
          Finset.sum_nonneg fun b _ => abs_nonneg _

section Means

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : ℤ → Ω → ℝ} (hY : ∀ t, Measurable (Y t)) (hS : StrictlyStationary P Y) {r : ℝ}
  (hr : 8 < r) (hMom : MemLp (Y 0) (ENNReal.ofReal r) P) (p : ℕ)
  (hMix : Summable (fun l : ℕ => (alphaMix P Y (l + 1)) ^ (1 / 2 - 4 / r)))

include hY hS hr hMom hMix

/-- ECON Theorem 14.34. Scaled sample means of window functions: a weak law with
rate under the mixing moment bound. -/
theorem tendstoInMeasure_scaled_mean {φ : (Fin (p + 1) → ℝ) → ℝ} (hφ : Measurable φ)
    {c1 : ℝ} (hφb : ∀ w, |φ w| ≤ c1 ^ 2 * (env w + env w)) {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => a n ^ 2 / n) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω => a n * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, φ (win Y p k ω) -
      ∫ ω', φ (win Y p 0 ω') ∂P)) atTop (fun _ => 0) := by
  have hconst (k : ℤ) : ∫ ω, φ (win Y p k ω) ∂P = ∫ ω', φ (win Y p 0 ω') ∂P :=
    ((strictlyStationary_identDistrib (measurable_win hY p) (strictlyStationary_win hY hS p)
      k).comp hφ).integral_eq
  have hC : 0 ≤ 8 * nwConst P Y p r c1 ^ 2 * ∑' k, gapZ P Y p (1 - 8 / r) k :=
    mul_nonneg (by positivity) (tsum_nonneg fun k => gapA_nonneg _ _ _ _ _)
  let g : ℕ → Ω → ℝ := fun n ω => a n * (n : ℝ)⁻¹ *
    ∑ k ∈ Finset.range n, (φ (win Y p k ω) - ∫ ω', φ (win Y p k ω') ∂P)
  have hZ (k : ℕ) : MemLp (fun ω => φ (win Y p k ω)) 2 P :=
    memLp_two_of_env hY hS hr hMom p (hφ.comp (measurable_win hY p k)).aestronglyMeasurable
      (fun ω => hφb _)
  have hgm (n : ℕ) : MemLp (g n) 2 P := by
    have h : MemLp (fun ω => ∑ k ∈ Finset.range n,
        (φ (win Y p k ω) - ∫ ω', φ (win Y p k ω') ∂P)) 2 P :=
      memLp_finsetSum _ fun k _ => (hZ k).sub (memLp_const _)
    exact h.const_mul (a n * (n : ℝ)⁻¹)
  have hbound (n : ℕ) : ∫ ω, (g n ω) ^ 2 ∂P ≤
      a n ^ 2 / n * (8 * nwConst P Y p r c1 ^ 2 * ∑' k, gapZ P Y p (1 - 8 / r) k) := by
    have hv := integral_sq_single_sum_le hY hS hr hMom p hMix hφ hφb (Finset.range n)
    rw [Finset.card_range] at hv
    have heq : ∫ ω, (g n ω) ^ 2 ∂P = (a n * (n : ℝ)⁻¹) ^ 2 * ∫ ω, (∑ k ∈ Finset.range n,
        (φ (win Y p k ω) - ∫ ω', φ (win Y p k ω') ∂P)) ^ 2 ∂P := by
      rw [← integral_const_mul]
      congr 1
      funext ω
      simp only [g]
      ring
    rw [heq]
    calc _ ≤ (a n * (n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * (8 * nwConst P Y p r c1 ^ 2 *
          ∑' k, gapZ P Y p (1 - 8 / r) k)) := mul_le_mul_of_nonneg_left hv (sq_nonneg _)
      _ = _ := by
        rcases Nat.eq_zero_or_pos n with h0 | hpos
        · subst h0
          simp
        · have : (n : ℝ) ≠ 0 := by positivity
          field_simp
  have hg : TendstoInMeasure P g atTop (fun _ => 0) := by
    refine tendstoInMeasure_of_sq hgm ?_
    refine squeeze_zero (fun n => integral_nonneg fun ω => sq_nonneg _) hbound ?_
    simpa using ha.mul_const (8 * nwConst P Y p r c1 ^ 2 * ∑' k, gapZ P Y p (1 - 8 / r) k)
  refine TendstoInMeasure.congr' ?_ EventuallyEq.rfl hg
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine ae_of_all _ fun ω => ?_
  simp only [g, hconst]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp

/-- ECON Theorem 14.34. The OLS error vanishes faster than the reciprocal
bandwidth: `(2M+1)(β̂ - β) →p 0` coordinatewise. -/
theorem tendstoInMeasure_ols_rate (hInnov : PositiveLinearInnovations P Y) {M : ℕ → ℕ}
    (hM : Tendsto M atTop atTop)
    (hRate : ∃ C : ℝ, ∀ᶠ n in atTop, ((M n : ℝ) ^ 3) / (n : ℝ) ≤ C) (c : Fin (p + 1)) :
    TendstoInMeasure P (fun n ω => (2 * (M n : ℝ) + 1) *
      ((Ch07.olsEstimator (fun i : ℕ => Y i)
          (fun (i : ℕ) ω => WithLp.toLp 2 (lagRegressor Y p i ω)) n ω).ofLp c -
        (Ch07.projCoef P (Y 0) (fun ω => WithLp.toLp 2 (lagRegressor Y p 0 ω))).ofLp c))
      atTop (fun _ => 0) := by
  set b := Ch07.projCoef P (Y 0) (fun ω => WithLp.toLp 2 (lagRegressor Y p 0 ω)) with hb
  set β := b.ofLp with hβ
  let Xn : ℕ → Ω → EuclideanSpace ℝ (Fin (p + 1)) := fun i ω =>
    WithLp.toLp 2 (lagRegressor Y p i ω)
  let Qh : ℕ → Ω → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := fun n ω => Ch07.sampleGram Xn n ω
  let Q := Ch07.popGram P (Xn 0)
  have h2 : MemLp (Y 0) 2 P := hMom.mono_exponent (by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith))
  have hCS := covarianceStationary_of_strict hY hS h2
  have hQ : Q.PosDef := (theorem_14_27 hCS hInnov p 0).1
  have hQh_apply (n : ℕ) (ω : Ω) (a e : Fin (p + 1)) : Qh n ω a e = (n : ℝ)⁻¹ *
      ∑ k ∈ Finset.range n, lagW (win Y p k ω) a * lagW (win Y p k ω) e := by
    simp only [Qh, Ch07.sampleGram, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply,
      smul_eq_mul, Xn, lagRegressor_eq_lagW]
  have hQ_apply (a e : Fin (p + 1)) :
      Q a e = ∫ ω, lagW (win Y p 0 ω) a * lagW (win Y p 0 ω) e ∂P := by
    simp only [Q, Ch07.popGram, Matrix.of_apply, Xn, lagRegressor_eq_lagW,
      Nat.cast_zero]
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) ^ 2 / n) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hQh : TendstoInMeasure P Qh atTop (fun _ => Q) := by
    rw [Ch07.tendstoInMeasure_matrix_iff_entry]
    intro a e
    have hφ : Measurable (fun w : Fin (p + 1) → ℝ => lagW w a * lagW w e) :=
      ((continuous_apply a).comp continuous_lagW).measurable.mul
        ((continuous_apply e).comp continuous_lagW).measurable
    have h := tendstoInMeasure_scaled_mean hY hS hr hMom p hMix hφ (c1 := 1)
      (fun w => single_env_bound le_rfl (abs_lagW_mul_le w a e)) hinv
    have h' := tendstoInMeasure_add h (tendstoInMeasure_of_tendsto (μ := P)
      (c := fun _ => Q a e) tendsto_const_nhds)
    refine TendstoInMeasure.congr (fun n => ae_of_all _ fun ω => ?_)
      (ae_of_all _ fun ω => by simp) h'
    simp only
    rw [hQh_apply, hQ_apply]
    ring
  have hQinv : TendstoInMeasure P (fun n ω => (Qh n ω)⁻¹) atTop (fun _ => Q⁻¹) :=
    Hansen_PSE.Common.tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
      (Ch07.continuousAt_inv_of_posDef hQ) hQh
  have hm2 := tendsto_bandwidth_sq_div hM hRate
  have hg (e : Fin (p + 1)) : TendstoInMeasure P (fun n ω => (2 * (M n : ℝ) + 1) *
      ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, gU β e (win Y p k ω))) atTop (fun _ => 0) := by
    have h := tendstoInMeasure_scaled_mean hY hS hr hMom p hMix
      (continuous_gU β e).measurable (c1 := cbeta β)
      (fun w => single_env_bound (one_le_cbeta β) (abs_gU_le β e w)) hm2
    have h0 : ∫ ω, gU β e (win Y p 0 ω) ∂P = 0 := integral_gU_eq_zero hY hS h2 hInnov p 0 e
    rw [h0] at h
    simpa only [sub_zero] using h
  have hh : TendstoInMeasure P (fun n ω => ∑ e, (Qh n ω)⁻¹ c e * ((2 * (M n : ℝ) + 1) *
      ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, gU β e (win Y p k ω)))) atTop (fun _ => 0) := by
    have h := tendstoInMeasure_finset_sum (μ := P) Finset.univ (fun e _ =>
      tendstoInMeasure_mul ((Ch07.tendstoInMeasure_matrix_iff_entry.mp hQinv) c e) (hg e))
    simpa only [mul_zero, Finset.sum_const_zero] using h
  have hdet : TendstoInMeasure P (fun n ω => (Qh n ω).det) atTop (fun _ => Q.det) :=
    Hansen_PSE.Common.tendstoInMeasure_comp_continuousAt_const (h := Matrix.det)
      (continuous_id.matrix_det.continuousAt) hQh
  have hQdet : 0 < Q.det := hQ.det_pos
  have hS0 : Tendsto (fun n => P {ω | ¬ IsUnit (Qh n ω).det}) atTop (𝓝 0) := by
    rw [tendstoInMeasure_iff_norm] at hdet
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hdet Q.det hQdet)
      (fun _ => zero_le) (fun n => measure_mono fun ω hω => ?_)
    have hz : (Qh n ω).det = 0 := by
      have hω' : ¬ IsUnit (Qh n ω).det := hω
      simpa [isUnit_iff_ne_zero] using hω'
    show Q.det ≤ ‖(Qh n ω).det - Q.det‖
    rw [hz, zero_sub, norm_neg, Real.norm_of_nonneg hQdet.le]
  refine tendstoInMeasure_zero_of_eq_off hh hS0 (fun n ω hω => ?_)
  have hu : IsUnit (Qh n ω).det := by
    by_contra hcon
    exact hω hcon
  -- algebraic identity on the event where the sample Gram matrix is invertible
  set Sv : Fin (p + 1) → ℝ := (Ch07.sampleCross Xn (fun i : ℕ => Y i) n ω).ofLp with hSv
  set gb : Fin (p + 1) → ℝ := fun e => (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, gU β e (win Y p k ω)
    with hgb
  have hS_apply (e : Fin (p + 1)) : Sv e = (n : ℝ)⁻¹ *
      ∑ k ∈ Finset.range n, Y k ω * lagW (win Y p k ω) e := by
    simp only [hSv, Ch07.sampleCross, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul, Xn, lagRegressor_eq_lagW]
  have hQβ (e : Fin (p + 1)) : (Qh n ω *ᵥ β) e = (n : ℝ)⁻¹ *
      ∑ k ∈ Finset.range n, dotProduct (lagW (win Y p k ω)) β * lagW (win Y p k ω) e := by
    simp only [Matrix.mulVec, dotProduct, hQh_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun f _ => by ring
  have hgb_eq : gb = Sv - Qh n ω *ᵥ β := by
    funext e
    rw [Pi.sub_apply, hS_apply, hQβ, hgb]
    simp only [gU, win_zero]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  have hδ : (Qh n ω)⁻¹ *ᵥ Sv - β = (Qh n ω)⁻¹ *ᵥ gb := by
    rw [hgb_eq, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu,
      Matrix.one_mulVec]
  have hols : (Ch07.olsEstimator (fun i : ℕ => Y i) Xn n ω).ofLp = (Qh n ω)⁻¹ *ᵥ Sv := rfl
  show (2 * (M n : ℝ) + 1) * ((Ch07.olsEstimator (fun i : ℕ => Y i) Xn n ω).ofLp c - β c) = _
  rw [hols, ← Pi.sub_apply, hδ]
  simp only [Matrix.mulVec, dotProduct, hgb, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => by ring_nf

end Means
end Hansen_METRICS.Ch14.NeweyWestAux
