import Hansen_METRICS.Ch14.NeweyWestHAC
import Hansen_METRICS.Ch16.KPSSLimit
import Hansen_METRICS.Ch16.KPSSStandardizedBrownian
import Hansen_METRICS.Ch16.KPSSWold
import Hansen_METRICS.Ch16.MixingFunctionalLimit

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Topology ENNReal Matrix Matrix.Norms.Frobenius

namespace Hansen_METRICS.Ch16

open Finset
open scoped RealInnerProductSpace

private theorem sum_range_from (n d : ℕ) (F : ℕ → ℝ) :
    (∑ i ∈ range n, if d ≤ i then F i else 0) = ∑ i ∈ range (n-d), F (i+d) := by
  by_cases hd : d ≤ n
  · conv_lhs => rw [show n = d+(n-d) by omega]
    rw [sum_range_add]
    have hZero : (∑ i ∈ range d, if d ≤ i then F i else 0) = 0 := by
      apply sum_eq_zero
      intro i hi
      exact ite_eq_right (by simpa using Finset.mem_range.mp hi)
    rw [hZero, zero_add]
    apply sum_congr rfl
    intro i _
    rw [ite_eq_left (by omega), Nat.add_comm]
  · rw [show n-d = 0 by omega, sum_range_zero]
    apply sum_eq_zero
    intro i hi
    exact ite_eq_right (by have hi' := Finset.mem_range.mp hi; omega)

private def bilateralLagSum (n : ℕ) (e : ℕ → ℝ) (l : ℤ) : ℝ :=
  ∑ i ∈ range n,
    if 0 ≤ (i : ℤ)-l ∧ (i : ℤ)-l < n
    then e ((i : ℤ)-l).toNat * e i else 0

private theorem bilateralLagSum_nat (n d : ℕ) (e : ℕ → ℝ) :
    bilateralLagSum n e d = ∑ t ∈ range (n-d), e t * e (t+d) := by
  unfold bilateralLagSum
  have heq : (∑ i ∈ range n, (if 0 ≤ (i : ℤ) - (d : ℤ) ∧ (i : ℤ) - (d : ℤ) < (n : ℤ)
      then e ((i : ℤ) - (d : ℤ)).toNat * e i else 0)) =
      ∑ i ∈ range n, if d ≤ i then e (i-d) * e i else 0 := by
    apply sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    by_cases hd : d ≤ i
    · rw [ite_eq_left hd, ite_eq_left (by omega)]
      congr 2
      omega
    · rw [ite_eq_right hd, ite_eq_right (by omega)]
  rw [heq, sum_range_from]
  simp

private theorem bilateralLagSum_neg (n d : ℕ) (e : ℕ → ℝ) :
    bilateralLagSum n e (-(d : ℤ)) = ∑ t ∈ range (n-d), e t * e (t+d) := by
  unfold bilateralLagSum
  have heq : (∑ i ∈ range n, (if 0 ≤ (i : ℤ) - (-(d : ℤ)) ∧ (i : ℤ) - (-(d : ℤ)) < (n : ℤ)
      then e ((i : ℤ) - (-(d : ℤ))).toNat * e i else 0)) =
      ∑ i ∈ range n, if i < n-d then e i * e (i+d) else 0 := by
    apply sum_congr rfl
    intro i hi
    by_cases hd : i < n-d
    · rw [ite_eq_left hd, ite_eq_left (by omega), mul_comm]
      congr 2
      omega
    · rw [ite_eq_right hd, ite_eq_right (by omega)]
  rw [heq, ← sum_filter]
  congr 1
  ext i
  simp only [mem_filter, Finset.mem_range]
  omega

/-- The positive-lag and bilateral forms of the scalar Bartlett estimator agree. -/
private theorem kpssBartlett_eq_bilateral (n M : ℕ) (e : ℕ → ℝ) :
    kpssBartlett n M e = ∑ j ∈ range (2*M+1),
      let l : ℤ := (j : ℤ) - (M : ℤ)
      (1 - (l.natAbs : ℝ) / ((M : ℝ) + 1)) *
        ((n : ℝ)⁻¹ * bilateralLagSum n (fun i => e (i+1)) l) := by
  let F (l : ℤ) := (1 - (l.natAbs : ℝ) / ((M : ℝ) + 1)) *
    ((n : ℝ)⁻¹ * bilateralLagSum n (fun i => e (i+1)) l)
  have hSymm (d : ℕ) : F (-(d : ℤ)) = F d := by
    simp only [F, Int.natAbs_neg, bilateralLagSum_neg, bilateralLagSum_nat]
  have hNeg : (∑ j ∈ range M, F ((j : ℤ) - (M : ℤ))) =
      ∑ j ∈ range M, F (j+1 : ℕ) := by
    rw [← sum_range_reflect (fun j => F ((j : ℤ) - (M : ℤ))) M]
    apply sum_congr rfl
    intro j hj
    rw [show ((M-1-j : ℕ) : ℤ) - (M : ℤ) = -((j+1 : ℕ) : ℤ) by
      have hj' := Finset.mem_range.mp hj
      omega, hSymm]
  have hPos : (∑ j ∈ range (M+1), F ((M+j : ℕ) - (M : ℤ))) =
      F 0 + ∑ j ∈ range M, F (j+1 : ℕ) := by
    simp only [Nat.cast_add, add_sub_cancel_left]
    rw [sum_range_succ']
    simp [add_comm]
  change kpssBartlett n M e = ∑ j ∈ range (2*M+1), F ((j : ℤ) - (M : ℤ))
  rw [show 2*M+1=M+(M+1) by omega, sum_range_add, hNeg, hPos]
  have hFZero : F 0 = (n : ℝ)⁻¹ * ∑ t ∈ range n, e (t+1)^2 := by
    simpa [F, pow_two] using congrArg (fun z => (n : ℝ)⁻¹ * z)
      (bilateralLagSum_nat n 0 (fun i => e (i+1)))
  have hFsum : (∑ j ∈ range M, F ((j+1 : ℕ) : ℤ)) =
      (n : ℝ)⁻¹ * ∑ l : Fin M, (1 - ((l.val+1 : ℕ) : ℝ)/((M : ℝ)+1)) *
        (∑ t : Fin (n-(l.val+1)), e (t.val+1)*e (t.val+l.val+2)) := by
    unfold F
    rw [mul_sum, ← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro l _
    rw [bilateralLagSum_nat, ← Fin.sum_univ_eq_sum_range]
    simp only [Int.natAbs_natCast]
    ac_rfl
  rw [hFZero, hFsum]
  unfold kpssBartlett
  rw [← Fin.sum_univ_eq_sum_range]
  ring

private theorem demeanedLevel_eq_interceptOLS {Ω : Type*} (e : ℕ → Ω → ℝ) (μ : ℝ)
    {n : ℕ} (hn : 0 < n) (i : ℕ) (ω : Ω) :
    (demeanedLevels (fun t => WithLp.toLp 2 (fun _ : Fin 1 => μ + e t ω)) n (i+1)).ofLp 0 =
      Ch07.olsResidual (fun t => e (t+1)) (fun _ _ => WithLp.toLp 2 (fun _ : Fin 1 => 1)) n i ω := by
  let X : ℕ → Ω → EuclideanSpace ℝ (Fin 1) := fun _ _ => WithLp.toLp 2 (fun _ => 1)
  let Y : ℕ → Ω → ℝ := fun t => e (t+1)
  let L : ℕ → EuclideanSpace ℝ (Fin 1) := fun t => WithLp.toLp 2 (fun _ => μ + e t ω)
  change (demeanedLevels L n (i+1)).ofLp 0 = Ch07.olsResidual Y X n i ω
  have hGram : Ch07.sampleGram X n ω = 1 := by
    ext a b
    fin_cases a
    fin_cases b
    simpa [Ch07.sampleGram, X, Matrix.smul_apply, Matrix.sum_apply, Matrix.one_apply] using
      (inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne') : (n : ℝ)⁻¹ * (n : ℝ) = 1)
  have hBeta : (Ch07.olsEstimator Y X n ω) 0 = (n : ℝ)⁻¹ * ∑ t ∈ range n, e (t+1) ω := by
    simp [Ch07.olsEstimator, hGram, Ch07.sampleCross, X, Y, WithLp.ofLp_smul,
      WithLp.ofLp_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Ch07.olsResidual, PiLp.inner_apply, Fin.sum_univ_one, hBeta]
  simp only [demeanedLevels, levelIntervalMean, WithLp.ofLp_sub, Pi.sub_apply, X, Y, L,
    WithLp.ofLp_smul, WithLp.ofLp_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    zero_add, Real.inner_apply, one_mul]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_add, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul,
    ← Fin.sum_univ_eq_sum_range]
  ring


/-- ECON Theorem 16.15. The intercept and trend KPSS statistics under
stationarity converge to the corrected tied-down Brownian functionals. -/
theorem theorem_16_15 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (e : ℤ → Ω → ℝ) (hMeas : ∀ t, Measurable (e t))
    (mu beta : ℝ) (M : ℕ → ℕ)
    (hShort : (∃ r : ℝ, StationaryMixingIncrements P (scalarAsVector e) r) ∨
      (∃ D E : ℤ → TimeSeriesL2 P 1, ∃ theta : ℕ → Matrix (Fin 1) (Fin 1) ℝ,
        Assumption16_1 D E theta ∧ (∀ t, D t =ᵐ[P] scalarAsVector e t) ∧
        ∃ (u : VectorSeries Ω 1) (F : Filtration ℤ ‹MeasurableSpace Ω›),
          StationaryErgodicMDS P u F ∧ ∀ t, E t =ᵐ[P] u t))
    (hVar : 0 < (seriesLongRunCovariance P (scalarAsVector e)) 0 0) :
    let omega2 := (seriesLongRunCovariance P (scalarAsVector e)) 0 0
    let res : Bool → ℕ → Ω → ℕ → ℝ := fun d n ω t =>
      let y : ℕ → EuclideanSpace ℝ (Fin 1) :=
        fun s => WithLp.toLp 2 (fun _ : Fin 1 => mu + (if d then beta*s else 0) + e s ω)
      ((if d then detrendedLevels y n t else demeanedLevels y n t)).ofLp 0
    (∀ d : Bool, TendstoInMeasure P (fun (n : ℕ) ω => kpssBartlett n (M n) (res d n ω))
      atTop (fun _ => omega2)) →
    ∃ ν : Measure (UnitPath 1), IsVectorBrownianPathLaw 1 ν ∧
      WeakConvergesOuter (fun _ => P)
        (fun (n : ℕ) ω => kpssNumerator n (res false n ω) / kpssBartlett n (M n) (res false n ω))
        (ν.map (fun p => scalarPathSquareIntegral (brownianBridgePath p))) ∧
      WeakConvergesOuter (fun _ => P)
        (fun (n : ℕ) ω => kpssNumerator n (res true n ω) / kpssBartlett n (M n) (res true n ω))
        (ν.map (fun p => ∫ t in (0 : ℝ)..1,
          (unitPathCoordinate p 0 t + (2*t-3*t^2)*unitPathCoordinate p 0 1 +
           (-6*t+6*t^2)*(unitPathIntegral (fun _ => 1) 0 1 p).ofLp 0)^2)) := by
  intro omega2 res hHAC
  obtain ⟨ν,hB,hF⟩ :
      ∃ ν : Measure (UnitPath 1),
        IsVectorBrownianPathLaw (seriesLongRunCovariance P (scalarAsVector e)) ν ∧
        WeakConvergesOuter (fun _ => P) (normalizedPartialSumPath (scalarAsVector e)) ν := by
    rcases hShort with ⟨r,hr⟩ | ⟨D,E,theta,hA,hD,u,F,hM,hE⟩
    · exact stationaryMixingIncrements_partialSums_FCLT hr
    · exact kpss_wold_partialSum_convergence e hMeas D E theta hA hD u F hM hE
  obtain ⟨ν₁,hB₁,hF₁⟩ := kpss_standardizedBrownian hB hF hVar
  refine ⟨ν₁,hB₁,?_,?_⟩
  · exact kpss_statistic_convergence e hMeas mu beta M omega2 hVar hB₁ hF₁ false (hHAC false)
  · exact kpss_statistic_convergence e hMeas mu beta M omega2 hVar hB₁ hF₁ true (hHAC true)

set_option maxHeartbeats 2000000 in
/-- The KPSS null limit with the intercept score HAC limit supplied by the mixing theorem.
The intercept denominator is the score estimator exactly. The transfer premise covers the trend residuals. -/
theorem theorem_16_15_of_mixing_hac {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (e : ℤ → Ω → ℝ) (hMeas : ∀ t, Measurable (e t))
    (mu beta : ℝ) (M : ℕ → ℕ)
    (r : ℝ) (hShort : StationaryMixingIncrements P (scalarAsVector e) r)
    (hStationary : Ch14.StrictlyStationary P (fun t => e (t + 1)))
    (hInnov : Ch14.PositiveLinearInnovations P (fun t => e (t + 1)))
    (hr : 8 < r) (hMoment : MemLp (e 1) (ENNReal.ofReal r) P)
    (hMix : Summable (fun (l : ℕ) => Ch14.alphaMix P (fun t => e (t + 1)) (l + 1) ^ (1 / 2 - 4 / r)))
    (hM : Tendsto M atTop atTop)
    (hRate : ∃ C : ℝ, ∀ᶠ n in atTop, ((M n : ℝ) ^ 3) / (n : ℝ) ≤ C)
    (hVar : 0 < (seriesLongRunCovariance P (scalarAsVector e)) 0 0) :
    let res : Bool → ℕ → Ω → ℕ → ℝ := fun d n ω t =>
      let y : ℕ → EuclideanSpace ℝ (Fin 1) :=
        fun s => WithLp.toLp 2 (fun _ : Fin 1 => mu + (if d then beta*s else 0) + e s ω)
      ((if d then detrendedLevels y n t else demeanedLevels y n t)).ofLp 0
    let Y := fun (t : ℤ) => e (t + 1)
    let X := fun t ω => WithLp.toLp 2 (Ch14.lagRegressor Y 0 t ω)
    let uHat := fun n i ω =>
      Ch07.olsResidual (fun (i : ℕ) => Y i) (fun (i : ℕ) => X i) n i ω * X i ω 0
    let nw := fun (n : ℕ) ω => ∑ j ∈ Finset.range (2 * M n + 1),
      let l : ℤ := (j : ℤ) - (M n : ℤ)
      (1 - (l.natAbs : ℝ) / ((M n : ℝ) + 1)) * ((n : ℝ)⁻¹ *
        ∑ i ∈ Finset.range n,
          if 0 ≤ (i : ℤ) - l ∧ (i : ℤ) - l < n
          then uHat n ((i : ℤ) - l).toNat ω * uHat n i ω else 0)
    TendstoInMeasure P (fun n ω => kpssBartlett n (M n) (res true n ω) - nw n ω) atTop 0 →
    ∃ ν : Measure (UnitPath 1), IsVectorBrownianPathLaw 1 ν ∧
      WeakConvergesOuter (fun _ => P)
        (fun (n : ℕ) ω => kpssNumerator n (res false n ω) / kpssBartlett n (M n) (res false n ω))
        (ν.map (fun p => scalarPathSquareIntegral (brownianBridgePath p))) ∧
      WeakConvergesOuter (fun _ => P)
        (fun (n : ℕ) ω => kpssNumerator n (res true n ω) / kpssBartlett n (M n) (res true n ω))
        (ν.map (fun p => ∫ t in (0 : ℝ)..1,
          (unitPathCoordinate p 0 t + (2*t-3*t^2)*unitPathCoordinate p 0 1 +
           (-6*t+6*t^2)*(unitPathIntegral (fun _ => 1) 0 1 p).ofLp 0)^2)) := by
  intro res Y X uHat nw hTransfer
  let omega2 := (seriesLongRunCovariance P (scalarAsVector e)) 0 0
  let b := Ch07.projCoef P (Y 0) (X 0)
  let u := fun t ω => (Y t ω - dotProduct (X t ω).ofLp b.ofLp) * X t ω 0
  let gamma := fun (l : ℤ) => ∫ ω, u (-l) ω * u 0 ω ∂P
  obtain ⟨_, hNW⟩ := Ch14.theorem_14_34 (Y := Y) (fun t => hMeas (t + 1)) hStationary
    hInnov 0 r hr hMoment hMix M hM hRate
  let score := fun t ω => (Y t ω - dotProduct (X t ω).ofLp b.ofLp) • X t ω
  let Γ : ℤ → Matrix (Fin 1) (Fin 1) ℝ := fun l => Matrix.of fun i j =>
    ∫ ω, score (-l) ω i * score 0 ω j ∂P
  have hEntry : TendstoInMeasure P nw atTop (fun _ => (∑' l, Γ l) 0 0) := by
    simpa only [nw, uHat, X, b, Γ, score, Matrix.sum_apply, Matrix.smul_apply, PiLp.smul_apply,
      Matrix.of_apply, smul_eq_mul] using (Ch07.tendstoInMeasure_matrix_iff_entry.mp hNW) 0 0
  have hVec : Integrable (scalarAsVector e 1) P := by
    have h : MemLp (scalarAsVector e 1) (ENNReal.ofReal r) P :=
      MemLp.of_eval_piLp fun _ => hMoment
    exact h.integrable (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith))
  have hCenter : (∫ ω, e 1 ω ∂P) = 0 := by
    change (∫ ω, (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) (scalarAsVector e 1 ω) ∂P) = 0
    rw [(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integral_comp_comm hVec,
      hShort.centered, map_zero]
  have hIntercept (t : ℤ) (ω : Ω) (i : Fin 1) : X t ω i = 1 := by
    fin_cases i
    rfl
  have hCross : Ch07.popCross P (X 0) (Y 0) = 0 := by
    ext i
    simp [Ch07.popCross, hIntercept, Y, hCenter]
  have hb : b = 0 := by simp [b, Ch07.projCoef, hCross]
  have hScore (t : ℤ) (ω : Ω) : u t ω = Y t ω := by
    simp [u, hb, hIntercept]
  have hΓ : Γ = seriesLagCovariance P (scalarAsVector e) := by
    funext l
    ext i j
    fin_cases i
    fin_cases j
    change gamma l = ∫ ω, e 0 ω * e (-l) ω ∂P
    simp only [gamma, hScore]
    have hShift := Ch14.NeweyWestAux.integral_pair_shift
      (fun t => hMeas (t + 1)) hStationary (F := fun p : ℝ × ℝ => p.1 * p.2)
      (measurable_fst.mul measurable_snd) (-l) 0 (-1)
    simpa [Y, add_assoc, mul_comm] using hShift.symm
  have hLimit : TendstoInMeasure P nw atTop (fun _ => omega2) := by
    simpa only [hΓ, omega2, seriesLongRunCovariance] using hEntry
  apply theorem_16_15 e hMeas mu beta M (Or.inl ⟨r, hShort⟩) hVar
  intro d
  cases d
  · refine hLimit.congr (fun n => Eventually.of_forall ?_) (Eventually.of_forall fun _ => rfl)
    intro ω
    by_cases hn : n = 0
    · subst n
      simp [nw, kpssBartlett]
    · have hx : (fun i : ℕ => X (i : ℤ)) =
          fun _ _ => WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ)) := by
        funext i ζ
        ext j
        exact hIntercept i ζ j
      have he : (fun i : ℕ => res false n ω (i+1)) = fun i => uHat n i ω := by
        funext i
        have hid := demeanedLevel_eq_interceptOLS (fun t : ℕ => e (t : ℤ)) mu
          (Nat.pos_of_ne_zero hn) i ω
        dsimp only [res, uHat]
        rw [hIntercept, mul_one, hx]
        simpa [Y] using hid
      change nw n ω = kpssBartlett n (M n) (res false n ω)
      rw [kpssBartlett_eq_bilateral, he]
      rfl
  · exact (Ch14.NeweyWestAux.tendstoInMeasure_add hTransfer hLimit).congr
      (fun n => Filter.Eventually.of_forall fun ω => sub_add_cancel _ _)
      (Filter.Eventually.of_forall fun _ => zero_add _)

set_option maxHeartbeats 2000000 in
/-- ECON Theorem 16.15, intercept case, under the mixing conditions of Theorem 14.34. The KPSS
statistic with the Bartlett denominator converges to the integral of the squared Brownian bridge.
The Bartlett limit of the denominator is proved, not assumed. -/
theorem theorem_16_15_intercept_of_mixing_hac {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (e : ℤ → Ω → ℝ) (hMeas : ∀ t, Measurable (e t))
    (mu beta : ℝ) (M : ℕ → ℕ)
    (r : ℝ) (hShort : StationaryMixingIncrements P (scalarAsVector e) r)
    (hStationary : Ch14.StrictlyStationary P (fun t => e (t + 1)))
    (hInnov : Ch14.PositiveLinearInnovations P (fun t => e (t + 1)))
    (hr : 8 < r) (hMoment : MemLp (e 1) (ENNReal.ofReal r) P)
    (hMix : Summable (fun (l : ℕ) => Ch14.alphaMix P (fun t => e (t + 1)) (l + 1) ^ (1 / 2 - 4 / r)))
    (hM : Tendsto M atTop atTop)
    (hRate : ∃ C : ℝ, ∀ᶠ n in atTop, ((M n : ℝ) ^ 3) / (n : ℝ) ≤ C)
    (hVar : 0 < (seriesLongRunCovariance P (scalarAsVector e)) 0 0) :
    let res : Bool → ℕ → Ω → ℕ → ℝ := fun d n ω t =>
      let y : ℕ → EuclideanSpace ℝ (Fin 1) :=
        fun s => WithLp.toLp 2 (fun _ : Fin 1 => mu + (if d then beta*s else 0) + e s ω)
      ((if d then detrendedLevels y n t else demeanedLevels y n t)).ofLp 0
    ∃ ν : Measure (UnitPath 1), IsVectorBrownianPathLaw 1 ν ∧
      WeakConvergesOuter (fun _ => P)
        (fun (n : ℕ) ω => kpssNumerator n (res false n ω) / kpssBartlett n (M n) (res false n ω))
        (ν.map (fun p => scalarPathSquareIntegral (brownianBridgePath p))) := by
  intro res
  let Y := fun (t : ℤ) => e (t + 1)
  let X := fun t ω => WithLp.toLp 2 (Ch14.lagRegressor Y 0 t ω)
  let uHat := fun n i ω =>
    Ch07.olsResidual (fun (i : ℕ) => Y i) (fun (i : ℕ) => X i) n i ω * X i ω 0
  let nw := fun (n : ℕ) ω => ∑ j ∈ Finset.range (2 * M n + 1),
    let l : ℤ := (j : ℤ) - (M n : ℤ)
    (1 - (l.natAbs : ℝ) / ((M n : ℝ) + 1)) * ((n : ℝ)⁻¹ *
      ∑ i ∈ Finset.range n,
        if 0 ≤ (i : ℤ) - l ∧ (i : ℤ) - l < n
        then uHat n ((i : ℤ) - l).toNat ω * uHat n i ω else 0)
  let omega2 := (seriesLongRunCovariance P (scalarAsVector e)) 0 0
  let b := Ch07.projCoef P (Y 0) (X 0)
  let u := fun t ω => (Y t ω - dotProduct (X t ω).ofLp b.ofLp) * X t ω 0
  let gamma := fun (l : ℤ) => ∫ ω, u (-l) ω * u 0 ω ∂P
  obtain ⟨_, hNW⟩ := Ch14.theorem_14_34 (Y := Y) (fun t => hMeas (t + 1)) hStationary
    hInnov 0 r hr hMoment hMix M hM hRate
  let score := fun t ω => (Y t ω - dotProduct (X t ω).ofLp b.ofLp) • X t ω
  let Γ : ℤ → Matrix (Fin 1) (Fin 1) ℝ := fun l => Matrix.of fun i j =>
    ∫ ω, score (-l) ω i * score 0 ω j ∂P
  have hEntry : TendstoInMeasure P nw atTop (fun _ => (∑' l, Γ l) 0 0) := by
    simpa only [nw, uHat, X, b, Γ, score, Matrix.sum_apply, Matrix.smul_apply, PiLp.smul_apply,
      Matrix.of_apply, smul_eq_mul] using (Ch07.tendstoInMeasure_matrix_iff_entry.mp hNW) 0 0
  have hVec : Integrable (scalarAsVector e 1) P := by
    have h : MemLp (scalarAsVector e 1) (ENNReal.ofReal r) P :=
      MemLp.of_eval_piLp fun _ => hMoment
    exact h.integrable (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith))
  have hCenter : (∫ ω, e 1 ω ∂P) = 0 := by
    change (∫ ω, (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) (scalarAsVector e 1 ω) ∂P) = 0
    rw [(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integral_comp_comm hVec,
      hShort.centered, map_zero]
  have hIntercept (t : ℤ) (ω : Ω) (i : Fin 1) : X t ω i = 1 := by
    fin_cases i
    rfl
  have hCross : Ch07.popCross P (X 0) (Y 0) = 0 := by
    ext i
    simp [Ch07.popCross, hIntercept, Y, hCenter]
  have hb : b = 0 := by simp [b, Ch07.projCoef, hCross]
  have hScore (t : ℤ) (ω : Ω) : u t ω = Y t ω := by
    simp [u, hb, hIntercept]
  have hΓ : Γ = seriesLagCovariance P (scalarAsVector e) := by
    funext l
    ext i j
    fin_cases i
    fin_cases j
    change gamma l = ∫ ω, e 0 ω * e (-l) ω ∂P
    simp only [gamma, hScore]
    have hShift := Ch14.NeweyWestAux.integral_pair_shift
      (fun t => hMeas (t + 1)) hStationary (F := fun p : ℝ × ℝ => p.1 * p.2)
      (measurable_fst.mul measurable_snd) (-l) 0 (-1)
    simpa [Y, add_assoc, mul_comm] using hShift.symm
  have hLimit : TendstoInMeasure P nw atTop (fun _ => omega2) := by
    simpa only [hΓ, omega2, seriesLongRunCovariance] using hEntry
  have hHAC : TendstoInMeasure P (fun (n : ℕ) ω => kpssBartlett n (M n) (res false n ω))
      atTop (fun _ => omega2) := by
    refine hLimit.congr (fun n => Eventually.of_forall ?_) (Eventually.of_forall fun _ => rfl)
    intro ω
    by_cases hn : n = 0
    · subst n
      simp [nw, kpssBartlett]
    · have hx : (fun i : ℕ => X (i : ℤ)) =
          fun _ _ => WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ)) := by
        funext i ζ
        ext j
        exact hIntercept i ζ j
      have he : (fun i : ℕ => res false n ω (i+1)) = fun i => uHat n i ω := by
        funext i
        have hid := demeanedLevel_eq_interceptOLS (fun t : ℕ => e (t : ℤ)) mu
          (Nat.pos_of_ne_zero hn) i ω
        dsimp only [res, uHat]
        rw [hIntercept, mul_one, hx]
        simpa [Y] using hid
      change nw n ω = kpssBartlett n (M n) (res false n ω)
      rw [kpssBartlett_eq_bilateral, he]
      rfl
  obtain ⟨ν, hB, hF⟩ :
      ∃ ν : Measure (UnitPath 1),
        IsVectorBrownianPathLaw (seriesLongRunCovariance P (scalarAsVector e)) ν ∧
        WeakConvergesOuter (fun _ => P) (normalizedPartialSumPath (scalarAsVector e)) ν :=
    stationaryMixingIncrements_partialSums_FCLT hShort
  obtain ⟨ν₁, hB₁, hF₁⟩ := kpss_standardizedBrownian hB hF hVar
  exact ⟨ν₁, hB₁, kpss_statistic_convergence e hMeas mu beta M omega2 hVar hB₁ hF₁ false hHAC⟩

end Hansen_METRICS.Ch16
