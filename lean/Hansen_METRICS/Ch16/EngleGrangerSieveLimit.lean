import Hansen_METRICS.Ch16.EngleGrangerBrownianRatioLaw
import Hansen_METRICS.Ch16.EngleGrangerFittedLevelMoments
import Hansen_METRICS.Ch16.EngleGrangerFittedBrownianEnergy
import Hansen_METRICS.Ch16.EngleGrangerNormalInputs
import Hansen_METRICS.Ch16.CointegratingVaryingReadout
import StatLean.AsymptoticStatistics.ForMathlib.WeakConvergence.OuterSlutsky

noncomputable section

open Filter MeasureTheory Matrix AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Topology Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. The normalized level Gram, score, and response moment after residualizing the lag columns. -/
def engleGrangerScalarMoments {n q : ℕ} (R : ℤ → ℝ) (c : ℝ) : ℝ × ℝ × ℝ :=
  let z := engleGrangerNormalInputs (n := n) (q := q) R c
  (z.1 0 0, z.2.1 0, z.2.2)

def residualTRatio (r : ℝ) (z : ℝ × ℝ × ℝ) : ℝ :=
  (z.2.1 / z.1) / Real.sqrt ((z.2.2 - r * (z.2.1 * (z.2.1 / z.1))) / z.1)

private theorem residualTRatio_eq_readout (G : Matrix (Fin 1) (Fin 1) ℝ)
    (s : Fin 1 → ℝ) (D r : ℝ) :
    (dickeyFullerFitReadout G s D r 0).2 = residualTRatio r (G 0 0,s 0,D) := by
  have hInv : G⁻¹ 0 0 = (G 0 0)⁻¹ := by
    rw [Matrix.inv_subsingleton, Matrix.diagonal_apply_eq, Ring.inverse_eq_inv]
  simp only [dickeyFullerFitReadout, residualTRatio, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
    hInv, div_eq_mul_inv, mul_comm (G 0 0)⁻¹ (s 0)]

private theorem residualTRatio_continuousAt (z : ℝ × ℝ × ℝ) (hG : 0 < z.1) (hD : 0 < z.2.2) :
    ContinuousAt (fun x : ℝ × (ℝ × ℝ × ℝ) => residualTRatio x.1 x.2) (0,z) := by
  have hR : ContinuousAt (fun x : ℝ × (ℝ × ℝ × ℝ) => x.1) (0,z) := continuous_fst.continuousAt
  have hG' : ContinuousAt (fun x : ℝ × (ℝ × ℝ × ℝ) => x.2.1) (0,z) :=
    continuous_snd.fst.continuousAt
  have hC : ContinuousAt (fun x : ℝ × (ℝ × ℝ × ℝ) => x.2.2.1) (0,z) :=
    continuous_snd.snd.fst.continuousAt
  have hD' : ContinuousAt (fun x : ℝ × (ℝ × ℝ × ℝ) => x.2.2.2) (0,z) :=
    continuous_snd.snd.snd.continuousAt
  have hB := hC.div hG' hG.ne'
  have hVar := (hD'.sub (hR.mul (hC.mul hB))).div hG' hG.ne'
  exact hB.div (Real.continuous_sqrt.continuousAt.comp hVar)
    ((Real.sqrt_pos.2 (by simpa only [zero_mul, sub_zero] using div_pos hD hG)).ne')

/-- ECON Theorem 16.20. The three population Schur complements sufficient for the Phillips-Ouliaris limit.
The factors c and d may depend on the full Brownian path. -/
def engleGrangerSieveLimitMoments {m : ℕ} (trend : Bool)
    (c d : UnitPath (m+1) → ℝ) (p : UnitPath (m+1)) : ℝ × ℝ × ℝ :=
  let (z,v) := brownianCointegratingResidual trend p
  let Q := 1 + ∑ j, (z j)^2
  ((c p)^2 * scalarPathSquareIntegral v,
    (c p)^2 * d p * ((unitPathCoordinate v 0 1)^2 - (unitPathCoordinate v 0 0)^2 - Q) / 2,
    (c p)^2 * (d p)^2 * Q)

private theorem residualTRatio_zero_scaled (g a v c d : ℝ)
    (hg : 0 < g) (hv : 0 < v) (hc : 0 < c) (hd : 0 < d) :
    residualTRatio 0 (c^2*g,c^2*d*a/2,c^2*d^2*v) =
      (a/2) / (Real.sqrt g * Real.sqrt v) := by
  have hG : c^2*g ≠ 0 := (mul_pos (sq_pos_of_pos hc) hg).ne'
  have hV : (c^2*d^2*v - 0 * (c^2*d*a/2 * (c^2*d*a/2/(c^2*g))))/(c^2*g) =
      d^2 * (v/g) := by simp only [zero_mul,sub_zero]; field_simp [hG,hc.ne',hg.ne']
  unfold residualTRatio
  dsimp only
  rw [hV, Real.sqrt_mul (sq_nonneg d), Real.sqrt_sq hd.le, Real.sqrt_div hv.le]
  have hg' : (Real.sqrt g)^2 = g := Real.sq_sqrt hg.le
  field_simp [hG, hc.ne', hg.ne', hd.ne', (Real.sqrt_pos.2 hg).ne', (Real.sqrt_pos.2 hv).ne']
  rw [hg']

/-- ECON Theorem 16.20. The Phillips-Ouliaris conclusion follows from the three joint lag-adjusted moment
limits and asymptotic nonsingularity of the lag fit. This statement applies to an
arbitrary sequence of lag counts and does not impose a fourth-moment bound. -/
theorem theorem_16_20_of_joint_schur_limits {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {ν : Measure (UnitPath (m+1))}
    [IsProbabilityMeasure ν] (trend : Bool) (Y : VectorSeries Ω (m+1))
    (q N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (s : ℕ → ℝ) (hs : ∀ n, 0 < s n)
    (c d : UnitPath (m+1) → ℝ)
    (hLimitMeas : AEMeasurable (engleGrangerSieveLimitMoments trend c d) ν)
    (hPos : ∀ᵐ p ∂ν, 0 < c p ∧ 0 < d p ∧
      0 < scalarPathSquareIntegral (brownianCointegratingResidual trend p).2)
    (hSampleMeas : ∀ n, Measurable (fun ω =>
      engleGrangerScalarMoments (n := N n) (q := q n)
        (cointegratingResidual n trend (fun t => Y t ω)) (s n)))
    (hJoint : WeakConvergesOuter (fun _ => P) (fun n ω =>
      engleGrangerScalarMoments (n := N n) (q := q n)
        (cointegratingResidual n trend (fun t => Y t ω)) (s n))
        (ν.map (engleGrangerSieveLimitMoments trend c d)))
    (hRank : Tendsto (fun n => P.real {ω |
      let X := engleGrangerLagDesign (q n) (N n) (cointegratingResidual n trend (fun t => Y t ω))
      ¬ IsUnit (Xᵀ * X).det}) atTop (𝓝 0)) :
    WeakConvergesOuter (fun _ => P)
      (fun n ω => adfStatistic (q n) (N n) .none (cointegratingResidual n trend (fun t => Y t ω)))
      (ν.map (engleGrangerBrownianLimit trend)) := by
  let L := engleGrangerSieveLimitMoments trend c d
  let F := fun z : ℝ × ℝ × ℝ => residualTRatio 0 z
  let G := fun n => residualTRatio (N n : ℝ)⁻¹
  let X := fun n ω => engleGrangerScalarMoments (n := N n) (q := q n)
    (cointegratingResidual n trend (fun t => Y t ω)) (s n)
  have hF : Measurable F := by unfold F residualTRatio; fun_prop
  have hG (n : ℕ) : Measurable (G n) := by unfold G residualTRatio; fun_prop
  let _ : IsProbabilityMeasure (ν.map L) := (Measure.isProbabilityMeasure_map_iff hLimitMeas).2 inferInstance
  have hPos' : ∀ᵐ z ∂(ν.map L), 0 < z.1 ∧ 0 < z.2.2 := by
    apply (ae_map_iff hLimitMeas (by measurability : MeasurableSet {z : ℝ × ℝ × ℝ |
      0 < z.1 ∧ 0 < z.2.2})).2
    filter_upwards [hPos] with p hp
    change 0 < (L p).1 ∧ 0 < (L p).2.2
    have hz : 0 < 1 + ∑ j : Fin m, ((brownianCointegratingResidual trend p).1 j)^2 := by positivity
    exact ⟨mul_pos (sq_pos_of_pos hp.1) hp.2.2,
      mul_pos (mul_pos (sq_pos_of_pos hp.1) (sq_pos_of_pos hp.2.1)) hz⟩
  have hAux := outer_weakConverges_varying_readout hJoint hF.aemeasurable
    (Y := fun n ω => G n (X n ω)) (G := G) (fun n => (hG n).comp (hSampleMeas n))
    (Eventually.of_forall fun _ => EventuallyEq.rfl) ?_
  · have hLaw : (ν.map L).map F = ν.map (engleGrangerBrownianLimit trend) := by
      rw [AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hLimitMeas]
      apply Measure.map_congr
      filter_upwards [hPos] with p hp
      let b := brownianCointegratingResidual trend p
      let Q : ℝ := 1 + ∑ j : Fin m, (b.1 j)^2
      change residualTRatio 0 (L p) = engleGrangerBrownianLimit trend p
      have hQ : 0 < Q := by dsimp [Q]; positivity
      exact residualTRatio_zero_scaled _ _ _ _ _ hp.2.2 hQ hp.1 hp.2.1
    rw [hLaw] at hAux
    let _ : IsProbabilityMeasure (ν.map (engleGrangerBrownianLimit trend)) :=
      hLaw ▸ (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
    apply hAux.slutsky_of_tendstoInOuterProbability_dist
    intro ε hε
    apply squeeze_zero (fun _ => ENNReal.toReal_nonneg) _ hRank
    intro n
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω hω
    by_contra hX
    have hEq := engleGranger_partialOut_readout (n := N n) (q := q n)
      (cointegratingResidual n trend (fun t => Y t ω)) (hs n) (not_not.mp hX)
    rw [residualTRatio_eq_readout] at hEq
    exact (not_le_of_gt hε) (by simpa only [Set.mem_ofPred_eq, G, X,
      engleGrangerScalarMoments, ← hEq, dist_self] using hω)
  · filter_upwards [hPos'] with z hz k w hk hw
    have hInv : Tendsto (fun j => (N (k j) : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (hN.comp hk))
    exact (residualTRatio_continuousAt z hz.1 hz.2).tendsto.comp (hInv.prodMk_nhds hw)

end Hansen_METRICS.Ch16

noncomputable section

open Matrix Filter MeasureTheory
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Topology Matrix

namespace Hansen_METRICS.Ch16

/-- The residual t-ratio is invariant under positive scaling of the
adjusted score and the corresponding squared scaling of its variance. -/
theorem engleGranger_residual_tRatio_gain_invariant (r : ℝ) (G C V : ℝ) {F : ℝ} (hF : 0 < F) :
    residualTRatio r (G,F*C,F^2*V) = residualTRatio r (G,C,V) := by
  unfold residualTRatio
  dsimp only
  have he : (F^2*V-r*(F*C*(F*C/G)))/G = F^2*((V-r*(C*(C/G)))/G) := by
    simp only [div_eq_mul_inv]
    ring
  rw [he,Real.sqrt_mul (sq_nonneg F) _,Real.sqrt_sq hF.le,show F*C/G = F*(C/G) by ring]
  exact mul_div_mul_left _ _ hF.ne'

/-- ECON Theorem 16.20. The readout from scaled Schur complements only
needs the weak law of the moments after dividing out the positive
finite predictor gain. -/
theorem engleGranger_tRatio_of_gain_adjusted_moments_weak {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure (ℝ × ℝ × ℝ)} [IsProbabilityMeasure ν]
    {X : ℕ → Ω → ℝ × ℝ × ℝ} (hX : WeakConvergesOuter (fun _ => P) X ν)
    (hPos : ∀ᵐ z ∂ν, 0 < z.1 ∧ 0 < z.2.2) (F : ℕ → Ω → ℝ)
    (hF : ∀ n ω, 0 < F n ω) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (hMe : ∀ n, Measurable (fun ω => residualTRatio (r n) (X n ω))) :
    WeakConvergesOuter (fun _ => P) (fun n ω =>
      let z := X n ω
      residualTRatio (r n) (z.1,F n ω*z.2.1,(F n ω)^2*z.2.2)) (ν.map (residualTRatio 0)) := by
  have hG : Measurable (residualTRatio 0) := by unfold residualTRatio; fun_prop
  have h := outer_weakConverges_varying_readout (G := residualTRatio ∘ r) hX hG.aemeasurable hMe
    (Eventually.of_forall fun _ => EventuallyEq.rfl) (by
      filter_upwards [hPos] with z hz n Z hn hZ
      exact (residualTRatio_continuousAt z hz.1 hz.2).tendsto.comp ((hr.comp hn).prodMk_nhds hZ))
  convert h using 1
  funext n ω
  exact engleGranger_residual_tRatio_gain_invariant (r n) (X n ω).1 (X n ω).2.1 (X n ω).2.2 (hF n ω)

end Hansen_METRICS.Ch16

noncomputable section

open Matrix Filter MeasureTheory
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Topology ENNReal Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. The actual ADF t-statistic reads out joint Schur
moment limits after a positive finite-predictor gain has been removed. -/
theorem engleGranger_adf_weak_of_gain_adjusted_schur_moments {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure (ℝ × ℝ × ℝ)} [IsProbabilityMeasure ν]
    (R : ℕ → Ω → ℤ → ℝ) (q N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (s : ℕ → ℝ) (hs : ∀ n, 0 < s n)
    (f : ℕ → Ω → ℝ) (hf : ∀ n ω, 0 < f n ω)
    (hRank : Tendsto (fun n => P.real {ω |
      let X := engleGrangerLagDesign (q n) (N n) (R n ω)
      ¬IsUnit (Xᵀ*X).det}) atTop (𝓝 0))
    (hPos : ∀ᵐ z ∂ν, 0 < z.1 ∧ 0 < z.2.2)
    (hRead : ∀ n, Measurable (fun ω =>
      let z := engleGrangerScalarMoments (n := N n) (q := q n) (R n ω) (s n)
      (z.1,z.2.1/(f n ω),z.2.2/(f n ω)^2)))
    (hJoint : WeakConvergesOuter (fun _ => P) (fun n ω =>
      let z := engleGrangerScalarMoments (n := N n) (q := q n) (R n ω) (s n)
      (z.1,z.2.1/(f n ω),z.2.2/(f n ω)^2)) ν) :
    WeakConvergesOuter (fun _ => P) (fun n ω => adfStatistic (q n) (N n) .none (R n ω))
      (ν.map (residualTRatio 0)) := by
  let X (n : ℕ) (ω : Ω) := engleGrangerScalarMoments (n := N n) (q := q n) (R n ω) (s n)
  let W (n : ℕ) (ω : Ω) := ((X n ω).1,(X n ω).2.1/(f n ω),(X n ω).2.2/(f n ω)^2)
  let r (n : ℕ) := (N n : ℝ)⁻¹
  have hr : Tendsto r atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
  have hMe (n : ℕ) : Measurable (residualTRatio (r n)) := by unfold residualTRatio; fun_prop
  have hW := engleGranger_tRatio_of_gain_adjusted_moments_weak (X := W) hJoint hPos f hf r hr
    (fun n => (hMe n).comp (hRead n))
  have hEq (n : ℕ) (ω : Ω) :
      ((W n ω).1,f n ω*(W n ω).2.1,(f n ω)^2*(W n ω).2.2) = X n ω := by
    rcases e : X n ω with ⟨G,C,V⟩
    simp only [W,e,Prod.mk.injEq,true_and]
    constructor
    · rw [← mul_div_assoc,mul_div_cancel_left₀ _ (hf n ω).ne']
    · rw [← mul_div_assoc,mul_div_cancel_left₀ _ (pow_ne_zero 2 (hf n ω).ne')]
  simp_rw [hEq] at hW
  have hMe₀ : Measurable (residualTRatio 0) := by unfold residualTRatio; fun_prop
  let _ : IsProbabilityMeasure (ν.map (residualTRatio 0)) :=
    (Measure.isProbabilityMeasure_map_iff hMe₀.aemeasurable).2 inferInstance
  apply hW.slutsky_of_tendstoInOuterProbability_dist
  intro ε hε
  apply squeeze_zero (fun _ => ENNReal.toReal_nonneg) _ hRank
  intro n
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω
  by_contra hX
  have he := engleGranger_partialOut_readout (n := N n) (q := q n) (R n ω) (hs n) (not_not.mp hX)
  rw [residualTRatio_eq_readout] at he
  exact (not_le_of_gt hε) (by simpa only [Set.mem_ofPred_eq,r,X,engleGrangerScalarMoments,← he,dist_self] using hω)

end Hansen_METRICS.Ch16

noncomputable section

open Matrix MeasureTheory Filter
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Topology ENNReal Matrix

namespace Hansen_METRICS.Ch16

/-- The gain-adjusted Schur moment limit, expressed in the original
spatial covariance. -/
def engleGrangerCovarianceSchurMoments {m : ℕ} (S : Matrix (Fin (m+1)) (Fin (m+1)) ℝ)
    (trend : Bool) (p : UnitPath (m+1)) : ℝ × ℝ × ℝ :=
  let z := engleGrangerBrownianLevelMoments trend p
  let L := z.1 ⬝ᵥ (S *ᵥ z.1)
  (z.2.2,(z.2.1-L)/2,L)

/-- ECON Theorem 16.20. The gain-adjusted Schur moment limit under the
original covariance, together with eventual sample nonsingularity,
gives the standard Phillips-Ouliaris t-statistic law. -/
theorem engleGranger_adf_weak_of_covariance_schur_moments {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ}
    {ν : Measure (UnitPath (m+1))} {S : Matrix (Fin (m+1)) (Fin (m+1)) ℝ}
    (hBrownian : IsVectorBrownianPathLaw S ν) (hS : S.PosDef) (trend : Bool)
    (R : ℕ → Ω → ℤ → ℝ) (q N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (s : ℕ → ℝ) (hs : ∀ n, 0 < s n)
    (f : ℕ → Ω → ℝ) (hf : ∀ n ω, 0 < f n ω)
    (hRank : Tendsto (fun n => P.real {ω |
      let X := engleGrangerLagDesign (q n) (N n) (R n ω)
      ¬IsUnit (Xᵀ*X).det}) atTop (𝓝 0))
    (hBMe : AEMeasurable (engleGrangerCovarianceSchurMoments S trend) ν)
    (hRead : ∀ n, Measurable (fun ω =>
      let z := engleGrangerScalarMoments (n := N n) (q := q n) (R n ω) (s n)
      (z.1,z.2.1/(f n ω),z.2.2/(f n ω)^2)))
    (hJoint : WeakConvergesOuter (fun _ => P) (fun n ω =>
      let z := engleGrangerScalarMoments (n := N n) (q := q n) (R n ω) (s n)
      (z.1,z.2.1/(f n ω),z.2.2/(f n ω)^2)) (ν.map (engleGrangerCovarianceSchurMoments S trend))) :
    ∃ ν₁ : Measure (UnitPath (m+1)), IsVectorBrownianPathLaw 1 ν₁ ∧
      WeakConvergesOuter (fun _ => P) (fun n ω => adfStatistic (q n) (N n) .none (R n ω))
        (ν₁.map (engleGrangerBrownianLimit trend)) := by
  let W := engleGrangerCovarianceSchurMoments S trend
  let _ : IsProbabilityMeasure ν := hBrownian.probability
  let _ : IsProbabilityMeasure (ν.map W) := (Measure.isProbabilityMeasure_map_iff hBMe).2 inferInstance
  have hE := engleGranger_fitted_brownian_energy_pos_ae hBrownian hS trend
  have hL (p : UnitPath (m+1)) : 0 < (W p).2.2 := by
    let c := (engleGrangerBrownianDirectionPath trend p).1
    have hc : c ≠ 0 := by
      intro hz
      have he := congrFun hz 0
      change (1:ℝ) = 0 at he
      norm_num at he
    simpa only [W,engleGrangerCovarianceSchurMoments,engleGrangerBrownianLevelMoments,c,star_trivial] using
      hS.dotProduct_mulVec_pos hc
  have hPos : ∀ᵐ z ∂ν.map W, 0 < z.1 ∧ 0 < z.2.2 := by
    apply (ae_map_iff hBMe (by measurability : MeasurableSet {z : ℝ × ℝ × ℝ |
      0 < z.1 ∧ 0 < z.2.2})).2
    filter_upwards [hE] with p hp
    exact ⟨hp,hL p⟩
  have h := engleGranger_adf_weak_of_gain_adjusted_schur_moments R q N hN s hs f hf hRank hPos hRead hJoint
  have hm : Measurable (residualTRatio 0) := by unfold residualTRatio; fun_prop
  have hEq : (ν.map W).map (residualTRatio 0) = ν.map (engleGrangerCovarianceBrownianRatio S trend) := by
    rw [AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hBMe]
    apply Measure.map_congr
    filter_upwards [hE] with p hp
    let z := engleGrangerBrownianLevelMoments trend p
    let L := z.1 ⬝ᵥ (S *ᵥ z.1)
    have he : 0 < z.2.2 := hp
    have hl : 0 < L := hL p
    have h := residualTRatio_zero_scaled z.2.2 (z.2.1-L) L 1 1 he hl zero_lt_one zero_lt_one
    simpa only [W,engleGrangerCovarianceSchurMoments,Function.comp_def,engleGrangerCovarianceBrownianRatio,
      engleGrangerBrownianLevelMoments,one_pow,one_mul,mul_one,L,z] using h
  obtain ⟨ν₁,hB₁,hLaw⟩ := engleGranger_covariance_brownian_ratio_standard_law hBrownian hS trend
  rw [hEq,hLaw] at h
  exact ⟨ν₁,hB₁,h⟩

end Hansen_METRICS.Ch16
