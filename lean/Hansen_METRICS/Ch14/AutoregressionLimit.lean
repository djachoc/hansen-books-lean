import Hansen_METRICS.Ch14.ARConsistency
import Hansen_METRICS.Ch14.OLSScoreLimit
import Hansen_METRICS.Ch14.StationaryMDS
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-! # ECON Chapter 14: Autoregression with Martingale Difference Innovations -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter
open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace ENNReal Topology
noncomputable section
namespace Hansen_METRICS.Ch14

private lemma memLp_causal_filter {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} (hMeas : ∀ t, Measurable (e t))
    (hStat : StrictlyStationary P e) {r : ℝ≥0∞} (hr : 1 ≤ r) (hE : MemLp (e 0) r P)
    {a : ℕ → ℝ} (ha : Summable (fun j => |a j|)) (t : ℤ) :
    MemLp (linearFilter a e t) r P := by
  let _ : Fact (1 ≤ r) := ⟨hr⟩
  have hF (j : ℕ) : MemLp (e (t - j)) r P := by
    rw [memLp_iff, (strictlyStationary_identDistrib hMeas hStat (t - j)).eLpNorm_eq r]
    exact hE.eLpNorm_lt_top
  let f := fun j ω => a j * e (t - j) ω
  let S := fun j => ((hF j).const_mul (a j)).toLp (f j)
  have hNorm (j : ℕ) : ‖S j‖ₑ = ‖a j‖ₑ * eLpNorm (e 0) r P := by
    simp only [S, Lp.enorm_toLp]
    change eLpNorm (a j • e (t - j)) r P = _
    rw [eLpNorm_const_smul, (strictlyStationary_identDistrib hMeas hStat (t - j)).eLpNorm_eq r]
  have hFin : (∑' j, ‖S j‖ₑ) ≠ ∞ := by
    simp_rw [hNorm, ENNReal.tsum_mul_right]
    exact ENNReal.mul_ne_top (tsum_enorm_ne_top_iff_summable_norm.mpr (by simpa using ha))
      hE.eLpNorm_lt_top.ne
  have hEq : ∀ᵐ ω ∂P, ∀ j, S j ω = f j ω :=
    ae_all_iff.mpr fun j => ((hF j).const_mul (a j)).coeFn_toLp
  refine MemLp.ae_eq ?_ (Lp.memLp (∑' j, S j))
  filter_upwards [Lp.coeFn_tsum hFin, hEq] with ω hL hS
  exact hL.trans (tsum_congr hS)

private lemma mds_conditional_cross_eq_zero {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : MeasurableSpace Ω}
    {x e : Ω → ℝ} (hx : StronglyMeasurable[m] x)
    (hI : Integrable (x * e) P) (he : Integrable e P) (hE : P[e | m] =ᵐ[P] 0) :
    P[x * e | m] =ᵐ[P] (0 : Ω → ℝ) := by
  have hPull := condExp_mul_of_stronglyMeasurable_left (m := m) hx hI he
  filter_upwards [hPull, hE] with ω hp h0
  change P[x * e | m] ω = x ω * P[e | m] ω at hp
  rw [hp, h0]
  exact mul_zero _

private lemma mds_cross_eq_zero {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {x e : Ω → ℝ} (hx : StronglyMeasurable[m] x) (hX : MemLp x 2 P) (hL : MemLp e 2 P)
    (hE : P[e | m] =ᵐ[P] 0) : (∫ ω, x ω * e ω ∂P) = 0 := by
  change (∫ ω, (x * e) ω ∂P) = _
  rw [← integral_condExp (μ := P) (f := x * e) hm,
    integral_congr_ae (mds_conditional_cross_eq_zero (mΩ := mΩ) hx
    (hX.integrable_mul hL) (hL.integrable (by norm_num)) hE)]
  exact integral_zero _ _

set_option maxHeartbeats 1600000 in
/-- ECON Theorem 14.30.
Stable causal autoregressions driven by fourth-integrable martingale
differences have the least-squares Gaussian limit. Absolute summability
of the causal transfer coefficients gives the required fourth moments
of the outcome and the regressors. -/
theorem theorem_14_30 {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℤ → Ω → ℝ} (hY : CovarianceStationary P Y) (hErg : ErgodicProcess P Y)
    {F : ℤ → MeasurableSpace Ω} (hAdapt : ∀ t, StronglyMeasurable[F t] (Y t))
    (p : ℕ) (β : EuclideanSpace ℝ (Fin (p + 1)))
    (c : ℝ) (a : ℕ → ℝ) (ha : Summable (fun j => |a j|)) :
    let X := fun t ω => WithLp.toLp 2 (lagRegressor Y p t ω)
    let e := fun t ω => Y t ω - ⟪X t ω, β⟫
    MartingaleDifferenceSequence P F e →
    MemLp (e 0) 4 P →
    0 < (∫ ω, (e 0 ω) ^ 2 ∂P) →
    (∀ t : ℤ, Y t =ᵐ[P] fun ω => c + linearFilter a e t ω) →
    let u := fun t ω => e t ω • X t ω
    let Q := Ch07.popGram P (X 0)
    let scoreCov := Matrix.of fun i j => ∫ ω, u 0 ω i * u 0 ω j ∂P
    (∀ t, MemLp (Y t) 4 P) ∧
    TendstoInDistribution (m := fun _ : ℕ => mΩ)
      (fun n ω => Real.sqrt (n : ℝ) •
        (Ch07.olsEstimator (fun i : ℕ => Y i) (fun i : ℕ => X i) n ω - β))
      atTop id (fun _ : ℕ => P) (multivariateGaussian 0 (Q⁻¹ * scoreCov * Q⁻¹)) := by
  intro X e hM hE₀ hσ hRep u Q scoreCov
  let φ : (ℕ → ℝ) → EuclideanSpace ℝ (Fin (p + 1)) := fun y =>
    WithLp.toLp 2 (Fin.cons 1 fun j : Fin p => y ((j : ℕ) + 1))
  have hφc : Continuous φ := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j =>
    Fin.cases continuous_const (fun _ => continuous_apply _) j)
  have hφ := hφc.measurable
  let ψ := fun y : ℕ → ℝ => y 0 - ⟪φ y, β⟫
  have hψ : Measurable ψ := (measurable_pi_apply 0).sub (hφc.inner continuous_const).measurable
  have hE (t : ℤ) : Measurable (e t) := ((hM.adapted t).mono (hM.le t)).measurable
  have hEpath : (fun t ω => ψ (fun j : ℕ => Y (t - j) ω)) = e := by
    funext t ω
    simp only [ψ, Nat.cast_zero, sub_zero]
    rfl
  have hES : StrictlyStationary P e := by
    rw [← hEpath]
    exact theorem_14_2 hY.measurable hErg.toMeasurePreserving hψ
  have hE₄ (t : ℤ) : MemLp (e t) 4 P := by
    rw [memLp_iff, (strictlyStationary_identDistrib hE hES t).eLpNorm_eq 4]
    exact hE₀.eLpNorm_lt_top
  have hY₄ (t : ℤ) : MemLp (Y t) 4 P :=
    MemLp.ae_eq (hRep t).symm
      ((memLp_const c).add (memLp_causal_filter hE hES (by norm_num) hE₀ ha t))
  have hX₄ (t : ℤ) : MemLp (X t) 4 P := by
    apply memLp_piLp_iff.mpr
    intro j
    exact Fin.cases (memLp_const 1) (fun k => hY₄ _) j
  have hXP (t : ℤ) : StronglyMeasurable[F (t - 1)] (X t) := by
    have hf (j : Fin (p + 1)) : StronglyMeasurable[F (t - 1)] (fun ω => X t ω j) := by
      refine Fin.cases ?_ (fun k => ?_) j
      · exact stronglyMeasurable_const
      · apply (hAdapt (t - ((k : ℤ) + 1))).mono (hM.monotone ?_)
        omega
    let _ : MeasurableSpace Ω := F (t - 1)
    have hp : Measurable (X t) :=
      (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun j => (hf j).measurable)
    exact hp.stronglyMeasurable
  have hXm (t : ℤ) : Measurable (X t) := ((hXP t).mono (hM.le _)).measurable
  have hE₂ (t : ℤ) : MemLp (e t) 2 P := (hE₄ t).mono_exponent (by norm_num)
  have hPast (s t : ℤ) (hs : s < t) : (∫ ω, Y s ω * e t ω ∂P) = 0 :=
    mds_cross_eq_zero (hM.le _) ((hAdapt s).mono (hM.monotone (by omega)))
      (hY.memLp s) (hE₂ t) (hM.conditional_mean t)
  have hPred (t : ℤ) : (∫ ω, ⟪X t ω, β⟫ * e t ω ∂P) = 0 :=
    mds_cross_eq_zero (hM.le _) ((hXP t).inner stronglyMeasurable_const)
      (((hX₄ t).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).inner_const β)
      (hE₂ t) (hM.conditional_mean t)
  have hInnovation : PositiveLinearInnovations P Y := by
    refine ⟨fun t => ⟨e t, hE₂ t, hM.mean_zero t, fun s hs => hPast s t hs, ?_, ?_⟩⟩
    · have hEq (ω : Ω) : Y t ω * e t ω = ⟪X t ω, β⟫ * e t ω + (e t ω) ^ 2 := by
        simp only [e]
        ring
      simp_rw [hEq]
      rw [integral_add ?_ (hE₂ t).integrable_sq, hPred, zero_add]
      exact (((hX₄ t).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).inner_const β).integrable_mul (hE₂ t)
    · have hEq := ((strictlyStationary_identDistrib hE hES t).comp (continuous_id.pow 2).measurable).integral_eq
      exact hEq.symm ▸ hσ
  have hQ : Q.PosDef := (theorem_14_27 hY hInnovation p 0).1
  have hGram := (theorem_14_29 hY hErg hInnovation p).1
  let _ : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4),
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  have hU₂ (t : ℤ) : MemLp (u t) 2 P := (hE₄ t).smul (hX₄ t)
  let g := fun v : ℕ → ℝ => ψ v • φ v
  have hg : Measurable g := hψ.smul hφ
  have hUErg : ErgodicProcess P u := by
    have hGpath : (fun t ω => g (fun j : ℕ => Y (t - j) ω)) = u := by
      funext t ω
      have ht := congrFun (congrFun hEpath t) ω
      simp only [g, ht]
      rfl
    rw [← hGpath]
    exact theorem_14_5 hY.measurable hErg hg
  have hUM : MartingaleDifferenceSequence P F u := by
    refine ⟨hM.le, hM.monotone, fun t =>
      (hM.adapted t).smul ((hXP t).mono (hM.monotone (by omega))),
      fun t => (hU₂ t).integrable (by norm_num), ?_⟩
    intro t
    have hCoord (j : Fin (p + 1)) : (fun ω => P[u t | F (t - 1)] ω j) =ᵐ[P] 0 := by
      let L : EuclideanSpace ℝ (Fin (p + 1)) →L[ℝ] ℝ := PiLp.proj 2 _ j
      have hx : StronglyMeasurable[F (t - 1)] (fun ω => X t ω j) :=
        L.continuous.comp_stronglyMeasurable (hXP t)
      have hU := L.comp_condExp_comm (m := F (t - 1)) ((hU₂ t).integrable (by norm_num))
      have hEq : (L ∘ u t) = (fun ω => X t ω j) * e t := by
        funext ω
        change e t ω * X t ω j = X t ω j * e t ω
        exact mul_comm _ _
      rw [hEq] at hU
      exact hU.trans (mds_conditional_cross_eq_zero hx
        (((hX₄ t).eval_piLp j |>.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_mul (hE₂ t))
        (hM.integrable t) (hM.conditional_mean t))
    filter_upwards [ae_all_iff.mpr hCoord] with ω hω
    ext j
    exact hω j
  have hCov : scoreCov.PosSemidef :=
    (Ch02.gramMatrix_posSemidef (fun j => (hU₂ 0).eval_piLp j)).2.2
  exact ⟨hY₄, ols_limit_of_score_limit hY.measurable hXm β hQ hCov hGram (theorem_14_11 hUM hUErg (hU₂ 0))⟩

end Hansen_METRICS.Ch14
