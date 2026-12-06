import Hansen_METRICS.Ch16.DickeyFuller
import Hansen_METRICS.Ch14.ARMAStability
import Hansen_METRICS.Ch14.ProjectionIdentification
import Hansen_METRICS.Ch14.MartingaleDifferences
import Hansen_METRICS.Ch14.MixingLimits
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-! ECON Chapter 16: Causal ADF Regressors and Population Moments. -/

noncomputable section

open MeasureTheory Filter ProbabilityTheory StatLean.TimeSeries Hansen_METRICS.Ch14
open scoped ENNReal Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.13. Select the stationary causal solution for the
differences of the level process. The finite recurrence alone permits
homogeneous solutions that change the population lag covariance. -/
def StationaryCausalDifferenceAR {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {q : ℕ} (beta : Fin q → ℝ) (Y e : ℤ → Ω → ℝ) : Prop :=
  ∀ t : ℤ, (fun ω => Y t ω - Y (t - 1) ω) =ᵐ[P]
    linearFilter (armaPsi beta (0 : Fin 0 → ℝ)) e t

private theorem scalar_innovation_process {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ}
    {F : Filtration ℤ mΩ} (hM : StationaryErgodicMDS P (scalarAsVector e) F) :
    MartingaleDifferenceSequence P (fun t => F t) e ∧ ErgodicProcess P e ∧
      ∀ t, MemLp (e t) 2 P := by
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hAdapt (t : ℤ) : StronglyMeasurable[F t] (e t) :=
    L.continuous.comp_stronglyMeasurable (hM.adapted t).stronglyMeasurable
  have h₂ (t : ℤ) : MemLp (e t) 2 P := L.comp_memLp' (hM.square_integrable t)
  refine ⟨⟨F.le, (fun _ _ h => F.mono h), hAdapt, fun t => (h₂ t).integrable (by norm_num), fun t => ?_⟩, ?_, h₂⟩
  · have h := (L.comp_condExp_comm (m := F (t-1))
      ((hM.square_integrable t).integrable (by norm_num))).symm
    refine h.trans ?_
    filter_upwards [hM.zero_conditional_mean t] with ω hω
    change L ((P[scalarAsVector e t | F (t-1)]) ω) = 0
    rw [hω, Pi.zero_apply, map_zero]
  · let v (t : ℤ) (ω : Ω) := (scalarAsVector e t ω).ofLp
    have hv (t : ℤ) : Measurable (v t) :=
      (PiLp.continuous_ofLp 2 _).measurable.comp (hM.measurable t)
    have hErg : ErgodicProcess P v := hM.ergodic
    have h := theorem_14_5 hv hErg (φ := fun y : ℕ → Fin 1 → ℝ => y 0 0)
      ((measurable_pi_apply 0).comp (measurable_pi_apply 0))
    simpa only [Nat.cast_zero, sub_zero, v, scalarAsVector, WithLp.ofLp_toLp] using h

private theorem memLp_linearFilter_of_stationary {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} (he : ∀ t, Measurable (e t))
    (hStat : StrictlyStationary P e) {r : ℝ≥0∞} (hr : 1 ≤ r) (hE : MemLp (e 0) r P)
    {a : ℕ → ℝ} (ha : Summable (fun j => |a j|)) (t : ℤ) :
    MemLp (linearFilter a e t) r P := by
  let : Fact (1 ≤ r) := ⟨hr⟩
  have hF (j : ℕ) : MemLp (e (t - j)) r P :=
    (strictlyStationary_identDistrib he hStat (t - j)).memLp_iff.mpr hE
  let f := fun j ω => a j * e (t - j) ω
  let S := fun j => ((hF j).const_mul (a j)).toLp (f j)
  have hNorm (j : ℕ) : ‖S j‖ₑ = ‖a j‖ₑ * eLpNorm (e 0) r P := by
    simp only [S, Lp.enorm_toLp]
    change eLpNorm (a j • e (t - j)) r P = _
    rw [eLpNorm_const_smul, (strictlyStationary_identDistrib he hStat (t - j)).eLpNorm_eq r]
  have hFin : (∑' j, ‖S j‖ₑ) ≠ ∞ := by
    simp_rw [hNorm, ENNReal.tsum_mul_right]
    exact ENNReal.mul_ne_top (tsum_enorm_ne_top_iff_summable_norm.mpr (by simpa using ha))
      hE.eLpNorm_lt_top.ne
  have hEq : ∀ᵐ ω ∂P, ∀ j, S j ω = f j ω :=
    ae_all_iff.mpr fun j => ((hF j).const_mul (a j)).coeFn_toLp
  refine MemLp.ae_eq ?_ (Lp.memLp (∑' j, S j))
  filter_upwards [Lp.coeFn_tsum hFin, hEq] with ω hL hS
  exact hL.trans (tsum_congr hS)

private theorem causal_scalar_filter_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {e : ℤ → Ω → ℝ} {F : ℤ → MeasurableSpace Ω}
    (hE : MartingaleDifferenceSequence P F e) (a : ℕ → ℝ) (t : ℤ) :
    StronglyMeasurable[F t] (linearFilter a e t) := by
  have hTerms (j : ℕ) : Measurable[F t] (fun ω => a j * e (t - j) ω) :=
    ((hE.adapted (t - j)).mono
      (hE.monotone (show t - (j : ℤ) ≤ t by omega))).measurable.const_mul (a j)
  have hMeas : Measurable[F t] (linearFilter a e t) := by
    let : MeasurableSpace Ω := F t
    exact Measurable.tsum hTerms
  exact hMeas.stronglyMeasurable

private theorem integral_predictable_score_eq_zero {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : MeasurableSpace Ω}
    (hF : F ≤ mΩ) {x e : Ω → ℝ} (hx : StronglyMeasurable[F] x)
    (hx₂ : MemLp x 2 P) (he₂ : MemLp e 2 P) (h0 : P[e | F] =ᵐ[P] 0) :
    (∫ ω, x ω * e ω ∂P) = 0 := by
  have hp := condExp_mul_of_stronglyMeasurable_left hx (hx₂.integrable_mul he₂)
    (he₂.integrable (by norm_num))
  have hZero : P[x * e | F] =ᵐ[P] (0 : Ω → ℝ) := hp.trans (by
    filter_upwards [h0] with ω hω
    change x ω * (P[e | F]) ω = 0
    rw [hω, Pi.zero_apply, mul_zero])
  change (∫ ω, (x * e) ω ∂P) = 0
  rw [← integral_condExp (μ := P) (f := x * e) hF, integral_congr_ae hZero]
  exact integral_zero _ _

set_option maxHeartbeats 1600000 in
/-- ECON Theorem 16.13. The stationary causal difference process is
centered, stationary, and ergodic, and has positive linear innovations.
These properties make every population short-run lag Gram positive definite. -/
theorem adf_causal_difference_properties {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {q : ℕ} {beta : Fin q → ℝ}
    {Y e : ℤ → Ω → ℝ} {F : Filtration ℤ mΩ}
    (hM : StationaryErgodicMDS P (scalarAsVector e) F)
    (hY : ∀ t, Measurable (Y t)) (hD : stableDifferenceAR P beta Y e)
    (hCausal : StationaryCausalDifferenceAR P beta Y e)
    (hVar : 0 < ∫ ω, (e 0 ω)^2 ∂P) :
    let d := fun t ω => Y t ω - Y (t-1) ω
    CovarianceStationary P d ∧ ErgodicProcess P d ∧
    (∀ t, (∫ ω, d t ω ∂P) = 0) ∧ PositiveLinearInnovations P d ∧
    (∀ t, (Ch02.gramMatrix P (differenceLags q Y t)).PosDef) := by
  intro d
  obtain ⟨hES,hErgE,hE₂⟩ := scalar_innovation_process hM
  have hEm (t : ℤ) : Measurable (e t) := ((hES.adapted t).mono (hES.le t)).measurable
  have hEStat : StrictlyStationary P e := hErgE.toMeasurePreserving
  have hRoot : NoRootClosedDisc beta := by
    intro z hz
    simpa [arPoly] using hD.1 z hz
  let ψ := armaPsi beta (0 : Fin 0 → ℝ)
  let c := linearFilter ψ e
  have hψ : Summable (fun j => |ψ j|) := summable_abs_armaPsi (0 : Fin 0 → ℝ) hRoot
  have hEC : ErgodicProcess P c :=
    (theorem_14_6 hEm hErgE ((hE₂ 0).integrable (by norm_num)) hψ).2.2
  have hRep (t : ℤ) : d t =ᵐ[P] c t := hCausal t
  have hLaw : processLaw P d = processLaw P c := by
    refine Measure.map_congr ((ae_all_iff.mpr hRep).mono fun ω hω => funext fun t => hω t)
  have hErg : ErgodicProcess P d := by
    change Ergodic timeShift (processLaw P d)
    rw [hLaw]
    exact hEC
  have hMeas (t : ℤ) : Measurable (d t) := (hY t).sub (hY (t-1))
  have hC₂ (t : ℤ) : MemLp (c t) 2 P :=
    memLp_linearFilter_of_stationary hEm hEStat (by norm_num) (hE₂ 0) hψ t
  have hD₂ (t : ℤ) : MemLp (d t) 2 P := (hC₂ t).ae_eq (hRep t).symm
  have hStatD : StrictlyStationary P d := hErg.toMeasurePreserving
  have hCov : CovarianceStationary P d := by
    refine ⟨hMeas,hD₂,fun t => (strictlyStationary_identDistrib hMeas hStatD t).integral_eq,?_⟩
    intro t l
    have h := strictlyStationary_covariance_lag hMeas hStatD measurable_id measurable_id t (t+l)
    simpa only [id_eq, add_sub_cancel_left] using h
  have hRec (t : ℤ) : d t =ᵐ[P] fun ω =>
      (∑ j : Fin q, beta j * d (t - (j.val : ℤ) - 1) ω) + e t ω := by
    filter_upwards [hD.2 t] with ω hω
    change Y t ω - Y (t-1) ω =
      (∑ j : Fin q, beta j * (Y (t-(j.val : ℤ)-1) ω - Y (t-(j.val : ℤ)-1-1) ω)) + e t ω
    have htime (j : Fin q) : t - (j.val : ℤ) - 1 - 1 = t - (j.val : ℤ) - 2 := by omega
    simpa only [htime] using hω
  have hCenter (t : ℤ) : (∫ ω, d t ω ∂P) = 0 := by
    let m := ∫ ω, d 0 ω ∂P
    have hLagInt (j : Fin q) : Integrable (fun ω => beta j * d (0 - (j.val : ℤ) - 1) ω) P :=
      ((hD₂ _).integrable (by norm_num)).const_mul _
    have hm := integral_congr_ae (hRec 0)
    rw [integral_add (integrable_finsetSum _ fun j _ => hLagInt j) (hES.integrable 0),
      hES.mean_zero 0, add_zero, integral_finsetSum _ fun j _ => hLagInt j] at hm
    simp_rw [integral_const_mul, hCov.mean_eq, ← Finset.sum_mul] at hm
    have ha : (1 - ∑ j, beta j) ≠ 0 := by
      intro h
      apply hD.1 1 (by simp)
      simpa using congrArg Complex.ofReal h
    have hmul : (1 - ∑ j, beta j) * m = 0 := by
      rw [sub_mul, one_mul]
      exact sub_eq_zero.mpr hm
    exact (hCov.mean_eq t).trans ((mul_eq_zero.mp hmul).resolve_left ha)
  have hPast (s t : ℤ) (hs : s < t) : (∫ ω, d s ω * e t ω ∂P) = 0 := by
    have hAdapt : StronglyMeasurable[F (t - 1)] (c s) :=
      (causal_scalar_filter_adapted hES ψ s).mono (hES.monotone (show s ≤ t-1 by omega))
    have hn := integral_predictable_score_eq_zero (hES.le (t-1)) hAdapt (hC₂ s)
      (hE₂ t) (hES.conditional_mean t)
    exact (integral_congr_ae ((hRep s).mono fun ω hω => by rw [hω])).trans hn
  have hInnov : PositiveLinearInnovations P d := by
    refine ⟨fun t => ⟨e t, hE₂ t, hES.mean_zero t, fun s hs => hPast s t hs, ?_, ?_⟩⟩
    · have hProd : (fun ω => d t ω * e t ω) =ᵐ[P] fun ω => (e t ω)^2 +
        ∑ j : Fin q, beta j * (d (t - (j.val : ℤ) - 1) ω * e t ω) := by
        filter_upwards [hRec t] with ω hω
        rw [hω, add_mul, Finset.sum_mul]
        simp only [pow_two, mul_assoc, add_comm]
      have hInt (j : Fin q) : Integrable
          (fun ω => beta j * (d (t - (j.val : ℤ) - 1) ω * e t ω)) P :=
        ((hD₂ _).integrable_mul (hE₂ t)).const_mul _
      have h0 (j : Fin q) : (∫ ω, d (t - (j.val : ℤ) - 1) ω * e t ω ∂P) = 0 :=
        hPast _ _ (by omega)
      rw [integral_congr_ae hProd, integral_add (hE₂ t).integrable_sq
        (integrable_finsetSum _ fun j _ => hInt j), integral_finsetSum _ fun j _ => hInt j]
      simp only [integral_const_mul, h0, mul_zero, Finset.sum_const_zero, add_zero]
    · have h := ((strictlyStationary_identDistrib hEm hEStat t).comp
        (measurable_id.pow_const (2 : ℕ))).integral_eq
      change (∫ ω, (e t ω)^2 ∂P) = ∫ ω, (e 0 ω)^2 ∂P at h
      rwa [h]
  refine ⟨hCov, hErg, hCenter, hInnov, fun t => ?_⟩
  have hGram :
      (Ch02.gramMatrix P (lagRegressor d q t)).PosDef :=
    (theorem_14_27 hCov hInnov q t).1
  have hSub : (Ch02.gramMatrix P (lagRegressor d q t)).submatrix Fin.succ Fin.succ =
      Ch02.gramMatrix P (differenceLags q Y t) := by
    have hEntry (ω : Ω) (j : Fin q) : lagRegressor d q t ω j.succ = differenceLags q Y t ω j := by
      simp only [lagRegressor, Fin.cons_succ, d, differenceLags]
      rw [show t - ((j.val : ℤ) + 1) = t - (j.val : ℤ) - 1 by omega,
        show t - (j.val : ℤ) - 1 - 1 = t - (j.val : ℤ) - 2 by omega]
    ext i j
    simp only [Matrix.submatrix_apply, Ch02.gramMatrix, Matrix.of_apply, hEntry]
  rw [← hSub]
  exact hGram.submatrix (fun i j h => Fin.succ_inj.mp h)


set_option maxHeartbeats 1100000 in
/-- ECON Theorem 16.13. In the stationary causal solution the lag vector
inherits each available innovation moment, is predictable up to null sets,
and is jointly ergodic with the innovation. -/
theorem adf_causal_lag_properties {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {q : ℕ} {beta : Fin q → ℝ}
    {Y e : ℤ → Ω → ℝ} {F : Filtration ℤ mΩ}
    (hM : StationaryErgodicMDS P (scalarAsVector e) F)
    (hD : stableDifferenceAR P beta Y e) (hCausal : StationaryCausalDifferenceAR P beta Y e)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (he : MemLp (e 0) p P) :
    let X := fun t ω => WithLp.toLp 2 (differenceLags q Y t ω)
    ErgodicProcess P (fun t ω => (e t ω, X t ω)) ∧
      ∀ t, MemLp (X t) p P ∧ AEStronglyMeasurable[F (t-1)] (X t) P := by
  intro X
  obtain ⟨hES,hErgE,hE₂⟩ := scalar_innovation_process hM
  have hEm (t : ℤ) : Measurable (e t) := ((hES.adapted t).mono (hES.le t)).measurable
  have hRoot : NoRootClosedDisc beta := by
    intro z hz
    simpa [arPoly] using hD.1 z hz
  let ψ := armaPsi beta (0 : Fin 0 → ℝ)
  have hψ : Summable (fun j => |ψ j|) := summable_abs_armaPsi (0 : Fin 0 → ℝ) hRoot
  let c := linearFilter ψ e
  let Z := fun t ω => WithLp.toLp 2 fun j : Fin q => c (t - (j.val : ℤ) - 1) ω
  have hRep : ∀ᵐ ω ∂P, ∀ t, X t ω = Z t ω := by
    filter_upwards [ae_all_iff.mpr hCausal] with ω hω
    intro t
    ext j
    have htime : t - (j.val : ℤ) - 1 - 1 = t - (j.val : ℤ) - 2 := by omega
    simpa only [X, Z, c, ψ, differenceLags, WithLp.ofLp_toLp, htime] using
      hω (t - (j.val : ℤ) - 1)
  let φ (z : ℕ → ℝ) := (z 0, WithLp.toLp 2 fun j : Fin q =>
    ∑' k : ℕ, ψ k * z (j.val + 1 + k))
  have hCoord (j : Fin q) : Measurable (fun z : ℕ → ℝ => ∑' k : ℕ, ψ k * z (j.val+1+k)) := by
    have hEach (k : ℕ) : Measurable (fun z : ℕ → ℝ => z (j.val+1+k)) :=
      measurable_pi_apply (j.val+1+k)
    exact Measurable.tsum fun k => (hEach k).const_mul (ψ k)
  have hφ : Measurable φ := (measurable_pi_apply (0 : ℕ)).prodMk
    ((PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr hCoord))
  have hf (t : ℤ) (ω : Ω) :
      φ (fun k : ℕ => e (t-k) ω) = (e t ω, Z t ω) := by
    refine Prod.ext ?_ ?_
    · simp [φ]
    · ext j
      change (∑' k : ℕ, ψ k * e (t - ((j.val + 1 + k : ℕ) : ℤ)) ω) =
        ∑' k : ℕ, ψ k * e (t - (j.val : ℤ) - 1 - (k : ℤ)) ω
      exact tsum_congr fun k => congrArg (fun u : ℤ => ψ k * e u ω) (by push_cast; omega)
  have hErgZ : ErgodicProcess P (fun t ω => (e t ω, Z t ω)) := by
    have hh := theorem_14_5 hEm hErgE hφ
    have heq : (fun t ω => φ (fun k : ℕ => e (t-k) ω)) = (fun t ω => (e t ω, Z t ω)) :=
      funext fun t => funext (hf t)
    rwa [heq] at hh
  have hLaw : processLaw P (fun t ω => (e t ω, X t ω)) =
      processLaw P (fun t ω => (e t ω, Z t ω)) :=
    Measure.map_congr (hRep.mono fun ω hω => funext fun t => Prod.ext rfl (hω t))
  refine ⟨?_,fun t => ?_⟩
  · change Ergodic timeShift (processLaw P (fun t ω => (e t ω, X t ω)))
    rw [hLaw]
    exact hErgZ
  have hZp : MemLp (Z t) p P := memLp_piLp_iff.mpr fun j =>
    memLp_linearFilter_of_stationary hEm hErgE.toMeasurePreserving hp he hψ
      (t - (j.val : ℤ) - 1)
  have hAdapt (j : Fin q) : StronglyMeasurable[F (t-1)] (fun ω => Z t ω j) :=
    (causal_scalar_filter_adapted hES ψ _).mono
      (hES.monotone (show t - (j.val : ℤ) - 1 ≤ t - 1 by omega))
  have hZadapt : StronglyMeasurable[F (t-1)] (Z t) := by
    have hZM : Measurable[F (t-1)] (Z t) := by
      let : MeasurableSpace Ω := F (t-1)
      exact (PiLp.continuous_toLp 2 _).measurable.comp
        (measurable_pi_iff.mpr fun j => (hAdapt j).measurable)
    exact hZM.stronglyMeasurable
  have ht : Z t =ᵐ[P] X t := hRep.mono fun ω hω => (hω t).symm
  exact ⟨hZp.ae_eq ht, hZadapt.aestronglyMeasurable.congr ht⟩



/-- ECON Theorem 16.13. The long-run scalar denominator is strictly
positive under the closed-disc root condition. -/
theorem adf_long_run_denominator_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {q : ℕ} {beta : Fin q → ℝ} {Y e : ℤ → Ω → ℝ}
    (hD : stableDifferenceAR P beta Y e) : 0 < 1 - ∑ j, beta j := by
  let f (x : ℝ) := 1 - ∑ j, beta j * x^(j.val+1)
  have hf : Continuous f :=
    continuous_const.sub (continuous_finsetSum _ fun j _ =>
      continuous_const.mul (continuous_id.pow (j.val+1)))
  have h0 : f 0 = 1 := by
    simp only [f]
    rw [Finset.sum_eq_zero]
    · simp
    · intro j _
      rw [zero_pow (Nat.succ_ne_zero _), mul_zero]
  have h1 : f 1 = 1 - ∑ j, beta j := by simp [f]
  rw [← h1]
  by_contra! hn
  have hI := intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num) hf.continuousOn
  obtain ⟨x,hx,hfx⟩ := hI (show (0 : ℝ) ∈ Set.Icc (f 1) (f 0) from ⟨hn, h0.symm ▸ zero_le_one⟩)
  have hnorm : ‖(x : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact hx.2
  apply hD.1 (x : ℂ) hnorm
  simpa [f] using congrArg Complex.ofReal hfx


end Hansen_METRICS.Ch16
