import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Martingale.OptionalSampling
import Mathlib.Probability.Process.HittingTime
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace Hansen_METRICS.Ch23

/-- The exponential process used to compute the distribution of the
maximum of Brownian motion with negative drift. -/
def thresholdBrownianExponential {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (a : ℝ) (t : ℝ≥0)
    (ω : Ω) : ℝ :=
  Real.exp (a * W t ω - a ^ 2 * (t : ℝ) / 2)

private theorem integrable_gaussian_scaled_exp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P)
    (a c : ℝ) : Integrable (fun ω => Real.exp (a * X ω - c)) P := by
  have hbase := hX.integrable_fun_comp (integrable_exp_mul_gaussianReal (μ := 0) (v := v) a)
  simpa only [sub_eq_add_neg, Real.exp_add] using hbase.mul_const (Real.exp (-c))

private theorem integral_gaussian_scaled_exp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P)
    (a c : ℝ) :
    (∫ ω, Real.exp (a * X ω - c) ∂P) = Real.exp ((v : ℝ) * a ^ 2 / 2 - c) := by
  simp only [sub_eq_add_neg, Real.exp_add, integral_mul_const]
  change mgf X P a * Real.exp (-c) = _
  rw [mgf_gaussianReal hX a, zero_mul, zero_add]

/-- Every fixed-time Brownian exponential has mean one. -/
theorem integral_thresholdBrownianExponential {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (a : ℝ) (t : ℝ≥0) :
    (∫ ω, thresholdBrownianExponential W a t ω ∂P) = 1 := by
  unfold thresholdBrownianExponential
  rw [integral_gaussian_scaled_exp (hW.hasLaw_eval t)]
  rw [mul_comm (t : ℝ), sub_self, Real.exp_zero]

/-- The fixed-time second moment of the Brownian exponential, needed to
control bounded-grid approximations to first passage. -/
theorem thresholdBrownianExponential_second_moment {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (a : ℝ) (t : ℝ≥0) :
    (∫ ω, (thresholdBrownianExponential W a t ω)^2 ∂P) =
      Real.exp (a ^ 2 * (t : ℝ)) := by
  have heq (ω : Ω) : (thresholdBrownianExponential W a t ω)^2 =
      Real.exp ((2 * a) * W t ω - a ^ 2 * (t : ℝ)) := by
    rw [thresholdBrownianExponential, pow_two, ← Real.exp_add]
    congr 1
    ring
  simp only [heq, integral_gaussian_scaled_exp (hW.hasLaw_eval t)]
  congr 1
  ring

/-- Brownian exponentials are martingales in the Brownian natural
filtration when the coordinate random variables are measurable. -/
theorem thresholdBrownianExponential_martingale {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) (hWm : ∀ t, Measurable (W t))
    (a : ℝ) :
    Martingale (thresholdBrownianExponential W a)
      (Filtration.natural W (fun t => (hWm t).stronglyMeasurable)) P := by
  let F := Filtration.natural W (fun t => (hWm t).stronglyMeasurable)
  have hAdapt : StronglyAdapted F (thresholdBrownianExponential W a) := by
    intro t
    have hcoord : @Measurable Ω ℝ (F t) _ (W t) := by
      rw [Filtration.natural_eq_comap]
      exact (measurable_pi_apply (⟨t, mem_Iic.mpr le_rfl⟩ : Iic t)).comp
        (comap_measurable (fun ω (u : Iic t) => W u ω))
    apply Measurable.stronglyMeasurable
    exact ((hcoord.const_mul a).sub_const _).exp
  have hIntegrable (t : ℝ≥0) : Integrable (thresholdBrownianExponential W a t) P :=
    integrable_gaussian_scaled_exp (hW.hasLaw_eval t) _ _
  refine ⟨hAdapt, ?_⟩
  intro s t hst
  let Δ (ω : Ω) := W t ω - W s ω
  let past (ω : Ω) (u : Iic s) := W u ω
  let G := MeasurableSpace.comap Δ inferInstance
  let _ : MeasurableSpace Ω := mΩ
  let D (ω : Ω) := Real.exp (a * Δ ω - a ^ 2 * ((t : ℝ) - s) / 2)
  have hInd' := (hW.indepFun_shift s).comp (measurable_pi_apply (t-s)) measurable_id
  have hInd : IndepFun Δ past P := by
    simpa only [Function.comp_def, id_eq, add_tsub_cancel_of_le hst, Δ, past] using hInd'
  have hLaw : HasLaw Δ (gaussianReal 0 (t-s)) P := by
    have hDist : nndist (t : ℝ) (s : ℝ) = t-s := by
      apply NNReal.eq
      rw [coe_nndist, Real.dist_eq, abs_of_nonneg, NNReal.coe_sub hst]
      exact sub_nonneg.mpr (by exact_mod_cast hst)
    rw [← hDist]
    exact hW.hasLaw_sub t s
  have hmeasD : @Measurable Ω ℝ G _ D :=
    (by fun_prop : Measurable (fun x : ℝ => Real.exp (a * x -
      a ^ 2 * ((t : ℝ) - s) / 2))).comp (comap_measurable Δ)
  have hG : G ≤ mΩ := ((hWm t).sub (hWm s)).comap_le
  have hF : F s = MeasurableSpace.comap past inferInstance := Filtration.natural_eq_comap _ _ _
  have hIndG : Indep G (F s) P := by rw [hF]; exact hInd
  have hIntD : Integrable D P := integrable_gaussian_scaled_exp hLaw _ _
  have hMD : (∫ ω, D ω ∂P) = 1 := by
    unfold D
    rw [integral_gaussian_scaled_exp hLaw, NNReal.coe_sub hst, mul_comm ((t : ℝ) - s),
      sub_self, Real.exp_zero]
  have hCD : P[D | F s] =ᵐ[P] fun _ => 1 := by
    exact (condExp_indep_eq hG (F.le s) hmeasD.stronglyMeasurable hIndG).trans
      (ae_of_all _ fun _ => hMD)
  have hSplit : thresholdBrownianExponential W a t =
      (fun ω => thresholdBrownianExponential W a s ω * D ω) := by
    funext ω
    simp only [thresholdBrownianExponential, D, Δ, ← Real.exp_add]
    congr 1
    ring
  rw [hSplit]
  have hprod : Integrable (fun ω => thresholdBrownianExponential W a s ω * D ω) P :=
    hSplit ▸ hIntegrable t
  apply (condExp_mul_of_stronglyMeasurable_left (hAdapt s) hprod hIntD).trans
  filter_upwards [hCD] with ω hω
  simp only [Pi.mul_apply, hω, mul_one]

/-- Stopping the Brownian exponential at the first crossing in any
finite grid preserves its mean and cannot increase its terminal `L²` norm. -/
theorem thresholdBrownianExponential_grid_stop {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) (hWm : ∀ t, Measurable (W t))
    (a barrier : ℝ) (grid : ℕ → ℝ≥0) (hgrid : Monotone grid) (N : ℕ) :
    let X (i : ℕ) := thresholdBrownianExponential W a (grid i)
    let stop (ω : Ω) := X (hittingBtwn X (Ioi barrier) 0 N ω) ω
    AEMeasurable stop P ∧ (∫ ω, stop ω ∂P) = 1 ∧
      eLpNorm stop 2 P ≤ eLpNorm (X N) 2 P := by
  intro X stop
  let F₀ := Filtration.natural W (fun t => (hWm t).stronglyMeasurable)
  let F : Filtration ℕ mΩ := ⟨fun n => F₀ (grid n), fun _ _ h => F₀.mono (hgrid h),
    fun n => F₀.le (grid n)⟩
  have hM₀ := thresholdBrownianExponential_martingale hW hWm a
  have hM : Martingale X F P :=
    ⟨fun n => hM₀.stronglyAdapted (grid n), fun i j hij => hM₀.condExp_ae_eq (hgrid hij)⟩
  let τ : Ω → WithTop ℕ := fun ω => ↑(hittingBtwn X (Ioi barrier) 0 N ω : ℕ)
  have hτ : IsStoppingTime F τ := hM.stronglyAdapted.adapted.isStoppingTime_hittingBtwn
    measurableSet_Ioi
  have hBound (ω : Ω) : τ ω ≤ N := by
    change ((hittingBtwn X (Ioi barrier) 0 N ω : ℕ) : WithTop ℕ) ≤ (N : WithTop ℕ)
    exact WithTop.coe_le_coe.mpr
      (hittingBtwn_le (u := X) (s := Ioi barrier) (n := 0) (m := N) ω)
  have hAE : stop =ᵐ[P] P[X N | hτ.measurableSpace] := by
    have hStopEq : stoppedValue X τ = stop := by
      funext ω
      change X (WithTop.untopD _ (↑(hittingBtwn X (Ioi barrier) 0 N ω) : WithTop ℕ)) ω =
        X (hittingBtwn X (Ioi barrier) 0 N ω) ω
      exact congrArg (fun i : ℕ => X i ω) (WithTop.untopD_coe _ _)
    rw [← hStopEq]
    exact hM.stoppedValue_ae_eq_condExp_of_le_const hτ hBound
  have hμ := hτ.measurableSpace_le
  refine ⟨(stronglyMeasurable_condExp.mono hμ).measurable.aemeasurable.congr hAE.symm, ?_, ?_⟩
  · rw [integral_congr_ae hAE, integral_condExp hμ]
    exact integral_thresholdBrownianExponential hW a (grid N)
  · rw [eLpNorm_congr_ae hAE]
    exact eLpNorm_condExp_le_eLpNorm _ (by norm_num)

/-- On an event where the stopped exponential has not crossed its
barrier by time `T`, its contribution to the expectation goes to zero
exponentially fast, without a Brownian strong-law hypothesis. -/
theorem thresholdBrownianExponential_uncrossed_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (T : ℝ≥0) {barrier : ℝ} (hbarrier : 0 ≤ barrier) {A : Set Ω}
    (hA : ∀ᵐ ω ∂P.restrict A, thresholdBrownianExponential W 1 T ω ≤ barrier) :
    (∫ ω in A, thresholdBrownianExponential W 1 T ω ∂P) ≤
      Real.sqrt barrier * Real.exp (-(T : ℝ) / 8) := by
  let U (ω : Ω) := Real.exp ((1 / 2) * W T ω - (T : ℝ) / 4)
  have hU : Integrable U P := integrable_gaussian_scaled_exp (hW.hasLaw_eval T) _ _
  have hM : Integrable (thresholdBrownianExponential W 1 T) P :=
    integrable_gaussian_scaled_exp (hW.hasLaw_eval T) _ _
  have hSq (ω : Ω) : (U ω)^2 = thresholdBrownianExponential W 1 T ω := by
    dsimp only [U]
    rw [pow_two, ← Real.exp_add, thresholdBrownianExponential]
    congr 1
    ring
  have hComp : ∀ᵐ ω ∂P.restrict A,
      thresholdBrownianExponential W 1 T ω ≤ Real.sqrt barrier * U ω := by
    filter_upwards [hA] with ω hω
    have hu : 0 ≤ U ω := (Real.exp_pos _).le
    have hle : U ω ≤ Real.sqrt barrier := by
      apply (sq_le_sq₀ hu (Real.sqrt_nonneg _)).mp
      rw [hSq, Real.sq_sqrt hbarrier]
      exact hω
    rw [← hSq, pow_two]
    exact mul_le_mul_of_nonneg_right hle hu
  calc
    _ ≤ ∫ ω in A, Real.sqrt barrier * U ω ∂P :=
      integral_mono_ae hM.integrableOn (hU.const_mul _).integrableOn hComp
    _ ≤ ∫ ω, Real.sqrt barrier * U ω ∂P :=
      setIntegral_le_integral (hU.const_mul _) (ae_of_all _ fun ω =>
        mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
    _ = _ := by
      rw [integral_const_mul]
      unfold U
      rw [integral_gaussian_scaled_exp (hW.hasLaw_eval T)]
      congr 2
      ring

end Hansen_METRICS.Ch23
