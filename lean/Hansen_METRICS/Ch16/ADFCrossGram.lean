import Hansen_METRICS.Ch16.ADFJointLimit
import Hansen_METRICS.Ch16.ADFLevelPath
import Hansen_METRICS.Ch16.StationaryCrossProduct
import Hansen_METRICS.Ch16.ForwardSumExtensions

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open Hansen_METRICS.Ch14 Hansen_PSE.Common
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Matrix Topology ENNReal

namespace Hansen_METRICS.Ch16

private theorem adf_shifted_lag_mean {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {q : ℕ} {β : Fin q → ℝ}
    {Y e : ℤ → Ω → ℝ} {F : Filtration ℤ mΩ}
    (hM : StationaryErgodicMDS P (scalarAsVector e) F)
    (hVar : 0 < ∫ ω, (e 0 ω)^2 ∂P) (hY : ∀ t, Measurable (Y t))
    (hD : stableDifferenceAR P β Y e) (hCausal : StationaryCausalDifferenceAR P β Y e)
    (s : ℤ) :
    let u (t : ℤ) (ω : Ω) := WithLp.toLp 2 (differenceLags q Y (t+s) ω)
    Ergodic seriesTimeShift (timeSeriesLaw P u) ∧ (∀ t, Measurable (u t)) ∧
      (∀ t, Integrable (u t) P) ∧ ∀ t, ∫ ω, u t ω ∂P = 0 := by
  intro u
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have he₂ : MemLp (e 0) 2 P := L.comp_memLp' (hM.square_integrable 0)
  let Z (t : ℤ) (ω : Ω) := (e t ω, WithLp.toLp 2 (differenceLags q Y t ω))
  have hZm (t : ℤ) : Measurable (Z t) :=
    (L.continuous.measurable.comp (hM.measurable t)).prodMk
      ((PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i =>
        (hY _).sub (hY _)))
  obtain ⟨hZErg,hZ₂⟩ := adf_causal_lag_properties hM hD hCausal (by norm_num) he₂
  have hU (t : ℤ) : Measurable (u t) := measurable_snd.comp (hZm (t+s))
  have hU₂ (t : ℤ) : MemLp (u t) 2 P := (hZ₂ (t+s)).1
  have hφ : Measurable (fun z : ℕ → ℝ × EuclideanSpace ℝ (Fin q) => (z 0).2.ofLp) :=
    (PiLp.continuous_ofLp 2 _).measurable.comp (measurable_snd.comp (measurable_pi_apply 0))
  have hUerg : Ergodic seriesTimeShift (timeSeriesLaw P u) := by
    have hh := theorem_14_5 (fun t => hZm (t+s)) (ergodicProcess_shift hZm hZErg s) hφ
    change ErgodicProcess P (fun t ω => (u t ω).ofLp)
    simpa only [u, Z, Nat.cast_zero, sub_zero] using hh
  refine ⟨hUerg, hU, fun t => (hU₂ t).integrable (by norm_num), ?_⟩
  intro t
  apply PiLp.ext
  intro k
  let eval := EuclideanSpace.proj (𝕜 := ℝ) k
  change eval (∫ ω, u t ω ∂P) = eval 0
  rw [← eval.integral_comp_comm ((hU₂ t).integrable (by norm_num)), map_zero]
  have hC := (adf_causal_difference_properties hM hY hD hCausal hVar).2.2.1
    (t+s-(k.val : ℤ)-1)
  change (∫ ω, differenceLags q Y (t+s) ω k ∂P) = 0
  rw [show (fun ω => differenceLags q Y (t+s) ω k) =
      (fun ω => Y (t+s-(k.val : ℤ)-1) ω - Y (t+s-(k.val : ℤ)-1-1) ω) by
    funext ω
    unfold differenceLags
    rw [show t+s-(k.val : ℤ)-1-1 = t+s-(k.val : ℤ)-2 by omega]]
  exact hC

private theorem adf_level_cross_coordinate {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {q : ℕ}
    (X : ℕ → Ω → UnitPath 1) (u : VectorSeries Ω q) (ν : Measure (UnitPath 1))
    {S : Matrix (Fin 1) (Fin 1) ℝ}
    (hB : IsVectorBrownianPathLaw S ν) (hX : WeakConvergesOuter (fun _ => P) X ν)
    (hUerg : Ergodic seriesTimeShift (timeSeriesLaw P u)) (hU : ∀ t, Measurable (u t))
    (hI : ∀ t, Integrable (u t) P) (hUm : ∀ t, ∫ ω, u t ω ∂P = 0) (j : Fin q) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ i : Fin n,
      X n ω (unitTimeGrid n i.succ,0) * (u ((i.val : ℤ)+1) ω).ofLp j) atTop (fun _ => 0) := by
  let M (n : ℕ) (ω : Ω) : Fin 1 → Fin q → ℝ := fun k l => (n : ℝ)⁻¹ * ∑ i : Fin n,
    X n ω (unitTimeGrid n i.succ,k) * (u ((i.val : ℤ)+1) ω).ofLp l
  have hM : TendstoInMeasure P M atTop (fun _ => 0) :=
    theorem_16_12 X u ν hB.tight hB.continuous_paths hX hUerg hU hI hUm
  let p (T : Fin 1 → Fin q → ℝ) := T 0 j
  have hp : Continuous p := (continuous_apply j).comp (continuous_apply 0)
  exact tendstoInMeasure_comp_continuousAt_const (h := p) (Z := M) (c := 0) hp.continuousAt hM

private theorem adf_cross_grid {Ω : Type*} (Y : ℤ → Ω → ℝ)
    (a : ℝ) (s : ℤ) {n : ℕ} (ω : Ω) (i : Fin n) :
    normalizedLevelPath (scalarAsVector fun t x => a * Y (t + (s-1)) x) n ω
      (unitTimeGrid n i.succ,0) = (Real.sqrt n)⁻¹ * (a * Y ((i.val : ℤ)+s) ω) := by
  have ht : (seriesGridIndex n (unitTimeGrid n i.succ)).val = i.val+1 :=
    congrArg Fin.val (seriesGridIndex_unitTimeGrid n i.succ)
  change (Real.sqrt n)⁻¹ * (a * Y ((↑(seriesGridIndex n (unitTimeGrid n i.succ)).val : ℤ)
    + (s-1)) ω) = _
  rw [ht]
  rw [show (↑(i.val+1) : ℤ)+(s-1) = (i.val : ℤ)+s by omega]

/-- ECON Theorem 16.13. The mixed level and lag Gram block of the ADF
regression vanishes under the stationary causal solution. -/
theorem adf_level_cross_gram_limit {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {q : ℕ} {β : Fin q → ℝ}
    {Y e : ℤ → Ω → ℝ} {F : Filtration ℤ mΩ}
    (hM : StationaryErgodicMDS P (scalarAsVector e) F)
    (hVar : 0 < ∫ ω, (e 0 ω)^2 ∂P) (hY : ∀ t, Measurable (Y t))
    (hD : stableDifferenceAR P β Y e) (hCausal : StationaryCausalDifferenceAR P β Y e)
    (s : ℤ) :
    let a := 1 - ∑ j, β j
    ∀ j : Fin q, TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ i : Fin n,
      (Real.sqrt n)⁻¹ * (a * Y ((i.val : ℤ)+s) ω) *
        differenceLags q Y ((i.val : ℤ)+1+s) ω j) atTop (fun _ => 0) := by
  intro a j
  let X := normalizedLevelPath (scalarAsVector fun t ω => a * Y (t + (s-1)) ω)
  let e' := scalarAsVector (fun t => e (t + (s-1)))
  let F' := adfShiftedFiltration F (s-1)
  have hM' : StationaryErgodicMDS P e' F' := adf_stationaryMDS_shift hM (s-1)
  obtain ⟨ν,hB,hP⟩ := theorem_16_1 e' F' hM'
  let _ : IsProbabilityMeasure ν := hB.probability
  have hX : WeakConvergesOuter (fun _ => P) X ν :=
    hP.slutsky_of_tendstoInOuterProbability_dist
      (adf_normalized_level_paths_close hD hY (adf_levelCorrection_moments hM hY hD hCausal).1 (s-1))
  let u (t : ℤ) (ω : Ω) := WithLp.toLp 2 (differenceLags q Y (t+s) ω)
  obtain ⟨hUerg, hU, hI, hMean⟩ := adf_shifted_lag_mean hM hVar hY hD hCausal s
  have h := adf_level_cross_coordinate X u ν hB hX hUerg hU hI hMean j
  refine h.congr (fun n => Eventually.of_forall fun ω => ?_) EventuallyEq.rfl
  apply congrArg (fun x : ℝ => (n : ℝ)⁻¹ * x)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show X n ω (unitTimeGrid n i.succ,0) =
    (Real.sqrt n)⁻¹ * (a * Y ((i.val : ℤ)+s) ω) from adf_cross_grid Y a s ω i]

end Hansen_METRICS.Ch16
