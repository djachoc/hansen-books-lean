import Hansen_METRICS.Ch14.Ergodicity
import Hansen_METRICS.Ch14.SecondMoments
import Mathlib.Analysis.InnerProductSpace.MeanErgodic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set StatLean.TimeSeries
open scoped ENNReal Topology RealInnerProductSpace

namespace Hansen_METRICS.Ch14

private theorem ae_coe_birkhoff_Lp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : Ω → Ω} (hT : MeasurePreserving T P P)
    {g : Ω → ℝ} (hg : MemLp g p P) (n : ℕ) :
    let U := (Lp.compMeasurePreservingₗᵢ (E := ℝ) ℝ T hT : Lp ℝ p P →ₗᵢ[ℝ] Lp ℝ p P)
    (fun ω => birkhoffAverage ℝ U id n (hg.toLp g) ω) =ᵐ[P]
      birkhoffAverage ℝ T g n := by
  intro U
  have hiter (k : ℕ) : (fun ω => U^[k] (hg.toLp g) ω) =ᵐ[P] g ∘ T^[k] := by
    change (fun ω => (Lp.compMeasurePreserving T hT)^[k] (hg.toLp g) ω) =ᵐ[P] _
    rw [Lp.compMeasurePreserving_iterate]
    exact (Lp.coeFn_compMeasurePreserving _ (hT.iterate k)).trans
      (((hT.iterate k).quasiMeasurePreserving).ae_eq_comp hg.coeFn_toLp)
  have hSum := Lp.coeFn_fun_finsetSum (Finset.range n) (fun k => U^[k] (hg.toLp g))
  have hall := ae_all_iff.mpr hiter
  filter_upwards [hSum, hall, Lp.coeFn_smul ((n : ℝ)⁻¹)
    (∑ k ∈ Finset.range n, U^[k] (hg.toLp g))] with ω hsum heach hsmul
  simp only [birkhoffAverage, birkhoffSum, id_eq]
  rw [hsmul]
  change (n : ℝ)⁻¹ • (∑ k ∈ Finset.range n, U^[k] (hg.toLp g)) ω = _
  rw [hsum]
  congr 1
  exact Finset.sum_congr rfl fun k _ => heach k

private theorem integrable_birkhoffAverage14 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : Ω → Ω} (hT : MeasurePreserving T P P) {g : Ω → ℝ} (hg : Integrable g P) (n : ℕ) :
    Integrable (birkhoffAverage ℝ T g n) P := by
  change Integrable (fun ω => (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, g (T^[k] ω)) P
  exact (integrable_finsetSum _ fun k _ => (hT.iterate k).integrable_comp_of_integrable hg).const_mul _

private theorem integral_comp_measurePreserving14 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : Ω → Ω} (hT : MeasurePreserving T P P) {g : Ω → ℝ}
    (hg : AEStronglyMeasurable g P) : (∫ ω, g (T ω) ∂P) = ∫ ω, g ω ∂P := by
  have hgm : AEStronglyMeasurable g (P.map T) := hT.map_eq.symm ▸ hg
  rw [← integral_map hT.measurable.aemeasurable hgm, hT.map_eq]

set_option maxHeartbeats 1200000 in
private theorem tendsto_birkhoff_L2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : Ω → Ω} (hT : Ergodic T P)
    {g : Ω → ℝ} (hg : MemLp g 2 P) :
    let U := Lp.compMeasurePreservingₗᵢ (E := ℝ) ℝ T hT.toMeasurePreserving
    Tendsto (fun n => birkhoffAverage ℝ U id n (hg.toLp g)) atTop
      (𝓝 ((memLp_const (p := (2 : ℝ≥0∞)) (μ := P) (∫ ω, g ω ∂P)).toLp _)) := by
  intro U
  let A : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P := U.toContinuousLinearMap
  have hA : ‖A‖ ≤ 1 := A.opNorm_le_bound zero_le_one (fun x => by simp [A])
  let _ : CompleteSpace (A.eqLocus 1) := (A.isClosed_eqLocus 1).completeSpace_coe
  let v : Lp ℝ 2 P := (A.eqLocus 1).orthogonalProjectionOnto (hg.toLp g)
  have hv : Tendsto (fun n => birkhoffAverage ℝ U id n (hg.toLp g)) atTop (𝓝 v) :=
    A.tendsto_birkhoffAverage_orthogonalProjection hA (hg.toLp g)
  have hvP := (tendstoInMeasure_of_tendsto_Lp hv).congr_left
    (ae_coe_birkhoff_Lp hT.toMeasurePreserving hg)
  have hgP := tendstoInMeasure_of_tendsto_ae
    (fun n => (integrable_birkhoffAverage14 hT.toMeasurePreserving
      (hg.integrable one_le_two) n).aestronglyMeasurable)
    (birkhoffAverage_ae_tendsto_integral hT hT.toMeasurePreserving.measurable (hg.integrable one_le_two))
  have hConst : MemLp (fun _ : Ω => ∫ ω, g ω ∂P) 2 P := memLp_const _
  have he : v = hConst.toLp _ := Lp.ext
    ((tendstoInMeasure_ae_unique hvP hgP).trans hConst.coeFn_toLp.symm)
  rwa [← he]

set_option maxHeartbeats 1800000 in
/-- ECON Theorem 14.7. For a stationary ergodic scalar process with finite
second moment, Cesàro averages of the positive-lag autocovariances vanish. -/
theorem theorem_14_7 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℤ → Ω → ℝ} (hY : ∀ t, Measurable (Y t))
    (hErg : ErgodicProcess P Y) (h₂ : MemLp (Y 0) 2 P) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
      cov[Y 0, Y ((k : ℤ) + 1); P]) atTop (𝓝 0) := by
  let Q := processLaw P Y
  let path := fun ω t => Y t ω
  have hPath : Measurable path := measurable_pi_iff.mpr hY
  let _ : IsProbabilityMeasure Q := ⟨by simp [Q, processLaw]⟩
  let g := fun y : ℤ → ℝ => y 0
  let f := fun y : ℤ → ℝ => y 1
  have hg : MemLp g 2 Q :=
    (memLp_map_measure_iff (measurable_pi_apply 0).aestronglyMeasurable hPath.aemeasurable).2 h₂
  let m := ∫ y, g y ∂Q
  let G := fun y => g y - m
  let F := fun y => f y - m
  have hG : MemLp G 2 Q := hg.sub (memLp_const m)
  have hF : MemLp F 2 Q := hG.comp_measurePreserving hErg.toMeasurePreserving
  have hmean : (∫ y, G y ∂Q) = 0 := by
    simp [G, m, integral_sub (hg.integrable one_le_two) (integrable_const _)]
  have hmeanF : (∫ y, F y ∂Q) = 0 := by
    change (∫ y, (G ∘ timeShift) y ∂Q) = 0
    rw [show (∫ y, (G ∘ timeShift) y ∂Q) = ∫ y, G y ∂Q from
      integral_comp_measurePreserving14 hErg.toMeasurePreserving hG.aestronglyMeasurable, hmean]
  let U : Lp ℝ 2 Q →ₗᵢ[ℝ] Lp ℝ 2 Q :=
    Lp.compMeasurePreservingₗᵢ (E := ℝ) ℝ timeShift hErg.toMeasurePreserving
  let A := fun n => birkhoffAverage ℝ U id n (hF.toLp F)
  have hA : Tendsto A atTop (𝓝 0) := by
    have h := tendsto_birkhoff_L2 hErg hF
    change Tendsto A atTop (𝓝 (Lp.const 2 Q (∫ y, F y ∂Q))) at h
    simpa only [hmeanF, map_zero] using h
  have hinner : Tendsto (fun n => ⟪hG.toLp G, A n⟫) atTop (𝓝 0) := by
    have h : Continuous (fun x : Lp ℝ 2 Q => ⟪hG.toLp G, x⟫) :=
      continuous_const.inner continuous_id
    simpa only [Function.comp_def, inner_zero_right] using h.continuousAt.tendsto.comp hA
  refine hinner.congr fun n => ?_
  have hterm (k : ℕ) :
      (fun y : ℤ → ℝ => F (timeShift^[k] y)) = fun y => y ((k : ℤ) + 1) - m := by
    funext y
    change F ((timeShiftBy 1)^[k] y) = _
    rw [iterate_timeShiftBy]
    simp [F, f, timeShiftBy, add_comm]
  have hInt (k : ℕ) : Integrable (fun y => G y * F (timeShift^[k] y)) Q :=
    hG.integrable_mul (hF.comp_measurePreserving (hErg.toMeasurePreserving.iterate k))
  rw [MeasureTheory.L2.inner_def]
  have hAE := ae_coe_birkhoff_Lp hErg.toMeasurePreserving hF n
  have heq : (fun y => ⟪(hG.toLp G) y, A n y⟫) =ᵐ[Q]
      fun y => (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, G y * F (timeShift^[k] y) := by
    filter_upwards [hG.coeFn_toLp, hAE] with y hy hny
    rw [Real.inner_apply, hy, show A n y = _ from hny]
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
    rw [mul_left_comm, Finset.mul_sum]
  rw [integral_congr_ae heq, integral_const_mul,
    integral_finsetSum (Finset.range n) (fun k _ => hInt k)]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  simp_rw [congrFun (hterm k)]
  have hmarg : (∫ y : ℤ → ℝ, y ((k : ℤ) + 1) ∂Q) = m := by
    have hShift := integral_comp_measurePreserving14
      (strictlyStationary_shiftBy hErg.toMeasurePreserving ((k : ℤ) + 1)) hg.aestronglyMeasurable
    simpa [g, m, timeShiftBy, Function.comp_def] using hShift
  have hc : cov[g, fun y : ℤ → ℝ => y ((k : ℤ) + 1); Q] =
      cov[Y 0, Y ((k : ℤ) + 1); P] :=
    covariance_map_fun hg.aestronglyMeasurable (measurable_pi_apply _).aestronglyMeasurable hPath.aemeasurable
  rw [← hc, covariance, hmarg]

private theorem integral_birkhoffAverage14 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : Ω → Ω} (hT : MeasurePreserving T P P) {g : Ω → ℝ} (hg : Integrable g P)
    {n : ℕ} (hn : 0 < n) :
    (∫ ω, birkhoffAverage ℝ T g n ω ∂P) = ∫ ω, g ω ∂P := by
  change (∫ ω, (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, g (T^[k] ω) ∂P) = _
  rw [integral_const_mul, integral_finsetSum (Finset.range n) (f := fun k ω => g (T^[k] ω))
    (fun k _ => (hT.iterate k).integrable_comp_of_integrable hg)]
  simp_rw [integral_comp_measurePreserving14 (hT.iterate _) hg.aestronglyMeasurable]
  simp [Nat.cast_ne_zero.mpr hn.ne']

private theorem tendsto_birkhoff_L1_of_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : Ω → Ω} (hT : Ergodic T P) {g : Ω → ℝ}
    (hg : Integrable g P) (h₀ : ∀ ω, 0 ≤ g ω) :
    Tendsto (fun n => ∫ ω, |birkhoffAverage ℝ T g n ω - ∫ y, g y ∂P| ∂P) atTop (𝓝 0) := by
  let a := birkhoffAverage ℝ T g
  let m := ∫ y, g y ∂P
  have hm : 0 ≤ m := integral_nonneg h₀
  have ha (n : ℕ) : Integrable (a n) P := integrable_birkhoffAverage14 hT.toMeasurePreserving hg n
  have ha₀ (n : ℕ) (ω : Ω) : 0 ≤ a n ω := by
    change 0 ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, g (T^[k] ω)
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun k _ => h₀ _)
  have hMin (n : ℕ) : Integrable (fun ω => min (a n ω) m) P := by
    refine (integrable_const m).mono'
      (((ha n).aemeasurable.min aemeasurable_const).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (ha₀ n ω) hm)]
      exact min_le_right _ _
  have hl : Tendsto (fun n => ∫ ω, min (a n ω) m ∂P) atTop (𝓝 m) := by
    have hd (n : ℕ) : ∀ᵐ ω ∂P, ‖min (a n ω) m‖ ≤ m :=
      Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (ha₀ n ω) hm)]
        exact min_le_right _ _
    have haLim : ∀ᵐ ω ∂P, Tendsto (fun n => min (a n ω) m) atTop (𝓝 m) := by
      filter_upwards [birkhoffAverage_ae_tendsto_integral hT hT.toMeasurePreserving.measurable hg] with ω hω
      change Tendsto (fun n => a n ω) atTop (𝓝 m) at hω
      simpa only [min_self] using hω.min (tendsto_const_nhds : Tendsto (fun _ : ℕ => m) atTop (𝓝 m))
    simpa using tendsto_integral_of_dominated_convergence (fun _ => m)
      (fun n => (hMin n).aestronglyMeasurable) (integrable_const m) hd haLim
  have hl' := (tendsto_const_nhds (x := m + m)).sub (hl.const_mul 2)
  rw [show m + m - 2 * m = 0 by ring] at hl'
  refine hl'.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  change m + m - 2 * (∫ ω, min (a n ω) m ∂P) = ∫ ω, |a n ω - m| ∂P
  rw [show (fun ω => |a n ω - m|) = (a n + fun _ => m) - (fun ω => 2 * min (a n ω) m) by
      funext ω
      change |a n ω - m| = a n ω + m - 2 * min (a n ω) m
      rcases le_total (a n ω) m with h | h
      · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]
        ring
      · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]
        ring]
  change m + m - 2 * (∫ ω, min (a n ω) m ∂P) = ∫ ω, (a n ω + m) - 2 * min (a n ω) m ∂P
  have hL : Integrable (fun ω => a n ω + m) P := (ha n).add (integrable_const m)
  have hR : Integrable (fun ω => 2 * min (a n ω) m) P := (hMin n).const_mul 2
  rw [integral_sub hL hR,
    integral_add (ha n) (integrable_const _), integral_const_mul, integral_const,
    integral_birkhoffAverage14 hT.toMeasurePreserving hg hn]
  simp [m]

private theorem tendsto_birkhoff_L1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : Ω → Ω} (hT : Ergodic T P) {g : Ω → ℝ}
    (hg : Integrable g P) :
    Tendsto (fun n => ∫ ω, |birkhoffAverage ℝ T g n ω - ∫ y, g y ∂P| ∂P) atTop (𝓝 0) := by
  let gPos := fun ω => max (g ω) 0
  let gNeg := fun ω => max (-g ω) 0
  have hm (f : Ω → ℝ) (hf : Integrable f P) : Integrable (fun ω => max (f ω) 0) P := by
    refine hf.norm.mono' ((hf.aemeasurable.max aemeasurable_const).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), max_le_iff]
      exact ⟨le_abs_self _, abs_nonneg _⟩
  have hp : Integrable gPos P := hm _ hg
  have hq : Integrable gNeg P := hm _ hg.neg
  have hsplit : gPos - gNeg = g := by
    funext ω
    change max (g ω) 0 - max (-g ω) 0 = g ω
    rcases le_total 0 (g ω) with h | h
    · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
  have hLim := (tendsto_birkhoff_L1_of_nonneg hT hp (fun _ => le_max_right _ _)).add
    (tendsto_birkhoff_L1_of_nonneg hT hq (fun _ => le_max_right _ _))
  rw [add_zero] at hLim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim
    (Eventually.of_forall fun n => integral_nonneg fun _ => abs_nonneg _) ?_
  refine Eventually.of_forall fun n => ?_
  let p := fun ω => birkhoffAverage ℝ T gPos n ω - ∫ y, gPos y ∂P
  let q := fun ω => birkhoffAverage ℝ T gNeg n ω - ∫ y, gNeg y ∂P
  have hp' : Integrable p P := (integrable_birkhoffAverage14 hT.toMeasurePreserving hp n).sub (integrable_const _)
  have hq' : Integrable q P := (integrable_birkhoffAverage14 hT.toMeasurePreserving hq n).sub (integrable_const _)
  change (∫ ω, |birkhoffAverage ℝ T g n ω - ∫ y, g y ∂P| ∂P) ≤
    (∫ ω, |p ω| ∂P) + ∫ ω, |q ω| ∂P
  have hgf : (fun ω => birkhoffAverage ℝ T g n ω - ∫ y, g y ∂P) = p - q := by
    funext ω
    dsimp [p, q]
    rw [← hsplit, birkhoffAverage_sub_apply]
    rw [show (∫ y, (gPos - gNeg) y ∂P) = (∫ y, gPos y ∂P) - (∫ y, gNeg y ∂P)
      from integral_sub hp hq]
    ring
  simp_rw [← Real.norm_eq_abs]
  rw [← integral_add hp'.norm hq'.norm]
  refine integral_mono ((integrable_birkhoffAverage14 hT.toMeasurePreserving hg n).sub
    (integrable_const _)).norm (hp'.norm.add hq'.norm) ?_
  intro ω
  change ‖birkhoffAverage ℝ T g n ω - ∫ y, g y ∂P‖ ≤ ‖p ω‖ + ‖q ω‖
  rw [congrFun hgf ω]
  exact norm_sub_le (p ω) (q ω)

/-- ECON Theorem 14.9. The scalar almost-sure ergodic law on the original
sample space, transported from the canonical law of the process. -/
theorem ergodicSampleMean_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℤ → Ω → ℝ} (hY : ∀ t, Measurable (Y t))
    (hErg : ErgodicProcess P Y) (h₁ : Integrable (Y 0) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, Y (k : ℤ) ω)
      atTop (𝓝 (∫ ω, Y 0 ω ∂P)) := by
  let path := fun ω t => Y t ω
  let Q := processLaw P Y
  have hPath : MeasurePreserving path P Q := ⟨measurable_pi_iff.mpr hY, rfl⟩
  let _ : IsProbabilityMeasure Q := ⟨by simp [Q, processLaw]⟩
  let g := fun y : ℤ → ℝ => y 0
  have hgm : Measurable g := measurable_pi_apply 0
  have hg : Integrable g Q := (hPath.integrable_comp hgm.aestronglyMeasurable).mp h₁
  have hMean : (∫ y, g y ∂Q) = ∫ ω, Y 0 ω ∂P :=
    integral_map hPath.measurable.aemeasurable hgm.aestronglyMeasurable
  filter_upwards [hPath.quasiMeasurePreserving.ae
    (birkhoffAverage_ae_tendsto_integral hErg measurable_timeShift hg)] with ω hω
  rw [hMean] at hω
  refine hω.congr fun n => ?_
  simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by
    change g ((timeShiftBy 1)^[k] (path ω)) = _
    rw [iterate_timeShiftBy]
    simp [g, path, timeShiftBy]

set_option maxHeartbeats 1800000 in
/-- ECON Theorem 14.9. The sample mean of an integrable stationary ergodic
finite-dimensional vector process converges to its mean in L¹ and probability. -/
theorem theorem_14_9 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {Y : ℤ → Ω → Fin d → ℝ}
    (hY : ∀ t, Measurable (Y t)) (hErg : ErgodicProcess P Y) (h₁ : Integrable (Y 0) P) :
    let a := fun (n : ℕ) (ω : Ω) => (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, Y (k : ℤ) ω
    let m := ∫ ω, Y 0 ω ∂P
    Tendsto (fun n => ∫ ω, ‖a n ω - m‖ ∂P) atTop (𝓝 0) ∧
      TendstoInMeasure P a atTop (fun _ => m) := by
  intro a m
  let Q := processLaw P Y
  let path := fun ω t => Y t ω
  have hPath : Measurable path := measurable_pi_iff.mpr hY
  let _ : IsProbabilityMeasure Q := ⟨by simp [Q, processLaw]⟩
  let g := fun (j : Fin d) (y : ℤ → Fin d → ℝ) => y 0 j
  have hgm (j : Fin d) : Measurable (g j) := (measurable_pi_apply j).comp (measurable_pi_apply 0)
  have hg (j : Fin d) : Integrable (g j) Q := by
    change Integrable (g j) (P.map path)
    rw [integrable_map_measure (hgm j).aestronglyMeasurable hPath.aemeasurable]
    exact (ContinuousLinearMap.proj (R := ℝ) j).integrable_comp h₁
  have hmean (j : Fin d) : (∫ y, g j y ∂Q) = m j := by
    rw [show (∫ y, g j y ∂Q) = ∫ ω, Y 0 ω j ∂P from
      integral_map hPath.aemeasurable (hgm j).aestronglyMeasurable]
    exact (ContinuousLinearMap.proj (R := ℝ) j).integral_comp_comm h₁
  have hcoord (n : ℕ) (j : Fin d) (ω : Ω) :
      birkhoffAverage ℝ timeShift (g j) n (path ω) = a n ω j := by
    simp only [a, birkhoffAverage, birkhoffSum, Pi.smul_apply, Finset.sum_apply]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by
      change g j ((timeShiftBy 1)^[k] (path ω)) = Y (k : ℤ) ω j
      rw [iterate_timeShiftBy]
      simp [g, path, timeShiftBy]
  have hA (n : ℕ) : Integrable (a n) P := by
    have hEach (k : ℕ) : Integrable (Y (k : ℤ)) P :=
      (strictlyStationary_identDistrib hY hErg.toMeasurePreserving _).integrable_iff.mpr h₁
    change Integrable (fun ω => (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, Y (k : ℤ) ω) P
    exact (integrable_finsetSum _ (fun k _ => hEach k)).smul ((n : ℝ)⁻¹)
  have hLoss (n : ℕ) (j : Fin d) : Integrable (fun ω => |a n ω j - m j|) P := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply, ContinuousLinearMap.proj_apply] using
      (((ContinuousLinearMap.proj (R := ℝ) j).integrable_comp (hA n)).sub (integrable_const (m j))).norm
  have hLim (j : Fin d) :
      Tendsto (fun n => ∫ ω, |a n ω j - m j| ∂P) atTop (𝓝 0) := by
    refine (tendsto_birkhoff_L1 hErg (hg j)).congr fun n => ?_
    rw [hmean, show (∫ y, |birkhoffAverage ℝ timeShift (g j) n y - m j| ∂Q) =
      ∫ ω, |birkhoffAverage ℝ timeShift (g j) n (path ω) - m j| ∂P from
      integral_map hPath.aemeasurable
        (by
          change AEStronglyMeasurable _ Q
          simpa only [Real.norm_eq_abs, Pi.sub_apply] using
          (((integrable_birkhoffAverage14 hErg.toMeasurePreserving (hg j) n).sub
            (integrable_const (m j))).norm.aestronglyMeasurable))]
    simp_rw [hcoord]
  have hMean : Tendsto (fun n => ∫ ω, ‖a n ω - m‖ ∂P) atTop (𝓝 0) := by
    have hSummed := tendsto_finsetSum Finset.univ (fun j (_ : j ∈ Finset.univ) => hLim j)
    simp only [Finset.sum_const_zero] at hSummed
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSummed
      (Eventually.of_forall fun n => integral_nonneg fun ω => norm_nonneg _) ?_
    refine Eventually.of_forall fun n => ?_
    rw [← integral_finsetSum Finset.univ (fun j _ => hLoss n j)]
    apply integral_mono ((hA n).sub (integrable_const m)).norm (integrable_finsetSum _ fun j _ => hLoss n j)
    intro ω
    apply (pi_norm_le_iff_of_nonneg (by exact Finset.sum_nonneg fun j _ => abs_nonneg _)).2
    intro j
    exact Finset.single_le_sum (fun i _ => abs_nonneg (a n ω i - m i)) (Finset.mem_univ j)
  refine ⟨hMean, ?_⟩
  apply tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
  suffices ∀ n, eLpNorm (a n - fun _ => m) 1 P = ENNReal.ofReal (∫ ω, ‖a n ω - m‖ ∂P) by
    simpa only [this, ENNReal.ofReal_zero, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hMean
  intro n
  rw [eLpNorm_one_eq_lintegral_enorm ((hA n).sub (integrable_const m)).aestronglyMeasurable]
  exact (ofReal_integral_norm_eq_lintegral_enorm ((hA n).sub (integrable_const m))).symm

end Hansen_METRICS.Ch14
