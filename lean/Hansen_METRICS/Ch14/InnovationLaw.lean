import Hansen_METRICS.Ch14.Wold

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped ENNReal Topology RealInnerProductSpace

namespace Hansen_METRICS.Ch14

private theorem compMeasurePreserving_constantOne {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} [IsFiniteMeasure P] [IsFiniteMeasure Q] {f : Ω → Ξ}
    (hf : MeasurePreserving f P Q) :
    (Lp.compMeasurePreservingₗᵢ ℝ f hf) (constantOneL2 Q) = constantOneL2 P := by
  change Lp.compMeasurePreserving f hf (constantOneL2 Q) = constantOneL2 P
  rw [constantOneL2, Lp.toLp_compMeasurePreserving]
  rfl

set_option maxHeartbeats 2200000 in
private theorem strictStationary_linearInnovation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℤ → Ω → ℝ} (hYm : ∀ t, Measurable (Y t))
    (hY : ∀ t, MemLp (Y t) 2 P) (hS : StrictlyStationary P Y) :
    let X := fun t => (hY t).toLp (Y t)
    StrictlyStationary P (fun t ω => linearInnovation X t ω) := by
  intro X
  let Q := processLaw P Y
  let path := fun ω t => Y t ω
  have hPath : MeasurePreserving path P Q := ⟨measurable_pi_iff.mpr hYm, rfl⟩
  let _ : IsProbabilityMeasure Q := ⟨by simp [Q, processLaw]⟩
  have hL2 (t : ℤ) : MemLp (fun y : ℤ → ℝ => y t) 2 Q :=
    (memLp_map_measure_iff (measurable_pi_apply t).aestronglyMeasurable
      hPath.measurable.aemeasurable).mpr (hY t)
  let D := fun t : ℤ => (hL2 t).toLp (fun y : ℤ → ℝ => y t)
  let L : Lp ℝ 2 Q →ₗᵢ[ℝ] Lp ℝ 2 P := Lp.compMeasurePreservingₗᵢ ℝ path hPath
  have hLD (t : ℤ) : L (D t) = X t := by
    change Lp.compMeasurePreserving path hPath ((hL2 t).toLp (fun y => y t)) = X t
    rw [Lp.toLp_compMeasurePreserving]
    rfl
  have hPull (t : ℤ) : L (linearInnovation D t) = linearInnovation X t :=
    linearInnovation_map_isometry L (compMeasurePreserving_constantOne hPath) hLD t
  have hShiftQ : MeasurePreserving timeShift Q Q := hS
  let U : Lp ℝ 2 Q →ₗᵢ[ℝ] Lp ℝ 2 Q := Lp.compMeasurePreservingₗᵢ ℝ timeShift hShiftQ
  let Dshift := fun t => D (t + 1)
  have hUD (t : ℤ) : U (D t) = Dshift t := by
    change Lp.compMeasurePreserving timeShift hShiftQ ((hL2 t).toLp (fun y => y t)) = Dshift t
    rw [Lp.toLp_compMeasurePreserving]
    rfl
  have hShiftErr (t : ℤ) : linearInnovation Dshift t = linearInnovation D (t + 1) := by
    have hPast :
        closedLinearPast Dshift (t - 1) = closedLinearPast D (t + 1 - 1) := by
      have hImage : Dshift '' Set.Iic (t - 1) = D '' Set.Iic (t + 1 - 1) := by
        ext z
        constructor
        · rintro ⟨j, hj, rfl⟩
          exact ⟨j + 1, by change j + 1 ≤ t + 1 - 1; change j ≤ t - 1 at hj; omega, rfl⟩
        · rintro ⟨j, hj, rfl⟩
          exact ⟨j - 1, by change j - 1 ≤ t - 1; change j ≤ t + 1 - 1 at hj; omega,
            by simp [Dshift]⟩
      unfold closedLinearPast
      rw [hImage]
    exact congrArg (fun C : ClosedSubmodule ℝ (Lp ℝ 2 Q) =>
      D (t + 1) - C.toSubmodule.starProjection (D (t + 1))) hPast
  have hShift (t : ℤ) : U (linearInnovation D t) = linearInnovation D (t + 1) :=
    (linearInnovation_map_isometry U (compMeasurePreserving_constantOne hShiftQ) hUD t).trans (hShiftErr t)
  let E := fun y t => linearInnovation D t y
  have hE : Measurable E := measurable_pi_iff.mpr fun t => (Lp.stronglyMeasurable (linearInnovation D t)).measurable
  have hAPull (t : ℤ) :
      (fun ω => linearInnovation X t ω) =ᵐ[P] (fun ω => E (path ω) t) := by
    rw [← hPull t]
    exact Lp.coeFn_compMeasurePreserving (linearInnovation D t) hPath
  have heLaw : processLaw P (fun t ω => linearInnovation X t ω) = Q.map E := by
    have heq : (fun ω t => linearInnovation X t ω) =ᵐ[P] (E ∘ path) := by
      filter_upwards [ae_all_iff.mpr hAPull] with ω hω
      exact funext hω
    rw [processLaw, Measure.map_congr heq, ← Measure.map_map hE hPath.measurable, hPath.map_eq]
  have hAShift (t : ℤ) :
      (fun y => E y (t + 1)) =ᵐ[Q] (fun y => E (timeShift y) t) := by
    change (fun y => linearInnovation D (t + 1) y) =ᵐ[Q] _
    rw [← hShift t]
    exact Lp.coeFn_compMeasurePreserving (linearInnovation D t) hShiftQ
  have hEq : timeShift ∘ E =ᵐ[Q] E ∘ timeShift := by
    filter_upwards [ae_all_iff.mpr hAShift] with y hy
    exact funext hy
  refine ⟨measurable_timeShift, ?_⟩
  rw [heLaw, Measure.map_map measurable_timeShift hE, Measure.map_congr hEq,
    ← Measure.map_map hE measurable_timeShift, hShiftQ.map_eq]

set_option maxHeartbeats 1800000 in
/-- ECON Theorem 14.16. Projection errors for a covariance-stationary scalar
process are white noise, and strict stationarity transfers to the errors. -/
theorem theorem_14_16 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℤ → Ω → ℝ} (hY : CovarianceStationary P Y) :
    let Y₂ := fun t => (hY.memLp t).toLp (Y t)
    let e := fun t ω => linearInnovation Y₂ t ω
    let σ₂ := ‖linearInnovation Y₂ 0‖ ^ 2
    (∀ t, Y₂ t = (closedLinearPast Y₂ (t - 1)).toSubmodule.starProjection (Y₂ t) +
      linearInnovation Y₂ t) ∧
    WhiteNoise P e σ₂ ∧
    (∀ t, σ₂ ≤ ∫ ω, (Y t ω) ^ 2 ∂P) ∧
    (StrictlyStationary P Y → StrictlyStationary P e) := by
  intro X e σ₂
  refine ⟨fun t => by simp [linearInnovation], ?_, ?_, fun hS =>
    strictStationary_linearInnovation hY.measurable hY.memLp hS⟩
  · refine ⟨fun t => (Lp.stronglyMeasurable (linearInnovation X t)).measurable,
      fun t => Lp.memLp (linearInnovation X t), linearInnovation_mean_zero X, ?_⟩
    intro s t
    unfold covariance
    rw [linearInnovation_mean_zero X s, linearInnovation_mean_zero X t]
    simp only [sub_zero]
    have h : (∫ ω, e s ω * e t ω ∂P) = ⟪linearInnovation X s, linearInnovation X t⟫ := by
      simp only [MeasureTheory.L2.inner_def, Real.inner_apply, e]
    rw [h]
    rcases lt_trichotomy s t with hst | rfl | hts
    · simp only [hst.ne, ↓reduceIte]
      exact inner_eq_zero_symm.mp (linearInnovation_orthogonal_of_lt X hst)
    · simp only [↓reduceIte, real_inner_self_eq_norm_sq, σ₂]
      have hN : ‖linearInnovation X s‖ = ‖linearInnovation X 0‖ := linearInnovation_norm_date hY s
      rw [hN]
    · simp only [hts.ne', ↓reduceIte]
      exact linearInnovation_orthogonal_of_lt X hts
  · intro t
    have he : σ₂ = ‖linearInnovation X t‖ ^ 2 := by rw [linearInnovation_norm_date hY]
    have hx : ‖X t‖ ^ 2 = ∫ ω, (Y t ω) ^ 2 ∂P := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(hY.memLp t).coeFn_toLp] with ω hω
      simp only [Real.inner_apply, pow_two]
      rw [show X t ω = Y t ω from hω]
    rw [he, ← hx]
    exact pow_le_pow_left₀ (norm_nonneg _) (linearInnovation_norm_le X t) _

end Hansen_METRICS.Ch14
