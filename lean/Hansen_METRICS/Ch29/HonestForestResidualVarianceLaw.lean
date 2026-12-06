import Hansen_METRICS.Ch29.HonestForestResidualLaw
import Hansen_METRICS.Ch29.HonestForestOutcomeMoments

noncomputable section

open Filter MeasureTheory Set
open scoped Classical NNReal

namespace Hansen_METRICS.Ch29

/-- A conditional moment specified by a measurable feature function
transports through the data law. -/
theorem forest_condExp_eq_feature_of_data_law {Ω E X : Type*} [mΩ : MeasurableSpace Ω]
    [mE : MeasurableSpace E] [MeasurableSpace X] {μ : Measure Ω} {Q : Measure E}
    [IsFiniteMeasure μ] [IsFiniteMeasure Q]
    (Z : Ω → E) (hZ : MeasurePreserving Z μ Q)
    (feature : E → X) (hFeature : Measurable feature)
    (r : E → ℝ) (hr : Integrable r Q)
    (g : X → ℝ) (hg : Measurable g) (hI : Integrable (g ∘ feature) Q)
    (hMoment : μ[r ∘ Z | MeasurableSpace.comap (feature ∘ Z) inferInstance] =ᵐ[μ]
      g ∘ (feature ∘ Z)) :
    Q[r | MeasurableSpace.comap feature inferInstance] =ᵐ[Q] g ∘ feature := by
  have hSub : MeasurableSpace.comap feature inferInstance ≤ mE := hFeature.comap_le
  have hSubΩ : MeasurableSpace.comap (feature ∘ Z) inferInstance ≤ mΩ :=
    (hFeature.comp hZ.measurable).comap_le
  let : IsFiniteMeasure (Q.trim hSub) := isFiniteMeasure_trim hSub
  let : IsFiniteMeasure (μ.trim hSubΩ) := isFiniteMeasure_trim hSubΩ
  let R := r - g ∘ feature
  have hR : Integrable R Q := hr.sub hI
  have hμI : Integrable (g ∘ (feature ∘ Z)) μ := hZ.integrable_comp_of_integrable hI
  have hμr : Integrable (r ∘ Z) μ := hZ.integrable_comp_of_integrable hr
  have hQg : StronglyMeasurable[MeasurableSpace.comap feature inferInstance] (g ∘ feature) :=
    (hg.comp (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable
  have hμg : StronglyMeasurable[MeasurableSpace.comap (feature ∘ Z) inferInstance] (g ∘ (feature ∘ Z)) :=
    (hg.comp (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable
  have hμZero : μ[R ∘ Z | MeasurableSpace.comap (feature ∘ Z) inferInstance] =ᵐ[μ] 0 := by
    have hgEq := condExp_of_stronglyMeasurable hSubΩ hμg hμI
    have hSubEq := condExp_sub hμr hμI (MeasurableSpace.comap (feature ∘ Z) inferInstance)
    filter_upwards [hSubEq,hMoment] with ω hs hm
    change μ[(r ∘ Z)-g ∘ (feature ∘ Z) | MeasurableSpace.comap (feature ∘ Z) inferInstance] ω = 0
    rw [hs, Pi.sub_apply, hgEq, hm, sub_self]
  have hQZero := forest_condExp_zero_of_data_law Z hZ feature hFeature R hR hμZero
  have hgEq := condExp_of_stronglyMeasurable hSub hQg hI
  filter_upwards [condExp_sub hr hI (MeasurableSpace.comap feature inferInstance), hQZero] with z hs hz
  change Q[r - g ∘ feature | MeasurableSpace.comap feature inferInstance] z = 0 at hz
  rw [hs, Pi.sub_apply, hgEq] at hz
  exact sub_eq_zero.mp hz

private theorem forest_cube_feature_function_abs_le {d : ℕ}
    {m : (Fin d → ℝ) → ℝ} {L : ℝ≥0} {x y : Fin d → ℝ}
    (hm : LipschitzOnWith L m (Icc (0 : Fin d → ℝ) 1))
    (hx : x ∈ Icc (0 : Fin d → ℝ) 1) (hy : y ∈ Icc (0 : Fin d → ℝ) 1) :
    |m y| ≤ |m x|+(L:ℝ) := by
  have hd : |m y-m x| ≤ (L:ℝ)*dist y x := by
    simpa only [Real.dist_eq] using hm.dist_le_mul y hy x hx
  have hd₁ := hd.trans (mul_le_of_le_one_right L.coe_nonneg (forest_unitCube_dist_le_one hx hy))
  have ha : |m y| ≤ |m y-m x|+|m x| := by simpa using abs_add_le (m y-m x) (m x)
  linarith only [ha,hd₁]

/-- ECON Result (29.17). The book's conditional response moments give a
square-integrable residual under the observation law, centered conditional
on the feature, with conditional variance equal to the book's expression.
The supplied measurable representatives need only agree on the cube. -/
theorem forest_residual_mean_variance_of_observation_law {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    (Z : Ω → (Fin d → ℝ) × ℝ) (hZ : Measurable Z)
    (m m₂ M M₂ : (Fin d → ℝ) → ℝ) (L L₂ : ℝ≥0) (x : Fin d → ℝ)
    (hx : x ∈ Icc (0 : Fin d → ℝ) 1)
    (hm : LipschitzOnWith L m (Icc (0 : Fin d → ℝ) 1))
    (hm₂ : LipschitzOnWith L₂ m₂ (Icc (0 : Fin d → ℝ) 1))
    (hM : Measurable M) (hM₂ : Measurable M₂)
    (heq : EqOn M m (Icc (0 : Fin d → ℝ) 1)) (heq₂ : EqOn M₂ m₂ (Icc (0 : Fin d → ℝ) 1))
    (hY : MemLp (fun ω => (Z ω).2) 2 μ)
    (hUniform : Measure.map (fun ω => (Z ω).1) μ = volume.restrict (Icc (0 : Fin d → ℝ) 1))
    (hMean : μ[(fun ω => (Z ω).2) | MeasurableSpace.comap (fun ω => (Z ω).1) inferInstance] =ᵐ[μ]
      fun ω => m (Z ω).1)
    (hSecond : μ[(fun ω => (Z ω).2^2) | MeasurableSpace.comap (fun ω => (Z ω).1) inferInstance] =ᵐ[μ]
      fun ω => m₂ (Z ω).1) :
    let Q := Measure.map Z μ
    let r (z : (Fin d → ℝ) × ℝ) := z.2-M z.1
    let v (y : Fin d → ℝ) := M₂ y-(M y)^2
    (∀ᵐ z ∂Q, z.1 ∈ Icc (0 : Fin d → ℝ) 1) ∧
      Measurable r ∧ MemLp r 2 Q ∧
      Q[r | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[Q] 0 ∧
      Q[(fun z => (r z)^2) | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[Q] fun z => v z.1 := by
  intro Q r v
  let E := (Fin d → ℝ) × ℝ
  let S := Icc (0 : Fin d → ℝ) 1
  let X (ω : Ω) := (Z ω).1
  let Y (ω : Ω) := (Z ω).2
  let n (ω : Ω) := m (X ω)
  let n₂ (ω : Ω) := m₂ (X ω)
  let : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).2 inferInstance
  have hZQ : MeasurePreserving Z μ Q := ⟨hZ,rfl⟩
  have hMap : Measure.map (Prod.fst : E → Fin d → ℝ) Q = volume.restrict S := by
    change Measure.map Prod.fst (Measure.map Z μ) = _
    rw [Measure.map_map measurable_fst hZ]
    exact hUniform
  have hCube : ∀ᵐ z ∂Q, z.1 ∈ S := by
    apply ae_of_ae_map measurable_fst.aemeasurable
    rw [hMap]
    exact ae_restrict_mem measurableSet_Icc
  have hCubeΩ : ∀ᵐ ω ∂μ, X ω ∈ S := hZQ.quasiMeasurePreserving.ae hCube
  have hSub : MeasurableSpace.comap X inferInstance ≤ mΩ := hZ.fst.comap_le
  have hnM : AEStronglyMeasurable[MeasurableSpace.comap X inferInstance] n μ :=
    stronglyMeasurable_condExp.aestronglyMeasurable.congr hMean
  obtain ⟨hr₀,hCenter₀,hVar₀⟩ := forest_outcome_residual_conditional_moments hSub μ Y n n₂ hY hnM hMean hSecond
  have hR : Measurable r := measurable_snd.sub (hM.comp measurable_fst)
  have hEq : (Y - n) =ᵐ[μ] r ∘ Z := by
    filter_upwards [hCubeΩ] with ω hω
    change (Z ω).2-m (X ω) = (Z ω).2-M (X ω)
    rw [heq hω]
  have hr₂ : MemLp r 2 Q :=
    (memLp_map_measure_iff hR.aestronglyMeasurable hZ.aemeasurable).mpr (hr₀.ae_eq hEq)
  have hCenterΩ : μ[r ∘ Z | MeasurableSpace.comap X inferInstance] =ᵐ[μ] 0 :=
    (condExp_congr_ae hEq.symm).trans hCenter₀
  refine ⟨hCube,hR,hr₂,
    forest_condExp_zero_of_data_law Z hZQ Prod.fst measurable_fst r (hr₂.integrable one_le_two) hCenterΩ,?_⟩
  have hVarEq : (n₂ - n^2) =ᵐ[μ] v ∘ X := by
    filter_upwards [hCubeΩ] with ω hω
    change m₂ (X ω)-(m (X ω))^2 = M₂ (X ω)-(M (X ω))^2
    rw [heq hω,heq₂ hω]
  have hSqEq : ((fun z => (r z)^2) ∘ Z) =ᵐ[μ] (Y - n)^2 :=
    hEq.symm.mono fun ω hω => by simpa only [Function.comp_apply, Pi.pow_apply] using congrArg (fun a : ℝ => a^2) hω
  have hVarΩ : μ[(fun z => (r z)^2) ∘ Z | MeasurableSpace.comap X inferInstance] =ᵐ[μ] v ∘ X :=
    (condExp_congr_ae hSqEq).trans (hVar₀.trans hVarEq)
  have hv : Measurable v := hM₂.sub (hM.pow_const _)
  have hVI : Integrable (v ∘ (Prod.fst : E → Fin d → ℝ)) Q := by
    refine Integrable.of_bound (hv.comp measurable_fst).aestronglyMeasurable
      ((|m₂ x|+(L₂:ℝ))+(|m x|+(L:ℝ))^2) ?_
    filter_upwards [hCube] with z hz
    change ‖M₂ z.1 - (M z.1)^2‖ ≤ _
    rw [Real.norm_eq_abs, heq hz, heq₂ hz]
    refine (abs_sub _ _).trans ?_
    apply add_le_add (forest_cube_feature_function_abs_le hm₂ hx hz)
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (forest_cube_feature_function_abs_le hm hx hz) _
  exact forest_condExp_eq_feature_of_data_law Z hZQ Prod.fst measurable_fst
    (fun z => (r z)^2) hr₂.integrable_sq v hv hVI hVarΩ

end Hansen_METRICS.Ch29
