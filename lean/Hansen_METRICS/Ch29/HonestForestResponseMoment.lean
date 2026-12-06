import Hansen_METRICS.Ch29.HonestForestExpectedDiameter
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

noncomputable section

open Filter MeasureTheory Set Real
open scoped Classical NNReal

namespace Hansen_METRICS.Ch29

/-- Conditional moment domination remains valid against any bounded
nonnegative feature weight under the observation law. -/
theorem forest_weighted_feature_integral_le_of_conditional_bound {Ω E X : Type*}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace X]
    {μ : Measure Ω} {Q : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure Q]
    (Z : Ω → E) (hZ : MeasurePreserving Z μ Q)
    (feature : E → X) (hFeature : Measurable feature)
    (r : E → ℝ) (hr : Integrable r Q) (M : ℝ)
    (hMoment : ∀ᵐ ω ∂μ, μ[r ∘ Z | MeasurableSpace.comap (feature ∘ Z) inferInstance] ω ≤ M)
    (w : X → ℝ) (hw : Measurable w) (hUnit : ∀ x, w x ∈ Icc (0 : ℝ) 1) :
    (∫ z, w (feature z)*r z ∂Q) ≤ M*(∫ z, w (feature z) ∂Q) := by
  let W (z : E) := w (feature z)
  let V := W ∘ Z
  have hm : Measurable W := hw.comp hFeature
  have hWInt : Integrable W Q := by
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun z => ?_)
    change ‖w (feature z)‖ ≤ 1
    rw [Real.norm_of_nonneg (hUnit (feature z)).1]
    exact (hUnit (feature z)).2
  have hProd : Integrable (W*r) Q :=
    hr.bdd_mul hm.aestronglyMeasurable (Eventually.of_forall fun z => by
      change ‖w (feature z)‖ ≤ 1
      rw [Real.norm_of_nonneg (hUnit (feature z)).1]
      exact (hUnit (feature z)).2)
  have hSub : MeasurableSpace.comap (feature ∘ Z) inferInstance ≤ mΩ :=
    (hFeature.comp hZ.measurable).comap_le
  let : IsFiniteMeasure (μ.trim hSub) := isFiniteMeasure_trim hSub
  have hVS : StronglyMeasurable[MeasurableSpace.comap (feature ∘ Z) inferInstance] V := by
    exact (hw.comp (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable
  have hVInt : Integrable V μ := hZ.integrable_comp_of_integrable hWInt
  have hrZ : Integrable (r ∘ Z) μ := hZ.integrable_comp_of_integrable hr
  have hVprod : Integrable (V*(r ∘ Z)) μ := hZ.integrable_comp_of_integrable hProd
  have hMap (f : E → ℝ) (hf : Integrable f Q) : (∫ z, f z ∂Q) = ∫ ω, f (Z ω) ∂μ := by
    rw [← hZ.map_eq]
    apply integral_map hZ.measurable.aemeasurable
    rw [hZ.map_eq]
    exact hf.aestronglyMeasurable
  have hC : ∀ᵐ ω ∂μ,
      μ[V*(r ∘ Z) | MeasurableSpace.comap (feature ∘ Z) inferInstance] ω ≤ M*V ω := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hVS hVprod hrZ, hMoment] with ω hEq hBound
    rw [hEq, Pi.mul_apply, mul_comm M]
    exact mul_le_mul_of_nonneg_left hBound (hUnit (feature (Z ω))).1
  calc
    _ = ∫ ω, (V*(r ∘ Z)) ω ∂μ := hMap (W*r) hProd
    _ = ∫ ω, μ[V*(r ∘ Z) | MeasurableSpace.comap (feature ∘ Z) inferInstance] ω ∂μ :=
      (integral_condExp hSub).symm
    _ ≤ ∫ ω, M*V ω ∂μ := integral_mono_ae integrable_condExp (hVInt.const_mul M) hC
    _ = _ := by rw [integral_const_mul, hMap W hWInt]; rfl

private theorem forest_abs_rpow_add_le {p : ℝ} (hp : 0 ≤ p) (u v : ℝ) :
    |u+v|^p ≤ (2:ℝ)^p*(|u|^p+|v|^p) := by
  have h1 : |u+v| ≤ 2*max |u| |v| :=
    (abs_add_le _ _).trans (by linarith only [le_max_left |u| |v|, le_max_right |u| |v|])
  have hmax : 0 ≤ max |u| |v| := (abs_nonneg u).trans (le_max_left _ _)
  refine (rpow_le_rpow (abs_nonneg _) h1 hp).trans ?_
  rw [mul_rpow (by norm_num) hmax]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total |u| |v| with h | h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (rpow_nonneg (abs_nonneg u) _)
  · rw [max_eq_left h]
    exact le_add_of_nonneg_right (rpow_nonneg (abs_nonneg v) _)

/-- ECON Result (29.17). The conditional bound on the residual moment and
Lipschitz regression on the cube give a finite response moment, uniformly
against bounded nonnegative weights that depend only on the feature. -/
theorem forest_response_moment_law {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (Z : Ω → (Fin d → ℝ) × ℝ) (hZ : Measurable Z)
    (m : (Fin d → ℝ) → ℝ) (L : ℝ≥0) (x : Fin d → ℝ)
    (hx : x ∈ Icc (0 : Fin d → ℝ) 1)
    (hm : LipschitzOnWith L m (Icc (0 : Fin d → ℝ) 1))
    (hUniform : Measure.map (fun ω => (Z ω).1) μ = volume.restrict (Icc (0 : Fin d → ℝ) 1))
    (M : ℝ)
    (hMoment : let r := fun ω => |(Z ω).2 - m (Z ω).1|^p
      Integrable r μ ∧ ∀ᵐ ω ∂μ,
        μ[r | MeasurableSpace.comap (fun ω' => (Z ω').1) inferInstance] ω ≤ M) :
    let Q := μ.map Z
    let C := (2:ℝ)^p*(M+(|m x|+(L:ℝ))^p)
    (∀ᵐ z ∂Q, z.1 ∈ Icc (0 : Fin d → ℝ) 1) ∧
      Integrable (fun z => |z.2|^p) Q ∧
      ∀ w : (Fin d → ℝ) → ℝ, Measurable w → (∀ x, w x ∈ Icc (0 : ℝ) 1) →
        (∫ z, w z.1*|z.2|^p ∂Q) ≤ C*(∫ z, w z.1 ∂Q) := by
  intro Q C
  let S := Icc (0 : Fin d → ℝ) 1
  let E := (Fin d → ℝ) × ℝ
  let r (z : E) := |z.2-m z.1|^p
  let R (z : E) := |z.2|^p
  let K := |m x|+(L:ℝ)
  let c := (2:ℝ)^p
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
  let m' := S.piecewise m (fun _ => 0)
  have hm' : Measurable m' :=
    hm.continuousOn.measurable_piecewise continuous_const.continuousOn measurableSet_Icc
  have hPow : Measurable (fun t : ℝ => |t|^p) :=
    ((continuous_rpow_const hp).comp continuous_abs).measurable
  have hrM : AEStronglyMeasurable r Q := by
    refine (hPow.comp (measurable_snd.sub (hm'.comp measurable_fst))).aestronglyMeasurable.congr ?_
    filter_upwards [hCube] with z hz
    change |z.2-m' z.1|^p = |z.2-m z.1|^p
    rw [show m' z.1 = m z.1 from piecewise_eq_of_mem S m _ hz]
  have hr : Integrable r Q :=
    (integrable_map_measure hrM hZ.aemeasurable).mpr hMoment.1
  have hRPoint : ∀ᵐ z ∂Q, R z ≤ c*(r z+K^p) := by
    filter_upwards [hCube] with z hz
    have hDist : dist z.1 x ≤ 1 := forest_unitCube_dist_le_one hx hz
    have hDiff : |m z.1-m x| ≤ (L:ℝ) :=
      (by simpa only [Real.dist_eq] using hm.dist_le_mul z.1 hz x hx : _ ≤ (L:ℝ)*dist z.1 x).trans
        (mul_le_of_le_one_right L.coe_nonneg hDist)
    have hK : |m z.1| ≤ K := by
      calc
        _ ≤ |m z.1-m x|+|m x| := by simpa using abs_add_le (m z.1-m x) (m x)
        _ ≤ _ := by linarith only [hDiff]
    calc
      R z = |(z.2-m z.1)+m z.1|^p := by rw [sub_add_cancel]
      _ ≤ c*(r z+|m z.1|^p) := forest_abs_rpow_add_le hp _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (add_le_add_right (rpow_le_rpow (abs_nonneg _) hK hp) _) (by positivity)
  have hRI : Integrable R Q := by
    apply ((hr.add (integrable_const (K^p))).const_mul c).mono'
      ((hPow.comp measurable_snd).aestronglyMeasurable)
    filter_upwards [hRPoint] with z hz
    change ‖R z‖ ≤ c*(r z+K^p)
    rw [Real.norm_of_nonneg (rpow_nonneg (abs_nonneg _) _)]
    exact hz
  refine ⟨hCube,hRI,?_⟩
  intro w hw hUnit
  let W (z : E) := w z.1
  have hwf : Measurable W := hw.comp measurable_fst
  have hBound : ∀ᵐ z ∂Q, ‖W z‖ ≤ 1 := Eventually.of_forall fun z => by
    change ‖w z.1‖ ≤ 1
    rw [Real.norm_of_nonneg (hUnit z.1).1]
    exact (hUnit z.1).2
  have hWR : Integrable (W*R) Q := hRI.bdd_mul hwf.aestronglyMeasurable hBound
  have hWr : Integrable (fun z => W z*r z) Q := hr.bdd_mul hwf.aestronglyMeasurable hBound
  have hW : Integrable W Q := Integrable.of_bound hwf.aestronglyMeasurable 1 hBound
  have hControl := forest_weighted_feature_integral_le_of_conditional_bound Z hZQ
    (Prod.fst : E → Fin d → ℝ) measurable_fst r hr M hMoment.2 w hw hUnit
  change (∫ z, W z*R z ∂Q) ≤ C*(∫ z, W z ∂Q)
  have hWRhs : Integrable (fun z => c*(W z*r z+K^p*W z)) Q :=
    (hWr.add (hW.const_mul (K^p))).const_mul c
  calc
    _ ≤ ∫ z, c*(W z*r z+K^p*W z) ∂Q := by
      apply integral_mono_ae hWR hWRhs
      filter_upwards [hRPoint] with z hz
      change W z*R z ≤ c*(W z*r z+K^p*W z)
      calc
        _ ≤ W z*(c*(r z+K^p)) := mul_le_mul_of_nonneg_left hz (hUnit z.1).1
        _ = _ := by ring
    _ = c*((∫ z, W z*r z ∂Q)+K^p*(∫ z, W z ∂Q)) := by
      rw [integral_const_mul, integral_add hWr (hW.const_mul (K^p)), integral_const_mul]
    _ ≤ c*(M*(∫ z, W z ∂Q)+K^p*(∫ z, W z ∂Q)) :=
      mul_le_mul_of_nonneg_left (add_le_add_left hControl _) (by positivity)
    _ = _ := by unfold C c K; ring

end Hansen_METRICS.Ch29
