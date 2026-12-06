import Hansen_METRICS.Ch29.HonestForestMarkedWeight
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

noncomputable section

open Filter MeasureTheory Set StatLean.ConcentrationInequalities
open scoped BigOperators Classical

namespace Hansen_METRICS.Ch29

/-- When a marked point is in the estimation sample, changing its response
at fixed features leaves every fitted leaf weight unchanged. -/
theorem forest_all_leafWeights_estimation_mark_independent_of_response {d s : ℕ}
    (tree : (Fin s → (Fin d → ℝ) × ℝ) → AxisTree d)
    (I : Finset (Fin s)) (x : Fin d → ℝ) (i : Fin s) (hi : i ∈ I)
    (hHonest : ∀ (v w : Fin s → (Fin d → ℝ) × ℝ),
      (∀ j, (v j).1 = (w j).1) → (∀ j ∉ I, (v j).2 = (w j).2) → tree v = tree w)
    (data : Fin s → (Fin d → ℝ) × ℝ) (y : Fin d → ℝ) (u v : ℝ) :
    let a := Function.update data i (y,u)
    let b := Function.update data i (y,v)
    (tree a).leafWeight I (fun j => (a j).1) x =
      (tree b).leafWeight I (fun j => (b j).1) x := by
  classical
  intro a b
  have hX (j : Fin s) : (a j).1 = (b j).1 := by
    by_cases hj : j = i
    · subst j
      simp [a,b]
    · simp [a,b,Function.update_of_ne hj]
  have hY (j : Fin s) (hj : j ∉ I) : (a j).2 = (b j).2 := by
    have hji : j ≠ i := fun h => hj (h ▸ hi)
    simp [a,b,Function.update_of_ne hji]
  rw [hHonest a b hX hY, funext hX]

private theorem forest_integral_feature_only_centered_residual_eq_zero {d : ℕ}
    {Q : Measure ((Fin d → ℝ) × ℝ)} [IsProbabilityMeasure Q]
    (r : (Fin d → ℝ) × ℝ → ℝ) (hr : Integrable r Q)
    (hCenter : Q[r | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[Q] 0)
    (w : (Fin d → ℝ) → ℝ) (hw : Measurable w) (hUnit : ∀ y, w y ∈ Icc (0 : ℝ) 1) :
    (∫ z, w z.1*r z ∂Q) = 0 := by
  let W (z : (Fin d → ℝ) × ℝ) := w z.1
  have hSub : MeasurableSpace.comap (Prod.fst : (Fin d → ℝ) × ℝ → Fin d → ℝ) inferInstance ≤
      (inferInstance : MeasurableSpace ((Fin d → ℝ) × ℝ)) := measurable_fst.comap_le
  let : IsFiniteMeasure (Q.trim hSub) := isFiniteMeasure_trim hSub
  have hW : StronglyMeasurable[MeasurableSpace.comap Prod.fst inferInstance] W :=
    (hw.comp (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable
  have hInt : Integrable (W*r) Q := hr.bdd_mul
    ((hW.mono hSub).aestronglyMeasurable) (Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (hUnit z.1).1]
      exact (hUnit z.1).2)
  change (∫ z, (W*r) z ∂Q) = 0
  rw [← integral_condExp hSub]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hW hInt hr,hCenter] with z hz hc
  rw [hz, Pi.mul_apply, hc, Pi.zero_apply, mul_zero]

/-- Resampling one coordinate gives zero weighted residual when the weight
is invariant to that coordinate's response at fixed features. Invariance
at any other coordinate is unnecessary. -/
theorem forest_integral_single_coordinate_weighted_residual_eq_zero {d s : ℕ}
    {Q : Measure ((Fin d → ℝ) × ℝ)} [IsProbabilityMeasure Q]
    (r : (Fin d → ℝ) × ℝ → ℝ) (hr : Integrable r Q)
    (hCenter : Q[r | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[Q] 0)
    (i : Fin s) (w : (Fin s → (Fin d → ℝ) × ℝ) → ℝ) (hw : Measurable w)
    (hUnit : ∀ data, w data ∈ Icc (0 : ℝ) 1)
    (hInv : ∀ (data : Fin s → (Fin d → ℝ) × ℝ) y u v,
      w (Function.update data i (y,u)) = w (Function.update data i (y,v))) :
    (∫ v, w v*r (v i) ∂(Measure.pi (fun _ : Fin s => Q))) = 0 := by
  classical
  let P := Measure.pi (fun _ : Fin s => Q)
  let F (v : Fin s → (Fin d → ℝ) × ℝ) := w v*r (v i)
  have hF : Integrable F P :=
    ((measurePreserving_eval (fun _ : Fin s => Q) i).integrable_comp_of_integrable hr).bdd_mul
      hw.aestronglyMeasurable (Eventually.of_forall fun v => by
        rw [Real.norm_of_nonneg (hUnit v).1]
        exact (hUnit v).2)
  change (∫ v, F v ∂P) = 0
  rw [← integral_integral_update (fun _ : Fin s => Q) i hF]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun v => ?_)
  let weight (y : Fin d → ℝ) := w (Function.update v i (y,0))
  have hMeas : Measurable weight :=
    hw.comp ((measurable_update v (a := i)).comp (measurable_id.prodMk measurable_const))
  have hW (z : (Fin d → ℝ) × ℝ) : w (Function.update v i z) = weight z.1 :=
    hInv v z.1 z.2 0
  simp only [F, Function.update_self, hW]
  exact forest_integral_feature_only_centered_residual_eq_zero r hr hCenter weight hMeas
    (fun _ => hUnit _)

/-- ECON Result (29.17). With the mark fixed at coordinate i, every other
coordinate's honest residual contribution has zero expectation. -/
theorem forest_fixed_mark_other_residual_integral_eq_zero {d s : ℕ}
    {Q : Measure ((Fin d → ℝ) × ℝ)} [IsProbabilityMeasure Q]
    (r : (Fin d → ℝ) × ℝ → ℝ) (hr : Integrable r Q)
    (hCenter : Q[r | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[Q] 0)
    (tree : (Fin s → (Fin d → ℝ) × ℝ) → AxisTree d)
    (I : Finset (Fin s)) (x : Fin d → ℝ) (i j : Fin s) (hji : j ≠ i)
    (z : (Fin d → ℝ) × ℝ)
    (hHonest : ∀ (v w : Fin s → (Fin d → ℝ) × ℝ),
      (∀ k, (v k).1 = (w k).1) → (∀ k ∉ I, (v k).2 = (w k).2) → tree v = tree w)
    (hW : Measurable (fun v => (tree v).leafWeight I (fun k => (v k).1) x j)) :
    let W (v : Fin s → (Fin d → ℝ) × ℝ) :=
      (tree (Function.update v i z)).leafWeight I (fun k => (Function.update v i z k).1) x j
    (∫ v, W v*r (Function.update v i z j) ∂(Measure.pi (fun _ : Fin s => Q))) = 0 := by
  classical
  intro W
  simp only [Function.update_of_ne hji]
  have hMeas : Measurable W := hW.comp (measurable_update_left (a := i))
  have hUnit (v : Fin s → (Fin d → ℝ) × ℝ) : W v ∈ Icc (0 : ℝ) 1 :=
    (tree (Function.update v i z)).leafWeight_mem_Icc I (fun k => (Function.update v i z k).1) x j
  apply forest_integral_single_coordinate_weighted_residual_eq_zero r hr hCenter j W hMeas hUnit
  intro v y u w
  by_cases hj : j ∈ I
  · unfold W
    rw [Function.update_comm hji, Function.update_comm hji]
    exact congrFun (forest_all_leafWeights_estimation_mark_independent_of_response tree I x j hj
      hHonest (Function.update v i z) y u w) j
  · simp only [W, AxisTree.leafWeight, Finset.mem_filter, hj, false_and, ite_false]

end Hansen_METRICS.Ch29
