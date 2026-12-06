import StatLean.ConcentrationInequalities.ForMathlib.PiUpdate
import Hansen_METRICS.Ch29.HonestForestLeafWeights
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section

open Filter MeasureTheory Set StatLean.ConcentrationInequalities
open scoped Classical

namespace Hansen_METRICS.Ch29

/-- A marked-coordinate kernel integrated over a set equals the restricted
sample expectation at that coordinate. -/
theorem forest_marked_kernel_setIntegral_eq {E : Type*} [MeasurableSpace E]
    (Q : Measure E) [IsProbabilityMeasure Q] {s : ℕ} (i : Fin s)
    (A : Set E) (hA : MeasurableSet A) (g : (Fin s → E) → ℝ)
    (hg : Integrable g (Measure.pi (fun _ : Fin s => Q))) :
    let P := Measure.pi (fun _ : Fin s => Q)
    (∫ z in A, ∫ v, g (Function.update v i z) ∂P ∂Q) =
      ∫ v, A.indicator (fun _ => (1:ℝ)) (v i)*g v ∂P := by
  classical
  intro P
  let B := {v : Fin s → E | v i ∈ A}
  let f := B.indicator g
  have hf : Integrable f P := hg.indicator ((measurable_pi_apply i) hA)
  have hSwap := (measurePreserving_updateAt (fun _ : Fin s => Q) i).comp Measure.measurePreserving_swap
  have hInt : Integrable (Function.uncurry fun z (v : Fin s → E) => f (Function.update v i z)) (Q.prod P) :=
    hSwap.integrable_comp_of_integrable hf
  calc
    _ = ∫ z, ∫ v, f (Function.update v i z) ∂P ∂Q := by
      rw [← integral_indicator hA]
      apply integral_congr_ae
      refine Eventually.of_forall fun z => ?_
      by_cases hz : z ∈ A
      · simp [f, B, hz]
      · simp [f, B, hz]
    _ = ∫ v, ∫ z, f (Function.update v i z) ∂Q ∂P := integral_integral_swap hInt
    _ = ∫ v, f v ∂P := integral_integral_update (fun _ : Fin s => Q) i hf
    _ = _ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun v => ?_
      by_cases hv : v i ∈ A <;> simp [f, B, hv]

/-- ECON Result (29.17). The mass of the marked, seed-averaged estimation
weight on a region is its integrated weight on the original sampling space. -/
theorem forest_marked_seed_weight_setIntegral_eq {Ω E Seed : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace Seed]
    {μ : Measure Ω} {Q : Measure E} {ν : Measure Seed}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure Q] [IsProbabilityMeasure ν] {s : ℕ}
    (i : Fin s) (A : Set E) (hA : MeasurableSet A)
    (data : Ω → Fin s → E)
    (hLaw : MeasurePreserving data μ (Measure.pi (fun _ : Fin s => Q)))
    (w : (Fin s → E) × Seed → ℝ)
    (hw : Integrable w ((Measure.pi (fun _ : Fin s => Q)).prod ν)) :
    let P := Measure.pi (fun _ : Fin s => Q)
    (∫ z in A, ∫ v, ∫ seed, w (Function.update v i z,seed) ∂ν ∂P ∂Q) =
      ∫ z : Ω × Seed, w (data z.1,z.2)*A.indicator (fun _ => (1:ℝ)) (data z.1 i) ∂μ.prod ν := by
  intro P
  let g (v : Fin s → E) := ∫ seed, w (v,seed) ∂ν
  let u (z : (Fin s → E) × Seed) := A.indicator (fun _ => (1:ℝ)) (z.1 i)*w z
  let T (z : Ω × Seed) := (data z.1,z.2)
  let B := {z : (Fin s → E) × Seed | z.1 i ∈ A}
  have hB : MeasurableSet B := ((measurable_pi_apply i).comp measurable_fst) hA
  have hEq : u = B.indicator w := by
    funext z
    by_cases hz : z.1 i ∈ A <;> simp [B,u,hz]
  have hu : Integrable u (P.prod ν) := hEq ▸ hw.indicator hB
  have hT : MeasurePreserving T (μ.prod ν) (P.prod ν) := hLaw.prod (MeasurePreserving.id ν)
  have hm : AEStronglyMeasurable u (Measure.map T (μ.prod ν)) := by
    rw [hT.map_eq]
    exact hu.aestronglyMeasurable
  change (∫ z in A, ∫ v, g (Function.update v i z) ∂P ∂Q) = _
  calc
    _ = ∫ v, A.indicator (fun _ => (1:ℝ)) (v i)*g v ∂P :=
      forest_marked_kernel_setIntegral_eq Q i A hA g hw.integral_prod_left
    _ = ∫ z, u z ∂P.prod ν := by
      rw [integral_prod u hu]
      apply integral_congr_ae
      refine Eventually.of_forall fun v => ?_
      simp only [g, u, integral_const_mul]
    _ = ∫ z, u (T z) ∂μ.prod ν := by
      rw [← hT.map_eq]
      exact integral_map hT.measurable.aemeasurable hm
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z => mul_comm _ _


/-- The estimation weight of a marked observation is invariant to its
response when its feature is fixed, including for marks outside the estimation set. -/
theorem forest_leafWeight_mark_independent_of_response {d s : ℕ}
    (tree : (Fin s → (Fin d → ℝ) × ℝ) → AxisTree d)
    (I : Finset (Fin s)) (x : Fin d → ℝ) (i : Fin s)
    (hHonest : ∀ (v w : Fin s → (Fin d → ℝ) × ℝ),
      (∀ j, (v j).1 = (w j).1) → (∀ j ∉ I, (v j).2 = (w j).2) → tree v = tree w)
    (data : Fin s → (Fin d → ℝ) × ℝ) (y : Fin d → ℝ) (v w : ℝ) :
    let a := Function.update data i (y,v)
    let b := Function.update data i (y,w)
    (tree a).leafWeight I (fun j => (a j).1) x i =
      (tree b).leafWeight I (fun j => (b j).1) x i := by
  classical
  intro a b
  by_cases hi : i ∈ I
  · have hX (j : Fin s) : (a j).1 = (b j).1 := by
      by_cases hj : j = i
      · subst j
        simp [a,b]
      · simp [a,b,Function.update_of_ne hj]
    have hY (j : Fin s) (hj : j ∉ I) : (a j).2 = (b j).2 := by
      have hji : j ≠ i := fun h => hj (h ▸ hi)
      simp [a,b,Function.update_of_ne hji]
    rw [hHonest a b hX hY, funext hX]
  · simp only [AxisTree.leafWeight, Finset.mem_filter, hi, false_and, ite_false]

/-- The localized mass of a marked estimation coefficient that depends on
only the feature equals the original-space integrated leaf weight. -/
theorem forest_marked_leafWeight_setIntegral_eq {Ω Seed : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Seed] {μ : Measure Ω} {ν : Measure Seed}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {d s : ℕ}
    {Q : Measure ((Fin d → ℝ) × ℝ)} [IsProbabilityMeasure Q]
    (data : Ω → Fin s → (Fin d → ℝ) × ℝ)
    (hLaw : MeasurePreserving data μ (Measure.pi (fun _ : Fin s => Q)))
    (tree : (Fin s → (Fin d → ℝ) × ℝ) → Seed → AxisTree d)
    (I : Seed → Finset (Fin s)) (x : Fin d → ℝ) (i : Fin s)
    (hHonest : ∀ seed (v w : Fin s → (Fin d → ℝ) × ℝ),
      (∀ j, (v j).1 = (w j).1) → (∀ j ∉ I seed, (v j).2 = (w j).2) →
      tree v seed = tree w seed)
    (hPred : Measurable (fun z : (Fin s → (Fin d → ℝ) × ℝ) × Seed =>
      ∑ j, (tree z.1 z.2).leafWeight (I z.2) (fun t => (z.1 t).1) x j * (z.1 j).2))
    (A : Set (Fin d → ℝ)) (hA : MeasurableSet A) :
    let P := Measure.pi (fun _ : Fin s => Q)
    let W (v : Fin s → (Fin d → ℝ) × ℝ) (seed : Seed) :=
      (tree v seed).leafWeight (I seed) (fun j => (v j).1) x i
    (∫ z in Prod.fst ⁻¹' A, ∫ v, ∫ seed, W (Function.update v i (z.1,0)) seed ∂ν ∂P ∂Q) =
      ∫ z : Ω × Seed, W (data z.1) z.2 * A.indicator (fun _ => (1:ℝ)) (data z.1 i).1 ∂μ.prod ν := by
  classical
  intro P W
  let E := (Fin d → ℝ) × ℝ
  let w (z : (Fin s → E) × Seed) := W z.1 z.2
  let B : Set E := Prod.fst ⁻¹' A
  have hB : MeasurableSet B := measurable_fst hA
  have hwM : Measurable w := forest_measurable_leafWeight tree I x i hHonest hPred
  have hw : Integrable w (P.prod ν) := by
    refine Integrable.of_bound hwM.aestronglyMeasurable 1 (Eventually.of_forall fun z => ?_)
    have hz := (tree z.1 z.2).leafWeight_mem_Icc (I z.2) (fun j => (z.1 j).1) x i
    rw [Real.norm_of_nonneg hz.1]
    exact hz.2
  calc
    _ = ∫ z in B, ∫ v, ∫ seed, w (Function.update v i z,seed) ∂ν ∂P ∂Q := by
      apply integral_congr_ae
      refine Eventually.of_forall fun z => ?_
      apply integral_congr_ae
      refine Eventually.of_forall fun v => ?_
      apply integral_congr_ae
      refine Eventually.of_forall fun seed => ?_
      exact forest_leafWeight_mark_independent_of_response (fun a => tree a seed) (I seed)
        x i (hHonest seed) v z.1 0 z.2
    _ = ∫ z : Ω × Seed, w (data z.1,z.2)*B.indicator (fun _ => (1:ℝ)) (data z.1 i) ∂μ.prod ν :=
      forest_marked_seed_weight_setIntegral_eq i B hB data hLaw w hw
    _ = _ := rfl

end Hansen_METRICS.Ch29
