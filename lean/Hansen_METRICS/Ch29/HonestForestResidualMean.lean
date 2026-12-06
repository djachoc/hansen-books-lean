import Hansen_METRICS.Ch29.HonestForestLeafWeights
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

noncomputable section

open Filter MeasureTheory Set
open scoped Classical BigOperators

namespace Hansen_METRICS.Ch29

private theorem forest_integral_feature_weighted_residual {d : ℕ}
    {Q : Measure ((Fin d → ℝ) × ℝ)} [IsProbabilityMeasure Q]
    (r : (Fin d → ℝ) × ℝ → ℝ) (hr : Integrable r Q)
    (hR : Q[r | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[Q] 0)
    (w : (Fin d → ℝ) → ℝ) (hw : Measurable w) (hUnit : ∀ x, w x ∈ Icc (0 : ℝ) 1) :
    (∫ z, w z.1*r z ∂Q) = 0 := by
  let ambient : MeasurableSpace ((Fin d → ℝ) × ℝ) := inferInstance
  let g := MeasurableSpace.comap
    (Prod.fst : (Fin d → ℝ) × ℝ → Fin d → ℝ) inferInstance
  let W (z : (Fin d → ℝ) × ℝ) := w z.1
  have hSub : g ≤ ambient := measurable_fst.comap_le
  let : IsFiniteMeasure (Q.trim hSub) := isFiniteMeasure_trim hSub
  have hW : StronglyMeasurable[g] W :=
    (hw.comp (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable
  have hInt : Integrable (W*r) Q := hr.bdd_mul
    ((hW.mono hSub).aestronglyMeasurable) (Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (hUnit z.1).1]
      exact (hUnit z.1).2)
  change (∫ z, (W*r) z ∂Q) = 0
  rw [← integral_condExp hSub]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hW hInt hr, hR] with z hz hzr
  rw [hz, Pi.mul_apply, hzr, Pi.zero_apply, mul_zero]

/-- ECON Result (29.17). An honest leaf weight annihilates the corresponding
centered response residual under independent sampling. Other observations
and the seed can be held fixed. -/
theorem forest_integral_honest_weighted_residual {d s : ℕ} {Q : Measure ((Fin d → ℝ) × ℝ)}
    [IsProbabilityMeasure Q]
    (r : (Fin d → ℝ) × ℝ → ℝ) (hr : Integrable r Q)
    (hR : Q[r | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[Q] 0)
    (tree : (Fin s → (Fin d → ℝ) × ℝ) → AxisTree d) (I : Finset (Fin s))
    (x : Fin d → ℝ) (i : Fin s)
    (hHonest : ∀ (v w : Fin s → (Fin d → ℝ) × ℝ),
      (∀ j, (v j).1 = (w j).1) → (∀ j ∉ I, (v j).2 = (w j).2) → tree v = tree w)
    (hW : Measurable (fun v => (tree v).leafWeight I (fun j => (v j).1) x i)) :
    (∫ v, (tree v).leafWeight I (fun j => (v j).1) x i * r (v i)
      ∂(Measure.pi (fun _ : Fin s => Q))) = 0 := by
  cases s with
  | zero => exact i.elim0
  | succ s =>
    let E := (Fin d → ℝ) × ℝ
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s+1) => E) i
    let R := Measure.pi (fun _ : Fin s => Q)
    let W (v : Fin (s+1) → E) := (tree v).leafWeight I (fun j => (v j).1) x i
    let F (v : Fin (s+1) → E) := W v * r (v i)
    have hMP : MeasurePreserving e (Measure.pi (fun _ : Fin (s+1) => Q)) (Q.prod R) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (s+1) => Q) i
    have hUnit (v : Fin (s+1) → E) : W v ∈ Icc (0 : ℝ) 1 :=
      (tree v).leafWeight_mem_Icc I (fun j => (v j).1) x i
    have hFInt : Integrable F (Measure.pi (fun _ : Fin (s+1) => Q)) :=
      ((measurePreserving_eval (fun _ : Fin (s+1) => Q) i).integrable_comp_of_integrable hr).bdd_mul
        hW.aestronglyMeasurable (Eventually.of_forall fun v => by
          rw [Real.norm_of_nonneg (hUnit v).1]
          exact (hUnit v).2)
    have hPInt : Integrable (F ∘ e.symm) (Q.prod R) := hMP.symm.integrable_comp_of_integrable hFInt
    change (∫ v, F v ∂(Measure.pi (fun _ : Fin (s+1) => Q))) = 0
    rw [← hMP.symm.integral_comp' F]
    change (∫ v, (F ∘ e.symm) v ∂Q.prod R) = 0
    rw [integral_prod_symm _ hPInt]
    suffices hSection : ∀ v : Fin s → E, (∫ z, (F ∘ e.symm) (z,v) ∂Q) = 0 by
      exact integral_eq_zero_of_ae (Eventually.of_forall hSection)
    intro v
    let w (q : Fin d → ℝ) := W (e.symm ((q,0),v))
    have hw : Measurable w := hW.comp
      (e.symm.measurable.comp ((measurable_id.prodMk measurable_const).prodMk measurable_const))
    have hWeight (z : E) : W (e.symm (z,v)) = w z.1 := by
      let a := e.symm (z,v)
      let b := e.symm ((z.1,0),v)
      have ha (j : Fin (s+1)) : a j = Fin.insertNth (α := fun _ => E) i z v j := rfl
      have hb (j : Fin (s+1)) : b j = Fin.insertNth (α := fun _ => E) i (z.1,0) v j := rfl
      by_cases hi : i ∈ I
      · have hElse (j : Fin (s+1)) (hj : j ≠ i) : a j = b j := by
          obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
          rw [ha, hb, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
        have hFirst (j : Fin (s+1)) : (a j).1 = (b j).1 := by
          by_cases hj : j = i
          · subst j
            rw [ha i, hb i, Fin.insertNth_apply_same, Fin.insertNth_apply_same]
          · rw [hElse j hj]
        have ht := hHonest a b hFirst (fun j hj => by
          rw [hElse j (fun he => hj (he ▸ hi))])
        have hX := funext hFirst
        change W a = W b
        unfold W
        rw [ht, hX]
      · have hz (v : Fin (s+1) → E) : W v = 0 := by
          simp only [W, AxisTree.leafWeight, Finset.mem_filter, hi, false_and, ite_false]
        exact (hz a).trans (hz b).symm
    have hEval (z : E) : (e.symm (z,v)) i = z := Fin.insertNth_apply_same (α := fun _ => E) i z v
    exact (integral_congr_ae (Eventually.of_forall fun z => by
      simp only [Function.comp_apply, F, hWeight, hEval])).trans
        (forest_integral_feature_weighted_residual r hr hR w hw
          (fun _ => hUnit _))

end Hansen_METRICS.Ch29
