import Hansen_METRICS.Ch29.HonestForestMarkedWeight
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

noncomputable section

open Filter MeasureTheory Set Real StatLean.ConcentrationInequalities
open scoped Classical BigOperators

namespace Hansen_METRICS.Ch29

/-- Terminal-node weights have mass one in a nonempty leaf and zero in an
empty leaf, even for an irregular tree. -/
theorem AxisTree.sum_leafWeight_le_one {d s : ℕ} (tree : AxisTree d)
    (I : Finset (Fin s)) (X : Fin s → Fin d → ℝ) (x : Fin d → ℝ) :
    (∑ i, tree.leafWeight I X x i) ≤ 1 := by
  let J := I.filter fun i => tree.predictPath (X i) = tree.predictPath x
  have hSum : (∑ i, tree.leafWeight I X x i) = (J.card:ℝ)⁻¹*(J.card:ℝ) := by
    simpa only [mul_one, Finset.sum_const, nsmul_eq_mul] using
      tree.sum_leafWeight_mul I X x (fun _ => 1)
  rw [hSum]
  by_cases h : (J.card:ℝ) = 0
  · simp [h]
  · rw [inv_mul_cancel₀ h]

/-- Jensen's inequality for the actual terminal-node prediction, including
the empty-leaf convention. -/
theorem AxisTree.abs_weighted_prediction_rpow_le {d s : ℕ} (tree : AxisTree d)
    (I : Finset (Fin s)) (X : Fin s → Fin d → ℝ) (x : Fin d → ℝ) (Y : Fin s → ℝ)
    {p : ℝ} (hp : 1 ≤ p) :
    |(∑ i, tree.leafWeight I X x i*Y i)|^p ≤ ∑ i, tree.leafWeight I X x i*|Y i|^p := by
  let J := I.filter fun i => tree.predictPath (X i) = tree.predictPath x
  let w := tree.leafWeight I X x
  have hW (i : Fin s) : 0 ≤ w i := (tree.leafWeight_mem_Icc I X x i).1
  have hp₀ : 0 ≤ p := zero_le_one.trans hp
  have hQ := tree.sum_leafWeight_mul I X x Y
  change (∑ i, w i*Y i) = (J.card:ℝ)⁻¹*(∑ i ∈ J, Y i) at hQ
  by_cases hJ : (J.card:ℝ) = 0
  · change |(∑ i, w i*Y i)|^p ≤ _
    rw [hQ, hJ, inv_zero, zero_mul, abs_zero, zero_rpow (zero_lt_one.trans_le hp).ne']
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hW i) (rpow_nonneg (abs_nonneg _) _)
  · have hSum : (∑ i, w i) = 1 := by
      have h := tree.sum_leafWeight_mul I X x (fun _ => 1)
      change (∑ i, w i*(1:ℝ)) = (J.card:ℝ)⁻¹*(∑ _i ∈ J, (1:ℝ)) at h
      simpa only [mul_one, Finset.sum_const, nsmul_eq_mul, inv_mul_cancel₀ hJ] using h
    have hTriangle : |(∑ i, w i*Y i)| ≤ ∑ i, w i*|Y i| := by
      exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
        (Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_of_nonneg (hW i)])
    calc
      _ ≤ (∑ i, w i*|Y i|)^p := rpow_le_rpow (abs_nonneg _) hTriangle hp₀
      _ ≤ _ := by
        simpa only [smul_eq_mul] using
          (convexOn_rpow hp).map_sum_le (t := Finset.univ) (w := w) (p := fun i => |Y i|)
            (fun i _ => hW i) hSum (fun i _ => abs_nonneg (Y i))

private theorem forest_integral_marked_weight_moment_le {d s : ℕ}
    {Q : Measure ((Fin d → ℝ) × ℝ)} [IsProbabilityMeasure Q]
    (r : (Fin d → ℝ) × ℝ → ℝ) (hr : Integrable r Q) (C : ℝ)
    (hBound : ∀ w : (Fin d → ℝ) → ℝ, Measurable w → (∀ y, w y ∈ Icc (0 : ℝ) 1) →
      (∫ z, w z.1*r z ∂Q) ≤ C*(∫ z, w z.1 ∂Q))
    (tree : (Fin s → (Fin d → ℝ) × ℝ) → AxisTree d) (I : Finset (Fin s))
    (x : Fin d → ℝ) (i : Fin s)
    (hHonest : ∀ (v w : Fin s → (Fin d → ℝ) × ℝ),
      (∀ j, (v j).1 = (w j).1) → (∀ j ∉ I, (v j).2 = (w j).2) → tree v = tree w)
    (hW : Measurable (fun v => (tree v).leafWeight I (fun j => (v j).1) x i)) :
    let P := Measure.pi (fun _ : Fin s => Q)
    let W (v : Fin s → (Fin d → ℝ) × ℝ) := (tree v).leafWeight I (fun j => (v j).1) x i
    (∫ v, W v*r (v i) ∂P) ≤ C*(∫ v, W v ∂P) := by
  classical
  intro P W
  let E := (Fin d → ℝ) × ℝ
  let Ψ (z : (Fin d → ℝ) × (Fin s → E)) : Fin s → E :=
    Function.update z.2 i (z.1,0)
  let γ (y : Fin d → ℝ) := ∫ v, W (Ψ (y,v)) ∂P
  have hΨ : Measurable Ψ := by
    apply measurable_pi_iff.mpr
    intro j
    by_cases hj : j = i
    · subst j
      simpa only [Ψ, Function.update_self] using
        (measurable_fst.prodMk measurable_const :
          Measurable (fun z : (Fin d → ℝ) × (Fin s → E) => (z.1, (0:ℝ))))
    · have hCoord : Measurable (fun z : (Fin d → ℝ) × (Fin s → E) => z.2 j) :=
        (measurable_pi_apply j).comp measurable_snd
      simpa only [Ψ, Function.update_of_ne hj] using hCoord
  have hγ : Measurable γ := ((hW.comp hΨ).stronglyMeasurable.integral_prod_right').measurable
  have hWunit (v : Fin s → E) : W v ∈ Icc (0 : ℝ) 1 :=
    (tree v).leafWeight_mem_Icc I (fun j => (v j).1) x i
  have hγUnit (y : Fin d → ℝ) : γ y ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact integral_nonneg fun v => (hWunit (Ψ (y,v))).1
    · have hWI : Integrable (fun v => W (Ψ (y,v))) P := by
        refine Integrable.of_bound (((hW.comp hΨ).comp
          (measurable_const.prodMk measurable_id)).aestronglyMeasurable) 1 ?_
        exact Eventually.of_forall fun v => by
          rw [Real.norm_of_nonneg (hWunit (Ψ (y,v))).1]
          exact (hWunit (Ψ (y,v))).2
      exact (integral_mono hWI (integrable_const (1:ℝ)) fun v => (hWunit (Ψ (y,v))).2).trans_eq
        (by simp)
  have hMark (v : Fin s → E) (z : E) : W (Function.update v i z) = W (Ψ (z.1,v)) :=
    forest_leafWeight_mark_independent_of_response tree I x i hHonest v z.1 z.2 0
  have hIntegrate (t : E → ℝ) (ht : Integrable t Q) :
      (∫ v, W v*t (v i) ∂P) = ∫ z, γ z.1*t z ∂Q := by
    let F (v : Fin s → E) := W v*t (v i)
    have hF : Integrable F P :=
      ((measurePreserving_eval (fun _ : Fin s => Q) i).integrable_comp_of_integrable ht).bdd_mul
        hW.aestronglyMeasurable (Eventually.of_forall fun v => by
          rw [Real.norm_of_nonneg (hWunit v).1]
          exact (hWunit v).2)
    have hSwap := (measurePreserving_updateAt (fun _ : Fin s => Q) i).comp Measure.measurePreserving_swap
    have hFI : Integrable (Function.uncurry fun (z : E) v => F (Function.update v i z)) (Q.prod P) :=
      hSwap.integrable_comp_of_integrable hF
    calc
      _ = ∫ v, ∫ z, F (Function.update v i z) ∂Q ∂P :=
        (integral_integral_update (fun _ : Fin s => Q) i hF).symm
      _ = ∫ z, ∫ v, F (Function.update v i z) ∂P ∂Q := (integral_integral_swap hFI).symm
      _ = _ := by
        apply integral_congr_ae
        refine Eventually.of_forall fun z => ?_
        simp only [F, Function.update_self, hMark, integral_mul_const, γ]
  have hOne : (∫ v, W v ∂P) = ∫ z, γ z.1 ∂Q := by
    simpa only [mul_one] using hIntegrate (fun _ => 1) (integrable_const _)
  rw [hIntegrate r hr, hOne]
  exact hBound γ hγ hγUnit

/-- ECON Result (29.17). An honest leaf's integrated response moment obeys
the same bound as the conditional response moment. The finite sample may
have arbitrary size and its estimation subset may depend on the seed. -/
theorem forest_honest_tree_joint_response_moment {Seed : Type*} [MeasurableSpace Seed]
    {ν : Measure Seed} [IsProbabilityMeasure ν] {d s : ℕ}
    {Q : Measure ((Fin d → ℝ) × ℝ)} [IsProbabilityMeasure Q] {p C : ℝ}
    (hp : 1 ≤ p) (hC : 0 ≤ C)
    (hRI : Integrable (fun z => |z.2|^p) Q)
    (hBound : ∀ w : (Fin d → ℝ) → ℝ, Measurable w → (∀ y, w y ∈ Icc (0 : ℝ) 1) →
      (∫ z, w z.1*|z.2|^p ∂Q) ≤ C*(∫ z, w z.1 ∂Q))
    (tree : (Fin s → (Fin d → ℝ) × ℝ) → Seed → AxisTree d)
    (I : Seed → Finset (Fin s)) (x : Fin d → ℝ)
    (hHonest : ∀ seed (v w : Fin s → (Fin d → ℝ) × ℝ),
      (∀ j, (v j).1 = (w j).1) → (∀ j ∉ I seed, (v j).2 = (w j).2) →
      tree v seed = tree w seed)
    (hPred : Measurable (fun z : (Fin s → (Fin d → ℝ) × ℝ) × Seed =>
      ∑ j, (tree z.1 z.2).leafWeight (I z.2) (fun t => (z.1 t).1) x j * (z.1 j).2)) :
    let ρ := (Measure.pi (fun _ : Fin s => Q)).prod ν
    let T (z : (Fin s → (Fin d → ℝ) × ℝ) × Seed) :=
      ∑ i, (tree z.1 z.2).leafWeight (I z.2) (fun j => (z.1 j).1) x i*(z.1 i).2
    Integrable (fun z => |T z|^p) ρ ∧ (∫ z, |T z|^p ∂ρ) ≤ C := by
  classical
  intro ρ T
  let E := (Fin d → ℝ) × ℝ
  let P := Measure.pi (fun _ : Fin s => Q)
  let V := (Fin s → E) × Seed
  let W (i : Fin s) (z : V) := (tree z.1 z.2).leafWeight (I z.2) (fun j => (z.1 j).1) x i
  let R (z : E) := |z.2|^p
  let U (i : Fin s) (z : V) := W i z*R (z.1 i)
  let D (z : V) := ∑ i, U i z
  have hW (i : Fin s) : Measurable (W i) := forest_measurable_leafWeight tree I x i hHonest hPred
  have hUnit (i : Fin s) (z : V) : W i z ∈ Icc (0 : ℝ) 1 :=
    (tree z.1 z.2).leafWeight_mem_Icc (I z.2) (fun j => (z.1 j).1) x i
  have hWB (i : Fin s) : ∀ᵐ z ∂ρ, ‖W i z‖ ≤ 1 := Eventually.of_forall fun z => by
    rw [Real.norm_of_nonneg (hUnit i z).1]
    exact (hUnit i z).2
  have hWInt (i : Fin s) : Integrable (W i) ρ :=
    Integrable.of_bound (hW i).aestronglyMeasurable 1 (hWB i)
  have hEval (i : Fin s) : MeasurePreserving (fun z : V => z.1 i) ρ Q :=
    (measurePreserving_eval (fun _ : Fin s => Q) i).comp measurePreserving_fst
  have hUInt (i : Fin s) : Integrable (U i) ρ :=
    ((hEval i).integrable_comp_of_integrable hRI).bdd_mul (hW i).aestronglyMeasurable (hWB i)
  have hUI (i : Fin s) : (∫ z, U i z ∂ρ) ≤ C*(∫ z, W i z ∂ρ) := by
    rw [integral_prod_symm _ (hUInt i), integral_prod_symm _ (hWInt i), ← integral_const_mul]
    apply integral_mono (hUInt i).swap.integral_prod_left ((hWInt i).swap.integral_prod_left.const_mul C)
    intro seed
    exact forest_integral_marked_weight_moment_le R hRI C hBound (fun v => tree v seed)
      (I seed) x i (hHonest seed) ((hW i).comp (measurable_id.prodMk measurable_const))
  have hDInt : Integrable D ρ := integrable_finsetSum _ fun i _ => hUInt i
  have hPoint (z : V) : |T z|^p ≤ D z :=
    (tree z.1 z.2).abs_weighted_prediction_rpow_le (I z.2) (fun j => (z.1 j).1) x (fun j => (z.1 j).2) hp
  have hPow : Measurable (fun t : ℝ => |t|^p) :=
    ((continuous_rpow_const (zero_le_one.trans hp)).comp continuous_abs).measurable
  have hTInt : Integrable (fun z => |T z|^p) ρ :=
    hDInt.mono_nonneg (hPow.comp hPred).aestronglyMeasurable
      (Eventually.of_forall fun _ => rpow_nonneg (abs_nonneg _) _) (Eventually.of_forall hPoint)
  have hWSumInt : Integrable (fun z => ∑ i, W i z) ρ :=
    integrable_finsetSum _ fun i _ => hWInt i
  have hWSum : (∫ z, ∑ i, W i z ∂ρ) ≤ 1 := by
    exact (integral_mono hWSumInt (integrable_const (1:ℝ)) fun z =>
      (tree z.1 z.2).sum_leafWeight_le_one (I z.2) (fun j => (z.1 j).1) x).trans_eq (by simp)
  refine ⟨hTInt, (integral_mono hTInt hDInt hPoint).trans ?_⟩
  calc
    _ = ∑ i, ∫ z, U i z ∂ρ := integral_finsetSum _ fun i _ => hUInt i
    _ ≤ ∑ i, C*(∫ z, W i z ∂ρ) := Finset.sum_le_sum fun i _ => hUI i
    _ = C*(∫ z, ∑ i, W i z ∂ρ) := by
      rw [integral_finsetSum _ (fun i _ => hWInt i), Finset.mul_sum]
    _ ≤ C := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hWSum hC

end Hansen_METRICS.Ch29
