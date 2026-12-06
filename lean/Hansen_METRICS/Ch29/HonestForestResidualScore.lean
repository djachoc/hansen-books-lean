import Hansen_METRICS.Ch29.HonestForestCoordinateResidual
import Hansen_METRICS.Ch29.HonestForestResidualMean
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

noncomputable section

open Filter MeasureTheory Set
open scoped Classical BigOperators

namespace Hansen_METRICS.Ch29

/-- The seed-averaged weight of a marked observation with its feature fixed.
Honesty makes its response value immaterial to this coefficient. -/
def forestMarkedLeafWeight {d s : ℕ} {Seed : Type*} [MeasurableSpace Seed]
    (Q : Measure ((Fin d → ℝ) × ℝ)) (ν : Measure Seed)
    (tree : (Fin s → (Fin d → ℝ) × ℝ) → Seed → AxisTree d)
    (I : Seed → Finset (Fin s)) (x : Fin d → ℝ) (i : Fin s) (y : Fin d → ℝ) : ℝ :=
  ∫ v, ∫ seed,
    let a := Function.update v i (y,0)
    (tree a seed).leafWeight (I seed) (fun j => (a j).1) x i
    ∂ν ∂Measure.pi (fun _ : Fin s => Q)

/-- ECON Result (29.17). The exact centered first score of the seed-averaged
honest residual prediction is its marked estimation weight times its marked
residual. With the mark fixed, every other residual integrates to zero. -/
theorem forest_seed_marked_residual_score {d s : ℕ} {Seed : Type*} [MeasurableSpace Seed]
    {Q : Measure ((Fin d → ℝ) × ℝ)} [IsProbabilityMeasure Q]
    {ν : Measure Seed} [IsProbabilityMeasure ν]
    (r : (Fin d → ℝ) × ℝ → ℝ) (hr : Integrable r Q)
    (hCenter : Q[r | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[Q] 0)
    (tree : (Fin s → (Fin d → ℝ) × ℝ) → Seed → AxisTree d)
    (I : Seed → Finset (Fin s)) (x : Fin d → ℝ) (i : Fin s)
    (hHonest : ∀ seed (v w : Fin s → (Fin d → ℝ) × ℝ),
      (∀ j, (v j).1 = (w j).1) → (∀ j ∉ I seed, (v j).2 = (w j).2) →
      tree v seed = tree w seed)
    (hPred : Measurable (fun z : (Fin s → (Fin d → ℝ) × ℝ) × Seed =>
      ∑ j, (tree z.1 z.2).leafWeight (I z.2) (fun t => (z.1 t).1) x j * (z.1 j).2)) :
    let P := Measure.pi (fun _ : Fin s => Q)
    let τ (v : Fin s → (Fin d → ℝ) × ℝ) := ∫ seed,
      ∑ j, (tree v seed).leafWeight (I seed) (fun t => (v t).1) x j*r (v j) ∂ν
    let B := forestMarkedLeafWeight Q ν tree I x i
    Measurable B ∧ (∀ y, B y ∈ Icc (0 : ℝ) 1) ∧ Integrable τ P ∧
      (∫ v, τ v ∂P) = 0 ∧
      ∀ z, (∫ v, τ (Function.update v i z) ∂P) - (∫ v, τ v ∂P) = B z.1*r z := by
  classical
  intro P τ B
  let E := (Fin d → ℝ) × ℝ
  let V := (Fin s → E) × Seed
  let W (j : Fin s) (a : V) := (tree a.1 a.2).leafWeight (I a.2) (fun t => (a.1 t).1) x j
  let F (j : Fin s) (a : V) := W j a*r (a.1 j)
  let G (a : V) := ∑ j, F j a
  let U (z : E) (a : V) : V := (Function.update a.1 i z,a.2)
  have hW (j : Fin s) : Measurable (W j) :=
    forest_measurable_leafWeight tree I x j hHonest hPred
  have hU (z : E) : Measurable (U z) :=
    ((measurable_update_left (a := i)).comp measurable_fst).prodMk measurable_snd
  have hUnit (j : Fin s) (a : V) : W j a ∈ Icc (0 : ℝ) 1 :=
    (tree a.1 a.2).leafWeight_mem_Icc (I a.2) (fun t => (a.1 t).1) x j
  have hEval (j : Fin s) : MeasurePreserving (fun a : V => a.1 j) (P.prod ν) Q :=
    (measurePreserving_eval (fun _ : Fin s => Q) j).comp measurePreserving_fst
  have hR (j : Fin s) : Integrable (fun a : V => r (a.1 j)) (P.prod ν) :=
    (hEval j).integrable_comp_of_integrable hr
  have hFInt (j : Fin s) : Integrable (F j) (P.prod ν) :=
    (hR j).bdd_mul (hW j).aestronglyMeasurable (Eventually.of_forall fun a => by
      rw [Real.norm_of_nonneg (hUnit j a).1]
      exact (hUnit j a).2)
  have hGInt : Integrable G (P.prod ν) := integrable_finsetSum _ fun j _ => hFInt j
  have hτ : Integrable τ P := hGInt.integral_prod_left
  have hZero (j : Fin s) : (∫ a, F j a ∂P.prod ν) = 0 := by
    rw [integral_prod_symm _ (hFInt j)]
    exact integral_eq_zero_of_ae (Eventually.of_forall fun seed =>
      forest_integral_honest_weighted_residual r hr hCenter (fun v => tree v seed) (I seed)
        x j (hHonest seed) ((hW j).comp (measurable_id.prodMk measurable_const)))
  have hMean : (∫ v, τ v ∂P) = 0 := by
    change (∫ v, ∫ seed, G (v,seed) ∂ν ∂P) = 0
    rw [← integral_prod G hGInt]
    unfold G
    rw [integral_finsetSum _ (fun j _ => hFInt j)]
    exact Finset.sum_eq_zero fun j _ => hZero j
  have hWMarkInt (z : E) : Integrable (W i ∘ U z) (P.prod ν) := by
    refine Integrable.of_bound ((hW i).comp (hU z)).aestronglyMeasurable 1 ?_
    exact Eventually.of_forall fun a => by
      change ‖W i (U z a)‖ ≤ 1
      rw [Real.norm_of_nonneg (hUnit i (U z a)).1]
      exact (hUnit i (U z a)).2
  have hBR (y : Fin d → ℝ) : B y = ∫ a, W i (U (y,0) a) ∂P.prod ν :=
    (integral_prod _ (hWMarkInt (y,0))).symm
  have hBM : Measurable B := by
    let g (v : Fin s → E) := ∫ seed, W i (v,seed) ∂ν
    have hg : Measurable g := (hW i).stronglyMeasurable.integral_prod_right'.measurable
    have hu : Measurable (fun a : (Fin d → ℝ) × (Fin s → E) => Function.update a.2 i (a.1,0)) :=
      (measurable_update' (a := i)).comp
        (measurable_snd.prodMk (measurable_fst.prodMk measurable_const))
    exact ((hg.comp hu).stronglyMeasurable.integral_prod_right').measurable
  have hBUnit (y : Fin d → ℝ) : B y ∈ Icc (0 : ℝ) 1 := by
    rw [hBR]
    exact ⟨integral_nonneg fun a => (hUnit i (U (y,0) a)).1,
      (integral_mono (hWMarkInt (y,0)) (integrable_const (1 : ℝ)) fun a =>
        (hUnit i (U (y,0) a)).2).trans_eq (by simp)⟩
  refine ⟨hBM,hBUnit,hτ,hMean,?_⟩
  intro z
  have hRInt (j : Fin s) : Integrable (fun a : V => r ((U z a).1 j)) (P.prod ν) := by
    by_cases hji : j = i
    · subst j
      simpa only [U, Function.update_self] using
        (integrable_const (r z) : Integrable (fun _ : V => r z) (P.prod ν))
    · simpa only [U, Function.update_of_ne hji] using hR j
  have hMarkedInt (j : Fin s) : Integrable (F j ∘ U z) (P.prod ν) :=
    (hRInt j).bdd_mul ((hW j).comp (hU z)).aestronglyMeasurable (Eventually.of_forall fun a => by
      change ‖W j (U z a)‖ ≤ 1
      rw [Real.norm_of_nonneg (hUnit j (U z a)).1]
      exact (hUnit j (U z a)).2)
  have hMarkedSumInt : Integrable (G ∘ U z) (P.prod ν) :=
    integrable_finsetSum _ fun j _ => hMarkedInt j
  have hOther (j : Fin s) (hji : j ≠ i) : (∫ a, (F j ∘ U z) a ∂P.prod ν) = 0 := by
    rw [integral_prod_symm _ (hMarkedInt j)]
    exact integral_eq_zero_of_ae (Eventually.of_forall fun seed =>
      forest_fixed_mark_other_residual_integral_eq_zero r hr hCenter (fun v => tree v seed)
        (I seed) x i j hji z (hHonest seed) ((hW j).comp (measurable_id.prodMk measurable_const)))
  have hSelf (a : V) : (F i ∘ U z) a = W i (U (z.1,0) a)*r z := by
    change W i (U z a)*r (Function.update a.1 i z i) = _
    rw [Function.update_self]
    congr 1
    exact forest_leafWeight_mark_independent_of_response (fun v => tree v a.2) (I a.2)
      x i (hHonest a.2) a.1 z.1 z.2 0
  calc
    _ = ∫ v, τ (Function.update v i z) ∂P := by rw [hMean, sub_zero]
    _ = ∫ a, (G ∘ U z) a ∂P.prod ν := (integral_prod _ hMarkedSumInt).symm
    _ = ∑ j, ∫ a, (F j ∘ U z) a ∂P.prod ν :=
      integral_finsetSum _ fun j _ => hMarkedInt j
    _ = ∫ a, (F i ∘ U z) a ∂P.prod ν :=
      Finset.sum_eq_single i (fun j _ hj => hOther j hj) (fun h => (h (Finset.mem_univ i)).elim)
    _ = ∫ a, W i (U (z.1,0) a)*r z ∂P.prod ν :=
      integral_congr_ae (Eventually.of_forall hSelf)
    _ = _ := by rw [integral_mul_const, ← hBR]

/-- The diagonal residual score is square integrable whenever the marked
residual is square integrable. -/
theorem forest_marked_residual_memLp_two {d : ℕ}
    {Q : Measure ((Fin d → ℝ) × ℝ)} (r : (Fin d → ℝ) × ℝ → ℝ) (hr : MemLp r 2 Q)
    (B : (Fin d → ℝ) → ℝ) (hB : Measurable B) (hUnit : ∀ y, B y ∈ Icc (0 : ℝ) 1) :
    MemLp (fun z => B z.1*r z) 2 Q := by
  refine hr.mono ((hB.comp measurable_fst).aestronglyMeasurable.mul hr.aestronglyMeasurable) ?_
  exact Eventually.of_forall fun z => by
    rw [norm_mul, Real.norm_of_nonneg (hUnit z.1).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hUnit z.1).2


/-- The seed-averaged residual prediction is measurable and square integrable
for a measurable, square-integrable single-observation residual. -/
theorem forest_seed_residual_kernel_measurable_memLp_two {d s : ℕ} {Seed : Type*}
    [MeasurableSpace Seed] {Q : Measure ((Fin d → ℝ) × ℝ)} [IsProbabilityMeasure Q]
    {ν : Measure Seed} [IsProbabilityMeasure ν]
    (r : (Fin d → ℝ) × ℝ → ℝ) (hrM : Measurable r) (hr : MemLp r 2 Q)
    (tree : (Fin s → (Fin d → ℝ) × ℝ) → Seed → AxisTree d)
    (I : Seed → Finset (Fin s)) (x : Fin d → ℝ)
    (hHonest : ∀ seed (v w : Fin s → (Fin d → ℝ) × ℝ),
      (∀ j, (v j).1 = (w j).1) → (∀ j ∉ I seed, (v j).2 = (w j).2) →
      tree v seed = tree w seed)
    (hPred : Measurable (fun z : (Fin s → (Fin d → ℝ) × ℝ) × Seed =>
      ∑ j, (tree z.1 z.2).leafWeight (I z.2) (fun t => (z.1 t).1) x j * (z.1 j).2)) :
    let P := Measure.pi (fun _ : Fin s => Q)
    let τ (v : Fin s → (Fin d → ℝ) × ℝ) := ∫ seed,
      ∑ j, (tree v seed).leafWeight (I seed) (fun t => (v t).1) x j*r (v j) ∂ν
    Measurable τ ∧ MemLp τ 2 P := by
  classical
  intro P τ
  let E := (Fin d → ℝ) × ℝ
  let W (j : Fin s) (a : (Fin s → E) × Seed) :=
    (tree a.1 a.2).leafWeight (I a.2) (fun t => (a.1 t).1) x j
  let F (a : (Fin s → E) × Seed) := ∑ j, W j a*r (a.1 j)
  have hF : Measurable F := Finset.measurable_sum _ fun j _ =>
    (forest_measurable_leafWeight tree I x j hHonest hPred).mul
      (hrM.comp ((measurable_pi_apply j).comp measurable_fst))
  have hτ : Measurable τ := hF.stronglyMeasurable.integral_prod_right'.measurable
  have hBound : MemLp (fun v : Fin s → E => ∑ j, ‖r (v j)‖) 2 P :=
    memLp_finsetSum _ fun j _ =>
      (hr.comp_measurePreserving (measurePreserving_eval (fun _ : Fin s => Q) j)).norm
  refine ⟨hτ,hBound.mono' hτ.aestronglyMeasurable (Eventually.of_forall fun v => ?_)⟩
  change ‖∫ seed, F (v,seed) ∂ν‖ ≤ _

  have hNorm : ∀ᵐ seed ∂ν, ‖F (v,seed)‖ ≤ ∑ j, ‖r (v j)‖ := by
    apply Eventually.of_forall
    intro seed
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have hW := (tree v seed).leafWeight_mem_Icc (I seed) (fun t => (v t).1) x j
    change W j (v,seed) ∈ Icc (0 : ℝ) 1 at hW
    rw [norm_mul, Real.norm_of_nonneg hW.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hW.2
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hNorm

end Hansen_METRICS.Ch29
