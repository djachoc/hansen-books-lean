import Hansen_PSE.Ch07.ConvergenceAndWeakLaws
import Mathlib.Probability.Independence.InfinitePi

/-!
PSE Chapter 7, Part 3: Consistency of the Sample Mean in Product-Measure Form.

Consistency of the sample mean (Theorem 7.5) under i.i.d. sampling `(X_1, …, X_n) ∼ P^{⊗n}` for
each fixed law `P` with finite mean, in the product-measure framework of
`theorem_7_9`-`theorem_7_11`. It sits in its own module so that `Ch07.ConvergenceAndWeakLaws`,
which `Ch08` and `Ch11` import, does not need `Mathlib.Probability.Independence.InfinitePi`.
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Finset Real
open scoped ENNReal NNReal Topology

namespace Hansen_PSE.Ch07

/-- PSE Theorem 7.5.
Consistency of the sample mean in product-measure form: for every probability law `P` on `ℝ`
with `𝔼_P|X| < ∞` and every `δ > 0`, `P^{⊗n} {|X̄_n - 𝔼_P[X]| > δ} → 0`. -/
theorem theorem_7_5_pi (P : Measure ℝ) [IsProbabilityMeasure P] (hP : Integrable id P)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => P)
        {x : Fin n → ℝ | δ < |(∑ i : Fin n, x i) / n - ∫ y, y ∂P|}) atTop (𝓝 0) := by
  set μ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => P with hμ
  have hind : iIndepFun (fun i (ω : ℕ → ℝ) => ω i) μ :=
    iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)
  have hmap : ∀ i, μ.map (fun ω : ℕ → ℝ => ω i) = P := fun i =>
    Measure.infinitePi_map_eval _ i
  have hident : ∀ i, IdentDistrib (fun ω : ℕ → ℝ => ω i) (fun ω => ω 0) μ μ := fun i =>
    ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      by rw [hmap, hmap]⟩
  have hint : Integrable (fun ω : ℕ → ℝ => ω 0) μ :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => P) 0).integrable_comp_of_integrable hP
  have hmean : ∫ ω, ω 0 ∂μ = ∫ y, y ∂P := by
    have h := integral_map (μ := μ) (measurable_pi_apply 0).aemeasurable
      (aestronglyMeasurable_id (μ := μ.map (fun ω : ℕ → ℝ => ω 0)))
    rw [hmap] at h
    simpa using h.symm
  have hwlln := theorem_7_4 hind hident hint
  have htail := (result_7_3_tendstoInMeasure_iff_upper_tail _).mp hwlln δ hδ
  refine htail.congr fun n => ?_
  have hfin : iIndepFun (fun (i : Fin n) (ω : ℕ → ℝ) => ω i) μ :=
    hind.precomp Fin.val_injective
  have hjoint : μ.map (fun ω (i : Fin n) => ω i) = Measure.pi fun _ : Fin n => P := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map
      (fun (i : Fin n) => (measurable_pi_apply (i : ℕ)).aemeasurable)).mp hfin]
    simp only [hmap]
  have hmeasS : MeasurableSet {x : Fin n → ℝ | δ < |(∑ i : Fin n, x i) / n - ∫ y, y ∂P|} :=
    measurableSet_lt measurable_const
      (by fun_prop : Continuous fun x : Fin n → ℝ =>
        |(∑ i : Fin n, x i) / (n : ℝ) - ∫ y, y ∂P|).measurable
  rw [← hjoint, Measure.map_apply (by fun_prop) hmeasS]
  congr 1
  ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  rw [hmean, Fin.sum_univ_eq_sum_range (fun i => ω i) n, div_eq_inv_mul]

end Hansen_PSE.Ch07
