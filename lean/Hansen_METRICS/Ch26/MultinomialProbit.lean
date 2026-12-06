import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Basic.ENNReal.BigOperators

noncomputable section

open Set MeasureTheory ProbabilityTheory

namespace Hansen_METRICS.Ch26

/-- ECON Theorem 26.3. For independent errors with a common law, integrating the
conditional rectangle probabilities against the selected coordinate gives its choice probability. -/
theorem independentChoice_probability {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (V : ι → ℝ) (j : ι) :
    (Measure.pi (fun _ : ι => ν)) {e : ι → ℝ | ∀ l ≠ j, e l ≤ e j + (V j - V l)} =
      ENNReal.ofReal (∫ v, ∏ l ∈ Finset.univ.erase j, cdf ν (v + (V j - V l)) ∂ν) := by
  let L := {l : ι // l = j}
  let R := {l : ι // l ≠ j}
  let : Fintype L := Subtype.fintype (fun x : ι => x = j)
  let : Fintype R := Subtype.fintype (fun x : ι => x ≠ j)
  let j₀ : L := ⟨j, rfl⟩
  let A : Set ((L → ℝ) × (R → ℝ)) :=
    {u | ∀ l : R, u.2 l ≤ u.1 j₀ + (V j - V l)}
  have hA : MeasurableSet A := by
    have heq : A = ⋂ l : R, {u : (L → ℝ) × (R → ℝ) | u.2 l ≤ u.1 j₀ + (V j - V l)} := by
      ext u
      simp [A]
    rw [heq]
    refine MeasurableSet.iInter fun l => ?_
    have hleft : Measurable (fun u : (L → ℝ) × (R → ℝ) => u.2 l) :=
      (measurable_pi_apply l).comp measurable_snd
    have hright : Measurable (fun u : (L → ℝ) × (R → ℝ) => u.1 j₀) :=
      (measurable_pi_apply j₀).comp measurable_fst
    exact measurableSet_le hleft (hright.add_const (V j - V l))
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) (· = j)
  have he := MeasurePreserving.measure_preimage_equiv
    (measurePreserving_piEquivPiSubtypeProd (fun _ : ι => ν) (· = j)) A
  have heq : {e : ι → ℝ | ∀ l ≠ j, e l ≤ e j + (V j - V l)} = e ⁻¹' A := by
    ext x
    change (∀ l ≠ j, x l ≤ x j + (V j - V l)) ↔ (∀ l : R, x l ≤ x j + (V j - V l))
    exact ⟨fun h l => h l l.2, fun h l hl => h ⟨l, hl⟩⟩
  rw [heq]
  change (Measure.pi (fun _ : ι => ν)) (e ⁻¹' A) = _
  rw [he, Measure.prod_apply hA]
  let f (v : ℝ) := ∏ l ∈ Finset.univ.erase j, cdf ν (v + (V j - V l))
  have hf : Measurable f :=
    Finset.measurable_prod _ fun l _ =>
      (monotone_cdf ν).measurable.comp (measurable_id.add_const (V j - V l))
  have hf₀ (v : ℝ) : 0 ≤ f v := Finset.prod_nonneg fun l _ => cdf_nonneg ν _
  have hfi : Integrable f ν := by
    refine Integrable.of_bound hf.aestronglyMeasurable 1 (.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hf₀ v)]
    exact Finset.prod_le_one₀ (fun l _ => cdf_nonneg ν _) (fun l _ => cdf_le_one ν _)
  change (∫⁻ a : L → ℝ, (Measure.pi (fun _ : R => ν)) (Prod.mk a ⁻¹' A)
    ∂Measure.pi (fun _ : L => ν)) = ENNReal.ofReal (∫ v, f v ∂ν)
  calc
    _ = ∫⁻ a : L → ℝ, ENNReal.ofReal (f (a j₀)) ∂Measure.pi (fun _ : L => ν) := by
      refine lintegral_congr fun a => ?_
      have hfiber : Prod.mk a ⁻¹' A = Set.pi univ (fun l : R => Iic (a j₀ + (V j - V l))) := by
        ext b
        simp only [mem_preimage, A, Set.mem_ofPred_eq, Set.mem_pi, mem_univ, true_implies, mem_Iic]
      rw [hfiber, Measure.pi_pi]
      simp_rw [← ofReal_cdf]
      unfold f
      rw [ENNReal.ofReal_prod_of_nonneg (fun l _ => cdf_nonneg ν _)]
      exact (Finset.prod_subtype (Finset.univ.erase j) (fun l => by simp)
        (fun l => ENNReal.ofReal (cdf ν (a j₀ + (V j - V l))))).symm
    _ = ∫⁻ v, ENNReal.ofReal (f v) ∂ν := by
      have hEval := measurePreserving_eval (μ := fun _ : L => ν) j₀
      conv_rhs => rw [← hEval.map_eq, lintegral_map hf.ennreal_ofReal hEval.measurable]
    _ = _ := (ofReal_integral_eq_lintegral_ofReal hfi (.of_forall hf₀)).symm

/-- ECON Theorem 26.3. The simple multinomial probit choice probability as a
one-dimensional integral against the standard normal law. -/
theorem theorem_26_3 {ι : Type*} [Fintype ι] [DecidableEq ι] (V : ι → ℝ) (j : ι) :
    (Measure.pi (fun _ : ι => gaussianReal 0 1))
        {e : ι → ℝ | ∀ l ≠ j, e l ≤ e j + (V j - V l)} =
      ENNReal.ofReal (∫ v, ∏ l ∈ Finset.univ.erase j,
        cdf (gaussianReal 0 1) (v + (V j - V l)) ∂gaussianReal 0 1) :=
  independentChoice_probability (gaussianReal 0 1) V j

end Hansen_METRICS.Ch26
