import StatLean.ConcentrationInequalities.Symmetrization.Symmetrization
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

noncomputable section

open Set MeasureTheory ProbabilityTheory StatLean.ConcentrationInequalities
open scoped ENNReal

namespace Hansen_METRICS.Ch20

private def boolSign (b : Bool) : ℝ := if b then 1 else -1

private def fairBool : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private instance : IsProbabilityMeasure fairBool := ⟨by
  simp [fairBool, ENNReal.inv_two_add_inv_two]⟩

private theorem fairBool_map_boolSign : fairBool.map boolSign = radLaw := by
  have hm : Measurable boolSign := measurable_of_countable _
  rw [fairBool, Measure.map_add _ _ hm, Measure.map_smul, Measure.map_smul,
    Measure.map_dirac' hm, Measure.map_dirac' hm]
  all_goals first | rfl | exact hm.aemeasurable

private theorem fairBool_apply_singleton (b : Bool) : fairBool {b} = (2⁻¹ : ℝ≥0∞) := by
  cases b <;> simp [fairBool, Measure.add_apply, Measure.smul_apply,
    Set.indicator_of_mem, Set.indicator_of_notMem]

private theorem signVec_eq_map_bool (n : ℕ) :
    signVec n = (Measure.pi (fun _ : Fin n => fairBool)).map
      (fun s i => boolSign (s i)) := by
  have hm : Measurable boolSign := measurable_of_countable _
  rw [Measure.pi_map_pi (fun _ => hm.aemeasurable)]
  simp only [fairBool_map_boolSign, signVec]

/-- ECON Theorem 20.4. Integrating over independent signs equals the
finite average over sign vectors. -/
theorem integral_signVec_finite_average {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf : Measurable f) :
    (∫ s, f s ∂signVec n) = (2 : ℝ)⁻¹ ^ n *
      ∑ b : Fin n → Bool, f (fun i => if b i then 1 else -1) := by
  let ν := Measure.pi (fun _ : Fin n => fairBool)
  let g (s : Fin n → Bool) (i : Fin n) := boolSign (s i)
  have hg : Measurable g := Measurable.of_eval (fun i =>
    (measurable_of_countable boolSign).comp (measurable_pi_apply i))
  rw [signVec_eq_map_bool, integral_map hg.aemeasurable hf.aestronglyMeasurable]
  change (∫ s, f (g s) ∂ν) = _
  have hIn : Integrable (fun s => f (g s)) ν := Integrable.of_finite
  rw [integral_fintype hIn]
  have hMass (b : Fin n → Bool) : ν.real {b} = (2 : ℝ)⁻¹ ^ n := by
    simp only [ν, measureReal_def, Measure.pi_singleton, fairBool_apply_singleton,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  simp only [hMass, smul_eq_mul, ← Finset.mul_sum, g, boolSign]

/-- ECON Theorem 20.4. Centered sums of independent integrable observations
are bounded in expected norm by twice the uncentered Rademacher average. -/
theorem integral_centered_norm_le_two_signVec {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {X : Fin n → Ω → E}
    (hX : ∀ i, Measurable (X i)) (hIn : ∀ i, Integrable (X i) μ)
    (hInd : iIndepFun X μ) :
    (∫ x, ‖∑ i, (X i x - ∫ y, X i y ∂μ)‖ ∂μ) ≤
      2 * ∫ z, ‖∑ i, z.2 i • X i z.1‖ ∂(μ.prod (signVec n)) := by
  let ν (i : Fin n) := μ.map (X i)
  have hνP (i : Fin n) : IsProbabilityMeasure (ν i) :=
    (Measure.isProbabilityMeasure_map_iff (hX i).aemeasurable).2 inferInstance
  let G (z : Fin n → E) := ‖∑ i, (z i - ∫ x, X i x ∂μ)‖
  let H (z : (Fin n → E) × (Fin n → ℝ)) := ‖∑ i, z.2 i • z.1 i‖
  have hG : Measurable G := (Finset.measurable_sum _ fun i _ =>
    (measurable_pi_apply i).sub_const _).norm
  have hH : Measurable H := (Finset.measurable_sum _ fun i _ =>
    ((measurable_pi_apply i).comp measurable_snd).smul
      ((measurable_pi_apply i).comp measurable_fst)).norm
  have hInt (i : Fin n) : Integrable id (ν i) :=
    (integrable_map_measure aestronglyMeasurable_id (hX i).aemeasurable).2 (hIn i)
  have hMean (i : Fin n) : ∫ z, z ∂(ν i) = ∫ x, X i x ∂μ :=
    integral_map (hX i).aemeasurable aestronglyMeasurable_id
  change (∫ x, G (fun i => X i x) ∂μ) ≤ 2 * ∫ z, H (fun i => X i z.1, z.2) ∂(μ.prod (signVec n))
  rw [integral_eq_integral_pi_map (fun i => (hX i).aemeasurable) hInd hG.aestronglyMeasurable,
    integral_prod_eq_integral_pi_prod hX hInd hH.aestronglyMeasurable]
  simpa only [G, H, hMean] using symmetrization_upper_pi ν hInt

end Hansen_METRICS.Ch20


