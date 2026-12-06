import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section

open Set Filter MeasureTheory Complex
open scoped Topology RealInnerProductSpace

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11.
Changing the summand on a measurable exceptional set perturbs its
characteristic function by at most twice the exceptional probability,
uniformly over all Fourier arguments. -/
theorem edgeworth_characteristic_disagreement_bound
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsFiniteMeasure P] {X Y : Ω → E}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) {B : Set Ω} (hB : MeasurableSet B)
    (hEq : ∀ ω ∉ B, X ω = Y ω) (t : E) :
    ‖charFun (P.map X) t - charFun (P.map Y) t‖ ≤ 2 * P.real B := by
  let f : E → ℂ := fun v => exp ((⟪v,t⟫ : ℝ) * I)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hn (v : E) : ‖f v‖ = 1 := by simp [f, norm_exp, mul_re]
  have hix : Integrable (fun ω => f (X ω)) P :=
    Integrable.of_bound ((hf.aemeasurable.comp_aemeasurable hX).aestronglyMeasurable) 1
      (Eventually.of_forall fun ω => le_of_eq (hn (X ω)))
  have hiy : Integrable (fun ω => f (Y ω)) P :=
    Integrable.of_bound ((hf.aemeasurable.comp_aemeasurable hY).aestronglyMeasurable) 1
      (Eventually.of_forall fun ω => le_of_eq (hn (Y ω)))
  rw [charFun_apply, charFun_apply, integral_map hX hf.aestronglyMeasurable,
    integral_map hY hf.aestronglyMeasurable, ← integral_sub hix hiy]
  have hi := (integrable_const (2 : ℝ) (μ := P)).indicator hB
  calc
    _ ≤ ∫ ω, B.indicator (fun _ => (2 : ℝ)) ω ∂P := by
      apply norm_integral_le_of_norm_le hi
      apply Eventually.of_forall
      intro ω
      by_cases hω : ω ∈ B
      · rw [indicator_of_mem hω]
        calc
          _ ≤ ‖f (X ω)‖ + ‖f (Y ω)‖ := norm_sub_le _ _
          _ = 2 := by rw [hn, hn]; norm_num
      · rw [indicator_of_notMem hω]
        change ‖f (X ω) - f (Y ω)‖ ≤ 0
        rw [hEq ω hω, sub_self, norm_zero]
    _ = _ := by rw [integral_indicator_const _ hB, smul_eq_mul, mul_comm]

/-- PSE Theorem 9.11.
A characteristic-function bound strictly below one on a prescribed band
continues to hold, with a fixed bound below one, after truncation at (sqrt n).
The frequency band is unchanged for all sufficiently large (n). -/
theorem edgeworth_cramer_band_after_truncation
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] {B : Set E} {c : ℝ}
    (hc : c < 1) (hB : ∀ t ∈ B, ‖charFun μ t‖ ≤ c) :
    ∃ ρ : ℝ, ρ < 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ t ∈ B,
      ‖charFun (μ.map (fun x : E => if ‖x‖ ≤ Real.sqrt (n : ℝ) then x else 0)) t‖ ≤ ρ := by
  let tail (n : ℕ) : Set E := {x | Real.sqrt (n : ℝ) < ‖x‖}
  have htail (n : ℕ) : MeasurableSet (tail n) := measurableSet_lt measurable_const measurable_norm
  have htend : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  let F (n : ℕ) := (tail n).indicator fun _ => (1 : ℝ)
  have hmeas (n : ℕ) : AEStronglyMeasurable (F n) μ :=
    aestronglyMeasurable_const.indicator (htail n)
  have hbound (n : ℕ) : ∀ᵐ x ∂μ, ‖F n x‖ ≤ 1 := Eventually.of_forall fun x => by
    by_cases hx : x ∈ tail n <;> simp [F, hx]
  have hlim (x : E) : Tendsto (fun n => F n x) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [(tendsto_atTop.1 htend) ‖x‖] with n hn
    have hnot : x ∉ tail n := fun h => (not_lt_of_ge hn) h
    simp [F, hnot]
  have htail0 : Tendsto (fun n => μ.real (tail n)) atTop (𝓝 0) := by
    have heq (n : ℕ) : (∫ x, F n x ∂μ) = μ.real (tail n) := by
      dsimp only [F]
      rw [integral_indicator_const _ (htail n), smul_eq_mul, mul_one]
    simpa only [integral_zero, heq] using
      tendsto_integral_of_dominated_convergence (fun _ : E => (1 : ℝ)) hmeas
        (integrable_const _) hbound (Eventually.of_forall hlim)
  have h2tail0 : Tendsto (fun n => 2 * μ.real (tail n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using htail0.const_mul 2
  let ρ := (c + 1) / 2
  have hρ : ρ < 1 := by dsimp [ρ]; linarith
  have hmargin : 0 < ρ - c := by dsimp [ρ]; linarith
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [h2tail0.eventually_lt_const hmargin] with n hn
  intro t ht
  let Z := fun x : E => if ‖x‖ ≤ Real.sqrt (n : ℝ) then x else 0
  have hZ : Measurable Z :=
    Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_id measurable_const
  have hEq (x : E) (hx : x ∉ tail n) : Z x = id x := by
    change ¬ Real.sqrt (n : ℝ) < ‖x‖ at hx
    simp [Z, le_of_not_gt hx]
  have hdis := edgeworth_characteristic_disagreement_bound (P := μ)
    hZ.aemeasurable aemeasurable_id (htail n) hEq t
  rw [Measure.map_id] at hdis
  calc
    ‖charFun (μ.map Z) t‖ ≤ ‖charFun (μ.map Z) t - charFun μ t‖ + ‖charFun μ t‖ :=
      norm_le_norm_sub_add _ _
    _ ≤ 2 * μ.real (tail n) + c := add_le_add hdis (hB t ht)
    _ ≤ ρ := by linarith

end Hansen_PSE.Ch09.SmoothEdgeworth
