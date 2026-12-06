import Hansen_PSE.Ch09.Edgeworth.SmoothingTail
import Hansen_PSE.Ch09.Edgeworth.NormalizedSumLaw

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. The convolution in the smoothed-density expansion is realized by
adding the independent Gaussian on the product sample space. -/
theorem edgeworth_smoothing_product_law
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    (P : Measure Ω) (ν : Measure E) [SFinite P] [SFinite ν]
    {S : Ω → E} (hS : Measurable S) :
    (P.prod ν).map (fun p : Ω × E => S p.1+p.2) = (P.map S) ∗ ν := by
  have hAdd : Measurable (fun p : E × E => p.1+p.2) := by fun_prop
  have hMap : Measurable (Prod.map S (id : E → E)) := hS.prodMap measurable_id
  change (P.prod ν).map ((fun p : E × E => p.1+p.2) ∘ Prod.map S id) = (P.map S) ∗ ν
  rw [← Measure.map_map hAdd hMap,← Measure.map_prod_map P ν hS measurable_id,Measure.map_id]
  rfl

/-- PSE Theorem 9.11. Outside the fourth-moment clipping event, the clipped normalized
sum is exactly the ordinary normalized sum. -/
theorem edgeworth_clipped_sum_eq_of_no_exception
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : ℕ → E) (n : ℕ)
    (h : ¬∃ i < n, Real.sqrt (n : ℝ) < ‖X i‖) :
    (∑ i ∈ Finset.range n, edgeworthClippedNormalizedRow n (X i)) =
      (Real.sqrt (n : ℝ))⁻¹ • (∑ i ∈ Finset.range n, X i) := by
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hle : ‖X i‖ ≤ Real.sqrt (n : ℝ) :=
    le_of_not_gt (fun hlt => h ⟨i,Finset.mem_range.1 hi,hlt⟩)
  simp [edgeworthClippedNormalizedRow,hle]

/-- PSE Theorem 9.11. The exceptional Gaussian-noise probability transfers exactly to
the second coordinate of the product sample space. -/
theorem edgeworth_product_smoothing_exception_rate
    {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] :
    let ν := fun n : ℕ => edgeworthGaussianSmoothingLaw (E := E)
      ((edgeworthSmoothingBandwidth n)^2/2)
    Tendsto (fun n : ℕ => (n : ℝ) *
      (P.prod (ν n)).real {p : Ω × E | ((n : ℝ)⁻¹)^2 ≤ ‖p.2‖}) atTop (𝓝 0) := by
  intro ν
  have hEq : ∀ᶠ n : ℕ in atTop,
      (P.prod (ν n)).real {p : Ω × E | ((n : ℝ)⁻¹)^2 ≤ ‖p.2‖} =
        (ν n).real {x : E | ((n : ℝ)⁻¹)^2 ≤ ‖x‖} := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hN : 0 < (n : ℝ) := by exact_mod_cast hn
    have hb : 0 < (edgeworthSmoothingBandwidth n)^2/2 := by
      dsimp [edgeworthSmoothingBandwidth]
      positivity
    let : IsProbabilityMeasure (ν n) := edgeworth_gaussian_smoothing_law_isProbability hb
    let S := {x : E | ((n : ℝ)⁻¹)^2 ≤ ‖x‖}
    have hS : MeasurableSet S := measurableSet_le measurable_const measurable_norm
    change (P.prod (ν n)).real (Prod.snd ⁻¹' S) = (ν n).real S
    rw [measureReal_def,measureReal_def,← Measure.map_apply measurable_snd hS,
      Measure.map_snd_prod,measure_univ,one_smul]
  refine (edgeworth_gaussian_smoothing_exception_rate (E := E)).congr' ?_
  filter_upwards [hEq] with n h
  rw [h]

end Hansen_PSE.Ch09.SmoothEdgeworth
