import Hansen_PSE.Ch09.Edgeworth.ActualSignedEvents

noncomputable section

open MeasureTheory
open scoped InnerProductSpace ENNReal

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. The fourth-moment condition on the actual sample gives every
integrability hypothesis of the characteristic-function expansion. -/
theorem edgeworth_smooth_iid_moment_inputs
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → E}
    (hX : MemLp X 4 P) (hMean : (∫ x : E, x ∂P.map X) = 0) :
    let μ := P.map X
    (∀ j ≤ 4, Integrable (fun x : E => ‖x‖^j) μ) ∧ MemLp id 3 μ ∧
    (∀ t : E, Integrable (fun x => ⟪t,x⟫_ℝ) μ) ∧
    (∀ t : E, (∫ x, ⟪t,x⟫_ℝ ∂μ) = 0) ∧
    (∀ t v : E, Integrable (fun x => ⟪t,x⟫_ℝ*⟪v,x⟫_ℝ) μ) := by
  intro μ
  let : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  have hL₄ : MemLp id 4 μ :=
    (memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable).mpr hX
  have hMom (j : ℕ) (hj : j ≤ 4) : Integrable (fun x : E => ‖x‖^j) μ := by
    have hL : MemLp id (j : ℝ≥0∞) μ := hL₄.mono_exponent (by exact_mod_cast hj)
    simpa only [id_eq] using hL.integrable_norm_pow'
  refine ⟨hMom,hL₄.mono_exponent (by norm_num),?_,?_,?_⟩
  · intro t
    have ht := (hMom 1 (by decide)).const_mul ‖t‖
    apply ht.mono' (by fun_prop)
    exact Filter.Eventually.of_forall fun x => by
      simpa only [pow_one] using norm_inner_le_norm (𝕜 := ℝ) t x
  · intro t
    have hInt : Integrable (id : E → E) μ := hL₄.integrable (by norm_num)
    calc
      (∫ x : E, ⟪t,x⟫_ℝ ∂μ) = (innerSL ℝ t) (∫ x : E, x ∂μ) :=
        (innerSL ℝ t).integral_comp_comm hInt
      _ = 0 := by rw [show (∫ x : E, x ∂μ) = 0 from hMean, map_zero]
  · intro t v
    have ht := (hMom 2 (by decide)).const_mul (‖t‖*‖v‖)
    apply ht.mono' (by fun_prop)
    apply Filter.Eventually.of_forall
    intro x
    rw [norm_mul]
    exact (mul_le_mul (norm_inner_le_norm (𝕜 := ℝ) t x) (norm_inner_le_norm (𝕜 := ℝ) v x)
      (norm_nonneg _) (by positivity)).trans_eq (by ring)

end Hansen_PSE.Ch09.SmoothEdgeworth
