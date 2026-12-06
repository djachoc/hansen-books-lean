import Hansen_PSE.Ch09.Edgeworth.ComplexPhase
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.IdentDistrib

noncomputable section

open Set Complex MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. A single normalized row with the cutoff used in the Edgeworth proof. -/
def edgeworthClippedNormalizedRow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (x : E) : E :=
  if ‖x‖ ≤ Real.sqrt (n : ℝ) then (Real.sqrt (n : ℝ))⁻¹ • x else 0

theorem edgeworth_measurable_clipped_normalized_row
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (n : ℕ) : Measurable (edgeworthClippedNormalizedRow (E := E) n) := by
  unfold edgeworthClippedNormalizedRow
  exact Measurable.ite (measurableSet_le measurable_norm measurable_const)
    (continuous_const_smul _).measurable measurable_const

/-- PSE Theorem 9.11. The real center of the complex disk is the characteristic function of
the clipped normalized row law. -/
theorem edgeworth_charFun_clipped_normalized_row
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {P : Measure Ω} {X : Ω → E} (hX : AEMeasurable X P)
    (n : ℕ) (t : E) :
    charFun (P.map (edgeworthClippedNormalizedRow n ∘ X)) t =
      edgeworthClippedDiskCharacteristic P X n t 0 0 := by
  let F := fun y : E => exp ((⟪y,t⟫_ℝ : ℂ)*I)
  have hF : Continuous F := by dsimp [F]; fun_prop
  rw [charFun_apply, integral_map
    ((edgeworth_measurable_clipped_normalized_row n).comp_aemeasurable hX) hF.aestronglyMeasurable]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  dsimp [edgeworthClippedDiskCharacteristic, edgeworthComplexPhase, F]
  simp only [zero_mul, add_zero]
  by_cases hx : ‖X x‖ ≤ Real.sqrt (n : ℝ)
  · rw [indicator_of_mem (show x ∈ {y | ‖X y‖ ≤ Real.sqrt (n : ℝ)} from hx)]
    simp only [edgeworthClippedNormalizedRow, ite_eq_left hx,
      real_inner_smul_left, real_inner_comm (X x) t, ofReal_mul, mul_assoc]
  · rw [indicator_of_notMem (show x ∉ {y | ‖X y‖ ≤ Real.sqrt (n : ℝ)} from hx)]
    simp [edgeworthClippedNormalizedRow, hx]

/-- PSE Theorem 9.11. The actual clipped normalized sum has the exact
characteristic power used in the three frequency-band proofs. -/
theorem edgeworth_charFun_clipped_normalized_sum
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hInd : iIndepFun X P) (hId : ∀ i : ℕ, IdentDistrib (X i) (X 0) P P)
    (n : ℕ) (t : E) :
    charFun (P.map (fun x => ∑ i ∈ Finset.range n, edgeworthClippedNormalizedRow n (X i x))) t =
      (edgeworthClippedDiskCharacteristic (P.map (X 0)) id n t 0 0)^n := by
  let S := edgeworthClippedNormalizedRow (E := E) n
  have hS : Measurable S := edgeworth_measurable_clipped_normalized_row n
  let Y := fun i : ℕ => S ∘ X i
  have hY : ∀ i, AEMeasurable (Y i) P :=
    fun i => hS.comp_aemeasurable (hId i).aemeasurable_fst
  have hYInd : iIndepFun Y P := hInd.comp (fun _ => S) (fun _ => hS)
  change charFun (P.map (fun x => ∑ i ∈ Finset.range n, Y i x)) t = _
  rw [(hYInd.restrict _).charFun_map_fun_finsetSum_eq_prod (fun i _ => hY i)]
  have hLaw (i : ℕ) : P.map (Y i) = (P.map (X 0)).map (S ∘ id) := by
    change P.map (S ∘ X i) = _
    have hEq := ((hId i).comp hS).map_eq
    rw [hEq, Function.comp_id, AEMeasurable.map_map_of_aemeasurable hS.aemeasurable
      (hId i).aemeasurable_snd]
  have hChar := edgeworth_charFun_clipped_normalized_row (P := P.map (X 0))
    (X := id) aemeasurable_id n t
  rw [Function.comp_id] at hChar
  simp [hLaw, hChar, S]

end Hansen_PSE.Ch09.SmoothEdgeworth
