import Hansen_METRICS.Ch16.JohansenDriftComponent
import Hansen_METRICS.Ch16.JohansenMixedTightness

/-! Entrywise tightness of normalized integrated Grams and scores. -/

noncomputable section

open Matrix Filter MeasureTheory ProbabilityTheory
open AsymptoticStatistics
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace Hansen_METRICS.Ch16

set_option maxHeartbeats 650000 in
/-- ECON Theorem 16.22. Weak convergence of the primitive joint moments supplies stochastic
boundedness of the normalized integrated norms and innovation scores. -/
theorem johansen_integrated_core_bounded {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {s d m : ℕ}
    {ν : Measure (JohansenMomentBlocks s d m)} [IsProbabilityMeasure ν]
    (E : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin m) ℝ)
    (W : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin s) ℝ)
    (X : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin d) ℝ)
    (h : WeakConvergesOuter (fun _ => P)
      (fun n ω => (johansenRawSampleMoments (E n ω) (W n ω) (X n ω)).1) ν) :
    (∀ i, ADFBoundedInProb P (fun (n : ℕ) ω => (((n:ℝ)⁻¹)^2 • ((X n ω)ᵀ*X n ω)) i i)) ∧
    (∀ i j, ADFBoundedInProb P (fun (n : ℕ) ω => ((n:ℝ)⁻¹ • ((X n ω)ᵀ*E n ω)) i j)) := by
  let T := JohansenMomentBlocks s d m
  let x (n : ℕ) (ω : Ω) : T := (johansenRawSampleMoments (E n ω) (W n ω) (X n ω)).1
  have hBound (f : T → ℝ) (hf : Continuous f) :
      ADFBoundedInProb P (fun n ω => f (x n ω)) := by
    let _ : IsProbabilityMeasure (ν.map f) :=
      (Measure.isProbabilityMeasure_map_iff hf.measurable.aemeasurable).mpr inferInstance
    exact johansen_bounded_of_outer_weak (h.map f hf hf.measurable.aemeasurable)
  constructor
  · intro i
    let f (z : T) := z.1.1.2 i i
    exact hBound f ((continuous_apply i).comp ((continuous_apply i).comp continuous_fst.fst.snd))
  · intro i j
    let f (z : T) := z.1.2.2 i j
    exact hBound f ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst.snd.snd))

/-- ECON Theorem 16.22. A single masked stochastic column can be added at a vanishing
scale relative to a deterministic drift limit. Both the core law and
the tightness of the stationary mixed block are preserved. -/
theorem johansen_masked_drift_component_law {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {s d m : ℕ}
    {ν ν₀ : Measure (JohansenMomentBlocks s d m)} [IsProbabilityMeasure ν] [IsProbabilityMeasure ν₀]
    (E : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin m) ℝ)
    (W : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin s) ℝ)
    (X Y : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin d) ℝ)
    (k : Fin d → Bool) (c : ℕ → ℝ) (hc : Tendsto c atTop (𝓝 0))
    (hX : WeakConvergesOuter (fun _ => P)
      (fun n ω => (johansenRawSampleMoments (E n ω) (W n ω) (X n ω)).1) ν)
    (hY : WeakConvergesOuter (fun _ => P)
      (fun n ω => (johansenRawSampleMoments (E n ω) (W n ω) (Y n ω)).1) ν₀)
    (hKX : ∀ i j, ADFBoundedInProb P (fun (n : ℕ) ω => ((n:ℝ)⁻¹ • ((X n ω)ᵀ*W n ω)) i j))
    (hKY : ∀ i j, ADFBoundedInProb P (fun (n : ℕ) ω => ((n:ℝ)⁻¹ • ((Y n ω)ᵀ*W n ω)) i j)) :
    let Z (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin d) ℝ := fun t j => if k j then Y n ω t j else 0
    let U (n : ℕ) (ω : Ω) := X n ω+c n • Z n ω
    (∀ i j, ADFBoundedInProb P (fun (n : ℕ) ω => ((n:ℝ)⁻¹ • ((U n ω)ᵀ*W n ω)) i j)) ∧
      WeakConvergesOuter (fun _ => P)
        (fun n ω => (johansenRawSampleMoments (E n ω) (W n ω) (U n ω)).1) ν := by
  intro Z U
  obtain ⟨hDX,_⟩ := johansen_integrated_core_bounded E W X hX
  obtain ⟨hDY,hJY⟩ := johansen_integrated_core_bounded E W Y hY
  have hkeep (i : Fin d) (hi : k i = true) (n : ℕ) (ω : Ω) (t : Fin n) :
      Z n ω t i = Y n ω t i := by simp only [Z,hi,ite_true]
  have hzero (i : Fin d) (hi : k i = false) (n : ℕ) (ω : Ω) (t : Fin n) :
      Z n ω t i = 0 := by simp only [Z,hi,Bool.false_eq_true,ite_false]
  have hDZ (i : Fin d) : ADFBoundedInProb P (fun (n : ℕ) ω =>
      (((n:ℝ)⁻¹)^2 • ((Z n ω)ᵀ*Z n ω)) i i) := by
    cases hi : k i
    · simpa only [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply,hzero i hi,
        mul_zero,Finset.sum_const_zero] using (adf_boundedInProb_const (P:=P) 0)
    · simpa only [Matrix.smul_apply,Matrix.mul_apply,Matrix.transpose_apply,hkeep i hi] using hDY i
  have hJZ {q : ℕ} (L : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin q) ℝ)
      (h : ∀ i j, ADFBoundedInProb P (fun (n : ℕ) ω => ((n:ℝ)⁻¹ • ((Y n ω)ᵀ*L n ω)) i j))
      (i : Fin d) (j : Fin q) : ADFBoundedInProb P (fun (n : ℕ) ω =>
        ((n:ℝ)⁻¹ • ((Z n ω)ᵀ*L n ω)) i j) := by
    cases hi : k i
    · simpa only [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply,hzero i hi,
        zero_mul,Finset.sum_const_zero,mul_zero] using (adf_boundedInProb_const (P:=P) 0)
    · simpa only [Matrix.smul_apply,Matrix.mul_apply,Matrix.transpose_apply,hkeep i hi] using h i j
  refine ⟨?_,johansen_smaller_grid_component_core E W X Z c hc hDX hDZ (hJZ E hJY) hX⟩
  intro i j
  let hC := adf_boundedInProb_of_zero (adf_tendstoInMeasure_seq_zero (P:=P) hc)
  apply ((hKX i j).add ((hC).mul (hJZ W hKY i j))).mono
  apply Eventually.of_forall
  intro n
  apply ae_of_all
  intro ω
  apply le_of_eq
  apply congrArg abs
  simp only [U,Matrix.transpose_add,Matrix.transpose_smul,Matrix.add_mul,Matrix.smul_mul,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

end Hansen_METRICS.Ch16
