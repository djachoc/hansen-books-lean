import Hansen_METRICS.Ch16.ForwardProbabilityTransfer
import Hansen_METRICS.Ch16.JohansenSpectralLimit

/-! Reciprocal weak limits from the joint normalized sample moment blocks. -/

noncomputable section

open Matrix Filter MeasureTheory ProbabilityTheory Set
open AsymptoticStatistics
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. The two level Grams, their response cross moments, and the response Gram. -/
abbrev JohansenMomentBlocks (r d m : ℕ) :=
  ((Matrix (Fin r) (Fin r) ℝ × Matrix (Fin d) (Fin d) ℝ) ×
    (Matrix (Fin r) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ)) × Matrix (Fin m) (Fin m) ℝ

abbrev JohansenSplitSquare (r d : ℕ) := Matrix (Fin r ⊕ Fin d) (Fin r ⊕ Fin d) ℝ

/-- ECON Theorem 16.22. The numerator with the stationary and integrated response scores entered
at their nondegenerate scales. -/
def johansenMomentNumerator {r d m : ℕ} (z : JohansenMomentBlocks r d m) :
    JohansenSplitSquare r d :=
  Matrix.fromBlocks (z.1.2.1*z.2⁻¹*z.1.2.1ᵀ) (z.1.2.1*z.2⁻¹*z.1.2.2ᵀ)
    (z.1.2.2*z.2⁻¹*z.1.2.1ᵀ) (z.1.2.2*z.2⁻¹*z.1.2.2ᵀ)

/-- ECON Theorem 16.22. The long-regressor Gram after the second, stationary-block congruence. -/
def johansenMomentGram {r d m : ℕ} (ε : ℝ) (z : JohansenMomentBlocks r d m) :
    JohansenSplitSquare r d :=
  Matrix.fromBlocks (ε^2 • z.1.1.1) 0 0 z.1.1.2

/-- ECON Theorem 16.22. The bounded reciprocal pencil applied to the moment readouts. -/
def johansenMomentReciprocal {r d m : ℕ} (ε : ℝ) (z : JohansenMomentBlocks r d m) :
    JohansenSplitSquare r d :=
  let B := johansenMomentGram ε z
  (johansenMomentNumerator z+B)⁻¹ * B

private theorem johansen_measurable_matrix_inv {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Measurable (Inv.inv : Matrix ι ι ℝ → Matrix ι ι ℝ) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  change Measurable (fun (A : Matrix ι ι ℝ) => A⁻¹ i j)
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  exact (continuous_id.matrix_det.measurable.inv).mul
    (((continuous_apply j).comp (continuous_apply i)).comp continuous_id.matrix_adjugate).measurable

private theorem johansen_continuousAt_matrix_inverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : IsUnit A) : ContinuousAt Inv.inv A :=
  continuousAt_matrix_inv A (by
    rw [show Ring.inverse = (Inv.inv : ℝ → ℝ) from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det A).mp hA).ne_zero)

private theorem johansen_continuous_fromBlocks {X ι κ l j : Type*} [TopologicalSpace X]
    {A : X → Matrix ι l ℝ} {B : X → Matrix ι j ℝ}
    {C : X → Matrix κ l ℝ} {D : X → Matrix κ j ℝ}
    (hA : Continuous A) (hB : Continuous B) (hC : Continuous C) (hD : Continuous D) :
    Continuous (fun x => Matrix.fromBlocks (A x) (B x) (C x) (D x)) := by
  apply continuous_matrix
  rintro (i|i) (j|j)
  · exact ((continuous_apply j).comp (continuous_apply i)).comp hA
  · exact ((continuous_apply j).comp (continuous_apply i)).comp hB
  · exact ((continuous_apply j).comp (continuous_apply i)).comp hC
  · exact ((continuous_apply j).comp (continuous_apply i)).comp hD

private theorem johansen_measurable_fromBlocks {X ι κ l j : Type*} [MeasurableSpace X]
    {A : X → Matrix ι l ℝ} {B : X → Matrix ι j ℝ}
    {C : X → Matrix κ l ℝ} {D : X → Matrix κ j ℝ}
    (hA : Measurable A) (hB : Measurable B) (hC : Measurable C) (hD : Measurable D) :
    Measurable (fun x => Matrix.fromBlocks (A x) (B x) (C x) (D x)) := by
  apply Measurable.of_eval
  rintro (i|i)
  · apply Measurable.of_eval
    rintro (j|j)
    · exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hA)
    · exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hB)
  · apply Measurable.of_eval
    rintro (j|j)
    · exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hC)
    · exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hD)

private theorem johansen_measurable_matmul {X i j k : Type*} [MeasurableSpace X] [Fintype i] [Fintype j] [Fintype k]
    {A : X → Matrix i j ℝ} {B : X → Matrix j k ℝ} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun x => A x * B x) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro k
  simp only [Matrix.mul_apply]
  exact Finset.measurable_fun_sum _ fun j _ =>
    (((measurable_pi_apply j).comp (measurable_pi_apply i)).comp hA).mul
      (((measurable_pi_apply k).comp (measurable_pi_apply j)).comp hB)

private theorem johansen_measurable_moment_numerator {r d m : ℕ} :
    Measurable (johansenMomentNumerator (r := r) (d := d) (m := m)) := by
  let S := JohansenMomentBlocks r d m
  have hA : Measurable (fun z : S => z.1.2.1) := measurable_fst.snd.fst
  have hB : Measurable (fun z : S => z.1.2.2) := measurable_fst.snd.snd
  have hI : Measurable (fun z : S => z.2⁻¹) := johansen_measurable_matrix_inv.comp measurable_snd
  have hAt : Measurable (fun z : S => z.1.2.1ᵀ) := continuous_id.matrix_transpose.measurable.comp hA
  have hBt : Measurable (fun z : S => z.1.2.2ᵀ) := continuous_id.matrix_transpose.measurable.comp hB
  have hAI := johansen_measurable_matmul hA hI
  have hBI := johansen_measurable_matmul hB hI
  exact johansen_measurable_fromBlocks (johansen_measurable_matmul hAI hAt)
    (johansen_measurable_matmul hAI hBt) (johansen_measurable_matmul hBI hAt)
    (johansen_measurable_matmul hBI hBt)

private theorem johansen_continuous_moment_gram {r d m : ℕ} :
    Continuous (fun z : JohansenMomentBlocks r d m × ℝ => johansenMomentGram z.2 z.1) :=
  johansen_continuous_fromBlocks ((continuous_snd.pow 2).smul continuous_fst.fst.fst.fst)
    continuous_const continuous_const continuous_fst.fst.fst.snd

/-- ECON Theorem 16.22. Adjugate measurability makes this readout well-defined as a statistic
even at singular sample matrices. -/
theorem johansen_measurable_moment_reciprocal {r d m : ℕ} :
    Measurable (fun z : JohansenMomentBlocks r d m × ℝ => johansenMomentReciprocal z.2 z.1) := by
  have hB := (johansen_continuous_moment_gram (r := r) (d := d) (m := m)).measurable
  have hA : Measurable (fun z : JohansenMomentBlocks r d m × ℝ => johansenMomentNumerator z.1) :=
    johansen_measurable_moment_numerator.comp measurable_fst
  exact johansen_measurable_matmul (johansen_measurable_matrix_inv.comp (hA.add hB)) hB


set_option maxHeartbeats 750000 in
/-- ECON Theorem 16.22. Measurability of the reciprocal readout at a fixed stationary scale. -/
theorem johansen_measurable_moment_reciprocal_fixed {r d m : ℕ} (ε : ℝ) :
    Measurable (johansenMomentReciprocal (r := r) (d := d) (m := m) ε) := by
  let ins (z : JohansenMomentBlocks r d m) : JohansenMomentBlocks r d m × ℝ := (z,ε)
  have hm : Measurable ins := measurable_id.prodMk measurable_const
  have hF := johansen_measurable_moment_reciprocal (r := r) (d := d) (m := m)
  simpa only [Function.comp_def,ins] using hF.comp hm

private theorem johansen_continuousAt_fromBlocks {X ι κ l j : Type*} [TopologicalSpace X]
    {A : X → Matrix ι l ℝ} {B : X → Matrix ι j ℝ}
    {C : X → Matrix κ l ℝ} {D : X → Matrix κ j ℝ} {x : X}
    (hA : ContinuousAt A x) (hB : ContinuousAt B x) (hC : ContinuousAt C x) (hD : ContinuousAt D x) :
    ContinuousAt (fun x => Matrix.fromBlocks (A x) (B x) (C x) (D x)) x := by
  let f (z : Matrix ι l ℝ × Matrix ι j ℝ × Matrix κ l ℝ × Matrix κ j ℝ) :=
    Matrix.fromBlocks z.1 z.2.1 z.2.2.1 z.2.2.2
  have hf : Continuous f :=
    johansen_continuous_fromBlocks continuous_fst continuous_snd.fst continuous_snd.snd.fst
      continuous_snd.snd.snd
  exact hf.continuousAt.comp (hA.prodMk (hB.prodMk (hC.prodMk hD)))

private theorem johansen_continuousAt_matmul {X i j k : Type*} [TopologicalSpace X] [Fintype j]
    {A : X → Matrix i j ℝ} {B : X → Matrix j k ℝ} {x : X}
    (hA : ContinuousAt A x) (hB : ContinuousAt B x) :
    ContinuousAt (fun x => A x * B x) x :=
  (continuous_fst.matrix_mul continuous_snd).continuousAt.comp (hA.prodMk hB)

private theorem johansen_continuousAt_moment_numerator {r d m : ℕ}
    (z : JohansenMomentBlocks r d m) (hH : IsUnit z.2) :
    ContinuousAt johansenMomentNumerator z := by
  let S := JohansenMomentBlocks r d m
  have hA : Continuous (fun z : S => z.1.2.1) := continuous_fst.snd.fst
  have hB : Continuous (fun z : S => z.1.2.2) := continuous_fst.snd.snd
  have hI : ContinuousAt (fun z : S => z.2⁻¹) z :=
    ContinuousAt.comp' (f := fun z : S => z.2) (johansen_continuousAt_matrix_inverse z.2 hH)
      continuous_snd.continuousAt
  have hAI := johansen_continuousAt_matmul hA.continuousAt hI
  have hBI := johansen_continuousAt_matmul hB.continuousAt hI
  exact johansen_continuousAt_fromBlocks
    (johansen_continuousAt_matmul hAI hA.matrix_transpose.continuousAt)
    (johansen_continuousAt_matmul hAI hB.matrix_transpose.continuousAt)
    (johansen_continuousAt_matmul hBI hA.matrix_transpose.continuousAt)
    (johansen_continuousAt_matmul hBI hB.matrix_transpose.continuousAt)

private theorem johansen_continuousAt_moment_reciprocal {r d m : ℕ}
    (x : JohansenMomentBlocks r d m × ℝ) (hH : IsUnit x.1.2)
    (hM : IsUnit (johansenMomentNumerator x.1+johansenMomentGram x.2 x.1)) :
    ContinuousAt (fun z : JohansenMomentBlocks r d m × ℝ => johansenMomentReciprocal z.2 z.1) x := by
  have hA : ContinuousAt (fun z : JohansenMomentBlocks r d m × ℝ =>
      johansenMomentNumerator z.1) x := (johansen_continuousAt_moment_numerator x.1 hH).comp
        continuous_fst.continuousAt
  have hB := (johansen_continuous_moment_gram (r := r) (d := d) (m := m)).continuousAt (x := x)
  have hI : ContinuousAt (fun z : JohansenMomentBlocks r d m × ℝ =>
      (johansenMomentNumerator z.1+johansenMomentGram z.2 z.1)⁻¹) x :=
    ContinuousAt.comp' (f := fun z : JohansenMomentBlocks r d m × ℝ =>
      johansenMomentNumerator z.1+johansenMomentGram z.2 z.1)
      (johansen_continuousAt_matrix_inverse _ hM) (hA.add hB)
  exact johansen_continuousAt_matmul hI hB

set_option maxHeartbeats 550000 in
/-- ECON Theorem 16.22. Joint weak convergence of the normalized moment blocks transfers to the
reciprocal pencil when the limiting response Gram and balanced sum are
nonsingular almost surely. -/
theorem johansen_moment_reciprocal_outer_limit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {r d m : ℕ}
    {X : ℕ → Ω → JohansenMomentBlocks r d m} {ν : Measure (JohansenMomentBlocks r d m)}
    [IsProbabilityMeasure ν] (hX : WeakConvergesOuter (fun _ => P) X ν)
    (hMeas : ∀ n, Measurable (X n))
    (hUnit : ∀ᵐ z ∂ν, IsUnit z.2 ∧ IsUnit (johansenMomentNumerator z+johansenMomentGram 0 z)) :
    WeakConvergesOuter (fun _ => P)
      (fun (n : ℕ) ω => johansenMomentReciprocal (Real.sqrt (n:ℝ))⁻¹ (X n ω))
      (ν.map (johansenMomentReciprocal 0)) := by
  let S := JohansenMomentBlocks r d m
  let embed (z : S) : S × ℝ := (z,0)
  have hEmbed : Measurable embed := measurable_id.prodMk measurable_const
  let _ : IsProbabilityMeasure (ν.map embed) :=
    (Measure.isProbabilityMeasure_map_iff hEmbed.aemeasurable).2 inferInstance
  let ε (n : ℕ) (_ : Ω) := (Real.sqrt (n:ℝ))⁻¹
  have hε : TendstoInMeasure P ε atTop (fun _ => 0) := by
    apply tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
    exact ae_of_all _ fun _ =>
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hJoint := forward_append_inMeasure hX hε
  let f (z : S × ℝ) := johansenMomentReciprocal z.2 z.1
  have hf : Measurable f := johansen_measurable_moment_reciprocal
  have hC : ∀ᵐ z ∂ν.map embed, ContinuousAt f z := by
    have hDet (ι : Type) [Fintype ι] [DecidableEq ι] :
        MeasurableSet {A : Matrix ι ι ℝ | IsUnit A} := by
      have hd : Measurable (fun A : Matrix ι ι ℝ => A.det) := continuous_id.matrix_det.measurable
      simp only [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
      exact (measurableSet_eq_fun hd measurable_const).compl
    have hB := (johansen_continuous_moment_gram (r := r) (d := d) (m := m)).measurable
    have hA : Measurable (fun z : S × ℝ => johansenMomentNumerator z.1) :=
      johansen_measurable_moment_numerator.comp measurable_fst
    have hm : MeasurableSet {z : S × ℝ | IsUnit z.1.2 ∧
        IsUnit (johansenMomentNumerator z.1+johansenMomentGram z.2 z.1)} :=
      ((hDet (Fin m)).preimage measurable_fst.snd).inter
        ((hDet (Fin r ⊕ Fin d)).preimage (hA.add hB))
    exact ((ae_map_iff hEmbed.aemeasurable hm).2 hUnit).mono fun z hz =>
      johansen_continuousAt_moment_reciprocal z hz.1 hz.2
  have hRead := outer_weakConverges_ae_continuous_readout hJoint hf
    (fun n => hf.comp ((hMeas n).prodMk measurable_const)) hC
  rw [Measure.map_map hf hEmbed] at hRead
  exact hRead

end Hansen_METRICS.Ch16
