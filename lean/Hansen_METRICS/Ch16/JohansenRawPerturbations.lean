import Hansen_METRICS.Ch16.JohansenFWLMomentLimit
import Hansen_METRICS.Ch16.JohansenStationaryTransientTransfer
import Hansen_METRICS.Ch16.JohansenInitialLevel
import Hansen_PSE.Common.TendstoInMeasure

/-! Transferring primitive moment laws from the causal state to observed columns. -/

noncomputable section

open Matrix Finset Filter MeasureTheory ProbabilityTheory Hansen_PSE.Common
open AsymptoticStatistics
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace Hansen_METRICS.Ch16

private theorem johansen_matrix_entries_to_inMeasure_zero {Ω : Type*} [u : MeasurableSpace Ω]
    {P : Measure Ω} {r d : ℕ} {M : ℕ → Ω → Matrix (Fin r) (Fin d) ℝ}
    (h : ∀ i j, TendstoInMeasure P (fun n ω => M n ω i j) atTop (fun _ => 0)) :
    TendstoInMeasure P M atTop (fun _ => 0) := by
  let A (n : ℕ) (ω : Ω) : Fin r → Fin d → ℝ := fun i j => M n ω i j
  let f (x : Fin r → Fin d → ℝ) : Matrix (Fin r) (Fin d) ℝ := Matrix.of x
  have hA : TendstoInMeasure P A atTop (fun _ => 0) :=
    adf_tendstoInMeasure_pi fun i => adf_tendstoInMeasure_pi fun j => h i j
  have hf : Continuous f := continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply j).comp (continuous_apply i)
  exact @tendstoInMeasure_comp_continuousAt_const Ω ℕ (Fin r → Fin d → ℝ)
    (Matrix (Fin r) (Fin d) ℝ) u P inferInstance Matrix.instL2OpMetricSpace.toPseudoMetricSpace
    atTop A 0 f hf.continuousAt hA

private theorem johansen_raw_perturbation_transfer {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {s d m : ℕ}
    {ν : Measure (JohansenRawMomentBlocks s d m)} [IsProbabilityMeasure ν]
    {A B : ℕ → Ω → JohansenRawMomentBlocks s d m}
    (h : WeakConvergesOuter (fun _ => P) A ν)
    (hG : ∀ i j, TendstoInMeasure P (fun n ω => ((B n ω).1.1.1.1-(A n ω).1.1.1.1) i j)
      atTop (fun _ => 0))
    (hQ : ∀ i j, TendstoInMeasure P (fun n ω => ((B n ω).1.1.1.2-(A n ω).1.1.1.2) i j)
      atTop (fun _ => 0))
    (hF : ∀ i j, TendstoInMeasure P (fun n ω => ((B n ω).1.1.2.1-(A n ω).1.1.2.1) i j)
      atTop (fun _ => 0))
    (hJ : ∀ i j, TendstoInMeasure P (fun n ω => ((B n ω).1.1.2.2-(A n ω).1.1.2.2) i j)
      atTop (fun _ => 0))
    (hS : ∀ i j, TendstoInMeasure P (fun n ω => ((B n ω).1.2-(A n ω).1.2) i j) atTop (fun _ => 0))
    (hK : ∀ i j, TendstoInMeasure P (fun n ω => ((B n ω).2-(A n ω).2) i j) atTop (fun _ => 0)) :
    WeakConvergesOuter (fun _ => P) B ν := by
  let MR := JohansenRawMomentBlocks s d m
  let r (n : ℕ) (ω : Ω) : MR := B n ω-A n ω
  have hR : TendstoInMeasure P r atTop (fun _ => 0) := by
    let a := johansen_matrix_entries_to_inMeasure_zero hG
    let b := johansen_matrix_entries_to_inMeasure_zero hQ
    let c := johansen_matrix_entries_to_inMeasure_zero hF
    let d' := johansen_matrix_entries_to_inMeasure_zero hJ
    let s' := johansen_matrix_entries_to_inMeasure_zero hS
    let k := johansen_matrix_entries_to_inMeasure_zero hK
    exact tendstoInMeasure_prodMk_const
      (tendstoInMeasure_prodMk_const
        (tendstoInMeasure_prodMk_const
          (tendstoInMeasure_prodMk_const a b)
          (tendstoInMeasure_prodMk_const c d')) s') k
  apply h.slutsky_of_tendstoInOuterProbability_dist
  rw [tendstoInMeasure_iff_measureReal_dist] at hR
  intro ε hε
  refine (hR ε hε).congr fun n => ?_
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq,dist_zero_right, r, dist_eq_norm, norm_sub_rev]

private theorem johansen_raw_constant_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] :
    TendstoInMeasure P (fun (_ : ℕ) (_ : Ω) => (0:ℝ)) atTop (fun _ => 0) :=
  adf_tendstoInMeasure_zero_zero

set_option maxHeartbeats 750000 in
/-- ECON Theorem 16.22. An observed stationary design that differs by a summable forward L²
transient has the same primitive law with the innovation walk. -/
theorem johansen_transfer_stationary_transient_raw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m r : ℕ} (e : VectorSeries Ω m)
    (E : ℕ → TimeSeriesL2 P m) (hE : ∀ t : ℕ, E t =ᵐ[P] e ((t:ℤ)+1))
    (S R : ℕ → TimeSeriesL2 P r) (hR : Summable (fun n => ‖R n‖))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hS : ∀ t, ‖S t‖ ≤ a) (hEb : ∀ t, ‖E t‖ ≤ b)
    {ν : Measure (UnitPath m)} [IsProbabilityMeasure ν]
    (hF : WeakConvergesOuter (fun _ => P) (normalizedPartialSumPath e) ν)
    {μ : Measure (JohansenRawMomentBlocks r m m)} [IsProbabilityMeasure μ] :
    let V (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin r) ℝ := fun t j => (S t.val ω).ofLp j
    let W (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin r) ℝ := fun t j => ((S t.val+R t.val) ω).ofLp j
    let I (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin m) ℝ := fun t j => (e ((t.val:ℤ)+1) ω).ofLp j
    let X (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin m) ℝ := fun t j => (vectorPartialSum e t.val ω).ofLp j
    WeakConvergesOuter (fun _ => P) (fun n ω => johansenRawSampleMoments (I n ω) (V n ω) (X n ω)) μ →
    WeakConvergesOuter (fun _ => P) (fun n ω => johansenRawSampleMoments (I n ω) (W n ω) (X n ω)) μ := by
  intro V W I X h
  obtain ⟨hG,hC,hK⟩ := johansen_stationary_transient_moment_perturbation e E hE S R hR ha hb hS hEb hF
  apply johansen_raw_perturbation_transfer h
  · intro i j
    refine TendstoInMeasure.congr_left ?_ (hG i j)
    exact fun n => ae_of_all P fun ω => by
      change (n:ℝ)⁻¹ * (∑ t : Fin n, (W n ω t i * W n ω t j - V n ω t i * V n ω t j)) = _
      dsimp only [johansenRawSampleMoments]
      simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply]
      rw [Finset.sum_sub_distrib,mul_sub]
  · intro i j
    simpa only [johansenRawSampleMoments,sub_self,Matrix.zero_apply] using
      (johansen_raw_constant_zero (P:=P))
  · intro i j
    refine TendstoInMeasure.congr_left ?_ (hC i j)
    exact fun n => ae_of_all P fun ω => by
      change (n:ℝ)⁻¹ * (∑ t : Fin n, (W n ω t i - V n ω t i) * I n ω t j) = _
      dsimp only [johansenRawSampleMoments]
      simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply,
        sub_mul,Finset.sum_sub_distrib,mul_sub]
  · intro i j
    simpa only [johansenRawSampleMoments,sub_self,Matrix.zero_apply] using
      (johansen_raw_constant_zero (P:=P))
  · intro i j
    simpa only [johansenRawSampleMoments,sub_self,Matrix.zero_apply] using
      (johansen_raw_constant_zero (P:=P))
  · intro i j
    refine TendstoInMeasure.congr_left ?_ (hK i j)
    exact fun n => ae_of_all P fun ω => by
      change (n:ℝ)⁻¹ * (∑ t : Fin n, X n ω t i * (W n ω t j - V n ω t j)) = _
      dsimp only [johansenRawSampleMoments]
      simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply,
        mul_sub,Finset.sum_sub_distrib]

/-- ECON Theorem 16.22. A fixed initial level does not alter the jointly convergent primitive
moments when the stationary columns and innovations have vanishing means. -/
theorem johansen_transfer_initial_level_raw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m s d : ℕ}
    (E : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin m) ℝ)
    (W : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin s) ℝ)
    (X : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin d) ℝ)
    (u : Ω → Fin d → ℝ) (hu : ∀ i, AEMeasurable (fun ω => u ω i) P)
    (hE : ∀ j, TendstoInMeasure P (fun (n : ℕ) ω => (n:ℝ)⁻¹ * ∑ t : Fin n, E n ω t j)
      atTop (fun _ => 0))
    (hW : ∀ j, TendstoInMeasure P (fun (n : ℕ) ω => (n:ℝ)⁻¹ * ∑ t : Fin n, W n ω t j)
      atTop (fun _ => 0))
    (hX : ∀ j, TendstoInMeasure P (fun (n : ℕ) ω => ((n:ℝ)⁻¹)^2 * ∑ t : Fin n, X n ω t j)
      atTop (fun _ => 0))
    {μ : Measure (JohansenRawMomentBlocks s d m)} [IsProbabilityMeasure μ] :
    let X' (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin d) ℝ := fun t j => X n ω t j + u ω j
    WeakConvergesOuter (fun _ => P) (fun n ω => johansenRawSampleMoments (E n ω) (W n ω) (X n ω)) μ →
    WeakConvergesOuter (fun _ => P) (fun n ω => johansenRawSampleMoments (E n ω) (W n ω) (X' n ω)) μ := by
  intro X' h
  obtain ⟨hQ,hK⟩ := johansen_initial_level_moment_perturbation X W u hu hX hW
  obtain ⟨_,hJ⟩ := johansen_initial_level_moment_perturbation X E u hu hX hE
  apply johansen_raw_perturbation_transfer h
  · intro i j
    simpa only [johansenRawSampleMoments,sub_self,Matrix.zero_apply] using
      (johansen_raw_constant_zero (P:=P))
  · exact hQ
  · intro i j
    simpa only [johansenRawSampleMoments,sub_self,Matrix.zero_apply] using
      (johansen_raw_constant_zero (P:=P))
  · exact hJ
  · intro i j
    simpa only [johansenRawSampleMoments,sub_self,Matrix.zero_apply] using
      (johansen_raw_constant_zero (P:=P))
  · exact hK

end Hansen_METRICS.Ch16
