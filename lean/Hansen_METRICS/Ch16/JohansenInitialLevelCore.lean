import Hansen_METRICS.Ch16.JohansenInitialLevel
import Hansen_METRICS.Ch16.JohansenTightStructuralTransfer

/-! Initial-level perturbations of the five primitive Johansen moments. -/

noncomputable section

open Matrix Filter MeasureTheory ProbabilityTheory Hansen_PSE.Common
open AsymptoticStatistics
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace Hansen_METRICS.Ch16

set_option maxHeartbeats 650000 in
/-- ECON Theorem 16.22. A random fixed shift of the integrated level preserves the joint
core moment law, without requiring a limit for the mixed moments. -/
theorem johansen_add_initial_level_core {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {s d m : ℕ}
    {ν : Measure (JohansenMomentBlocks s d m)} [IsProbabilityMeasure ν]
    (E : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin m) ℝ)
    (W : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin s) ℝ)
    (X : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin d) ℝ)
    (u : Ω → Fin d → ℝ) (hu : ∀ j, AEMeasurable (fun ω => u ω j) P)
    (hX : ∀ i, TendstoInMeasure P (fun (n : ℕ) ω => ((n:ℝ)⁻¹)^2 * ∑ t : Fin n, X n ω t i)
      atTop (fun _ => 0))
    (hE : ∀ j, TendstoInMeasure P (fun (n : ℕ) ω => (n:ℝ)⁻¹ * ∑ t : Fin n, E n ω t j)
      atTop (fun _ => 0))
    (h : WeakConvergesOuter (fun _ => P)
      (fun n ω => (johansenRawSampleMoments (E n ω) (W n ω) (X n ω)).1) ν) :
    WeakConvergesOuter (fun _ => P)
      (fun n ω => (johansenRawSampleMoments (E n ω) (W n ω)
        (fun t i => X n ω t i+u ω i)).1) ν := by
  let X' (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin d) ℝ := fun t i => X n ω t i+u ω i
  let a (n : ℕ) (ω : Ω) : JohansenMomentBlocks s d m :=
    (johansenRawSampleMoments (E n ω) (W n ω) (X n ω)).1
  let b (n : ℕ) (ω : Ω) : JohansenMomentBlocks s d m :=
    (johansenRawSampleMoments (E n ω) (W n ω) (X' n ω)).1
  let Δ (n : ℕ) (ω : Ω) : JohansenScoreCorrection d m :=
    ((a n ω).1.1.2-(b n ω).1.1.2,(a n ω).1.2.2-(b n ω).1.2.2)
  obtain ⟨hG,hS⟩ := johansen_initial_level_moment_perturbation X E u hu hX hE
  have hQ (i j : Fin d) : TendstoInMeasure P (fun n ω => (Δ n ω).1 i j) atTop (fun _ => 0) := by
    apply adf_tendstoInMeasure_zero_of_abs_le (hG i j)
    exact .of_forall fun n => ae_of_all P fun ω => by
      simp only [Δ,a,b,X',johansenRawSampleMoments,Matrix.sub_apply,abs_sub_comm,le_refl]
  have hJ (i : Fin d) (j : Fin m) : TendstoInMeasure P (fun n ω => (Δ n ω).2 i j) atTop (fun _ => 0) := by
    apply adf_tendstoInMeasure_zero_of_abs_le (hS i j)
    exact .of_forall fun n => ae_of_all P fun ω => by
      simp only [Δ,a,b,X',johansenRawSampleMoments,Matrix.sub_apply,abs_sub_comm,le_refl]
  have hΔ : TendstoInMeasure P Δ atTop (fun _ => 0) :=
    tendstoInMeasure_prodMk_const (johansen_correction_inMeasure hQ) (johansen_correction_inMeasure hJ)
  have h' := johansen_weak_subtract_correction (X:=a) (Δ:=Δ) h hΔ
  have he : (fun n ω => johansenSubtractCorrection (a n ω,Δ n ω)) = b := by
    funext n ω
    simp only [johansenSubtractCorrection,Δ,a,b,johansenRawSampleMoments,sub_sub_cancel]
  rw [he] at h'
  exact h'

end Hansen_METRICS.Ch16
