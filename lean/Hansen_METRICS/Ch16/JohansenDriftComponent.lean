import Hansen_METRICS.Ch16.JohansenCrossGridTightness
import Hansen_METRICS.Ch16.JohansenTightStructuralTransfer

/-! A smaller stochastic component in an aligned deterministic drift column. -/

noncomputable section

open Matrix Finset Filter MeasureTheory ProbabilityTheory Hansen_PSE.Common
open AsymptoticStatistics
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace Hansen_METRICS.Ch16

private theorem johansen_tendstoInMeasure_add_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {a b : ℕ → Ω → ℝ}
    (ha : TendstoInMeasure P a atTop (fun _ => 0))
    (hb : TendstoInMeasure P b atTop (fun _ => 0)) :
    TendstoInMeasure P (fun n ω => a n ω+b n ω) atTop (fun _ => 0) := by
  let f (z : ℝ × ℝ) := z.1+z.2
  have hf : Continuous f := continuous_fst.add continuous_snd
  simpa only [f,add_zero] using tendstoInMeasure_comp_continuousAt_const (h:=f) hf.continuousAt
    (tendstoInMeasure_prodMk_const ha hb)

set_option maxHeartbeats 950000 in
/-- ECON Theorem 16.22. A stochastic component scaled by a null deterministic sequence
does not change the joint primitive Gram and score limit when its own
normalized column norms and innovation scores are tight. -/
theorem johansen_smaller_grid_component_core {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {s d m : ℕ}
    {ν : Measure (JohansenMomentBlocks s d m)} [IsProbabilityMeasure ν]
    (E : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin m) ℝ)
    (W : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin s) ℝ)
    (X Y : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin d) ℝ)
    (c : ℕ → ℝ) (hc : Tendsto c atTop (𝓝 0))
    (hX : ∀ i, ADFBoundedInProb P (fun (n : ℕ) ω => (((n:ℝ)⁻¹)^2 • ((X n ω)ᵀ*X n ω)) i i))
    (hY : ∀ i, ADFBoundedInProb P (fun (n : ℕ) ω => (((n:ℝ)⁻¹)^2 • ((Y n ω)ᵀ*Y n ω)) i i))
    (hQ : ∀ i j, ADFBoundedInProb P (fun (n : ℕ) ω => ((n:ℝ)⁻¹ • ((Y n ω)ᵀ*E n ω)) i j))
    (h : WeakConvergesOuter (fun _ => P)
      (fun n ω => (johansenRawSampleMoments (E n ω) (W n ω) (X n ω)).1) ν) :
    WeakConvergesOuter (fun _ => P)
      (fun n ω => (johansenRawSampleMoments (E n ω) (W n ω) (X n ω+c n • Y n ω)).1) ν := by
  let X' (n : ℕ) (ω : Ω) := X n ω+c n • Y n ω
  let a (n : ℕ) (ω : Ω) : JohansenMomentBlocks s d m :=
    (johansenRawSampleMoments (E n ω) (W n ω) (X n ω)).1
  let b (n : ℕ) (ω : Ω) : JohansenMomentBlocks s d m :=
    (johansenRawSampleMoments (E n ω) (W n ω) (X' n ω)).1
  let Δ (n : ℕ) (ω : Ω) : JohansenScoreCorrection d m :=
    ((a n ω).1.1.2-(b n ω).1.1.2,(a n ω).1.2.2-(b n ω).1.2.2)
  have hc₁ := adf_tendstoInMeasure_seq_zero (P:=P) hc
  have hc₂ : TendstoInMeasure P (fun (n : ℕ) (_ : Ω) => c n*c n) atTop (fun _ => 0) :=
    adf_tendstoInMeasure_seq_zero (by simpa only [mul_zero] using hc.mul hc)
  have hXY := johansen_cross_grid_gram_bounded X Y hX hY
  have hYX := johansen_cross_grid_gram_bounded Y X hY hX
  have hYY := johansen_cross_grid_gram_bounded Y Y hY hY
  have hΔG (i j : Fin d) : TendstoInMeasure P (fun n ω => (Δ n ω).1 i j) atTop (fun _ => 0) := by
    have h₁ := adf_tendstoInMeasure_zero_mul (hXY i j) hc₁
    have h₂ := adf_tendstoInMeasure_zero_mul (hYX i j) hc₁
    have h₃ := adf_tendstoInMeasure_zero_mul (hYY i j) hc₂
    apply adf_tendstoInMeasure_zero_of_abs_le
      (johansen_tendstoInMeasure_add_zero (johansen_tendstoInMeasure_add_zero h₁ h₂) h₃)
    apply Eventually.of_forall
    intro n
    apply ae_of_all
    intro ω
    apply le_of_eq
    rw [← abs_neg]
    congr 1
    simp only [Δ,a,b,X',johansenRawSampleMoments,Matrix.sub_apply,Matrix.transpose_add,
      Matrix.transpose_smul,Matrix.add_mul,Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,
      smul_add,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  have hΔJ (i : Fin d) (j : Fin m) : TendstoInMeasure P (fun n ω => (Δ n ω).2 i j) atTop (fun _ => 0) := by
    have hh := adf_tendstoInMeasure_zero_mul (hQ i j) hc₁
    apply adf_tendstoInMeasure_zero_of_abs_le hh
    apply Eventually.of_forall
    intro n
    apply ae_of_all
    intro ω
    apply le_of_eq
    rw [← abs_neg]
    congr 1
    simp only [Δ,a,b,X',johansenRawSampleMoments,Matrix.sub_apply,Matrix.transpose_add,
      Matrix.transpose_smul,Matrix.add_mul,Matrix.smul_mul,smul_add,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  have hΔ : TendstoInMeasure P Δ atTop (fun _ => 0) :=
    tendstoInMeasure_prodMk_const (johansen_correction_inMeasure hΔG) (johansen_correction_inMeasure hΔJ)
  have h' := johansen_weak_subtract_correction (X:=a) (Δ:=Δ) h hΔ
  have he : (fun n ω => johansenSubtractCorrection (a n ω,Δ n ω)) = b := by
    funext n ω
    simp only [johansenSubtractCorrection,Δ,a,b,johansenRawSampleMoments,sub_sub_cancel]
  rw [he] at h'
  exact h'

end Hansen_METRICS.Ch16
