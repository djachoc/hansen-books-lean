import Hansen_METRICS.Ch16.JohansenFWLMomentLimit
import Hansen_METRICS.Ch16.JohansenIntegratedMean

/-! Linear recoding of the integrated columns in a primitive sample law. -/

noncomputable section

open Matrix Finset Filter MeasureTheory ProbabilityTheory
open AsymptoticStatistics
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. Read the primitive moments after projecting the integrated coordinates. -/
def johansenProjectRawMoments {s d k m : ℕ} (L : Matrix (Fin k) (Fin d) ℝ)
    (z : JohansenRawMomentBlocks s d m) : JohansenRawMomentBlocks s k m :=
  ((((z.1.1.1.1,L*z.1.1.1.2*Lᵀ),(z.1.1.2.1,L*z.1.1.2.2)),z.1.2),L*z.2)

theorem johansen_sample_project_raw_moments {n s d k m : ℕ}
    (E : Matrix (Fin n) (Fin m) ℝ) (W : Matrix (Fin n) (Fin s) ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (L : Matrix (Fin k) (Fin d) ℝ) :
    johansenRawSampleMoments E W (X*Lᵀ) = johansenProjectRawMoments L (johansenRawSampleMoments E W X) := by
  dsimp only [johansenRawSampleMoments,johansenProjectRawMoments]
  simp only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]

theorem continuous_johansenProjectRawMoments {s d k m : ℕ} (L : Matrix (Fin k) (Fin d) ℝ) :
    Continuous (johansenProjectRawMoments (s:=s) (m:=m) L) := by
  let T := JohansenRawMomentBlocks s d m
  have hG : Continuous (fun z : T => z.1.1.1.1) := continuous_fst.fst.fst.fst
  have hQ : Continuous (fun z : T => L*z.1.1.1.2*Lᵀ) :=
    ((continuous_const (y:=L)).matrix_mul continuous_fst.fst.fst.snd).matrix_mul continuous_const
  have hC : Continuous (fun z : T => z.1.1.2.1) := continuous_fst.fst.snd.fst
  have hJ : Continuous (fun z : T => L*z.1.1.2.2) :=
    (continuous_const (y:=L)).matrix_mul continuous_fst.fst.snd.snd
  have hS : Continuous (fun z : T => z.1.2) := continuous_fst.snd
  have hK : Continuous (fun z : T => L*z.2) := (continuous_const (y:=L)).matrix_mul continuous_snd
  exact (((hG.prodMk hQ).prodMk (hC.prodMk hJ)).prodMk hS).prodMk hK

/-- ECON Theorem 16.22. Joint weak convergence of all primitive blocks survives a fixed
linear projection of the integrated coordinates. -/
theorem johansen_project_raw_moment_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s d k m : ℕ} {ν : Measure (JohansenRawMomentBlocks s d m)}
    [IsProbabilityMeasure ν]
    (E : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin m) ℝ)
    (W : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin s) ℝ)
    (X : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin d) ℝ)
    (L : Matrix (Fin k) (Fin d) ℝ)
    (h : WeakConvergesOuter (fun _ => P)
      (fun n ω => johansenRawSampleMoments (E n ω) (W n ω) (X n ω)) ν) :
    WeakConvergesOuter (fun _ => P)
      (fun n ω => johansenRawSampleMoments (E n ω) (W n ω) (X n ω*Lᵀ))
      (ν.map (johansenProjectRawMoments L)) := by
  let R (n : ℕ) (ω : Ω) := johansenRawSampleMoments (E n ω) (W n ω) (X n ω)
  let f := johansenProjectRawMoments (s:=s) (m:=m) L
  have hf : Continuous f := continuous_johansenProjectRawMoments L
  have hMapped : WeakConvergesOuter (fun _ => P) (fun n => f ∘ R n) (ν.map f) :=
    h.continuous_comp hf
  have he : (fun n ω => johansenRawSampleMoments (E n ω) (W n ω) (X n ω*Lᵀ)) =
      (fun n => f ∘ R n) := by
    funext n ω
    exact johansen_sample_project_raw_moments (E n ω) (W n ω) (X n ω) L
  rw [he]
  exact hMapped

end Hansen_METRICS.Ch16
