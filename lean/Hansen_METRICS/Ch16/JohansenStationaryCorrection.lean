import Hansen_METRICS.Ch16.JohansenFWLMomentLimit
import Hansen_METRICS.Ch16.ForwardProbabilityTransfer

/-! Replacing the permanent random walk by its observed stationary correction. -/

noncomputable section

open Matrix Filter MeasureTheory ProbabilityTheory
open AsymptoticStatistics
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. A finite stationary correction to the integrated design changes its
mixed block and leaves the normalized integrated Gram unchanged in the limit. -/
def johansenAddStationaryMoments {s d m : ℕ} (T : Matrix (Fin s) (Fin d) ℝ)
    (c : ℝ) (z : JohansenRawMomentBlocks s d m) : JohansenRawMomentBlocks s d m :=
  let A := z.1.1.1.1
  let B := z.1.1.1.2
  let K := z.2
  let J := z.1.1.2.2
  let C := z.1.1.2.1
  ((((A,B+c • (K*T+(K*T)ᵀ+Tᵀ*A*T)),(C,J+Tᵀ*C)),z.1.2),K+Tᵀ*A)

theorem johansen_sample_add_stationary_moments {n m s d : ℕ}
    (E : Matrix (Fin n) (Fin m) ℝ) (W : Matrix (Fin n) (Fin s) ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (T : Matrix (Fin s) (Fin d) ℝ) :
    johansenRawSampleMoments E W (X+W*T) =
      johansenAddStationaryMoments T (n:ℝ)⁻¹ (johansenRawSampleMoments E W X) := by
  dsimp only [johansenRawSampleMoments,johansenAddStationaryMoments]
  simp only [Matrix.transpose_add,Matrix.transpose_mul,Matrix.transpose_transpose,
    Matrix.transpose_smul, Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    smul_add,smul_smul,← pow_two,Matrix.mul_assoc]
  congr 3
  abel_nf

private theorem continuous_johansenAddStationaryMoments {s d m : ℕ}
    (T : Matrix (Fin s) (Fin d) ℝ) :
    Continuous (fun z : JohansenRawMomentBlocks s d m × ℝ => johansenAddStationaryMoments T z.2 z.1) := by
  let X := JohansenRawMomentBlocks s d m × ℝ
  have hA : Continuous (fun z : X => z.1.1.1.1.1) := continuous_fst.fst.fst.fst.fst
  have hB : Continuous (fun z : X => z.1.1.1.1.2) := continuous_fst.fst.fst.fst.snd
  have hK : Continuous (fun z : X => z.1.2) := continuous_fst.snd
  have hJ : Continuous (fun z : X => z.1.1.1.2.2) := continuous_fst.fst.fst.snd.snd
  have hC : Continuous (fun z : X => z.1.1.1.2.1) := continuous_fst.fst.fst.snd.fst
  have hKT := hK.matrix_mul (continuous_const (y:=T))
  have hTAT := ((continuous_const (y:=Tᵀ)).matrix_mul hA).matrix_mul (continuous_const (y:=T))
  have hB' := hB.add (continuous_snd.smul ((hKT.add hKT.matrix_transpose).add hTAT))
  have hJ' := hJ.add ((continuous_const (y:=Tᵀ)).matrix_mul hC)
  have hK' := hK.add ((continuous_const (y:=Tᵀ)).matrix_mul hA)
  exact (((hA.prodMk hB').prodMk (hC.prodMk hJ')).prodMk continuous_fst.fst.snd).prodMk hK'

/-- ECON Theorem 16.22. The full primitive sample-moment law survives the finite stationary
correction to the integrated design. -/
theorem johansen_add_stationary_moment_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s d m : ℕ} {ν : Measure (JohansenRawMomentBlocks s d m)}
    [IsProbabilityMeasure ν]
    (E : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin m) ℝ)
    (W : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin s) ℝ)
    (X : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin d) ℝ)
    (T : Matrix (Fin s) (Fin d) ℝ)
    (h : WeakConvergesOuter (fun _ => P)
      (fun n ω => johansenRawSampleMoments (E n ω) (W n ω) (X n ω)) ν) :
    WeakConvergesOuter (fun _ => P)
      (fun n ω => johansenRawSampleMoments (E n ω) (W n ω) (X n ω+W n ω*T))
      (ν.map (johansenAddStationaryMoments T 0)) := by
  let Q := JohansenRawMomentBlocks s d m
  let embed (z : Q) : Q × ℝ := (z,0)
  let f (z : Q × ℝ) := johansenAddStationaryMoments T z.2 z.1
  have hc : TendstoInMeasure P (fun (n : ℕ) (_ : Ω) => (n:ℝ)⁻¹) atTop (fun _ => 0) :=
    tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (ae_of_all P fun _ => tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have he : Measurable embed := measurable_id.prodMk measurable_const
  have hf : Continuous f := continuous_johansenAddStationaryMoments T
  have hh := (forward_append_inMeasure h hc).continuous_comp hf
  change WeakConvergesOuter (fun _ => P) (fun n ω =>
    johansenAddStationaryMoments T (n:ℝ)⁻¹ (johansenRawSampleMoments (E n ω) (W n ω) (X n ω)))
    ((ν.map embed).map f) at hh
  have hcomp : f ∘ embed = johansenAddStationaryMoments T 0 := by
    funext z
    rfl
  rw [Measure.map_map hf.measurable he,hcomp] at hh
  simpa only [johansen_sample_add_stationary_moments] using hh

end Hansen_METRICS.Ch16
