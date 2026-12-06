import Hansen_METRICS.Ch16.JohansenShortMomentLimit

/-! Joint short-run projection with a centered stationary design. -/

noncomputable section

open Matrix Filter MeasureTheory ProbabilityTheory
open AsymptoticStatistics
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. A primitive limiting moment array with zero stationary innovation score. -/
def johansenCenteredRawSeed {s d m : ℕ}
    (C : Matrix (Fin s) (Fin s) ℝ) (Q : Matrix (Fin d) (Fin d) ℝ)
    (J : Matrix (Fin d) (Fin m) ℝ) (Sigma : Matrix (Fin m) (Fin m) ℝ)
    (K : Matrix (Fin d) (Fin s) ℝ) : JohansenRawMomentBlocks s d m :=
  ((((C,Q),(0,J)),Sigma),K)

theorem johansen_short_centered_seed_measurable {D : Type*} [MeasurableSpace D]
    {ν : Measure D} {s d m : ℕ}
    (C : Matrix (Fin s) (Fin s) ℝ) (Sigma : Matrix (Fin m) (Fin m) ℝ)
    {Q : D → Matrix (Fin d) (Fin d) ℝ} {J : D → Matrix (Fin d) (Fin m) ℝ}
    {K : D → Matrix (Fin d) (Fin s) ℝ}
    (hQ : AEMeasurable Q ν) (hJ : AEMeasurable J ν) (hK : AEMeasurable K ν) :
    AEMeasurable (fun w => johansenCenteredRawSeed C (Q w) (J w) Sigma (K w)) ν := by
  have hA : AEMeasurable (fun _ : D => C) ν := aemeasurable_const
  have hB : AEMeasurable (fun _ : D => (0 : Matrix (Fin s) (Fin m) ℝ)) ν := aemeasurable_const
  have hD : AEMeasurable (fun _ : D => Sigma) ν := aemeasurable_const
  exact (((hA.prodMk hQ).prodMk (hB.prodMk hJ)).prodMk hD).prodMk hK

theorem johansen_short_unit_ae_of_centered_seed {D : Type*} [MeasurableSpace D]
    {ν : Measure D} {s q d m : ℕ}
    (Z : Matrix (Fin s) (Fin q) ℝ) (C : Matrix (Fin s) (Fin s) ℝ)
    (hZ : IsUnit (Zᵀ*C*Z)) (seed : D → JohansenRawMomentBlocks s d m)
    (hSeed : AEMeasurable seed ν) (hC : ∀ w, (seed w).1.1.1.1 = C) :
    ∀ᵐ z ∂ν.map seed, IsUnit (Zᵀ*z.1.1.1.1*Z) := by
  let T := JohansenRawMomentBlocks s d m
  have hZc : Continuous (fun (z : T) => Zᵀ*z.1.1.1.1*Z) :=
    ((continuous_const (y:=Zᵀ)).matrix_mul continuous_fst.fst.fst.fst).matrix_mul continuous_const
  have hSet : MeasurableSet {z : T | IsUnit (Zᵀ*z.1.1.1.1*Z)} := by
    simp only [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
    exact (measurableSet_eq_fun hZc.matrix_det.measurable measurable_const).compl
  apply (ae_map_iff hSeed hSet).mpr
  exact ae_of_all ν fun w => by rw [hC w]; exact hZ

theorem johansen_short_centered_seed_readout {s q r d m : ℕ}
    (Z : Matrix (Fin s) (Fin q) ℝ) (S : Matrix (Fin s) (Fin r) ℝ)
    (C : Matrix (Fin s) (Fin s) ℝ) (Q : Matrix (Fin d) (Fin d) ℝ)
    (J : Matrix (Fin d) (Fin m) ℝ) (Sigma : Matrix (Fin m) (Fin m) ℝ)
    (K : Matrix (Fin d) (Fin s) ℝ) :
    let C' := Sᵀ*C*S-(Sᵀ*C*Z)*(Zᵀ*C*Z)⁻¹*(Zᵀ*C*S)
    let K' := K*S-(K*Z)*(Zᵀ*C*Z)⁻¹*(Zᵀ*C*S)
    johansenRemoveShortReadout Z S 0 (johansenCenteredRawSeed C Q J Sigma K) =
      johansenCenteredRawSeed C' Q J Sigma K' := by
  simp only [johansenRemoveShortReadout,johansenRemoveShortMoments,johansenCenteredRawSeed,
    zero_smul,sub_zero,Matrix.mul_zero,Matrix.zero_mul,Matrix.transpose_zero]



end Hansen_METRICS.Ch16
