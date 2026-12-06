import Hansen_METRICS.Ch16.JohansenSampleMomentBridge
import Hansen_METRICS.Ch16.JohansenFWLMomentLimit
import Hansen_METRICS.Ch14.OLSScoreLimit

/-! Measurability of the observed finite-sample moment readouts. -/

noncomputable section

open Matrix MeasureTheory Finset
open scoped Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

private theorem johansen_measurable_matrix_product {Ω i j k : Type*} [MeasurableSpace Ω]
    [Fintype i] [Fintype j] [Fintype k]
    {A : Ω → Matrix i j ℝ} {B : Ω → Matrix j k ℝ}
    (hA : Measurable A) (hB : Measurable B) : Measurable (fun ω => A ω*B ω) := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun k => ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_fun_sum _ fun j _ =>
    (((measurable_pi_apply j).comp (measurable_pi_apply i)).comp hA).mul
      (((measurable_pi_apply k).comp (measurable_pi_apply j)).comp hB)

private theorem johansen_measurable_matrix_cross {Ω : Type*} [MeasurableSpace Ω] {n a b : ℕ}
    {A : Ω → Matrix (Fin n) (Fin a) ℝ} {B : Ω → Matrix (Fin n) (Fin b) ℝ}
    (hA : Measurable A) (hB : Measurable B) (c : ℝ) :
    Measurable (fun ω => c • ((A ω)ᵀ*B ω)) :=
  (continuous_const (y:=c)).smul continuous_id |>.measurable |>.comp
    (johansen_measurable_matrix_product (continuous_id.matrix_transpose.measurable.comp hA) hB)

private theorem johansen_measurable_residualizer {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    {Z : Ω → Matrix (Fin n) (Fin d) ℝ} (hZ : Measurable Z) :
    Measurable (fun ω => johansenResidualizer (Z ω)) := by
  have hT := continuous_id.matrix_transpose.measurable.comp hZ
  have hGram := johansen_measurable_matrix_product hT hZ
  have hInv := Ch14.measurable_matrix_total_inverse.comp hGram
  unfold johansenResidualizer
  exact measurable_const.sub
    (johansen_measurable_matrix_product (johansen_measurable_matrix_product hZ hInv) hT)

/-- ECON Theorem 16.22. The raw sample moments are measurable for measurable observed designs. -/
theorem johansen_measurable_raw_sample_moments {Ω : Type*} [MeasurableSpace Ω] {n m r d : ℕ}
    {E : Ω → Matrix (Fin n) (Fin m) ℝ} {S : Ω → Matrix (Fin n) (Fin r) ℝ}
    {X : Ω → Matrix (Fin n) (Fin d) ℝ}
    (hE : Measurable E) (hS : Measurable S) (hX : Measurable X) :
    Measurable (fun ω => johansenRawSampleMoments (E ω) (S ω) (X ω)) := by
  exact (((((johansen_measurable_matrix_cross hS hS _).prodMk
      (johansen_measurable_matrix_cross hX hX _)).prodMk
      ((johansen_measurable_matrix_cross hS hE _).prodMk
        (johansen_measurable_matrix_cross hX hE _))).prodMk
      (johansen_measurable_matrix_cross hE hE _)).prodMk (johansen_measurable_matrix_cross hX hS _))

/-- ECON Theorem 16.22. The normalized moment readout remains measurable even when a finite
sample Gram is singular and the totalized inverse is used. -/
theorem johansen_measurable_residualized_sample_moments {Ω : Type*} [MeasurableSpace Ω]
    {n m q r d : ℕ}
    {Z : Ω → Matrix (Fin n) (Fin q) ℝ} {U : Ω → Matrix (Fin n) (Fin m) ℝ}
    {S : Ω → Matrix (Fin n) (Fin r) ℝ} {X : Ω → Matrix (Fin n) (Fin d) ℝ}
    (hZ : Measurable Z) (hU : Measurable U) (hS : Measurable S) (hX : Measurable X) :
    Measurable (fun ω => johansenResidualizedSampleMoments (Z ω) (U ω) (S ω) (X ω)) := by
  have hM := johansen_measurable_residualizer hZ
  have hUr := johansen_measurable_matrix_product hM hU
  have hSr := johansen_measurable_matrix_product hM hS
  have hXr := johansen_measurable_matrix_product
    (johansen_measurable_residualizer hSr) (johansen_measurable_matrix_product hM hX)
  exact (((johansen_measurable_matrix_cross hSr hSr _).prodMk
      (johansen_measurable_matrix_cross hXr hXr _)).prodMk
      ((johansen_measurable_matrix_cross hSr hUr _).prodMk
        (johansen_measurable_matrix_cross hXr hUr _))).prodMk
      (johansen_measurable_matrix_cross hUr hUr _)


/-- ECON Theorem 16.22. Short-run projected raw moments are measurable for measurable observations. -/
theorem johansen_measurable_projected_raw_sample_moments {Ω : Type*} [MeasurableSpace Ω]
    {n m q r d : ℕ}
    {Z : Ω → Matrix (Fin n) (Fin q) ℝ} {E : Ω → Matrix (Fin n) (Fin m) ℝ}
    {S : Ω → Matrix (Fin n) (Fin r) ℝ} {X : Ω → Matrix (Fin n) (Fin d) ℝ}
    (hZ : Measurable Z) (hE : Measurable E) (hS : Measurable S) (hX : Measurable X) :
    Measurable (fun ω => let M := johansenResidualizer (Z ω)
      johansenRawSampleMoments (M*E ω) (M*S ω) (M*X ω)) := by
  have hM := johansen_measurable_residualizer hZ
  exact johansen_measurable_raw_sample_moments (johansen_measurable_matrix_product hM hE)
    (johansen_measurable_matrix_product hM hS) (johansen_measurable_matrix_product hM hX)

end Hansen_METRICS.Ch16
