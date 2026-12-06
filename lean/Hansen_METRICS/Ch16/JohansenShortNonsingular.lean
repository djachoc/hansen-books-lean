import Hansen_METRICS.Ch16.JohansenFWLMomentLimit
import Hansen_METRICS.Ch16.ForwardProbabilityTransfer

/-! Nonsingularity in probability for the observed short regression. -/

noncomputable section

open Matrix Filter MeasureTheory
open AsymptoticStatistics
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace Hansen_METRICS.Ch16

set_option maxHeartbeats 600000 in
/-- ECON Theorem 16.22. A constant nonsingular population lag Gram in the joint moment law
makes the observed short Gram nonsingular with probability tending to one. -/
theorem johansen_short_gram_singular_prob_zero {Ω D : Type*}
    [MeasurableSpace Ω] [MeasurableSpace D] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure D} [IsProbabilityMeasure ν] {s d m q : ℕ}
    (E : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin m) ℝ)
    (W : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin s) ℝ)
    (X : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin d) ℝ)
    (Z : Matrix (Fin s) (Fin q) ℝ) (C : Matrix (Fin s) (Fin s) ℝ)
    (hCZ : IsUnit (Zᵀ*C*Z))
    (seed : D → JohansenRawMomentBlocks s d m) (hSeed : AEMeasurable seed ν)
    (hC : ∀ᵐ x ∂ν, (seed x).1.1.1.1 = C)
    (h : WeakConvergesOuter (fun _ => P)
      (fun n ω => johansenRawSampleMoments (E n ω) (W n ω) (X n ω)) (ν.map seed)) :
    Tendsto (fun n => P.real {ω | ¬ IsUnit ((W n ω*Z)ᵀ*(W n ω*Z))}) atTop (𝓝 0) := by
  let T := JohansenRawMomentBlocks s d m
  let f (z : T) := (Zᵀ*z.1.1.1.1*Z).det
  let x (n : ℕ) (ω : Ω) := johansenRawSampleMoments (E n ω) (W n ω) (X n ω)
  let a := (Zᵀ*C*Z).det
  have ha : a ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hCZ).ne_zero
  have hG : Continuous (fun z : T => Zᵀ*z.1.1.1.1*Z) :=
    ((continuous_const (y:=Zᵀ)).matrix_mul continuous_fst.fst.fst.fst).matrix_mul continuous_const
  have hf : Continuous f := hG.matrix_det
  let _ : IsProbabilityMeasure (ν.map seed) :=
    (Measure.isProbabilityMeasure_map_iff hSeed).mpr inferInstance
  have hWeak := h.continuous_comp hf
  rw [AEMeasurable.map_map_of_aemeasurable hf.measurable.aemeasurable hSeed] at hWeak
  have hMap : ν.map (f ∘ seed) = Measure.dirac a := by
    have he : f ∘ seed =ᵐ[ν] fun _ => a := hC.mono fun x hx => by simp only [Function.comp_apply,f,hx,a]
    rw [Measure.map_congr he, Measure.map_const, measure_univ, one_smul]
  rw [hMap] at hWeak
  have hProb := forward_tendstoInMeasure_of_outer_dirac hWeak
  rw [tendstoInMeasure_iff_measureReal_dist] at hProb
  have hε : 0 < |a| := abs_pos.mpr ha
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hProb _ hε)
    (.of_forall fun _ => measureReal_nonneg) ?_
  apply Eventually.of_forall
  intro n
  refine measureReal_mono ?_ (measure_ne_top P _)
  intro ω hω
  change ¬ IsUnit ((W n ω*Z)ᵀ*(W n ω*Z)) at hω
  change |a| ≤ dist (f (x n ω)) a
  have hD : ((W n ω*Z)ᵀ*(W n ω*Z)).det = 0 := by
    by_contra hD
    exact hω ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hD))
  have he : Zᵀ*(x n ω).1.1.1.1*Z =
      (n:ℝ)⁻¹ • ((W n ω*Z)ᵀ*(W n ω*Z)) := by
    simp only [x,johansenRawSampleMoments,Matrix.transpose_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_assoc]
  simp only [f,he,Matrix.det_smul,hD,mul_zero,Real.dist_eq,zero_sub,abs_neg,le_refl]

end Hansen_METRICS.Ch16
