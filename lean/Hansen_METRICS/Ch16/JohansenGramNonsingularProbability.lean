import Hansen_METRICS.Ch16.JohansenSampleBlocks
import Hansen_METRICS.Ch16.ADFProbabilityTools

/-! Sample Gram nonsingularity from an invertible probability limit. -/

noncomputable section

open Matrix Filter MeasureTheory Hansen_PSE.Common
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. A normalized Gram that converges in probability to a nonsingular
matrix is unnormalized-nonsingular outside events of vanishing probability. -/
theorem johansen_gram_singular_prob_zero_of_inMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {q : ℕ}
    (S : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin q) ℝ)
    (C : Matrix (Fin q) (Fin q) ℝ) (hC : IsUnit C)
    (hG : TendstoInMeasure P (fun (n : ℕ) ω => (n:ℝ)⁻¹ • ((S n ω)ᵀ*S n ω))
      atTop (fun _ => C)) :
    Tendsto (fun n => P.real {ω | ¬ IsUnit ((S n ω)ᵀ*S n ω)}) atTop (𝓝 0) := by
  let f (z : Matrix (Fin q) (Fin q) ℝ) := z.det
  have hf : Continuous f := continuous_id.matrix_det
  have h := tendstoInMeasure_comp_continuousAt_const (h:=f) hf.continuousAt hG
  rw [tendstoInMeasure_iff_measureReal_dist] at h
  have hε : 0 < |f C| := abs_pos.mpr ((Matrix.isUnit_iff_isUnit_det _).mp hC).ne_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h _ hε)
    (.of_forall fun _ => measureReal_nonneg) ?_
  apply Eventually.of_forall
  intro n
  apply measureReal_mono _ (measure_ne_top P _)
  intro ω hω
  change ¬ IsUnit ((S n ω)ᵀ*S n ω) at hω
  have hd : ((S n ω)ᵀ*S n ω).det = 0 := by
    by_contra hn
    exact hω ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn))
  change |f C| ≤ dist (f ((n:ℝ)⁻¹ • ((S n ω)ᵀ*S n ω))) (f C)
  simp only [f,Matrix.det_smul,hd,mul_zero,Real.dist_eq,zero_sub,abs_neg,le_refl]

end Hansen_METRICS.Ch16
