import Hansen_METRICS.Ch16.ADFPerturbation
import Hansen_PSE.Common.TendstoInMeasure

/-! Tightness suffices for the mixed moments in the final Johansen FWL step. -/

noncomputable section

open Matrix Filter MeasureTheory ProbabilityTheory Hansen_PSE.Common
open scoped Matrix Topology ENNReal

namespace Hansen_METRICS.Ch16

set_option maxHeartbeats 1600000 in
/-- ECON Theorem 16.22. The integrated Gram and innovation score corrections vanish if the
stationary Gram has an invertible probability limit, its innovation cross
score vanishes, and the mixed block is bounded in probability. -/
theorem johansen_fwl_perturbation_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r d m : ℕ} {G : ℕ → Ω → Matrix (Fin r) (Fin r) ℝ}
    {K : ℕ → Ω → Matrix (Fin d) (Fin r) ℝ}
    {E : ℕ → Ω → Matrix (Fin r) (Fin m) ℝ} {C : Matrix (Fin r) (Fin r) ℝ}
    (hC : IsUnit C)
    (hG : ∀ i j, TendstoInMeasure P (fun n ω => G n ω i j) atTop (fun _ => C i j))
    (hK : ∀ i j, ADFBoundedInProb P (fun n ω => K n ω i j))
    (hE : ∀ i j, TendstoInMeasure P (fun n ω => E n ω i j) atTop (fun _ => 0)) :
    (∀ i j : Fin d,
      TendstoInMeasure P (fun (n : ℕ) ω => ((n:ℝ)⁻¹ • (K n ω*(G n ω)⁻¹*(K n ω)ᵀ)) i j)
        atTop (fun _ => 0)) ∧
    (∀ (i : Fin d) (j : Fin m),
      TendstoInMeasure P (fun n ω => (K n ω*(G n ω)⁻¹*E n ω) i j) atTop (fun _ => 0)) := by
  have hCd := ((Matrix.isUnit_iff_isUnit_det _).mp hC).ne_zero
  let B (n : ℕ) (ω : Ω) := (K n ω)ᵀ
  have hB (j : Fin r) (i : Fin d) : ADFBoundedInProb P (fun n ω => B n ω j i) := by simpa only [B,Matrix.transpose_apply] using hK i j
  constructor
  · intro i j
    have h0 : ∀ j : Fin r, TendstoInMeasure P (fun (_ : ℕ) (_ : Ω) => (0:ℝ)) atTop (fun _ => 0) :=
      fun _ => adf_tendstoInMeasure_seq_zero tendsto_const_nhds
    have h := adf_quadratic_perturbation_tendsto hCd hG hB h0 0
    let q (x : (Fin d → Fin d → ℝ) × (Fin d → ℝ) × ℝ) := x.1 i j
    have hq : Continuous q := (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)
    have hp := tendstoInMeasure_comp_continuousAt_const hq.continuousAt h
    rw [show q 0 = 0 from rfl] at hp
    simpa only [q,B,Function.comp_apply,Matrix.transpose_transpose,
      Matrix.of_symm_apply] using hp
  · intro i j
    let v (n : ℕ) (ω : Ω) (k : Fin r) := E n ω k j
    have hv (k : Fin r) : TendstoInMeasure P (fun n ω => v n ω k) atTop (fun _ => 0) :=
      hE k j
    have h := adf_quadratic_perturbation_tendsto hCd hG hB hv 1
    let q (x : (Fin d → Fin d → ℝ) × (Fin d → ℝ) × ℝ) := x.2.1 i
    have hq : Continuous q := (continuous_apply i).comp continuous_snd.fst
    have hg := tendstoInMeasure_comp_continuousAt_const hq.continuousAt h
    rw [show q 0 = 0 from rfl] at hg
    simp_rw [Matrix.mul_assoc]
    simpa only [q,one_smul,B,Matrix.transpose_transpose,Matrix.mulVec,
      Matrix.mul_apply,dotProduct,v] using hg


end Hansen_METRICS.Ch16
