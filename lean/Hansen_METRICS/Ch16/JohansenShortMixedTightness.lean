import Hansen_METRICS.Ch16.JohansenShortMomentAlgebra
import Hansen_METRICS.Ch16.ADFProbabilityTools
import Hansen_METRICS.Ch16.ADFPerturbation
import Hansen_PSE.Common.TendstoInMeasure

/-! Tightness of the mixed moments persists after short-run residualization. -/

noncomputable section

open Matrix Finset Filter MeasureTheory ProbabilityTheory Hansen_PSE.Common
open AsymptoticStatistics
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace Hansen_METRICS.Ch16

set_option maxHeartbeats 1000000 in
/-- ECON Theorem 16.22. A constant nonsingular limiting lag Gram and a tight primitive mixed
block yield a tight mixed block after short-run projection. -/
theorem johansen_short_mixed_block_bounded {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {s q r d : ℕ}
    (W : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin s) ℝ)
    (X : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin d) ℝ)
    (R : Matrix (Fin s) (Fin q) ℝ) (L : Matrix (Fin s) (Fin r) ℝ)
    (C : Matrix (Fin s) (Fin s) ℝ) (hR : IsUnit (Rᵀ*C*R))
    (hG : TendstoInMeasure P (fun (n : ℕ) ω => (n:ℝ)⁻¹ • ((W n ω)ᵀ*W n ω))
      atTop (fun _ => C))
    (hK : ∀ i j, ADFBoundedInProb P (fun (n : ℕ) ω => ((n:ℝ)⁻¹ • ((X n ω)ᵀ*W n ω)) i j)) :
    let M (n : ℕ) (ω : Ω) := johansenResidualizer (W n ω*R)
    ∀ i j, ADFBoundedInProb P (fun (n : ℕ) ω =>
      ((n:ℝ)⁻¹ • ((M n ω*X n ω)ᵀ*(M n ω*(W n ω*L)))) i j) := by
  intro M i j
  let G (n : ℕ) (ω : Ω) : Matrix (Fin s) (Fin s) ℝ := (n:ℝ)⁻¹ • ((W n ω)ᵀ*W n ω)
  let K (n : ℕ) (ω : Ω) : Matrix (Fin d) (Fin s) ℝ := (n:ℝ)⁻¹ • ((X n ω)ᵀ*W n ω)
  let D (G : Matrix (Fin s) (Fin s) ℝ) : Matrix (Fin s) (Fin r) ℝ :=
    L-R*(Rᵀ*G*R)⁻¹*(Rᵀ*G*L)
  let A (n : ℕ) (ω : Ω) := Rᵀ*G n ω*R
  let B (n : ℕ) (ω : Ω) := Rᵀ*G n ω*L
  have hAg (i j : Fin q) : TendstoInMeasure P (fun n ω => A n ω i j) atTop
      (fun _ => (Rᵀ*C*R) i j) := by
    let f (z : Matrix (Fin s) (Fin s) ℝ) : ℝ := (Rᵀ*z*R) i j
    have hf : Continuous f := (continuous_apply j).comp ((continuous_apply i).comp
      (((continuous_const (y:=Rᵀ)).matrix_mul continuous_id).matrix_mul continuous_const))
    exact tendstoInMeasure_comp_continuousAt_const (h:=f) hf.continuousAt hG
  have hBi (i : Fin q) (j : Fin r) : ADFBoundedInProb P (fun n ω => B n ω i j) := by
    let f (z : Matrix (Fin s) (Fin s) ℝ) : ℝ := (Rᵀ*z*L) i j
    have hf : Continuous f := (continuous_apply j).comp ((continuous_apply i).comp
      (((continuous_const (y:=Rᵀ)).matrix_mul continuous_id).matrix_mul continuous_const))
    exact adf_boundedInProb_of_tendstoInMeasure
      (tendstoInMeasure_comp_continuousAt_const (h:=f) hf.continuousAt hG)
  have hInv (i j : Fin q) : ADFBoundedInProb P (fun n ω => (A n ω)⁻¹ i j) :=
    adf_boundedInProb_of_tendstoInMeasure
      (adf_matrix_inv_tendstoInMeasure (M:=A) (Q:=Rᵀ*C*R)
        ((Matrix.isUnit_iff_isUnit_det _).mp hR).ne_zero hAg i j)
  have hRInv (k : Fin s) (j : Fin q) : ADFBoundedInProb P (fun n ω => (R*(A n ω)⁻¹) k j) := by
    change ADFBoundedInProb P (fun n ω => ∑ i, R k i*((A n ω)⁻¹ i j))
    exact adf_boundedInProb_sum univ _ fun i _ => (hInv i j).const_mul (R k i)
  have hDc (k : Fin s) : ADFBoundedInProb P (fun n ω => D (G n ω) k j) := by
    change ADFBoundedInProb P (fun n ω => L k j-∑ i, (R*(A n ω)⁻¹) k i*B n ω i j)
    exact (adf_boundedInProb_const (L k j)).sub
      (adf_boundedInProb_sum univ _ fun i _ => (hRInv k i).mul (hBi i j))
  have hB : ADFBoundedInProb P (fun n ω => (K n ω*D (G n ω)) i j) := by
    simpa only [Matrix.mul_apply] using adf_boundedInProb_sum univ
      (fun k n ω => K n ω i k * D (G n ω) k j) (fun k _ => (hK i k).mul (hDc k))
  apply hB.mono
  filter_upwards [eventually_gt_atTop 0] with n hn
  apply ae_of_all
  intro ω
  apply le_of_eq
  apply congrArg abs
  let Y : Matrix (Fin n) (Fin 0) ℝ := 0
  have hS := congrArg (fun z : JohansenRawMomentBlocks r d 0 => z.2)
    (johansen_sample_remove_short_moments hn Y (W n ω) (X n ω) R L)
  change ((n:ℝ)⁻¹ • ((M n ω*X n ω)ᵀ*(M n ω*(W n ω*L)))) i j =
    (K n ω*D (G n ω)) i j
  have hEq : (n:ℝ)⁻¹ • ((M n ω*X n ω)ᵀ*(M n ω*(W n ω*L))) =
      K n ω*L-(K n ω*R)*(Rᵀ*G n ω*R)⁻¹*(Rᵀ*G n ω*L) := hS
  rw [hEq]
  simp only [D,Matrix.mul_sub,Matrix.mul_assoc]

end Hansen_METRICS.Ch16
