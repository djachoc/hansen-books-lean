import Hansen_METRICS.Ch16.ADFJointLimit
import Hansen_METRICS.Ch16.JohansenStationaryMoments
import Hansen_METRICS.Ch16.JohansenPredictableMoments
import Hansen_PSE.Common.TendstoInMeasure

/-! The stationary Gram and predictable cross block of the Johansen design. -/

noncomputable section

open Matrix Finset Filter MeasureTheory ProbabilityTheory Hansen_PSE.Common
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace Hansen_METRICS.Ch16

private theorem johansen_matrix_of_inMeasure {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {d m : ℕ} {A : ℕ → Ω → Fin d → Fin m → ℝ}
    {a : Fin d → Fin m → ℝ}
    (hA : TendstoInMeasure P A atTop (fun _ => a)) :
    TendstoInMeasure P (fun n ω => Matrix.of (A n ω)) atTop (fun _ => Matrix.of a) := by
  let F := Matrix (Fin d) (Fin m) ℝ
  let f (x : Fin d → Fin m → ℝ) : F := Matrix.of x
  have hf : Continuous f := continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply j).comp (continuous_apply i)
  exact @tendstoInMeasure_comp_continuousAt_const Ω ℕ (Fin d → Fin m → ℝ) F mΩ P
    inferInstance Matrix.instL2OpMetricSpace.toPseudoMetricSpace atTop A a f hf.continuousAt hA


/-- ECON Theorem 16.22. The stationary long design has its population Gram, and its normalized
cross moment with the next innovation converges to zero. Both conclusions
are for the same left-grid design and require only L². -/
theorem johansen_causal_stationary_sample_moments {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m d : ℕ} {e : VectorSeries Ω m}
    {F : Filtration ℤ mΩ} (hM : StationaryErgodicMDS P e F)
    (phi : (ℕ → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d))
    (hm : Measurable phi)
    (h₂ : MemLp (fun ω => phi (fun k : ℕ => e (-(k:ℤ)) ω)) 2 P) :
    let S (t : ℤ) (ω : Ω) := phi (fun k : ℕ => e (t-k) ω)
    let Y (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin d) ℝ :=
      fun t i => (S (t.val:ℤ) ω).ofLp i
    let E (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin m) ℝ :=
      fun t j => (e ((t.val:ℤ)+1) ω).ofLp j
    let C : Matrix (Fin d) (Fin d) ℝ := fun i j => ∫ ω, (S 0 ω).ofLp i * (S 0 ω).ofLp j ∂P
    TendstoInMeasure P (fun (n : ℕ) ω => ((n:ℝ)⁻¹ • ((Y n ω)ᵀ*(Y n ω)),
      (n:ℝ)⁻¹ • ((Y n ω)ᵀ*(E n ω)))) atTop (fun _ => (C,0)) := by
  intro S Y E C
  let u (t : ℤ) := e (t+1)
  have hu : StationaryErgodicMDS P u (adfShiftedFiltration F 1) :=
    adf_stationaryMDS_shift hM 1
  have hu₂ : MemLp (fun ω => phi (fun k : ℕ => u (-1-(k:ℤ)) ω)) 2 P := by
    simpa only [u,show ∀ k : ℕ, -1 - (k:ℤ) + 1 = - (k:ℤ) by intro k; omega] using h₂
  have hC := johansen_history_product_tendsto e hM.measurable hM.ergodic phi phi hm hm h₂ h₂
  have hCross := johansen_predictable_history_cross_tendsto hu phi hm hu₂
  have hc : TendstoInMeasure P
      (fun (n : ℕ) ω => (n:ℝ)⁻¹ • ((Y n ω)ᵀ*(Y n ω))) atTop (fun _ => C) := by
    have heq : (fun (n : ℕ) ω => (n:ℝ)⁻¹ • ((Y n ω)ᵀ*(Y n ω))) =
        (fun n ω i j => (n:ℝ)⁻¹ * ∑ k ∈ range n, (S (k:ℤ) ω).ofLp i*(S (k:ℤ) ω).ofLp j :
          ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) := by
      funext n ω
      ext i j
      simp only [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply]
      exact congrArg (fun x : ℝ => (n:ℝ)⁻¹*x)
        (Fin.sum_univ_eq_sum_range (fun t : ℕ => (S (t:ℤ) ω).ofLp i*(S (t:ℤ) ω).ofLp j) n)
    rw [heq]
    exact johansen_matrix_of_inMeasure hC
  have he : TendstoInMeasure P
      (fun (n : ℕ) ω => (n:ℝ)⁻¹ • ((Y n ω)ᵀ*(E n ω))) atTop (fun _ => 0) := by
    have heq : (fun (n : ℕ) ω => (n:ℝ)⁻¹ • ((Y n ω)ᵀ*(E n ω))) =
        (fun n ω i j => (n:ℝ)⁻¹ * ∑ k ∈ range n, (S (k:ℤ) ω).ofLp i*(u (k:ℤ) ω).ofLp j :
          ℕ → Ω → Matrix (Fin d) (Fin m) ℝ) := by
      funext n ω
      ext i j
      simp only [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply]
      exact congrArg (fun x : ℝ => (n:ℝ)⁻¹*x)
        (Fin.sum_univ_eq_sum_range (fun t : ℕ => (S (t:ℤ) ω).ofLp i*(u (t:ℤ) ω).ofLp j) n)
    rw [heq]
    have h := johansen_matrix_of_inMeasure hCross
    have hz : Matrix.of (0 : Fin d → Fin m → ℝ) = 0 := rfl
    rw [hz] at h
    refine TendstoInMeasure.congr_left ?_ h
    intro n
    apply ae_of_all
    intro ω
    ext i j
    simp only [Matrix.of_apply,S,u,
      show ∀ t k : ℕ, (t:ℤ)-1-(k:ℤ)+1 = (t:ℤ)-(k:ℤ) by intro t k; omega]
  exact tendstoInMeasure_prodMk_const hc he

end Hansen_METRICS.Ch16
