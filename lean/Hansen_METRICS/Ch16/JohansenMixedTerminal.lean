import Hansen_METRICS.Ch16.ForwardProbabilityTransfer
import Hansen_METRICS.Ch16.TimeSeriesModels
import Hansen_PSE.Common.TendstoInMeasure

/-! Boundary terms in the mixed integrated-stationary sample moments. -/

noncomputable section

open Matrix Filter MeasureTheory ProbabilityTheory Hansen_PSE.Common
open AsymptoticStatistics
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. The endpoint product of the innovation random walk and a stationary
sequence, divided by sample size, vanishes in probability. -/
theorem johansen_mixed_terminal_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m d : ℕ} (e : VectorSeries Ω m)
    (V : VectorSeries Ω d) (hV : ∀ t : ℤ, IdentDistrib (V t) (V 0) P P)
    {ν : Measure (UnitPath m)} [IsProbabilityMeasure ν]
    (hF : WeakConvergesOuter (fun _ => P) (normalizedPartialSumPath e) ν) :
    TendstoInMeasure P (fun (n : ℕ) ω =>
      (n:ℝ)⁻¹ • Matrix.vecMulVec (vectorPartialSum e n ω).ofLp (V (n:ℤ) ω).ofLp)
      atTop (fun _ => 0) := by
  let X := normalizedPartialSumPath e
  let T (n : ℕ) (ω : Ω) := (Real.sqrt n)⁻¹ • V (n:ℤ) ω
  have hT : TendstoInMeasure P T atTop (fun _ => 0) := by
    rw [tendstoInMeasure_euclideanSpace_iff_coord]
    intro j
    simpa only [T,WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul,WithLp.ofLp_zero,Pi.zero_apply,Function.comp_apply,PiLp.proj_apply]
      using forward_identDistrib_divSqrt_tendstoInMeasure
        (fun n => (hV (n:ℤ)).comp (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable)
  have hP := forward_append_inMeasure hF hT
  let one : UnitTime := ⟨1,by simp [UnitTime]⟩
  let f (z : UnitPath m × EuclideanSpace ℝ (Fin d)) : Matrix (Fin m) (Fin d) ℝ :=
    fun i j => z.1 (one,i) * z.2.ofLp j
  have hf : Continuous f := by
    apply continuous_matrix
    intro i j
    exact ((lp.evalCLM ℝ (fun _ : UnitTime × Fin m => ℝ) ∞ (one,i)).continuous.comp
      continuous_fst).mul ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_snd)
  let G (p : UnitPath m) : UnitPath m × EuclideanSpace ℝ (Fin d) := (p,0)
  have hG : Measurable G := measurable_id.prodMk measurable_const
  let _ : IsProbabilityMeasure (ν.map G) :=
    (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).mpr inferInstance
  have hL := hP.continuous_comp hf
  have hMap : (ν.map G).map f = Measure.dirac (0 : Matrix (Fin m) (Fin d) ℝ) := by
    rw [Measure.map_map hf.measurable hG]
    have hZ : f ∘ G = fun _ => 0 := by
      funext p
      ext i j
      change p (one,i) * (0 : EuclideanSpace ℝ (Fin d)).ofLp j = 0
      simp
    rw [hZ,Measure.map_const,measure_univ,one_smul]
  rw [hMap] at hL
  have hEq (n : ℕ) (ω : Ω) :
      f (X n ω,T n ω) =
        (n:ℝ)⁻¹ • Matrix.vecMulVec (vectorPartialSum e n ω).ofLp (V (n:ℤ) ω).ofLp := by
    ext i j
    have hn : (seriesGridIndex n one).val = n := by simp [seriesGridIndex_val,one]
    change ((Real.sqrt n)⁻¹ * (vectorPartialSum e (seriesGridIndex n one).val ω).ofLp i) *
        ((Real.sqrt n)⁻¹ * (V (n:ℤ) ω).ofLp j) =
        (n:ℝ)⁻¹ * ((vectorPartialSum e n ω).ofLp i * (V (n:ℤ) ω).ofLp j)
    rw [hn, show (n:ℝ)⁻¹ = (Real.sqrt (n:ℝ))⁻¹ * (Real.sqrt (n:ℝ))⁻¹ by
      rw [← pow_two,inv_pow,Real.sq_sqrt (Nat.cast_nonneg n)]]
    ring
  exact TendstoInMeasure.congr_left
    (fun n => Eventually.of_forall (hEq n))
    (forward_tendstoInMeasure_of_outer_dirac (E := Matrix (Fin m) (Fin d) ℝ) hL)

end Hansen_METRICS.Ch16
