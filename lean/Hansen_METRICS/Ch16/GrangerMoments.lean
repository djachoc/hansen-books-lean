import Hansen_METRICS.Ch16.GrangerFilter
import Hansen_METRICS.Ch16.ARMALongRunCovariance
import Mathlib.Probability.Process.FiniteDimensionalLaws

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Matrix Filter MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal RealInnerProductSpace

namespace Hansen_METRICS.Ch16

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}

def grangerMeanCoordinate [IsFiniteMeasure P] (i : Fin m) :
    TimeSeriesL2 P m →L[ℝ] ℝ :=
  (innerSLFlip ℝ ((memLp_const (μ := P) (p := 2) (1 : ℝ)).toLp (fun _ => 1))).comp
    ((PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin m => ℝ) i).compLpL 2 P)

theorem granger_mean_coordinate [IsFiniteMeasure P] (i : Fin m) (X : TimeSeriesL2 P m) :
    grangerMeanCoordinate (P := P) i X = (∫ ω, X ω ∂P).ofLp i := by
  let L := PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin m => ℝ) i
  have hXi : Integrable (fun ω => X ω) P := (Lp.memLp X).integrable (by norm_num)
  change ⟪L.compLpL 2 P X, (memLp_const (μ := P) (p := 2) (1 : ℝ)).toLp
    (fun _ => (1 : ℝ))⟫ = L (∫ ω, X ω ∂P)
  rw [MeasureTheory.L2.inner_def, ← L.integral_comp_comm hXi]
  apply integral_congr_ae
  filter_upwards [ContinuousLinearMap.coeFn_compLpL L X,
    (memLp_const (μ := P) (p := 2) (1 : ℝ)).coeFn_toLp] with ω h₁ h₂
  simp only [Real.inner_apply, h₁, h₂, mul_one]

theorem granger_filter_mean_zero [IsFiniteMeasure P] {U e : ℤ → TimeSeriesL2 P m}
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ}
    (he : ∀ t, (∫ ω, e t ω ∂P) = 0)
    (hRep : ∀ t : ℤ, HasSum (fun n : ℕ => woldApply (A n) (e (t-n))) (U t)) :
    ∀ t, (∫ ω, U t ω ∂P) = 0 := by
  intro t
  apply PiLp.ext
  intro i
  change (∫ ω, U t ω ∂P).ofLp i = 0
  rw [← granger_mean_coordinate]
  have h := (hRep t).mapL (grangerMeanCoordinate (P := P) i)
  have hzero (n : ℕ) :
      grangerMeanCoordinate (P := P) i (woldApply (A n) (e (t - (n : ℤ)))) = 0 := by
    rw [granger_mean_coordinate]
    let L := Matrix.toEuclideanCLM (𝕜 := ℝ) (A n)
    have hEq : (∫ ω, woldApply (A n) (e (t - (n : ℤ))) ω ∂P) =
        ∫ ω, L (e (t - (n : ℤ)) ω) ∂P :=
      integral_congr_ae (L.coeFn_compLp (e (t - (n : ℤ))))
    rw [hEq, L.integral_comp_comm ((Lp.memLp _).integrable (by norm_num)), he, map_zero]
    rfl
  simpa only [hzero, tsum_zero] using h.tsum_eq.symm

private theorem granger_vector_coordinate_aemeasurable (U : TimeSeriesL2 P m) (i : Fin m) :
    AEMeasurable (fun ω => (U ω).ofLp i) P :=
  (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin m => ℝ) i).continuous.measurable.comp_aemeasurable
    (Lp.aestronglyMeasurable U).aemeasurable

set_option maxHeartbeats 1000000 in
/-- ECON Theorem 16.18. An affine transformation of a stationary square-integrable vector series
has a shift-invariant path law, including for almost-everywhere versions. -/
theorem granger_affine_path_stationary [IsProbabilityMeasure P]
    (U : ℤ → TimeSeriesL2 P m) (hU : StrictStationaryL2 U)
    (Z : VectorSeries Ω m) (F : Matrix (Fin m) (Fin m) ℝ) (c : EuclideanSpace ℝ (Fin m))
    (hEq : ∀ t, Z t =ᵐ[P] fun ω => (Matrix.toEuclideanCLM (𝕜 := ℝ) F) (U t ω) + c) :
    MeasurePreserving seriesTimeShift (timeSeriesLaw P Z) (timeSeriesLaw P Z) := by
  let W (t : ℤ) (ω : Ω) := (Z t ω).ofLp
  have hW (t : ℤ) : AEMeasurable (W t) P := by
    apply AEMeasurable.of_eval
    intro i
    let L := Matrix.toEuclideanCLM (𝕜 := ℝ) F
    let proj := PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin m => ℝ) i
    have hL : AEMeasurable (fun ω => L (U t ω) + c) P :=
      (L.continuous.measurable.comp_aemeasurable (Lp.aestronglyMeasurable (U t)).aemeasurable).add
        aemeasurable_const
    refine (proj.continuous.measurable.comp_aemeasurable hL).congr ?_
    filter_upwards [hEq t] with ω hw
    exact congrArg (fun u : EuclideanSpace ℝ (Fin m) => u.ofLp i) hw.symm
  have hShift : Measurable (seriesTimeShift (m := m)) := by
    apply Measurable.of_eval
    intro t
    exact measurable_pi_apply (t+1)
  refine ⟨hShift, ?_⟩
  unfold timeSeriesLaw
  rw [hShift.aemeasurable.map_map_of_aemeasurable (AEMeasurable.of_eval hW)]
  change P.map (fun ω (t : ℤ) => W (t+1) ω) = P.map (fun ω (t : ℤ) => W t ω)
  apply (map_eq_iff_forall_finset_map_restrict_eq (AEMeasurable.of_eval fun t => hW (t+1))
    (AEMeasurable.of_eval hW)).mpr
  intro I
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let time (i : Fin (Fintype.card I)) : ℤ := (e.symm i).val
  let a (x : Fin (Fintype.card I) → Fin m → ℝ) (t : I) :=
    fun j => (F *ᵥ x (e t)) j + c.ofLp j
  have ha : Measurable a := by
    apply Measurable.of_eval
    intro t
    apply Measurable.of_eval
    intro j
    dsimp only [a, Matrix.mulVec, dotProduct]
    exact (Finset.measurable_sum _ (fun k _ => measurable_const.mul
      ((measurable_pi_apply k).comp (measurable_pi_apply (e t))))).add_const _
  let law (k : ℤ) (ω : Ω) (i : Fin (Fintype.card I)) := (U (time i+k) ω).ofLp
  have hLaw (k : ℤ) : AEMeasurable (law k) P :=
    AEMeasurable.of_eval fun i => AEMeasurable.of_eval fun j => granger_vector_coordinate_aemeasurable _ j
  have hmap (k : ℤ) :
      P.map (fun ω => I.restrict (fun t => W (t+k) ω)) = (P.map (law k)).map a := by
    rw [ha.aemeasurable.map_map_of_aemeasurable (hLaw k)]
    apply Measure.map_congr
    have hAll : ∀ᵐ ω ∂P, ∀ t : I, Z (t.val+k) ω =
        (Matrix.toEuclideanCLM (𝕜 := ℝ) F) (U (t.val+k) ω) + c :=
      ae_all_iff.mpr fun t => hEq (t.val+k)
    filter_upwards [hAll] with ω hω
    funext t j
    change (Z (t.val+k) ω).ofLp j = (F *ᵥ (U (time (e t)+k) ω).ofLp) j + c.ofLp j
    rw [hω t]
    simp only [time, Equiv.symm_apply_apply, PiLp.add_apply, Matrix.ofLp_toEuclideanCLM]
  have h := hU time 1
  have hz : P.map (law 1) = P.map (law 0) := by
    simpa only [law, Int.add_zero] using h
  calc
    _ = (P.map (law 1)).map a := hmap 1
    _ = (P.map (law 0)).map a := congrArg (fun p : Measure _ => p.map a) hz
    _ = _ := by simpa only [Int.add_zero] using (hmap 0).symm

end Hansen_METRICS.Ch16
