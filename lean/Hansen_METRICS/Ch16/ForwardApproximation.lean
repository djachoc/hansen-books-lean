import Hansen_METRICS.Ch16.ForwardSumCauchy
import StatLean.AsymptoticStatistics.ForMathlib.WeakConvergence.OuterFiniteProduct
import StatLean.AsymptoticStatistics.ForMathlib.WeakConvergence.OuterSlutsky
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! Transfer from jointly converging fixed-mesh readouts to a fine-mesh limit. -/

noncomputable section

open Filter MeasureTheory Set
open AsymptoticStatistics
open scoped ENNReal Topology

namespace Hansen_METRICS.Ch16

set_option maxHeartbeats 2300000 in
/-- Uniformly small mesh errors on the sample paths imply a probability limit
of the mesh readouts under the limiting law. -/
theorem forward_limit_in_measure {Ω D E : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    [PseudoMetricSpace D] [MetricSpace E] [CompleteSpace E] [Nonempty E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure D} [IsProbabilityMeasure ν]
    {Y : ℕ → Ω → D} (hY : WeakConvergesOuter (fun _ => P) Y ν)
    {G : ℕ → D → E} (hG : ∀ k, Continuous (G k)) (hGm : ∀ k, Measurable (G k))
    (hMeas : ∀ k n, Measurable (fun w => G k (Y n w)))
    {fine : ℕ → Ω → E}
    (hApprox : ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ N : ℕ, ∀ k : ℕ, N ≤ k → ∀ᶠ n in atTop,
      P {w | ε ≤ dist (fine n w) (G k (Y n w))} ≤ ENNReal.ofReal η) :
    ∃ J : D → E, AEStronglyMeasurable J ν ∧ TendstoInMeasure ν G atTop J := by
  apply exists_limit_of_cauchy_in_measure (fun k => (hGm k).aestronglyMeasurable)
  intro ε η hε hη
  obtain ⟨N,hN⟩ := hApprox (ε/4) (η/2) (by positivity) (by positivity)
  refine ⟨N, ?_⟩
  intro k l hk hl
  let g (z : D) := dist (G k z) (G l z)
  let gN (n : ℕ) (w : Ω) := g (Y n w)
  have hm : Measurable g := (hGm k).dist (hGm l)
  have hmn (n : ℕ) : Measurable (gN n) := (hMeas k n).dist (hMeas l n)
  have hD : WeakConverges (fun n => P.map (gN n)) (ν.map g) :=
    (weakConvergesOuter_of_measurable hmn).1
      (hY.map g ((hG k).dist (hG l)) hm.aemeasurable)
  let _ (n : ℕ) : IsProbabilityMeasure (P.map (gN n)) :=
    (Measure.isProbabilityMeasure_map_iff (hmn n).aemeasurable).2 inferInstance
  let _ : IsProbabilityMeasure (ν.map g) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  let ρn (n : ℕ) : ProbabilityMeasure ℝ := ⟨P.map (gN n), inferInstance⟩
  let ρ : ProbabilityMeasure ℝ := ⟨ν.map g, inferInstance⟩
  have hP : Tendsto ρn atTop (𝓝 ρ) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 hD
  have hbd : ∀ᶠ n in atTop, (P.map (gN n)) (Ioi (ε/2)) ≤ ENNReal.ofReal η := by
    filter_upwards [hN k hk,hN l hl] with n hn hm'
    rw [Measure.map_apply (hmn n) measurableSet_Ioi]
    let A := {w | ε/4 ≤ dist (fine n w) (G k (Y n w))}
    let B := {w | ε/4 ≤ dist (fine n w) (G l (Y n w))}
    have hSub : gN n ⁻¹' Ioi (ε/2) ⊆ A ∪ B := by
      intro w hw
      by_contra h
      have h₁ : dist (fine n w) (G k (Y n w)) < ε/4 :=
        lt_of_not_ge fun hle => h (Or.inl hle)
      have h₂ : dist (fine n w) (G l (Y n w)) < ε/4 :=
        lt_of_not_ge fun hle => h (Or.inr hle)
      have h₃ := dist_triangle_left (G k (Y n w)) (G l (Y n w)) (fine n w)
      change ε/2 < dist (G k (Y n w)) (G l (Y n w)) at hw
      linarith only [h₁,h₂,h₃,hw]
    refine (measure_mono hSub).trans ((measure_union_le A B).trans ((add_le_add hn hm').trans ?_))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hLim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hP
    (isOpen_Ioi (a := ε/2))
  calc
    _ ≤ ν (g ⁻¹' Ioi (ε/2)) := measure_mono fun w hw => by
      change ε/2 < g w
      exact (half_lt_self hε).trans_le hw
    _ = (ν.map g) (Ioi (ε/2)) := (Measure.map_apply hm measurableSet_Ioi).symm
    _ ≤ _ := hLim.trans (liminf_le_of_frequently_le' hbd.frequently)

open scoped NNReal

set_option maxHeartbeats 2300000 in
/-- Convergence together for finite-mesh forward sums in outer law. -/
theorem forward_mesh_converges_outer {Ω D E : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure D} [IsProbabilityMeasure ν]
    {G : ℕ → D → E} (hG : ∀ k, AEMeasurable (G k) ν)
    {J : D → E} (hJ : AEMeasurable J ν) (hLim : TendstoInMeasure ν G atTop J)
    {mesh : ℕ → ℕ → Ω → E} {fine : ℕ → Ω → E}
    (hMesh : ∀ k, WeakConvergesOuter (fun _ => P) (mesh k) (ν.map (G k)))
    (hApprox : ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ N : ℕ, ∀ k : ℕ, N ≤ k → ∀ᶠ n in atTop,
      P {w | ε ≤ dist (fine n w) (mesh k n w)} ≤ ENNReal.ofReal η) :
    WeakConvergesOuter (fun _ => P) fine (ν.map J) := by
  let _ : IsProbabilityMeasure (ν.map J) :=
    (Measure.isProbabilityMeasure_map_iff hJ).2 inferInstance
  apply weakConvergesOuter_of_lipschitz_readout
  intro f ⟨K,hK⟩
  let R (X : Ω → E) := (outerExpectation P
    (fun w => ENNReal.ofReal (f (X w) + ‖f‖))).toReal - ‖f‖
  have h₁ (k : ℕ) : Tendsto (fun n => R (mesh k n)) atTop (𝓝 (∫ z, f z ∂ν.map (G k))) := by
    simpa only [R, measure_univ, ENNReal.toReal_one, mul_one] using hMesh k f
  have h₂ := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1
    (hLim.tendstoInDistribution_of_aemeasurable hG hJ).tendsto f
  simp only [measure_univ, ENNReal.toReal_one, mul_one]
  change Tendsto (fun n => R (fine n)) atTop (𝓝 (∫ z, f z ∂ν.map J))
  apply Metric.tendsto_nhds.2
  intro ε hε
  let M : ℝ := (K : ℝ) + 2*‖f‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  let δ := ε / (4*M)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N,hN⟩ := hApprox δ δ hδ hδ
  obtain ⟨N',hN'⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 h₂ (ε/3) (by positivity))
  let k := max N N'
  have hk := hN' k (le_max_right _ _)
  change dist (∫ z, f z ∂ν.map (G k)) (∫ z, f z ∂ν.map J) < ε/3 at hk
  filter_upwards [hN k (le_max_left _ _),
    Metric.tendsto_nhds.1 (h₁ k) (ε/3) (by positivity)] with n hn hm
  have hMass : (P.outerMeasureStar {w | δ < dist (fine n w) (mesh k n w)}).toReal ≤ δ := by
    calc
      _ ≤ (ENNReal.ofReal δ).toReal := ENNReal.toReal_mono (by simp)
        ((outerMeasureStar_le_measure P _).trans
          ((measure_mono fun w hw => show δ ≤ dist (fine n w) (mesh k n w) from
            le_of_lt (show δ < dist (fine n w) (mesh k n w) from hw)).trans hn))
      _ = _ := ENNReal.toReal_ofReal hδ.le
  have hCompare := abs_outerReadout_diff_le_of_modulus P f (fine n) (mesh k n)
    (δ := δ) (η := (K:ℝ)*δ) (by positivity)
    (fun _ hw => hK.dist_le_mul_of_le hw)
  have hClose : dist (R (fine n)) (R (mesh k n)) ≤ ε/4 := by
    rw [Real.dist_eq, show R (fine n) - R (mesh k n) = _ from sub_sub_sub_cancel_right _ _ _]
    refine hCompare.trans ?_
    change (K:ℝ)*δ + 2*‖f‖*(P.outerMeasureStar {w | δ < dist (fine n w) (mesh k n w)}).toReal ≤ _
    calc
      _ ≤ (K:ℝ)*δ + 2*‖f‖*δ := by gcongr
      _ ≤ M*δ := by dsimp [M]; nlinarith only [hδ]
      _ = _ := by dsimp [δ]; field_simp [hM.ne']
  have ha := dist_triangle (R (fine n)) (R (mesh k n)) (∫ z, f z ∂ν.map J)
  have hb := dist_triangle (R (mesh k n)) (∫ z, f z ∂ν.map (G k)) (∫ z, f z ∂ν.map J)
  linarith only [ha,hb,hClose,hm,hk,hε]

end Hansen_METRICS.Ch16
