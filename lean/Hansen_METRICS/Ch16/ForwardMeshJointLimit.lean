import Hansen_METRICS.Ch16.ForwardApproximation

noncomputable section

open Filter MeasureTheory Set
open AsymptoticStatistics
open scoped ENNReal Topology

namespace Hansen_METRICS.Ch16

open scoped NNReal

set_option maxHeartbeats 2300000 in
/-- ECON Theorem 16.7. Convergence together holds for Borel metric readouts,
including the path paired with a finite-dimensional product. -/
theorem forward_mesh_converges_outer_borel {Ω D E : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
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
    (hLim.tendstoInDistribution hG).tendsto f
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
