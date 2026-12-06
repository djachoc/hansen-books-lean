import Hansen_METRICS.Ch16.EngleGrangerTrimmedLevelGrid

noncomputable section

open Filter MeasureTheory
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Topology ENNReal

namespace Hansen_METRICS.Ch16

def engleGrangerLevelAtZero : UnitTime := ⟨0, by constructor <;> norm_num⟩
def engleGrangerLevelAtOne : UnitTime := ⟨1, by constructor <;> norm_num⟩

/-- The squared endpoint change entering the integrated residual score. -/
def engleGrangerPathEndpointChange (p : UnitPath 1) : ℝ :=
  p (engleGrangerLevelAtOne,0)^2-p (engleGrangerLevelAtZero,0)^2

theorem engleGranger_path_endpoint_change_continuous :
    Continuous engleGrangerPathEndpointChange := by
  have h (t : UnitTime) : Continuous (fun p : UnitPath 1 => p (t,0)) :=
    (lp.evalCLM ℝ (fun _ : UnitTime × Fin 1 => ℝ) ∞ (t,0)).continuous
  exact ((h engleGrangerLevelAtOne).pow 2).sub ((h engleGrangerLevelAtZero).pow 2)

private theorem egTrimmedLevelGrid_continuous (n q : ℕ) :
    Continuous (engleGrangerTrimmedLevelGrid n q) := by
  unfold engleGrangerTrimmedLevelGrid
  apply continuous_const.mul
  apply continuous_finsetSum
  intro i _
  exact (lp.evalCLM ℝ (fun _ : UnitTime × Fin 1 => ℝ) ∞
    (levelGridTime n (q+i),0)).continuous.pow 2

/-- ECON Theorem 16.20. Jointly with a finite-dimensional first-stage
direction, the fitted level energy and score endpoint change have the
continuous-path readouts. -/
theorem engleGranger_joint_level_path_readout_weak {Ω D : Type*} [MeasurableSpace Ω]
    [MeasurableSpace D] [PseudoMetricSpace D] [SecondCountableTopology D] [BorelSpace D]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure (D × UnitPath 1)} [IsProbabilityMeasure ν]
    {X : ℕ → Ω → D × UnitPath 1} (hX : WeakConvergesOuter (fun _ => P) X ν)
    (hMe : ∀ n, Measurable (X n))
    (hC : ∀ᵐ x ∂ν, Continuous (fun t : UnitTime => x.2 (t,0)))
    (q : ℕ → ℕ) (hq : Tendsto (fun n : ℕ => (q n:ℝ)/n) atTop (𝓝 0)) :
    let F (n : ℕ) (z : D × UnitPath 1) :=
      (z.1,engleGrangerPathEndpointChange z.2,engleGrangerTrimmedLevelGrid n (q n) z.2)
    let G (z : D × UnitPath 1) :=
      (z.1,engleGrangerPathEndpointChange z.2,scalarPathSquareIntegral z.2)
    AEMeasurable G ν ∧ WeakConvergesOuter (fun _ => P) (fun n => F n ∘ X n) (ν.map G) := by
  intro F G
  have hF (n : ℕ) : Continuous (F n) := by
    exact continuous_fst.prodMk ((engleGranger_path_endpoint_change_continuous.comp continuous_snd).prodMk
      ((egTrimmedLevelGrid_continuous n (q n)).comp continuous_snd))
  have hVar : ∀ᵐ z ∂ν, ∀ (n : ℕ → ℕ) (x : ℕ → D × UnitPath 1), Tendsto n atTop atTop →
      Tendsto x atTop (𝓝 z) → Tendsto (fun k => F (n k) (x k)) atTop (𝓝 (G z)) := by
    filter_upwards [hC] with z hz n x hn hx
    have hp : Tendsto (fun k => (x k).2) atTop (𝓝 z.2) := continuous_snd.continuousAt.tendsto.comp hx
    have hW := engleGranger_trimmed_level_grid_tendsto hn (hq.comp hn) hp hz
    exact (continuous_fst.continuousAt.tendsto.comp hx).prodMk_nhds
      ((engleGranger_path_endpoint_change_continuous.continuousAt.tendsto.comp hp).prodMk_nhds hW)
  have hG : AEMeasurable G ν := by
    apply aemeasurable_of_tendsto_metrizable_ae atTop (f := F)
      (fun n => (hF n).measurable.aemeasurable)
    filter_upwards [hVar] with z hz
    exact hz id (fun _ => z) tendsto_id tendsto_const_nhds
  exact ⟨hG,outer_weakConverges_varying_readout hX hG
    (fun n => (hF n).measurable.comp (hMe n)) (Eventually.of_forall fun _ => EventuallyEq.rfl) hVar⟩

end Hansen_METRICS.Ch16
