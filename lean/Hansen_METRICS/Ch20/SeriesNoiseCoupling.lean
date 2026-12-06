import Hansen_METRICS.Ch20.SeriesCommonMassCoupling
import Hansen_METRICS.Ch20.SeriesSmoothingCouplingLift

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BoundedContinuousFunction

namespace Hansen_METRICS.Ch20

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E] [StandardBorelSpace E]

/-- ECON Result (20.21 Gaussian strong approximation for series process).
Add an independent noise with distribution γ, scaled by σ. -/
def seriesAddNoise (μ γ : Measure E) (σ : ℝ) : Measure E :=
  (μ.prod γ).map (fun z : E × E => z.1 + σ • z.2)

/-- ECON Result (20.21 Gaussian strong approximation for series process).
If the noisy laws are close in total variation then the original laws can
be coupled up to the marginal probabilities of large noise. -/
theorem series_coupling_of_noisy_discrepancy
    (μ ν γ : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure γ] (σ r : ℝ) {δ : ℝ≥0∞}
    (hTV : ∀ s : Set E, MeasurableSet s →
      (seriesAddNoise ν γ σ) s ≤ (seriesAddNoise μ γ σ) s + δ) :
    ∃ π : Measure (E × E), IsProbabilityMeasure π ∧ π.fst = μ ∧ π.snd = ν ∧
      π {z | 2*r ≤ dist z.1 z.2} ≤
        γ {g | r ≤ |σ| * ‖g‖} + δ + γ {g | r ≤ |σ| * ‖g‖} := by
  let F (z : E × E) := z.1 + σ • z.2
  have hF : Measurable F := by dsimp [F]; fun_prop
  let fL (z : E × E) := (z.1,F z)
  let fR (z : E × E) := (F z,z.1)
  have hL : Measurable fL := measurable_fst.prodMk hF
  have hR : Measurable fR := hF.prodMk measurable_fst
  let L := (μ.prod γ).map fL
  let R := (ν.prod γ).map fR
  let : IsProbabilityMeasure L := (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure R := (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure (seriesAddNoise μ γ σ) :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure (seriesAddNoise ν γ σ) :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  have hLf : L.fst = μ := by
    rw [show L = (μ.prod γ).map (fun z => (z.1,F z)) from rfl,
      Measure.fst_map_prodMk measurable_fst hF]
    exact Measure.fst_prod
  have hLs : L.snd = seriesAddNoise μ γ σ :=
    Measure.snd_map_prodMk measurable_fst hF
  have hRf : R.fst = seriesAddNoise ν γ σ :=
    Measure.fst_map_prodMk hF measurable_fst
  have hRs : R.snd = ν := by
    rw [show R = (ν.prod γ).map (fun z => (F z,z.1)) from rfl,
      Measure.snd_map_prodMk hF measurable_fst]
    exact Measure.fst_prod
  have hEqMeas : MeasurableSet {z : E × E | z.1 ≠ z.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  obtain ⟨J, hJ, hJf, hJs, hJtail⟩ := series_coupling_of_measure_discrepancy
    (seriesAddNoise μ γ σ) (seriesAddNoise ν γ σ) hTV hEqMeas
  let : IsProbabilityMeasure J := hJ
  obtain ⟨π, hπ, hπf, hπs, htail⟩ := series_lift_smoothed_coupling L J R
    (hLs.trans hJf.symm) (hJs.trans hRf.symm) r
  have hTailMeas : MeasurableSet {z : E × E | r ≤ dist z.1 z.2} :=
    measurableSet_le measurable_const (measurable_fst.dist measurable_snd)
  let N : Set E := {g | r ≤ |σ| * ‖g‖}
  have hN : MeasurableSet N :=
    measurableSet_le measurable_const (measurable_const.mul measurable_norm)
  have hDist (z : E × E) : dist (F z) z.1 = |σ| * ‖z.2‖ := by
    rw [dist_eq_norm]
    simp [F, norm_smul, Real.norm_eq_abs]
  have hLt : L {z | r ≤ dist z.1 z.2} = γ N := by
    change (μ.prod γ).map fL _ = _
    rw [Measure.map_apply hL hTailMeas]
    change (μ.prod γ) {z | r ≤ dist z.1 (F z)} = _
    simp_rw [dist_comm _ (F _), hDist]
    change (μ.prod γ) (Prod.snd ⁻¹' N) = γ N
    rw [← Measure.snd_apply hN, Measure.snd_prod]
  have hRt : R {z | r ≤ dist z.1 z.2} = γ N := by
    change (ν.prod γ).map fR _ = _
    rw [Measure.map_apply hR hTailMeas]
    change (ν.prod γ) {z | r ≤ dist (F z) z.1} = _
    simp_rw [hDist]
    change (ν.prod γ) (Prod.snd ⁻¹' N) = γ N
    rw [← Measure.snd_apply hN, Measure.snd_prod]
  rw [hLt, hRt] at htail
  exact ⟨π, hπ, hπf.trans hLf, hπs.trans hRs,
    htail.trans (add_le_add (add_le_add le_rfl hJtail) le_rfl)⟩

end Hansen_METRICS.Ch20
