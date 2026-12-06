import Hansen_METRICS.Ch16.IntegratedWoldFCLT
import Hansen_METRICS.Ch16.MartingaleFunctionalLimit

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Topology ENNReal Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.3. The integrated Wold process converges to Brownian
motion with its permanent innovation covariance. -/
theorem theorem_16_3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (Y e : VectorSeries Ω m)
    (D E : ℤ → TimeSeriesL2 P m) (θ : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (F : Filtration ℤ ‹MeasurableSpace Ω›) (hM : StationaryErgodicMDS P e F)
    (hA : Assumption16_1 D E θ) (hE : ∀ t, E t =ᵐ[P] e t)
    (hY : ∀ t, Measurable (Y t))
    (hDiff : ∀ t, D t =ᵐ[P] fun ω => Y t ω - Y (t-1) ω) :
    let T := ∑' j, θ j
    ∃ ν : Measure (UnitPath m),
      IsVectorBrownianPathLaw (T * innovationCrossMoment (E 0) (E 0) * Tᵀ) ν ∧
      WeakConvergesOuter (fun _ => P) (normalizedLevelPath Y) ν := by
  obtain ⟨ν, hLaw, hConv⟩ := theorem_16_1 e F hM
  exact integratedWold_from_brownianPartialSums Y e D E θ hA hE hY hDiff
    (stationaryMDS_lagZero_posSemidef hM) hLaw hConv

/-- ECON Theorem 16.3. Two path laws with the vector Brownian characterization
for the same covariance have the same finite coordinate laws. -/
theorem vectorBrownianPathLaw_map_coordinates_eq {m : ℕ}
    {Sigma : Matrix (Fin m) (Fin m) ℝ} {ν ν' : Measure (UnitPath m)}
    (hν : IsVectorBrownianPathLaw Sigma ν) (hν' : IsVectorBrownianPathLaw Sigma ν')
    {d : ℕ} (θ : Fin d → UnitTime × Fin m) :
    ν.map (finiteCoordinateProjection θ) = ν'.map (finiteCoordinateProjection θ) := by
  let full : UnitPath m → EuclideanSpace ℝ (Fin d × Fin m) :=
    fun p => WithLp.toLp 2 (fun ij : Fin d × Fin m => p ((fun i => (θ i).1) ij.1, ij.2))
  let sel : EuclideanSpace ℝ (Fin d × Fin m) → EuclideanSpace ℝ (Fin d) :=
    fun v => WithLp.toLp 2 (fun i => v.ofLp (i, (θ i).2))
  have hproj : (finiteCoordinateProjection θ : UnitPath m → EuclideanSpace ℝ (Fin d)) =
      sel ∘ full := by
    funext p
    rfl
  have hfull : Measurable full := by
    refine (MeasurableEquiv.toLp 2 (Fin d × Fin m → ℝ)).measurable.comp
      (Measurable.of_eval fun ij => ?_)
    exact (lp.evalCLM ℝ (fun _ : UnitTime × Fin m => ℝ) ∞
      ((θ ij.1).1, ij.2)).continuous.measurable
  have hsel : Measurable sel := by
    refine (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.comp
      (Measurable.of_eval fun i => ?_)
    exact (PiLp.continuous_apply 2 _ (i, (θ i).2)).measurable
  have h₁ : ν.map full = ν'.map full :=
    (hν.gaussian_marginals (fun i => (θ i).1)).trans
      (hν'.gaussian_marginals (fun i => (θ i).1)).symm
  rw [hproj, ← Measure.map_map hsel hfull, ← Measure.map_map hsel hfull, h₁]

/-- ECON Theorem 16.3. Outer weak convergence to one vector Brownian path law
transfers to every path law with the same Brownian characterization. -/
theorem weakConvergesOuter_vectorBrownian_transfer {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ}
    {Sigma : Matrix (Fin m) (Fin m) ℝ} {S : ℕ → Ω → UnitPath m}
    {ν ν' : Measure (UnitPath m)}
    (hν : IsVectorBrownianPathLaw Sigma ν) (hν' : IsVectorBrownianPathLaw Sigma ν')
    (h : WeakConvergesOuter (fun _ => P) S ν) :
    WeakConvergesOuter (fun _ => P) S ν' := by
  let _ : IsProbabilityMeasure ν := hν.probability
  let _ : IsProbabilityMeasure ν' := hν'.probability
  obtain ⟨hfdd, haec⟩ := (Hansen_PSE.Ch18.theorem_18_3 (fun _ => P) S ν hν.tight).1 h
  refine (Hansen_PSE.Ch18.theorem_18_3 (fun _ => P) S ν' hν'.tight).2 ⟨?_, haec⟩
  intro d θ
  rw [← vectorBrownianPathLaw_map_coordinates_eq hν hν' θ]
  exact hfdd θ

/-- ECON Theorem 16.3. The normalized level path converges to every path law
with the vector Brownian characterization for the covariance
`Θ(1) Σ Θ(1)ᵀ`. -/
theorem theorem_16_3_forall {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (Y e : VectorSeries Ω m)
    (D E : ℤ → TimeSeriesL2 P m) (θ : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (F : Filtration ℤ ‹MeasurableSpace Ω›) (hM : StationaryErgodicMDS P e F)
    (hA : Assumption16_1 D E θ) (hE : ∀ t, E t =ᵐ[P] e t)
    (hY : ∀ t, Measurable (Y t))
    (hDiff : ∀ t, D t =ᵐ[P] fun ω => Y t ω - Y (t-1) ω)
    (ν' : Measure (UnitPath m))
    (hν' : IsVectorBrownianPathLaw
      ((∑' j, θ j) * innovationCrossMoment (E 0) (E 0) * (∑' j, θ j)ᵀ) ν') :
    WeakConvergesOuter (fun _ => P) (normalizedLevelPath Y) ν' := by
  obtain ⟨ν, hν, hW⟩ := theorem_16_3 Y e D E θ F hM hA hE hY hDiff
  exact weakConvergesOuter_vectorBrownian_transfer hν hν' hW

end Hansen_METRICS.Ch16

