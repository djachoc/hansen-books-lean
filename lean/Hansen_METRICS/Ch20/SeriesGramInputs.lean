import Hansen_METRICS.Ch20.SeriesSampling
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix ENNReal Matrix.Norms.L2Operator MatrixOrder

namespace Hansen_METRICS.Ch20

variable {Ω Ξ S : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Ξ} [IsProbabilityMeasure μ]
    {k : ℕ → ℕ}

omit [IsProbabilityMeasure μ] in
/-- ECON Theorem 20.4. Every bounded basis coordinate is square-integrable
under the population law of the regressors. -/
theorem SeriesDesign.basis_coordinate_memLp (D : SeriesDesign Ω Ξ S P μ k)
    (d : ℕ) (j : Fin d) : MemLp (fun x => D.basis d x j) 2 (P.map D.regressor) := by
  have : IsProbabilityMeasure (P.map D.regressor) :=
    (Measure.isProbabilityMeasure_map_iff D.measurable_regressor.aemeasurable).2 inferInstance
  obtain ⟨C,hC⟩ := D.bounded_basis d j
  exact MemLp.of_bound
    ((measurable_pi_apply j).comp (D.measurable_basis d)).aestronglyMeasurable C
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hC x)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
/-- ECON Theorem 20.4. Whitening is a measurable transformation of each
measurable series basis. -/
theorem SeriesDesign.measurable_whitened_basis (D : SeriesDesign Ω Ξ S P μ k) (d : ℕ) :
    Measurable (whitenedSeries (P.map D.regressor) (D.basis d)) := by
  let A := (CFC.sqrt (seriesGram (P.map D.regressor) (D.basis d)))⁻¹
  exact ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous.measurable.comp
    (PiLp.continuous_toLp 2 (β := fun _ : Fin d => ℝ)).measurable).comp
    (D.measurable_basis d)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
private theorem range_norm_whitened_basis_bddAbove (D : SeriesDesign Ω Ξ S P μ k) (d : ℕ) :
    BddAbove (range (fun x => ‖whitenedSeries (P.map D.regressor) (D.basis d) x‖)) := by
  choose C hC using D.bounded_basis d
  let A := (CFC.sqrt (seriesGram (P.map D.regressor) (D.basis d)))⁻¹
  let B := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  refine ⟨‖B‖ * Real.sqrt (∑ j : Fin d, (C j)^2), ?_⟩
  rintro _ ⟨x,rfl⟩
  have hX : ‖WithLp.toLp 2 (D.basis d x)‖ ≤ Real.sqrt (∑ j : Fin d, (C j)^2) := by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum (fun a _ => ?_))
    have habs : |D.basis d x a| ≤ |C a| := (hC a x).trans (le_abs_self _)
    exact sq_le_sq.mpr (by simpa only [WithLp.ofLp_toLp, Real.norm_eq_abs, abs_abs] using habs)
  change ‖B (WithLp.toLp 2 (D.basis d x))‖ ≤ _
  exact (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left hX (norm_nonneg _))

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
/-- ECON Theorem 20.4. The leverage envelope bounds the norm of the
whitened basis at every point of the regressor space. -/
theorem SeriesDesign.norm_whitened_basis_le_envelope (D : SeriesDesign Ω Ξ S P μ k)
    (d : ℕ) (x : S) :
    ‖whitenedSeries (P.map D.regressor) (D.basis d) x‖ ≤
      seriesEnvelope (P.map D.regressor) (D.basis d) :=
  le_csSup (range_norm_whitened_basis_bddAbove D d) (mem_range_self x)

omit [IsProbabilityMeasure μ] in
/-- ECON Theorem 20.4. The finite block of whitened observations has
independent coordinates indexed by draw and a common isotropic law. -/
theorem SeriesDesign.whitened_inputs (D : SeriesDesign Ω Ξ S P μ k)
    (hA : Assumption20_1 (P.map D.regressor) k D.basis) (n : ℕ) :
    let X (i : Fin n) (ξ : Ξ) := whitenedSeries (P.map D.regressor) (D.basis (k n))
      (D.regressor (D.draw i ξ))
    (∀ i, Measurable (X i)) ∧ iIndepFun X μ ∧
      (∀ i ξ, ‖X i ξ‖ ≤ seriesEnvelope (P.map D.regressor) (D.basis (k n))) ∧
      ∀ i j l, (∫ ξ, (X i ξ).ofLp j * (X i ξ).ofLp l ∂μ) =
        (1 : Matrix (Fin (k n)) (Fin (k n)) ℝ) j l := by
  dsimp only
  let W := whitenedSeries (P.map D.regressor) (D.basis (k n))
  have hm := (D.measurable_whitened_basis (k n)).comp D.measurable_regressor
  have hW := whitenedSeries_orthonormal (hA.positiveGram (k n)) (D.basis_coordinate_memLp (k n))
  refine ⟨fun i => hm.comp (D.measurable_draw i), ?_, fun _ _ =>
    D.norm_whitened_basis_le_envelope _ _, ?_⟩
  · exact (D.independent_draws.precomp Fin.val_injective).comp (fun _ => W ∘ D.regressor) (fun _ => hm)
  · intro i j l
    have hRead : Measurable (fun x : S => (W x).ofLp j * (W x).ofLp l) :=
      (((EuclideanSpace.proj j).continuous.measurable).comp
        (D.measurable_whitened_basis _)).mul
      (((EuclideanSpace.proj l).continuous.measurable).comp
        (D.measurable_whitened_basis _))
    let q (x : S) := (W x).ofLp j * (W x).ofLp l
    calc
      _ = ∫ x, (q ∘ D.regressor) x ∂(μ.map (D.draw i)) :=
        (integral_map (D.measurable_draw i).aemeasurable
          (hRead.comp D.measurable_regressor).aestronglyMeasurable).symm
      _ = ∫ x, q x ∂(P.map D.regressor) := by
        rw [D.population_law]
        exact (integral_map D.measurable_regressor.aemeasurable hRead.aestronglyMeasurable).symm
      _ = _ := congrFun (congrFun hW j) l

end Hansen_METRICS.Ch20



