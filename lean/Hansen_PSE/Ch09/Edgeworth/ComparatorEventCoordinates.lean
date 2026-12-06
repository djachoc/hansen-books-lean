import Hansen_PSE.Ch09.Edgeworth.ActualLogWindow
import Hansen_PSE.Ch09.Edgeworth.OrthogonalGaussianLaw
import Hansen_PSE.Ch09.Edgeworth.CoordinateTaylor

noncomputable section

open Set MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. The scalar-conditional expression in the signed Gaussian-Hermite
comparison, with the orthogonal Gaussian law carried by the measure. -/
def edgeworthConditionalComparator {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin (d+1)))) (h : ℝ) (p : (Fin d → ℝ) × ℝ) : ℝ :=
  gaussianPDFReal 0 1 p.2 *
    (1+h*(edgeworthHermiteFirstSection μ p.1).eval p.2+
      h^2*(edgeworthHermiteSecondSection μ p.1).eval p.2)

private theorem edgeworth_gaussian_product_setIntegral {d : ℕ}
    (f : (Fin d → ℝ) × ℝ → ℝ) {S : Set ((Fin d → ℝ) × ℝ)} (hS : MeasurableSet S) :
    (∫ p in S, f p ∂((edgeworthOrthogonalGaussianLaw d).prod volume)) =
      ∫ p in S, edgeworthOrthogonalGaussianDensity p.1*f p
        ∂((volume : Measure (Fin d → ℝ)).prod (volume : Measure ℝ)) := by
  rw [← integral_indicator hS, edgeworth_integral_orthogonal_gaussian_product (S.indicator f)]
  rw [← integral_indicator hS]
  exact integral_congr_ae (Eventually.of_forall fun p => by
    by_cases hp : p ∈ S <;> simp [hp])

/-- PSE Theorem 9.11. The comparator used by the density and signed-event estimates is
exactly the product-coordinate conditional comparator on every event. -/
theorem edgeworth_comparator_event_coordinates {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin (d+1)))) (h : ℝ)
    {S : Set (EuclideanSpace ℝ (Fin (d+1)))} (hS : MeasurableSet S) :
    (∫ z in S, edgeworthHermiteComparator μ h z) =
      ∫ p in edgeworthJoinCoordinates d ⁻¹' S, edgeworthConditionalComparator μ h p
        ∂((edgeworthOrthogonalGaussianLaw d).prod volume) := by
  let J := edgeworthJoinCoordinates d
  have hJ : MeasurableSet (J ⁻¹' S) := J.measurable hS
  rw [edgeworth_gaussian_product_setIntegral _ hJ,← integral_indicator hS,
    ← (edgeworth_join_coordinates_preserves_volume d).integral_comp J.measurableEmbedding,
    ← integral_indicator hJ]
  exact integral_congr_ae (Eventually.of_forall fun p => by
    change S.indicator (edgeworthHermiteComparator μ h) (J p) =
      (J ⁻¹' S).indicator (fun p => edgeworthOrthogonalGaussianDensity p.1 *
        edgeworthConditionalComparator μ h p) p
    by_cases hp : p ∈ J ⁻¹' S
    · rw [indicator_of_mem hp,indicator_of_mem (show J p ∈ S from hp)]
      rcases p with ⟨y,t⟩
      rw [show J (y,t) = edgeworthJoinCoordinates d (y,t) from rfl,
        edgeworth_hermite_comparator_by_section]
      dsimp [edgeworthConditionalComparator]
      ring
    · rw [indicator_of_notMem hp,indicator_of_notMem (show J p ∉ S from hp)])

theorem edgeworth_abs_comparator_event_coordinates {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin (d+1)))) (h : ℝ)
    {S : Set (EuclideanSpace ℝ (Fin (d+1)))} (hS : MeasurableSet S) :
    (∫ z in S, |edgeworthHermiteComparator μ h z|) =
      ∫ p in edgeworthJoinCoordinates d ⁻¹' S, |edgeworthConditionalComparator μ h p|
        ∂((edgeworthOrthogonalGaussianLaw d).prod volume) := by
  let J := edgeworthJoinCoordinates d
  have hJ : MeasurableSet (J ⁻¹' S) := J.measurable hS
  rw [edgeworth_gaussian_product_setIntegral _ hJ,← integral_indicator hS,
    ← (edgeworth_join_coordinates_preserves_volume d).integral_comp J.measurableEmbedding,
    ← integral_indicator hJ]
  exact integral_congr_ae (Eventually.of_forall fun p => by
    change S.indicator (fun z => |edgeworthHermiteComparator μ h z|) (J p) =
      (J ⁻¹' S).indicator (fun p => edgeworthOrthogonalGaussianDensity p.1 *
        |edgeworthConditionalComparator μ h p|) p
    by_cases hp : p ∈ J ⁻¹' S
    · rw [indicator_of_mem hp,indicator_of_mem (show J p ∈ S from hp)]
      rcases p with ⟨y,t⟩
      rw [show J (y,t) = edgeworthJoinCoordinates d (y,t) from rfl,
        edgeworth_hermite_comparator_by_section, mul_assoc,abs_mul,
        abs_of_nonneg (edgeworth_orthogonal_gaussian_density_nonneg y)]
      rfl
    · rw [indicator_of_notMem hp,indicator_of_notMem (show J p ∉ S from hp)])

end Hansen_PSE.Ch09.SmoothEdgeworth
