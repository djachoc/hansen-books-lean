import Hansen_PSE.Ch09.Edgeworth.ComparatorEventCoordinates

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace Hansen_PSE.Ch09.SmoothEdgeworth

theorem edgeworth_join_coordinates_norm_lower {d : ℕ} (y : Fin d → ℝ) (t : ℝ) :
    |t| ≤ ‖edgeworthJoinCoordinates d (y,t)‖ ∧ ‖y‖ ≤ ‖edgeworthJoinCoordinates d (y,t)‖ := by
  let J := edgeworthJoinCoordinates d (y,t)
  have hSq : ‖J‖^2 = t^2 + ∑ i, (y i)^2 := edgeworth_join_coordinates_norm_square y t
  have hT : t^2 ≤ ‖J‖^2 := by
    rw [hSq]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)
  constructor
  · nlinarith [abs_nonneg t,norm_nonneg J,sq_abs t]
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg J)).2
    intro i
    have hYi : (y i)^2 ≤ (∑ j, (y j)^2) :=
      Finset.single_le_sum (f := fun j => (y j)^2) (fun _ _ => by positivity) (Finset.mem_univ i)
    have hyi : (y i)^2 ≤ ‖J‖^2 := hYi.trans (by rw [hSq]; exact le_add_of_nonneg_left (sq_nonneg t))
    rw [Real.norm_eq_abs]
    nlinarith [abs_nonneg (y i),norm_nonneg J,sq_abs (y i)]

/-- PSE Theorem 9.11. The log-window tail bound for the signed comparator also controls
every point outside the rectangle used by the curved-boundary proof. -/
theorem edgeworth_conditional_comparator_rectangle_tail
    {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin (d+1)))) :
    let R := fun n : ℕ => Real.sqrt (8*Real.log ((n : ℝ)+1))
    let ν := edgeworthOrthogonalGaussianLaw d
    Tendsto (fun n : ℕ => (n : ℝ) *
      ∫ p in ({y : Fin d → ℝ | ‖y‖ < R n} ×ˢ Icc (-(R n+1)) (R n+1))ᶜ,
        |edgeworthConditionalComparator μ (Real.sqrt (n : ℝ))⁻¹ p| ∂(ν.prod volume))
      atTop (𝓝 0) := by
  intro R ν
  let J := edgeworthJoinCoordinates d
  let S := fun n : ℕ => {z : EuclideanSpace ℝ (Fin (d+1)) | R n ≤ ‖z‖}
  let Q := fun n : ℕ => ({y : Fin d → ℝ | ‖y‖ < R n} ×ˢ Icc (-(R n+1)) (R n+1))ᶜ
  have hS (n : ℕ) : MeasurableSet (S n) := measurableSet_le measurable_const measurable_norm
  have hQ (n : ℕ) : Q n ⊆ J ⁻¹' (S n) := by
    intro p hp
    rcases p with ⟨y,t⟩
    have hJ := edgeworth_join_coordinates_norm_lower y t
    change R n ≤ ‖J (y,t)‖
    by_cases hy : R n ≤ ‖y‖
    · exact hy.trans hJ.2
    · have ht : t ∉ Icc (-(R n+1)) (R n+1) := fun ht => hp ⟨lt_of_not_ge hy,ht⟩
      have htAbs : R n ≤ |t| := by
        by_contra! htAbs
        exact ht ⟨by linarith [neg_le_abs t],by linarith [le_abs_self t]⟩
      exact htAbs.trans hJ.1
  have hTail := edgeworth_hermite_comparator_log_tail μ
  apply squeeze_zero' (Eventually.of_forall fun n =>
    mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun _ => abs_nonneg _)) _ hTail
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  let h := (Real.sqrt (n : ℝ))⁻¹
  let f : (Fin d → ℝ) × ℝ → ℝ := fun p => |edgeworthConditionalComparator μ h p|
  change (n : ℝ)*(∫ p in Q n, f p ∂(ν.prod volume)) ≤
    (n : ℝ)*(∫ z in S n, |edgeworthHermiteComparator μ h z|)
  rw [edgeworth_abs_comparator_event_coordinates μ h (hS n)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  have hI : Integrable f (ν.prod volume) := by
    have hC : Measurable (fun y : Fin d → ℝ => ENNReal.ofReal (edgeworthOrthogonalGaussianDensity y)) :=
      (edgeworth_orthogonal_gaussian_density_continuous d).measurable.ennreal_ofReal
    have hMF : Measurable (fun p : (Fin d → ℝ) × ℝ =>
        ENNReal.ofReal (edgeworthOrthogonalGaussianDensity p.1)) := hC.comp measurable_fst
    dsimp only [ν]
    rw [edgeworthOrthogonalGaussianLaw,prod_withDensity_left hC]
    apply (integrable_withDensity_iff_integrable_smul' hMF
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).2
    simp only [ENNReal.toReal_ofReal,edgeworth_orthogonal_gaussian_density_nonneg,smul_eq_mul]
    have hPoint (p : (Fin d → ℝ) × ℝ) :
        edgeworthOrthogonalGaussianDensity p.1*f p = |edgeworthHermiteComparator μ h (J p)| := by
      rcases p with ⟨y,t⟩
      change edgeworthOrthogonalGaussianDensity y*|edgeworthConditionalComparator μ h (y,t)| =
        |edgeworthHermiteComparator μ h (edgeworthJoinCoordinates d (y,t))|
      rw [edgeworth_hermite_comparator_by_section,mul_assoc,abs_mul,
        abs_of_nonneg (edgeworth_orthogonal_gaussian_density_nonneg y)]
      rfl
    simp_rw [hPoint]
    exact (((edgeworth_join_coordinates_preserves_volume d).integrable_comp_emb
      J.measurableEmbedding).2 (by simpa only [Real.norm_eq_abs] using
        (edgeworth_hermite_comparator_integrable μ h).norm))
  exact setIntegral_mono_set hI.integrableOn (Eventually.of_forall fun _ => abs_nonneg _)
    (Eventually.of_forall (hQ n))

end Hansen_PSE.Ch09.SmoothEdgeworth
