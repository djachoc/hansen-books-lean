import Hansen_PSE.Ch09.Edgeworth.NormalizedSumDensityExpansion
import Hansen_PSE.Ch09.Edgeworth.ComparatorHermiteDensity
import Hansen_PSE.Ch09.Edgeworth.HermiteEnvelope
import Hansen_PSE.Ch09.Edgeworth.UniformCDFTransfer

noncomputable section

open Filter Set MeasureTheory ProbabilityTheory StatLean.HypothesisTesting Polynomial Complex
open scoped Topology InnerProductSpace ENNReal

namespace Hansen_PSE.Ch09.SmoothEdgeworth

theorem edgeworth_hermite_density_integrable {ι : Type*} [Fintype ι] (k : ι → ℕ) :
    Integrable (edgeworthHermiteDensity k) := by
  have hPDF : Continuous (gaussianPDFReal 0 1) := by
    unfold gaussianPDFReal
    fun_prop
  have hHe (j : ℕ) : Continuous (fun x : ℝ => aeval x (hermite j)) := by
    simpa [Polynomial.aeval_def,Polynomial.eval_map] using
      ((hermite j).map (Int.castRingHom ℝ)).continuous
  have hF : Continuous (edgeworthHermiteDensity k) := by
    unfold edgeworthHermiteDensity
    fun_prop
  obtain ⟨C,hC,h⟩ := edgeworth_hermite_density_envelope k
  have hDom := edgeworth_integrable_polynomial_gaussian_radial
    (μ := (volume : Measure (EuclideanSpace ℝ ι))) (by norm_num : 0 < (1/2 : ℝ)) (∑ i, k i)
  exact (hDom.const_mul C).mono' hF.aestronglyMeasurable
    (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using h x)

theorem edgeworth_hermite_comparator_integrable
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure (EuclideanSpace ℝ ι)) (h : ℝ) :
    Integrable (edgeworthHermiteComparator μ h) := by
  unfold edgeworthHermiteComparator
  apply integrable_finsetSum
  intro i _
  apply Integrable.const_mul
  exact edgeworth_hermite_density_integrable _

theorem edgeworth_gaussian_mixture_integrable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure E} [IsFiniteMeasure μ] {b : ℝ} (hb : 0 < b) :
    Integrable (edgeworthMixtureDensity μ (edgeworthGaussianKernel b)) := by
  let : IsProbabilityMeasure (edgeworthGaussianSmoothingLaw (E := E) b) :=
    edgeworth_gaussian_smoothing_law_isProbability hb
  have h₀ : 0 ≤ᵐ[volume] edgeworthMixtureDensity μ (edgeworthGaussianKernel b) := by
    exact Eventually.of_forall fun x => integral_nonneg fun y => by
      unfold edgeworthGaussianKernel
      positivity
  have hCont : Continuous (fun p : E × E => edgeworthGaussianKernel b (p.1-p.2)) := by
    unfold edgeworthGaussianKernel
    fun_prop
  have hM : AEStronglyMeasurable (edgeworthMixtureDensity μ (edgeworthGaussianKernel b)) volume :=
    (hCont.stronglyMeasurable.integral_prod_right' (ν := μ)).aestronglyMeasurable
  apply (lintegral_ofReal_ne_top_iff_integrable hM h₀).1
  rw [← Measure.restrict_univ (μ := (volume : Measure E)),← withDensity_apply _ MeasurableSet.univ,
    ← edgeworth_gaussian_smoothed_law_density hb]
  exact measure_ne_top _ _

/-- PSE Theorem 9.11. The actual smoothed iid sum and the exact signed Gaussian-Hermite
comparator differ by a single o(n⁻¹) bound valid for every measurable
event. The smooth sublevel event can depend on sample size and cutoff. -/
theorem edgeworth_smoothed_sum_uniform_signed_events
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → EuclideanSpace ℝ ι}
    (hInd : iIndepFun X P) (hId : ∀ i : ℕ, IdentDistrib (X i) (X 0) P P)
    (hMom : ∀ j ≤ 4, Integrable (fun x : EuclideanSpace ℝ ι => ‖x‖^j) (P.map (X 0)))
    (hLp₃ : MemLp id 3 (P.map (X 0)))
    (hI₁ : ∀ t : EuclideanSpace ℝ ι, Integrable (fun x => ⟪t,x⟫_ℝ) (P.map (X 0)))
    (hMean : ∀ t : EuclideanSpace ℝ ι, (∫ x, ⟪t,x⟫_ℝ ∂(P.map (X 0))) = 0)
    (hI₂ : ∀ t v : EuclideanSpace ℝ ι,
      Integrable (fun x => ⟪t,x⟫_ℝ*⟪v,x⟫_ℝ) (P.map (X 0)))
    (hIso : ∀ t v : EuclideanSpace ℝ ι,
      (∫ x, ⟪t,x⟫_ℝ*⟪v,x⟫_ℝ ∂(P.map (X 0))) = ⟪t,v⟫_ℝ)
    (hCramer : VecCramerCondition (P.map (X 0))) :
    let T := fun n : ℕ => P.map (fun x => ∑ i ∈ Finset.range n,
      edgeworthClippedNormalizedRow n (X i x))
    let b := fun n : ℕ => (edgeworthSmoothingBandwidth n)^2/2
    ∃ e : ℕ → ℝ, Tendsto (fun n : ℕ => (n : ℝ)*e n) atTop (𝓝 0) ∧
      ∀ n : ℕ, 0 < n → ∀ S : Set (EuclideanSpace ℝ ι), MeasurableSet S →
        |(T n ∗ edgeworthGaussianSmoothingLaw (b n)).real S -
          (∫ x in S, edgeworthHermiteComparator (P.map (X 0)) (Real.sqrt (n : ℝ))⁻¹ x)| ≤ e n := by
  intro T b
  let μ := P.map (X 0)
  let g := fun (n : ℕ) (x : EuclideanSpace ℝ ι) =>
    (edgeworthCharacteristicInversion (fun t => edgeworthComplexTwoTerms μ id n t 0 0) x).re
  let f := fun n => edgeworthMixtureDensity (T n) (edgeworthGaussianKernel (b n))
  have hTmeas (n : ℕ) : AEMeasurable (fun x => ∑ i ∈ Finset.range n,
      edgeworthClippedNormalizedRow n (X i x)) P := by
    apply Finset.aemeasurable_fun_sum
    intro i _
    exact (edgeworth_measurable_clipped_normalized_row n).comp_aemeasurable (hId i).aemeasurable_fst
  let (n : ℕ) : IsProbabilityMeasure (T n) :=
    (Measure.isProbabilityMeasure_map_iff (hTmeas n)).2 inferInstance
  have h := edgeworth_normalized_sum_smoothed_density_L1 hInd hId
    hMom hLp₃ hI₁ hMean hI₂ hIso hCramer
  refine ⟨fun n => ∫ x, |f n x-g n x|,h.2,fun n hn S hS => ?_⟩
  have hb : 0 < b n := by
    have hN : 0 < (n : ℝ) := Nat.cast_pos.2 hn
    dsimp [b,edgeworthSmoothingBandwidth]
    positivity
  have hG (x : EuclideanSpace ℝ ι) :
      g n x = edgeworthHermiteComparator μ (Real.sqrt (n : ℝ))⁻¹ x := by
    simp only [g,edgeworth_comparator_hermite_density (μ := μ) hI₂ hIso
      (hMom 3 (by decide)) (hMom 4 le_rfl) hn,Complex.ofReal_re]
  simp_rw [hG]
  rw [h.1 n hn]
  refine edgeworth_density_event_bound (edgeworth_gaussian_mixture_integrable hb)
    (edgeworth_hermite_comparator_integrable _ _) ?_ hS
  exact Eventually.of_forall fun x => integral_nonneg fun y => by
    unfold edgeworthGaussianKernel
    positivity

end Hansen_PSE.Ch09.SmoothEdgeworth
