import Hansen_METRICS.Ch07.EdgeworthCovarianceSupport
import Hansen_METRICS.Ch07.EdgeworthRawMoments
import Hansen_METRICS.Ch07.EdgeworthCovarianceWhitening

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory StatLean.HypothesisTesting
open scoped InnerProductSpace

namespace Hansen_METRICS.Ch07

/-- ECON Theorem 7.15. The centred compressed moment sample can be put
in isotropic Euclidean coordinates while preserving iid sampling,
fourth moments, Cramér's condition, and the empirical mean readout. -/
theorem edgeworth_raw_moment_sample_whitened
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℕ → Ω → EuclideanSpace ℝ ι}
    (hW : MemLp (W 0) 4 P) (hI : iIndepFun W P)
    (hId : ∀ i, IdentDistrib (W i) (W 0) P P)
    (hCramer : NonRedundantCramerCondition P (W 0)) :
    let μ := P.map (W 0)
    let m := ∫ x, W 0 x ∂P
    let H := (LinearMap.ker (covarianceBilin μ).toLinearMap)ᗮ
    let V := EuclideanSpace ℝ (Fin (Module.finrank ℝ H))
    ∃ e : H ≃L[ℝ] V,
      let X := fun i x => e (H.orthogonalProjectionOnto (W i x-m))
      let τ := P.map (X 0)
      iIndepFun X P ∧ (∀ i, IdentDistrib (X i) (X 0) P P) ∧ MemLp (X 0) 4 P ∧
        (∫ y : V, y ∂τ) = 0 ∧
        (∀ u v : V, (∫ y : V, ⟪u,y⟫_ℝ*⟪v,y⟫_ℝ ∂τ) = ⟪u,v⟫_ℝ) ∧
        VecCramerCondition τ ∧
        ∀ n : ℕ, 0 < n → ∀ᵐ x ∂P,
          m + ↑(e.symm ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i x)) =
            (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, W i x := by
  intro μ m H V
  let g : EuclideanSpace ℝ ι → H := fun x => H.orthogonalProjectionOnto (x-m)
  let Z := fun i x => g (W i x)
  let ν := P.map (Z 0)
  have hg : Measurable g :=
    H.orthogonalProjectionOnto.continuous.measurable.comp (measurable_id.sub measurable_const)
  have hW₂ : MemLp (W 0) 2 P := hW.mono_exponent (by norm_num)
  let _ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hW₂.aemeasurable).2 inferInstance
  have hμ₂ : MemLp id 2 μ :=
    (memLp_map_measure_iff aestronglyMeasurable_id hW₂.aemeasurable).mpr hW₂
  have hMeanμ : (∫ x, x ∂μ) = m :=
    integral_map hW₂.aemeasurable aestronglyMeasurable_id
  have hRaw := edgeworth_centered_compressed_sample hW₂ hI hId
  change iIndepFun Z P ∧ (∀ i, IdentDistrib (Z i) (Z 0) P P) ∧
    MemLp (Z 0) 2 P ∧ (∫ x, Z 0 x ∂P) = 0 ∧ _ at hRaw
  obtain ⟨hZI,hZId,hZ₂,hZMean,hReadout⟩ := hRaw
  have hZ₄ : MemLp (Z 0) 4 P :=
    (hW.sub (memLp_const m)).continuousLinearMap_comp H.orthogonalProjectionOnto
  let _ : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hZ₂.aemeasurable).2 inferInstance
  have hν₂ : MemLp id 2 ν :=
    (memLp_map_measure_iff aestronglyMeasurable_id hZ₂.aemeasurable).mpr hZ₂
  have hνMean : (∫ u : H, u ∂ν) = 0 := by
    have hInt : (∫ u : H, u ∂ν) = ∫ x, Z 0 x ∂P :=
      integral_map hZ₂.aemeasurable aestronglyMeasurable_id
    rw [hInt,hZMean]
  have hMap : ν = μ.map g := by
    exact (AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hW₂.aemeasurable).symm
  have hCov (u : H) : covarianceBilin ν u u = covarianceBilin μ (u : EuclideanSpace ℝ ι) (u : EuclideanSpace ℝ ι) := by
    have hνMean' : (∫ u : H, id u ∂ν) = 0 := hνMean
    have hμMean' : (∫ x : EuclideanSpace ℝ ι, id x ∂μ) = m := hMeanμ
    rw [covarianceBilin_apply hν₂,hνMean',covarianceBilin_apply hμ₂,hμMean',hMap]
    have hCont : Continuous (fun z : H => ⟪u,z⟫_ℝ * ⟪u,z⟫_ℝ) := by fun_prop
    simp only [sub_zero]
    rw [integral_map hg.aemeasurable hCont.aestronglyMeasurable]
    have hp (x : EuclideanSpace ℝ ι) : ⟪u,g x⟫_ℝ = ⟪(u : EuclideanSpace ℝ ι),x-m⟫_ℝ := calc
      _ = ⟪g x,u⟫_ℝ := real_inner_comm _ _
      _ = ⟪x-m,(u : EuclideanSpace ℝ ι)⟫_ℝ :=
        H.inner_orthogonalProjectionOnto_eq_of_mem_right u (x-m)
      _ = _ := real_inner_comm _ _
    simp only [hp]
  have hPos (u : H) (hu : u ≠ 0) : 0 < covarianceBilin ν u u := by
    rw [hCov]
    exact edgeworth_covariance_positive_on_support hμ₂ (fun h => hu (Subtype.ext h)) u.property
  have hCramerν : VecCramerCondition ν := by
    change ∃ c : ℝ, c < 1 ∧ ∀ᶠ t : H in cocompact H, ‖charFun ν t‖ ≤ c
    unfold NonRedundantCramerCondition at hCramer
    dsimp only at hCramer
    rw [edgeworth_covariance_matrix_kernel_eq hW₂] at hCramer
    obtain ⟨c,hc,hFar⟩ := hCramer
    refine ⟨c,hc,hFar.mono fun t ht => ?_⟩
    rw [hMap]
    exact (edgeworth_norm_charFun_centered_projection H m t).trans_le ht
  obtain ⟨e,hMean,hIso,hC⟩ :=
    edgeworth_covariance_whitening hν₂ hνMean hPos hCramerν
  let X := fun i x => e (Z i x)
  let τ := P.map (X 0)
  have hLaw : τ = ν.map e := by
    exact (AEMeasurable.map_map_of_aemeasurable e.continuous.measurable.aemeasurable
      hZ₂.aemeasurable).symm
  have hX₄ : MemLp (X 0) 4 P := hZ₄.continuousLinearMap_comp e.toContinuousLinearMap
  refine ⟨e, hZI.comp (fun _ => e) (fun _ => e.continuous.measurable),
    (fun i => (hZId i).comp e.continuous.measurable),hX₄,?_,?_,?_,?_⟩
  · change (∫ y : V, y ∂τ) = 0
    rw [hLaw]
    exact hMean
  · change ∀ u v : V, (∫ y : V, ⟪u,y⟫_ℝ*⟪v,y⟫_ℝ ∂τ) = ⟪u,v⟫_ℝ
    rw [hLaw]
    exact hIso
  · change VecCramerCondition τ
    rw [hLaw]
    exact hC
  · intro n hn
    filter_upwards [hReadout n hn] with x hx
    have hSum : e.symm ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i x) =
        (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Z i x := by
      rw [map_smul,map_sum]
      simp [X]
    rw [hSum]
    exact hx

end Hansen_METRICS.Ch07
