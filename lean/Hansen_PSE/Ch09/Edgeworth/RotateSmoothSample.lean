import Hansen_PSE.Ch09.Edgeworth.AlignedCoordinates
import Hansen_PSE.Ch09.Edgeworth.IsotropicGradient
import Hansen_PSE.Ch09.Edgeworth.CovarianceWhitening

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory StatLean.HypothesisTesting Complex
open scoped InnerProductSpace ContDiff

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. Rotate the whitened sample to put the linear derivative of the
smooth statistic in its first coordinate. Rotation preserves all
probabilistic hypotheses for the Edgeworth expansion. -/
theorem edgeworth_rotate_isotropic_smooth_sample
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hMeas : ∀ i, Measurable (X i))
    (hI : iIndepFun X P) (hId : ∀ i, IdentDistrib (X i) (X 0) P P) (hL₄ : MemLp (X 0) 4 P)
    (hMean : (∫ y : E, y ∂P.map (X 0)) = 0)
    (hIso : ∀ u v : E, (∫ y, ⟪u,y⟫_ℝ*⟪v,y⟫_ℝ ∂P.map (X 0)) = ⟪u,v⟫_ℝ)
    (hC : VecCramerCondition (P.map (X 0)))
    {F : E → ℝ} (hF : ContDiffAt ℝ 4 F 0) (hF₀ : F 0 = 0)
    (hUnit : (∫ y, (fderiv ℝ F 0 y)^2 ∂P.map (X 0)) = 1) :
    ∃ d : ℕ, ∃ (Z : ℕ → Ω → EuclideanSpace ℝ (Fin (d+1)))
      (G : EuclideanSpace ℝ (Fin (d+1)) → ℝ),
      (∀ i, Measurable (Z i)) ∧ iIndepFun Z P ∧ (∀ i, IdentDistrib (Z i) (Z 0) P P) ∧
      MemLp (Z 0) 4 P ∧ (∫ y, y ∂P.map (Z 0)) = 0 ∧
      (∀ u v, (∫ y, ⟪u,y⟫_ℝ*⟪v,y⟫_ℝ ∂P.map (Z 0)) = ⟪u,v⟫_ℝ) ∧
      VecCramerCondition (P.map (Z 0)) ∧ ContDiffAt ℝ 4 G 0 ∧
      G 0 = 0 ∧ (∀ z, fderiv ℝ G 0 z = z 0) ∧
      ∀ (n : ℕ) (x : Ω), G ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Z i x) =
        F ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i x) := by
  let μ := P.map (X 0)
  obtain ⟨u,hu,hD⟩ := edgeworth_isotropic_unit_gradient hIso (fderiv ℝ F 0) hUnit
  obtain ⟨d,B,hB⟩ := edgeworth_exists_aligned_coordinates hu
  let V := EuclideanSpace ℝ (Fin (d+1))
  let Z := fun i x => B (X i x)
  let G := F ∘ B.symm
  have hBₘ : Measurable (B : E → V) := B.continuous.measurable
  have hZₘ (i : ℕ) : Measurable (Z i) := hBₘ.comp (hMeas i)
  have hτ : P.map (Z 0) = μ.map B := (Measure.map_map hBₘ (hMeas 0)).symm
  let e : E ≃L[ℝ] V := B.toContinuousLinearEquiv
  let A : V →L[ℝ] E := e.symm.toContinuousLinearMap
  have hF' : ContDiffAt ℝ 4 F (A 0) := by simpa [A] using hF
  have hG : ContDiffAt ℝ 4 G 0 := hF'.comp 0 A.contDiff.contDiffAt
  have hDer : HasFDerivAt G ((fderiv ℝ F 0).comp A) 0 := by
    have hDf : HasFDerivAt F (fderiv ℝ F 0) (A 0) := by
      simpa [A] using (hF.differentiableAt (by norm_num)).hasFDerivAt
    exact hDf.comp 0 A.hasFDerivAt
  have hInner (a : V) (b : E) : ⟪a,B b⟫_ℝ = ⟪B.symm a,b⟫_ℝ := by
    rw [← B.inner_map_map, B.apply_symm_apply]
  refine ⟨d,Z,G,hZₘ,hI.comp (fun _ => B) (fun _ => hBₘ),
    (fun i => (hId i).comp hBₘ), hL₄.continuousLinearMap_comp e.toContinuousLinearMap,
    ?_,?_,?_,hG,by simp [G,hF₀],?_,?_⟩
  · have hm : (∫ y : V, y ∂μ.map B) = ∫ x : E, B x ∂μ :=
      integral_map hBₘ.aemeasurable aestronglyMeasurable_id
    have hi := B.toLinearIsometry.integral_comp_comm (μ := μ) id
    simp only [id_eq] at hi
    rw [hτ,hm]
    have hComm : (∫ x : E, B x ∂μ) = B (∫ x : E, x ∂μ) := hi
    rw [hComm,hMean,map_zero]
  · intro a b
    have hCont : Continuous (fun y : V => ⟪a,y⟫_ℝ*⟪b,y⟫_ℝ) := by fun_prop
    rw [hτ,integral_map hBₘ.aemeasurable hCont.aestronglyMeasurable]
    change (∫ x : E, ⟪a,B x⟫_ℝ*⟪b,B x⟫_ℝ ∂μ) = ⟪a,b⟫_ℝ
    simp_rw [hInner]
    rw [hIso]
    simpa only [B.apply_symm_apply] using (B.inner_map_map (B.symm a) (B.symm b)).symm
  · rw [hτ]
    obtain ⟨c,hc,hFar⟩ := hC
    have ht : Tendsto B.symm (cocompact V) (cocompact E) :=
      (isProperMap_iff_tendsto_cocompact.1 B.symm.toHomeomorph.isProperMap).2
    refine ⟨c,hc,(ht.eventually hFar).mono fun t ht' => ?_⟩
    have hChar : charFun (μ.map B) t = charFun μ (B.symm t) := by
      have hφ : Continuous (fun x : V => exp ((⟪x,t⟫_ℝ : ℂ)*I)) := by fun_prop
      rw [charFun_apply,integral_map hBₘ.aemeasurable hφ.aestronglyMeasurable,charFun_apply]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        change exp ((⟪B x,t⟫_ℝ : ℂ)*I) = exp ((⟪x,B.symm t⟫_ℝ : ℂ)*I)
        exact congrArg (fun v : ℝ => exp ((v : ℂ)*I))
          ((real_inner_comm t (B x)).trans ((hInner t x).trans (real_inner_comm x (B.symm t))))
    rwa [hChar]
  · intro z
    rw [hDer.fderiv]
    change fderiv ℝ F 0 (B.symm z) = z 0
    rw [hD, ← hB, B.apply_symm_apply]
  · intro n x
    dsimp [G,Z]
    rw [map_smul,map_sum]
    simp

end Hansen_PSE.Ch09.SmoothEdgeworth
