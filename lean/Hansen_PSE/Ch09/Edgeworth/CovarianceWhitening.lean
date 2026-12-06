import Mathlib.Probability.Moments.CovarianceBilin
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import StatLean.HypothesisTesting.Bootstrap.Edgeworth

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory StatLean.HypothesisTesting Complex
open scoped InnerProductSpace

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. A strictly positive symmetric covariance form gives Euclidean
coordinates for the corresponding inner product. -/
theorem edgeworth_covariance_form_coordinates
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hSym : ∀ x y : E, B x y = B y x)
    (hPos : ∀ x : E, x ≠ 0 → 0 < B x x) :
    ∃ e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
      ∀ x y : E, ⟪e x,e y⟫_ℝ = B x y := by
  have h' : ∃ e : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
      ∀ x y : E, ⟪e x,e y⟫_ℝ = B x y := by
    let c : InnerProductSpace.Core ℝ E :=
      { inner := fun x y => B x y
        conj_inner_symm := fun x y => by simpa using hSym y x
        re_inner_nonneg := fun x => by
          change 0 ≤ B x x
          by_cases hx : x = 0
          · subst x; simp
          · exact (hPos x hx).le
        add_left := fun x y z => by simp
        smul_left := fun x y a => by simp
        definite := fun x hx => by
          by_contra h
          exact (hPos x h).ne' hx }
    let _ : InnerProductSpace.Core ℝ E := c
    let M : Module ℝ E := inferInstance
    let _ : NormedAddCommGroup E := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ) (F := E)
    let _ : Module ℝ E := M
    let _ : InnerProductSpace ℝ E := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ E)
    let e := (stdOrthonormalBasis ℝ E).repr
    refine ⟨e.toLinearEquiv, fun x y => ?_⟩
    change ⟪e x,e y⟫_ℝ = B x y
    rw [e.inner_map_map]
    rfl
  obtain ⟨e,he⟩ := h'
  exact ⟨e.toContinuousLinearEquiv,he⟩

/-- PSE Theorem 9.11. Whitening a centered, positive-definite law gives an isotropic
Euclidean law and preserves the Cramér condition. The returned
continuous linear map has an explicit continuous inverse. -/
theorem edgeworth_covariance_whitening
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure E} [IsProbabilityMeasure μ]
    (hMom : MemLp id 2 μ) (hMean : (∫ x : E, x ∂μ) = 0)
    (hPos : ∀ x : E, x ≠ 0 → 0 < covarianceBilin μ x x)
    (hCramer : VecCramerCondition μ) :
    let V := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
    ∃ W : E ≃L[ℝ] V, (∫ x : V, x ∂μ.map W) = 0 ∧
      (∀ u v : V, (∫ x : V, ⟪u,x⟫_ℝ*⟪v,x⟫_ℝ ∂μ.map W) = ⟪u,v⟫_ℝ) ∧
      VecCramerCondition (μ.map W) := by
  intro V
  obtain ⟨e,he⟩ := edgeworth_covariance_form_coordinates (covarianceBilin μ)
    (covarianceBilin_comm (μ := μ)) hPos
  let A : V →L[ℝ] E := e.symm.toContinuousLinearMap
  let B : E →L[ℝ] V := e.toContinuousLinearMap
  let U := A.adjoint
  let J := B.adjoint
  have hAB : A ∘L B = ContinuousLinearMap.id ℝ E := by
    ext x
    exact e.symm_apply_apply x
  have hBA : B ∘L A = ContinuousLinearMap.id ℝ V := by
    apply ContinuousLinearMap.ext
    intro x
    exact e.apply_symm_apply x
  have hJU : J ∘L U = ContinuousLinearMap.id ℝ E := by
    change B.adjoint ∘L A.adjoint = _
    rw [← ContinuousLinearMap.adjoint_comp,hAB,ContinuousLinearMap.adjoint_id]
  have hUJ : U ∘L J = ContinuousLinearMap.id ℝ V := by
    change A.adjoint ∘L B.adjoint = _
    rw [← ContinuousLinearMap.adjoint_comp,hBA,ContinuousLinearMap.adjoint_id]
  let W : E ≃L[ℝ] V := ContinuousLinearEquiv.equivOfInverse U J
    (fun x => DFunLike.congr_fun hJU x) (fun x => DFunLike.congr_fun hUJ x)
  have hMap : Measurable (W : E → V) := W.continuous.measurable
  have hU (x : E) : W x = U x := rfl
  have hPair (u : V) (x : E) : ⟪u,W x⟫_ℝ = ⟪e.symm u,x⟫_ℝ := by
    rw [hU]
    exact ContinuousLinearMap.adjoint_inner_right A u x
  refine ⟨W,?_,?_,?_⟩
  · have hInt : (∫ x : V, x ∂μ.map W) = ∫ x : E, U x ∂μ :=
      integral_map hMap.aemeasurable aestronglyMeasurable_id
    rw [hInt]
    have hComm : (∫ x : E, U x ∂μ) = U (∫ x : E, x ∂μ) :=
      U.integral_comp_comm (hMom.integrable (by norm_num))
    rw [hComm,hMean,map_zero]
  · intro u v
    have hCont : Continuous (fun x : V => ⟪u,x⟫_ℝ*⟪v,x⟫_ℝ) := by fun_prop
    rw [integral_map hMap.aemeasurable hCont.aestronglyMeasurable]
    simp only [hPair]
    have hMean' : (∫ x : E, id x ∂μ) = 0 := hMean
    rw [← show covarianceBilin μ (e.symm u) (e.symm v) =
      (∫ x, ⟪e.symm u,x⟫_ℝ*⟪e.symm v,x⟫_ℝ ∂μ) from by
        rw [covarianceBilin_apply hMom,hMean']
        simp only [sub_zero]]
    rw [← he,e.apply_symm_apply,e.apply_symm_apply]
  · obtain ⟨c,hc,hfar⟩ := hCramer
    have ht : Tendsto e.symm (cocompact V) (cocompact E) :=
      (isProperMap_iff_tendsto_cocompact.1 e.symm.toHomeomorph.isProperMap).2
    refine ⟨c,hc,(ht.eventually hfar).mono ?_⟩
    intro t ht'
    have hEq : charFun (μ.map W) t = charFun μ (e.symm t) := by
      let F := fun x : V => exp ((⟪x,t⟫_ℝ : ℂ)*I)
      have hF : Continuous F := by dsimp [F]; fun_prop
      rw [charFun_apply, integral_map hMap.aemeasurable hF.aestronglyMeasurable, charFun_apply]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      change exp ((⟪W x,t⟫_ℝ : ℂ)*I) = exp ((⟪x,e.symm t⟫_ℝ : ℂ)*I)
      have hFirst : ⟪W x,t⟫_ℝ = ⟪t,W x⟫_ℝ := real_inner_comm t (W x)
      have hLast : ⟪e.symm t,x⟫_ℝ = ⟪x,e.symm t⟫_ℝ := real_inner_comm x (e.symm t)
      exact congrArg (fun a : ℝ => exp ((a : ℂ)*I)) (hFirst.trans ((hPair t x).trans hLast))
    simpa only [hEq] using ht'

end Hansen_PSE.Ch09.SmoothEdgeworth
