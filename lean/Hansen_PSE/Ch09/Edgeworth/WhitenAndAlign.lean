import Hansen_PSE.Ch09.Edgeworth.RawSampleWhitening
import Hansen_PSE.Ch09.Edgeworth.RotateSmoothSample

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory StatLean.HypothesisTesting
open scoped InnerProductSpace ContDiff

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. The centred raw-moment sample and its smooth studentized map have
aligned isotropic coordinates. The empirical-mean statistic is
preserved almost surely for every positive sample size. -/
theorem edgeworth_whiten_and_align_raw_smooth_sample
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℕ → Ω → EuclideanSpace ℝ ι}
    (hW : MemLp (W 0) 4 P)
    (hI : iIndepFun W P) (hId : ∀ i, IdentDistrib (W i) (W 0) P P)
    (hC : NonRedundantCramerCondition P (W 0)) (F : EuclideanSpace ℝ ι → ℝ) :
    let m := ∫ x, W 0 x ∂P
    ContDiffAt ℝ 4 F m → F m = 0 →
    (∫ x, (fderiv ℝ F m (W 0 x-m))^2 ∂P) = 1 →
    ∃ d : ℕ, ∃ (Z : ℕ → Ω → EuclideanSpace ℝ (Fin (d+1)))
      (G : EuclideanSpace ℝ (Fin (d+1)) → ℝ),
      (∀ i, Measurable (Z i)) ∧ iIndepFun Z P ∧ (∀ i, IdentDistrib (Z i) (Z 0) P P) ∧
      MemLp (Z 0) 4 P ∧ (∫ y, y ∂P.map (Z 0)) = 0 ∧
      (∀ u v, (∫ y, ⟪u,y⟫_ℝ*⟪v,y⟫_ℝ ∂P.map (Z 0)) = ⟪u,v⟫_ℝ) ∧
      VecCramerCondition (P.map (Z 0)) ∧ ContDiffAt ℝ 4 G 0 ∧
      G 0 = 0 ∧ (∀ z, fderiv ℝ G 0 z = z 0) ∧
      ∀ n : ℕ, 0 < n → ∀ᵐ x ∂P,
        G ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Z i x) =
          F ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, W i x) := by
  intro m hF hF₀ hUnit
  let μ := P.map (W 0)
  let H := (LinearMap.ker (covarianceBilin μ).toLinearMap)ᗮ
  let V := EuclideanSpace ℝ (Fin (Module.finrank ℝ H))
  obtain ⟨e,hX₀I,hX₀Id,hX₀₄,hX₀Mean,hX₀Cov,hX₀C,hReconstruct⟩ :=
    edgeworth_raw_moment_sample_whitened hW hI hId hC
  let X₀ := fun i (x : Ω) => e (H.orthogonalProjectionOnto (W i x-m))
  have hX₀m (i : ℕ) : AEMeasurable (X₀ i) P := (hX₀Id i).aemeasurable_fst
  let X := fun i => (hX₀m i).mk (X₀ i)
  have hXm (i : ℕ) : Measurable (X i) := (hX₀m i).measurable_mk
  have hXX (i : ℕ) : X₀ i =ᵐ[P] X i := (hX₀m i).ae_eq_mk
  have hXI : iIndepFun X P := (iIndepFun_congr hXX).1 hX₀I
  have hXId (i : ℕ) : IdentDistrib (X i) (X 0) P P :=
    (hX₀m i).identDistrib_mk.symm.trans ((hX₀Id i).trans (hX₀m 0).identDistrib_mk)
  have hX₄ : MemLp (X 0) 4 P := (memLp_congr_ae (hXX 0)).1 hX₀₄
  have hMap : P.map (X 0) = P.map (X₀ 0) := Measure.map_congr (hXX 0).symm
  have hXMean : (∫ y, y ∂P.map (X 0)) = 0 := by rw [hMap]; exact hX₀Mean
  have hXCov (u v : V) :
      (∫ y, ⟪u,y⟫_ℝ*⟪v,y⟫_ℝ ∂P.map (X 0)) = ⟪u,v⟫_ℝ := by rw [hMap]; exact hX₀Cov u v
  have hXC : VecCramerCondition (P.map (X 0)) := by rw [hMap]; exact hX₀C
  let L : V →L[ℝ] EuclideanSpace ℝ ι := H.subtypeL.comp e.symm.toContinuousLinearMap
  let T := fun x : V => m+L x
  let G₀ := F ∘ T
  have hT₀ : T 0 = m := by simp [T]
  have hT : ContDiffAt ℝ 4 T 0 :=
    ((contDiff_const : ContDiff ℝ 4 (fun _ : V => m)).add L.contDiff).contDiffAt
  have hF' : ContDiffAt ℝ 4 F (T 0) := by rwa [hT₀]
  have hG₀ : ContDiffAt ℝ 4 G₀ 0 := hF'.comp 0 hT
  have hG₀z : G₀ 0 = 0 := by simp [G₀,hT₀,hF₀]
  have hDerT : HasFDerivAt T L 0 := L.hasFDerivAt.const_add m
  have hDerF : HasFDerivAt F (fderiv ℝ F m) (T 0) := by
    rw [hT₀]
    exact (hF.differentiableAt (by norm_num)).hasFDerivAt
  have hDerG : fderiv ℝ G₀ 0 = (fderiv ℝ F m).comp L :=
    (hDerF.comp 0 hDerT).fderiv
  have hRaw : ∀ᵐ x ∂P, L (X 0 x) = W 0 x-m := by
    filter_upwards [hReconstruct 1 (by decide),hXX 0] with x hx hxx
    simp only [Nat.cast_one,inv_one,one_smul,Finset.sum_range_one] at hx
    change m+L (X₀ 0 x) = W 0 x at hx
    rw [← hxx, ← hx, add_sub_cancel_left]
  have hU : (∫ x : V, (fderiv ℝ G₀ 0 x)^2 ∂P.map (X 0)) = 1 := by
    have hM : Continuous (fun x : V => (fderiv ℝ G₀ 0 x)^2) := by fun_prop
    rw [integral_map (hXm 0).aemeasurable hM.aestronglyMeasurable]
    rw [← hUnit]
    apply integral_congr_ae
    filter_upwards [hRaw] with x hx
    rw [hDerG,ContinuousLinearMap.comp_apply,hx]
  obtain ⟨d,Z,G,hZm,hZi,hZId,hZ₄,hZMean,hZCov,hZC,hGD,hGz,hGL,hGRead⟩ :=
    edgeworth_rotate_isotropic_smooth_sample hXm hXI hXId hX₄ hXMean hXCov hXC hG₀ hG₀z hU
  refine ⟨d,Z,G,hZm,hZi,hZId,hZ₄,hZMean,hZCov,hZC,hGD,hGz,hGL,?_⟩
  intro n hn
  filter_upwards [hReconstruct n hn,ae_all_iff.2 hXX] with x hx hxx
  change T ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X₀ i x) = _ at hx
  have hSum : (∑ i ∈ Finset.range n, X₀ i x) = ∑ i ∈ Finset.range n, X i x :=
    Finset.sum_congr rfl (fun i _ => hxx i)
  rw [hSum] at hx
  rw [hGRead,show G₀ = F ∘ T from rfl]
  exact congrArg F hx

end Hansen_PSE.Ch09.SmoothEdgeworth
