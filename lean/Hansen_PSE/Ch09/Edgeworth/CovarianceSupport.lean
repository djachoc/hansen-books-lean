import Mathlib.Probability.Moments.CovarianceBilin
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Probability.Independence.Basic

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Classical

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11.
Multivariate Cramér condition on the non-redundant support subspace
`K_perp = (ker Var[W])ᗮ` of a random vector `W`: `‖charFun (P.map W) t‖ ≤ c < 1` for cocompactly
large `t ∈ K_perp` (eliminating collinear or deterministic coordinates). -/
def NonRedundantCramerCondition {ι : Type*} [Fintype ι]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : Ω → EuclideanSpace ℝ ι) : Prop :=
  let V : Matrix ι ι ℝ := Matrix.of fun i j =>
    ProbabilityTheory.covariance (fun ω => W ω i) (fun ω => W ω j) P
  let K_perp : Submodule ℝ (EuclideanSpace ℝ ι) :=
    (LinearMap.ker (Matrix.toEuclideanLin V))ᗮ
  ∃ c : ℝ, c < 1 ∧
    ∀ᶠ t : K_perp in Filter.cocompact K_perp,
      ‖charFun (P.map W) (t : EuclideanSpace ℝ ι)‖ ≤ c


/-- PSE Theorem 9.11.
A square-integrable law is supported, after centering, on the orthogonal
complement of its covariance kernel. This lets a smooth-function expansion
use the nonredundant moment coordinates even with an intercept. -/
theorem edgeworth_centered_law_ae_mem_covariance_support
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasure μ]
    (h2 : MemLp id 2 μ) :
    ∀ᵐ x ∂μ, x - ∫ y, y ∂μ ∈ (LinearMap.ker (covarianceBilin μ).toLinearMap)ᗮ := by
  let K := LinearMap.ker (covarianceBilin μ).toLinearMap
  let b := Module.finBasis ℝ K
  have hB (i : Fin (Module.finrank ℝ K)) :
      ∀ᵐ x ∂μ, ⟪(b i : E), x - ∫ y, y ∂μ⟫ = 0 := by
    let L : E →L[ℝ] ℝ := innerSL ℝ (b i : E)
    have hkernel : covarianceBilin μ (b i : E) = 0 := (b i).property
    have hvar : variance L μ = 0 := by
      change variance (fun x : E => ⟪(b i : E),x⟫) μ = 0
      simpa only [hkernel, zero_apply] using
        (covarianceBilin_self h2 (b i : E)).symm
    have hL2 : MemLp L 2 μ := h2.continuousLinearMap_comp L
    filter_upwards [ae_eq_integral_of_variance_eq_zero hL2 hvar] with x hx
    change L (x - ∫ y, y ∂μ) = 0
    have hLI : (∫ y, L y ∂μ) = L (∫ y, y ∂μ) :=
      L.integral_comp_comm (show Integrable (fun y : E => y) μ from h2.integrable (by norm_num))
    rw [map_sub, ← hLI, hx, sub_self]
  filter_upwards [ae_all_iff.2 hB] with x hx
  change x - ∫ y, y ∂μ ∈ Kᗮ
  rw [Submodule.mem_orthogonal]
  intro v hv
  let w : K := ⟨v,hv⟩
  have hrepr : v = ∑ i, (b.repr w i) • (b i : E) := by
    simpa only [map_sum, map_smul, Submodule.subtype_apply, w] using congrArg K.subtype (b.sum_repr w).symm
  rw [hrepr, sum_inner]
  exact Finset.sum_eq_zero fun i _ => by rw [real_inner_smul_left, hx i, mul_zero]

/-- PSE Theorem 9.11.
Centering and orthogonal compression preserve the norm of the
characteristic function along the frequencies in the retained subspace. -/
theorem edgeworth_norm_charFun_centered_projection
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasure μ]
    (H : Submodule ℝ E) [H.HasOrthogonalProjection] (m : E) (t : H) :
    ‖charFun (μ.map (fun x => H.orthogonalProjectionOnto (x - m))) t‖ =
      ‖charFun μ (t : E)‖ := by
  let L := H.orthogonalProjectionOnto
  have hL : Measurable L := L.continuous.measurable
  have hcomp : (fun x => L (x - m)) = (fun y : H => y + -L m) ∘ L := by
    funext x
    simp [sub_eq_add_neg]
  have hproj : charFun (μ.map L) t = charFun μ (t : E) := by
    rw [charFun_apply, charFun_apply, integral_map hL.aemeasurable (by fun_prop)]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      dsimp only
      rw [show ⟪L x,t⟫ = ⟪x,(t : E)⟫ from H.inner_orthogonalProjectionOnto_eq_of_mem_right t x])
  change ‖charFun (μ.map (fun x => L (x - m))) t‖ = _
  rw [hcomp, ← Measure.map_map (by fun_prop) hL, charFun_map_add_const, hproj]
  simp [Complex.norm_exp, Complex.mul_re]

/-- PSE Theorem 9.11.
Each nonzero direction in the covariance support has strictly positive
variance, so compression retains exactly the nondegenerate directions. -/
theorem edgeworth_covariance_positive_on_support
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasure μ]
    (h2 : MemLp id 2 μ) {t : E} (ht : t ≠ 0)
    (hs : t ∈ (LinearMap.ker (covarianceBilin μ).toLinearMap)ᗮ) :
    0 < covarianceBilin μ t t := by
  by_contra! hnon
  have hv := le_antisymm hnon (covarianceBilin_self_nonneg t)
  let L : E →L[ℝ] ℝ := innerSL ℝ t
  have hvar : variance L μ = 0 := (covarianceBilin_self h2 t).symm.trans hv
  have hL2 : MemLp L 2 μ := h2.continuousLinearMap_comp L
  have hLI : (∫ y, L y ∂μ) = L (∫ y, y ∂μ) :=
    L.integral_comp_comm (show Integrable (fun y : E => y) μ from h2.integrable (by norm_num))
  have hK : t ∈ LinearMap.ker (covarianceBilin μ).toLinearMap := by
    change covarianceBilin μ t = 0
    ext y
    rw [covarianceBilin_apply h2]
    simp only [zero_apply]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_eq_integral_of_variance_eq_zero hL2 hvar] with x hx
    have hzero : ⟪t, x - ∫ y, y ∂μ⟫ = 0 := by
      change L (x - ∫ y, y ∂μ) = 0
      rw [map_sub, ← hLI, hx, sub_self]
    simp [hzero]
  rw [Submodule.mem_orthogonal] at hs
  exact ht (inner_self_eq_zero.mp (hs t hK))

/-- PSE Theorem 9.11.
The covariance kernel used in the raw moment Cramér condition equals the
kernel of the covariance bilinear form on the raw moment law. -/
theorem edgeworth_covariance_matrix_kernel_eq
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsFiniteMeasure P] {W : Ω → EuclideanSpace ℝ ι} (hW : MemLp W 2 P) :
    let V : Matrix ι ι ℝ := Matrix.of fun i j =>
      covariance (fun ω => W ω i) (fun ω => W ω j) P
    LinearMap.ker (Matrix.toEuclideanLin V) =
      LinearMap.ker (covarianceBilin (P.map W)).toLinearMap := by
  intro V
  have hb (x y : EuclideanSpace ℝ ι) :
      covarianceBilin (P.map W) x y = ⟪x, Matrix.toEuclideanLin V y⟫ := by
    have hW₁ (i : ι) : MemLp (fun ω => W ω i) 2 P := hW.eval_piLp i
    have h := covarianceBilin_apply_pi hW₁ x y
    change covarianceBilin (P.map W) x y = _ at h
    rw [h]
    change (∑ i, ∑ j, x i * y j * V i j) = ⟪x, Matrix.toLpLin 2 2 V y⟫
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.inner_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  ext x
  constructor
  · intro hx
    change Matrix.toEuclideanLin V x = 0 at hx
    change covarianceBilin (P.map W) x = 0
    ext y
    rw [covarianceBilin_comm, hb, hx, inner_zero_right, zero_apply]
  · intro hx
    change covarianceBilin (P.map W) x = 0 at hx
    change Matrix.toEuclideanLin V x = 0
    have hzero : ⟪Matrix.toEuclideanLin V x, Matrix.toEuclideanLin V x⟫ = 0 := by
      rw [← hb, covarianceBilin_comm, hx, zero_apply]
    exact inner_self_eq_zero.mp hzero

/-- PSE Theorem 9.11.
The iid moment sample can be centered and compressed to its covariance
support. Its compressed law is centered and square integrable, and its
compressed empirical mean recovers the original mean almost surely. -/
theorem edgeworth_centered_compressed_sample
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℕ → Ω → E}
    (hW : MemLp (W 0) 2 P) (hIndep : iIndepFun W P)
    (hIdent : ∀ i, IdentDistrib (W i) (W 0) P P) :
    let μ := P.map (W 0)
    let m := ∫ ω, W 0 ω ∂P
    let H := (LinearMap.ker (covarianceBilin μ).toLinearMap)ᗮ
    let Z := fun i ω => H.orthogonalProjectionOnto (W i ω - m)
    iIndepFun Z P ∧ (∀ i, IdentDistrib (Z i) (Z 0) P P) ∧
      MemLp (Z 0) 2 P ∧ (∫ ω, Z 0 ω ∂P) = 0 ∧
      ∀ n : ℕ, 0 < n → ∀ᵐ ω ∂P,
        m + ↑((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Z i ω : H) =
          (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, W i ω := by
  intro μ m H Z
  let L := H.orthogonalProjectionOnto
  let g : E → H := fun x => L (x - m)
  have hg : Measurable g := L.continuous.measurable.comp (measurable_id.sub measurable_const)
  have hL2 : MemLp (W 0 - fun _ => m) 2 P := hW.sub (memLp_const m)
  have hZ2 : MemLp (Z 0) 2 P := hL2.continuousLinearMap_comp L
  have hWint : Integrable (W 0) P := hW.integrable (by norm_num)
  have hcent : (∫ ω, Z 0 ω ∂P) = 0 := by
    change (∫ ω, L (W 0 ω - m) ∂P) = 0
    have hh : (∫ ω, L (W 0 ω - m) ∂P) = L (∫ ω, W 0 ω - m ∂P) :=
      L.integral_comp_comm (show Integrable (fun ω => W 0 ω - m) P from hWint.sub (integrable_const m))
    rw [hh]
    change L (∫ ω, W 0 ω - m ∂P) = 0
    rw [integral_sub hWint (integrable_const m), integral_const, probReal_univ, one_smul]
    change L (m - m) = 0
    rw [sub_self]
    exact L.map_zero
  refine ⟨hIndep.comp (fun _ => g) (fun _ => hg), fun i => (hIdent i).comp hg, hZ2, hcent, ?_⟩
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hW.aemeasurable).2 inferInstance
  have hμ2 : MemLp id 2 μ := (memLp_map_measure_iff aestronglyMeasurable_id hW.aemeasurable).mpr hW
  have hme : (∫ x : E, x ∂μ) = m := integral_map hW.aemeasurable aestronglyMeasurable_id
  have hS : ∀ᵐ x ∂μ, x - m ∈ H := by
    rw [← hme]
    exact edgeworth_centered_law_ae_mem_covariance_support hμ2
  have hSM : MeasurableSet {x : E | x - m ∈ H} := by
    exact (Submodule.isClosed_orthogonal (LinearMap.ker (covarianceBilin μ).toLinearMap)).measurableSet.preimage
      (measurable_id.sub measurable_const)
  have hRow (i : ℕ) : ∀ᵐ ω ∂P, (Z i ω : E) = W i ω - m := by
    have hlaw : ∀ᵐ x ∂P.map (W i), x - m ∈ H := (hIdent i).map_eq.symm ▸ hS
    filter_upwards [(ae_map_iff (hIdent i).aemeasurable_fst hSM).mp hlaw] with ω hω
    exact H.starProjection_eq_self_iff.mpr hω
  intro n hn
  filter_upwards [ae_all_iff.2 hRow] with ω hω
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [Submodule.coe_smul, Submodule.coe_sum]
  simp only [hω]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_sub, smul_smul, inv_mul_cancel₀ hnR, one_smul]
  abel




end Hansen_PSE.Ch09.SmoothEdgeworth
