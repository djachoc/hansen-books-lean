import Hansen_METRICS.Ch14.LinearInnovations
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace Topology

namespace Hansen_METRICS.Ch14

/-- ECON Theorem 14.16. The closed real linear span of a family of predictors. -/
def closedSpan14 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (s : Set V) : ClosedSubmodule ℝ V := (Submodule.span ℝ s).closure

/-- ECON Theorem 14.16. An isometry maps a closed span to the closed span
of the images of its generators. -/
theorem map_closedSpan14 {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ V] [InnerProductSpace ℝ W] [CompleteSpace V]
    (L : V →ₗᵢ[ℝ] W) (s : Set V) :
    (closedSpan14 s).toSubmodule.map L.toLinearMap = (closedSpan14 (L '' s)).toSubmodule := by
  apply SetLike.coe_injective
  change L '' closure (↑(Submodule.span ℝ s) : Set V) = closure (↑(Submodule.span ℝ (L '' s)) : Set W)
  have h := Submodule.map_span L.toLinearMap s
  change (Submodule.span ℝ s).map L.toLinearMap = Submodule.span ℝ (L '' s) at h
  rw [← h]
  exact ((L.isometry.isClosedEmbedding.isClosedMap).closure_image_eq_of_continuous
    L.continuous (↑(Submodule.span ℝ s) : Set V)).symm

set_option maxHeartbeats 1200000 in
private theorem gram_isometry {ι V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ V] [InnerProductSpace ℝ W] [CompleteSpace W]
    (x : ι → V) (y : ι → W) (hGram : ∀ i j, ⟪y i, y j⟫ = ⟪x i, x j⟫) :
    let K := closedSpan14 (range x)
    let X : ι → K := fun i => ⟨x i, subset_closure (Submodule.subset_span (mem_range_self i))⟩
    ∃ L : K →ₗᵢ[ℝ] W, ∀ i, L (X i) = y i := by
  classical
  intro K X
  let e := Finsupp.linearCombination ℝ X
  let f := Finsupp.linearCombination ℝ y
  have he : K.toSubmodule.subtype.comp e = Finsupp.linearCombination ℝ x := by
    apply Finsupp.lhom_ext
    intro i a
    simp [e, X, Finsupp.linearCombination_single]
  have hDense : DenseRange e := by
    intro w
    have hSet : (Subtype.val '' range e : Set V) = (↑(Submodule.span ℝ (range x)) : Set V) := by
      rw [← Set.range_comp]
      exact congrArg (fun g : (ι →₀ ℝ) →ₗ[ℝ] V => (↑(LinearMap.range g) : Set V)) he |>.trans
        (congrArg (fun B : Submodule ℝ V => (B : Set V)) (Finsupp.range_linearCombination ℝ (v := x)))
    rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, hSet]
    exact w.2
  have hNorm (c : ι →₀ ℝ) : ‖f c‖ = ‖e c‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    change ⟪f c, f c⟫ = ⟪(↑(e c) : V), (↑(e c) : V)⟫
    have hco : ((e c : K) : V) = Finsupp.linearCombination ℝ x c :=
      DFunLike.congr_fun he c
    rw [hco]
    simp only [f, Finsupp.linearCombination_apply, Finsupp.sum_inner, Finsupp.inner_sum,
      real_inner_smul_left, real_inner_smul_right, hGram]
  let L := f.extendOfIsometry hDense hNorm
  refine ⟨L, fun i => ?_⟩
  simpa only [e, f, Finsupp.linearCombination_single, one_smul] using
    LinearMap.extendOfIsometry_eq f hDense hNorm (Finsupp.single i 1)

/-- ECON Theorem 14.16. Orthogonal projection commutes with an isometric
embedding when the target space is the image of the predictor space. -/
theorem map_projection_of_map_eq {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ V] [InnerProductSpace ℝ W] (L : V →ₗᵢ[ℝ] W)
    {S : Submodule ℝ V} {T : Submodule ℝ W} [S.HasOrthogonalProjection] [T.HasOrthogonalProjection]
    (hST : S.map L.toLinearMap = T) (v : V) :
    L (S.starProjection v) = T.starProjection (L v) := by
  symm
  apply T.eq_starProjection_of_mem_of_inner_eq_zero
  · rw [← hST]
    exact ⟨S.starProjection v, S.starProjection_apply_mem v, rfl⟩
  · intro w hw
    rw [← hST] at hw
    obtain ⟨u, hu, rfl⟩ := hw
    change ⟪L v - L (S.starProjection v), L u⟫ = 0
    rw [← map_sub, L.inner_map_map, S.starProjection_inner_eq_zero v u hu]

set_option maxHeartbeats 1300000 in
/-- ECON Theorem 14.16. Equality of Gram matrices preserves the mixed inner
product of an observation and a projection residual for any predictor subset. -/
theorem inner_projection_residual_congr_gram {ι V W : Type*}
    [NormedAddCommGroup V] [NormedAddCommGroup W] [InnerProductSpace ℝ V] [InnerProductSpace ℝ W]
    [CompleteSpace V] [CompleteSpace W] (x : ι → V) (y : ι → W)
    (hGram : ∀ i j, ⟪y i, y j⟫ = ⟪x i, x j⟫) (S : Set ι) (i j : ι) :
    ⟪y i, y j - (closedSpan14 (y '' S)).toSubmodule.starProjection (y j)⟫ =
      ⟪x i, x j - (closedSpan14 (x '' S)).toSubmodule.starProjection (x j)⟫ := by
  let K := closedSpan14 (range x)
  let X : ι → K := fun a => ⟨x a, subset_closure (Submodule.subset_span (mem_range_self a))⟩
  obtain ⟨L, hL⟩ := gram_isometry x y hGram
  let L₀ : K →ₗᵢ[ℝ] V := K.toSubmodule.subtypeₗᵢ
  let U := (closedSpan14 (X '' S)).toSubmodule
  have hMap₁ : U.map L.toLinearMap = (closedSpan14 (y '' S)).toSubmodule := by
    rw [map_closedSpan14, Set.image_image]
    rw [show (fun i => L (X i)) = y from funext hL]
  have hMap₀ : U.map L₀.toLinearMap = (closedSpan14 (x '' S)).toSubmodule := by
    rw [map_closedSpan14, Set.image_image]
    rfl
  have hProj₁ := map_projection_of_map_eq L hMap₁ (X j)
  have hProj₀ := map_projection_of_map_eq L₀ hMap₀ (X j)
  rw [hL j] at hProj₁
  rw [show L₀ (X j) = x j from rfl] at hProj₀
  rw [← hProj₁, ← hProj₀, ← hL i, ← hL j, ← map_sub]
  change _ = ⟪L₀ (X i), L₀ (X j) - L₀ (U.starProjection (X j))⟫
  rw [← map_sub, L.inner_map_map, L₀.inner_map_map]

private theorem inner_L2_observations {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hx : MemLp X 2 P) (hy : MemLp Y 2 P) :
    ⟪hx.toLp X, hy.toLp Y⟫ = ∫ ω, X ω * Y ω ∂P := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hx.coeFn_toLp, hy.coeFn_toLp] with ω hω hω'
  rw [Real.inner_apply, hω, hω']

private theorem inner_L2_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} (hx : MemLp X 2 P) :
    ⟪constantOneL2 P, hx.toLp X⟫ = ∫ ω, X ω ∂P := by
  rw [constantOneL2, inner_L2_observations]
  simp

set_option maxHeartbeats 1600000 in
/-- ECON Theorem 14.16. Covariance stationarity preserves all mixed inner
products between observations and time-shifted linear innovations. -/
theorem inner_observation_innovation_shift {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℤ → Ω → ℝ} (hY : CovarianceStationary P Y)
    (t s k : ℤ) :
    let X := fun j => (hY.memLp j).toLp (Y j)
    ⟪X (t + k), linearInnovation X (s + k)⟫ = ⟪X t, linearInnovation X s⟫ := by
  intro X
  let x := fun i : Option ℤ => i.elim (constantOneL2 P) X
  let y := fun i : Option ℤ => i.elim (constantOneL2 P) (fun j => X (j + k))
  have hGram (i j : Option ℤ) : ⟪y i, y j⟫ = ⟪x i, x j⟫ := by
    cases i <;> cases j
    · rfl
    · rename_i j
      change ⟪constantOneL2 P, X (j + k)⟫ = ⟪constantOneL2 P, X j⟫
      simp only [X, inner_L2_one, hY.mean_eq]
    · rename_i i
      change ⟪X (i + k), constantOneL2 P⟫ = ⟪X i, constantOneL2 P⟫
      simp only [real_inner_comm (constantOneL2 P), X, inner_L2_one, hY.mean_eq]
    · rename_i i j
      change ⟪X (i + k), X (j + k)⟫ = ⟪X i, X j⟫
      simp only [X, inner_L2_observations]
      have hc := hY.covariance_eq (i + k) (j + k)
      rw [show j + k - (i + k) = j - i by ring, ← hY.covariance_eq i j] at hc
      rw [covariance_eq_sub (hY.memLp _) (hY.memLp _),
        covariance_eq_sub (hY.memLp _) (hY.memLp _)] at hc
      simpa only [hY.mean_eq, sub_left_inj, Pi.mul_apply] using hc
  let S : Set (Option ℤ) := { o | o.elim True (fun j => j ≤ s - 1) }
  have hS₀ : x '' S = insert (constantOneL2 P) (X '' Iic (s - 1)) := by
    ext z
    constructor
    · rintro ⟨i, hi, rfl⟩
      cases i with
      | none => exact mem_insert _ _
      | some i => exact mem_insert_of_mem _ ⟨i, hi, rfl⟩
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨none, trivial, rfl⟩
      · exact ⟨some i, hi, rfl⟩
  have hS₁ : y '' S = insert (constantOneL2 P) (X '' Iic (s + k - 1)) := by
    ext z
    constructor
    · rintro ⟨i, hi, rfl⟩
      cases i with
      | none => exact mem_insert _ _
      | some i =>
        change i ≤ s - 1 at hi
        exact mem_insert_of_mem _ ⟨i + k, by change i + k ≤ s + k - 1; omega, rfl⟩
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨none, trivial, rfl⟩
      · change i ≤ s + k - 1 at hi
        exact ⟨some (i - k), by change i - k ≤ s - 1; omega,
          by change X (i - k + k) = X i; rw [sub_add_cancel]⟩
  have h := inner_projection_residual_congr_gram x y hGram S (some t) (some s)
  rw [hS₀, hS₁] at h
  exact h

/-- ECON Theorem 14.16. An isometry that carries the observations and the
constant to another probability space commutes with linear innovations. -/
theorem linearInnovation_map_isometry {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (L : Lp ℝ 2 P →ₗᵢ[ℝ] Lp ℝ 2 Q) (hOne : L (constantOneL2 P) = constantOneL2 Q)
    {X : ℤ → Lp ℝ 2 P} {Y : ℤ → Lp ℝ 2 Q} (hXY : ∀ t, L (X t) = Y t) (t : ℤ) :
    L (linearInnovation X t) = linearInnovation Y t := by
  have hMap :
      (closedLinearPast X (t - 1)).toSubmodule.map L.toLinearMap =
        (closedLinearPast Y (t - 1)).toSubmodule := by
    change (closedSpan14 (insert (constantOneL2 P) (X '' Iic (t - 1)))).toSubmodule.map L.toLinearMap =
      (closedSpan14 (insert (constantOneL2 Q) (Y '' Iic (t - 1)))).toSubmodule
    rw [map_closedSpan14, Set.image_insert_eq, hOne, Set.image_image,
      show (fun s => L (X s)) = Y from funext hXY]
  rw [linearInnovation, linearInnovation, map_sub, map_projection_of_map_eq L hMap, hXY]

end Hansen_METRICS.Ch14
