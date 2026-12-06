import Hansen_METRICS.Ch14.InnovationShift
import Hansen_METRICS.Ch14.Stationarity

/-! # ECON Chapter 15: Vector Linear Innovations -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Hansen_METRICS.Ch14
open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Hansen_METRICS.Ch15

/-- The closed linear history of all components and the constant up to a date. -/
def vectorLinearPast {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {m : ℕ} (X : ℤ → Fin m → Lp ℝ 2 P) (t : ℤ) : ClosedSubmodule ℝ (Lp ℝ 2 P) :=
  closedSpan14 (insert (constantOneL2 P) ((fun k : ℤ × Fin m => X k.1 k.2) '' {k | k.1 ≤ t}))

/-- Orthogonal projection errors for predicting each outcome component
from the joint linear past. -/
def vectorInnovation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {m : ℕ} (X : ℤ → Fin m → Lp ℝ 2 P) (t : ℤ) (i : Fin m) : Lp ℝ 2 P :=
  X t i - (vectorLinearPast X (t - 1)).toSubmodule.starProjection (X t i)

private lemma vectorPast_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {m : ℕ} (X : ℤ → Fin m → Lp ℝ 2 P) (t : ℤ) :
    constantOneL2 P ∈ vectorLinearPast X t :=
  subset_closure (Submodule.subset_span (mem_insert _ _))

private lemma vectorPast_obs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {m : ℕ} (X : ℤ → Fin m → Lp ℝ 2 P) {s t : ℤ} (hst : s ≤ t) (i : Fin m) :
    X s i ∈ vectorLinearPast X t :=
  subset_closure (Submodule.subset_span (mem_insert_of_mem _ ⟨⟨s, i⟩, hst, rfl⟩))

private lemma vectorPast_mono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {m : ℕ} (X : ℤ → Fin m → Lp ℝ 2 P) : Monotone (vectorLinearPast X) := by
  intro s t hst
  apply Submodule.topologicalClosure_mono
  exact Submodule.span_mono (insert_subset_insert (image_mono fun k hk => hk.trans hst))

private lemma vectorInnovation_orthogonal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {m : ℕ} (X : ℤ → Fin m → Lp ℝ 2 P) (t : ℤ) (i : Fin m) {w : Lp ℝ 2 P}
    (hw : w ∈ vectorLinearPast X (t - 1)) : ⟪vectorInnovation X t i, w⟫ = 0 :=
  (vectorLinearPast X (t - 1)).toSubmodule.starProjection_inner_eq_zero _ _ hw

private lemma vectorInnovation_mem_current {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {m : ℕ} (X : ℤ → Fin m → Lp ℝ 2 P) (t : ℤ) (i : Fin m) :
    vectorInnovation X t i ∈ vectorLinearPast X t :=
  (vectorLinearPast X t).toSubmodule.sub_mem (vectorPast_obs X le_rfl i)
    (vectorPast_mono X (by omega)
      ((vectorLinearPast X (t - 1)).toSubmodule.starProjection_apply_mem (X t i)))

private lemma inner_vector_obs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {x y : Ω → ℝ} (hx : MemLp x 2 P) (hy : MemLp y 2 P) :
    ⟪hx.toLp x, hy.toLp y⟫ = ∫ ω, x ω * y ω ∂P := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hx.coeFn_toLp, hy.coeFn_toLp] with ω hω hω'
  rw [Real.inner_apply, hω, hω']

private lemma vectorInnovation_cov_shift {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (X : ℤ → Fin m → Lp ℝ 2 P)
    (hMean : ∀ t i, ⟪constantOneL2 P, X t i⟫ = ⟪constantOneL2 P, X 0 i⟫)
    (hCov : ∀ s t i j a, ⟪X (s + a) i, X (t + a) j⟫ = ⟪X s i, X t j⟫)
    (t : ℤ) (i j : Fin m) :
    ⟪vectorInnovation X t i, vectorInnovation X t j⟫ =
      ⟪vectorInnovation X 0 i, vectorInnovation X 0 j⟫ := by
  let obs := fun (a : ℤ) (k : Option (ℤ × Fin m)) =>
    match k with
    | none => constantOneL2 P
    | some k => X (k.1 + a) k.2
  let S : Set (Option (ℤ × Fin m)) := {k | k = none ∨ ∃ s i, k = some (s, i) ∧ s ≤ -1}
  have hGram (k l : Option (ℤ × Fin m)) : ⟪obs t k, obs t l⟫ = ⟪obs 0 k, obs 0 l⟫ := by
    cases k with
    | none => cases l <;> simp only [obs, add_zero, hMean]
    | some k =>
      cases l with
      | none =>
        rw [real_inner_comm (obs t none) (obs t (some k)),
          real_inner_comm (obs 0 none) (obs 0 (some k))]
        simp only [obs, add_zero, hMean]
      | some l => simp only [obs, add_zero, hCov]
  have hPast (a : ℤ) : closedSpan14 (obs a '' S) = vectorLinearPast X (a - 1) := by
    unfold vectorLinearPast
    congr 1
    ext w
    constructor
    · rintro ⟨k, hk, rfl⟩
      rcases hk with rfl | ⟨s, i, rfl, hs⟩
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ ⟨⟨s + a,i⟩, by dsimp; omega, rfl⟩
    · intro hw
      rcases mem_insert_iff.mp hw with rfl | ⟨⟨s, i⟩, hs, rfl⟩
      · exact ⟨none, Or.inl rfl, rfl⟩
      · refine ⟨some (s - a, i), Or.inr ⟨s - a, i, rfl, by dsimp at hs; omega⟩, ?_⟩
        simp [obs]
  have hCross := inner_projection_residual_congr_gram (obs 0) (obs t) hGram S (some (0, i)) (some (0, j))
  rw [hPast t, hPast 0] at hCross
  simp only [obs, zero_add] at hCross
  change ⟪X t i, vectorInnovation X t j⟫ = ⟪X 0 i, vectorInnovation X 0 j⟫ at hCross
  have hRemove (r : ℤ) : ⟪vectorInnovation X r i, vectorInnovation X r j⟫ =
      ⟪X r i, vectorInnovation X r j⟫ := by
    change ⟪X r i - (vectorLinearPast X (r - 1)).toSubmodule.starProjection (X r i),
      vectorInnovation X r j⟫ = _
    rw [inner_sub_left]
    have hOrth := vectorInnovation_orthogonal X r j
      ((vectorLinearPast X (r - 1)).toSubmodule.starProjection_apply_mem (X r i))
    rw [real_inner_comm] at hOrth
    rw [hOrth, sub_zero]
  rw [hRemove t, hRemove 0, hCross]

private lemma map_vectorInnovation {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (L : Lp ℝ 2 Q →ₗᵢ[ℝ] Lp ℝ 2 P) (hOne : L (constantOneL2 Q) = constantOneL2 P)
    {m : ℕ} {X : ℤ → Fin m → Lp ℝ 2 Q} {Y : ℤ → Fin m → Lp ℝ 2 P} (a : ℤ)
    (hXY : ∀ t i, L (X t i) = Y (t + a) i) (i : Fin m) :
    L (vectorInnovation X 0 i) = vectorInnovation Y a i := by
  have hMap :
      (vectorLinearPast X (0 - 1)).toSubmodule.map L.toLinearMap = (vectorLinearPast Y (a - 1)).toSubmodule := by
    unfold vectorLinearPast
    rw [map_closedSpan14, Set.image_insert_eq, hOne, Set.image_image]
    congr 2
    ext w
    constructor
    · intro hw
      rcases mem_insert_iff.mp hw with rfl | ⟨⟨s, j⟩, hs, rfl⟩
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ ⟨⟨s + a, j⟩, by dsimp at hs ⊢; omega, (hXY s j).symm⟩
    · intro hw
      rcases mem_insert_iff.mp hw with rfl | ⟨⟨s, j⟩, hs, rfl⟩
      · exact mem_insert _ _
      · refine mem_insert_of_mem _ ⟨⟨s - a, j⟩, by dsimp at hs ⊢; omega, ?_⟩
        change L (X (s - a) j) = Y s j
        rw [hXY, sub_add_cancel]
  rw [vectorInnovation, vectorInnovation, map_sub, map_projection_of_map_eq L hMap,
    hXY, zero_add]

private lemma stationary_vector_innovation_version {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {Y : ℤ → Ω → Fin m → ℝ}
    (hY : ∀ t, Measurable (Y t)) (hStrict : StrictlyStationary P Y)
    (hL : ∀ t i, MemLp (fun ω => Y t ω i) 2 P) :
    let X := fun t i => (hL t i).toLp _
    ∃ e : ℤ → Ω → Fin m → ℝ, (∀ t, Measurable (e t)) ∧
      (∀ t i, ⇑(vectorInnovation X t i) =ᵐ[P] fun ω => e t ω i) ∧ StrictlyStationary P e := by
  intro X
  let Path := ℤ → Fin m → ℝ
  let path : Ω → Path := fun ω t => Y t ω
  let Q := processLaw P Y
  have hPath : MeasurePreserving path P Q := ⟨measurable_pi_iff.mpr hY, rfl⟩
  let _ : IsProbabilityMeasure Q := ⟨by simp [Q, processLaw]⟩
  let V := fun t (i : Fin m) (w : Path) => w t i
  have hV (t : ℤ) (i : Fin m) : Measurable (V t i) :=
    (measurable_pi_apply i).comp (measurable_pi_apply t)
  have hQ (t : ℤ) (i : Fin m) : MemLp (V t i) 2 Q := by
    exact (memLp_map_measure_iff (hV t i).aestronglyMeasurable hPath.measurable.aemeasurable).mpr (hL t i)
  let U := fun t i => (hQ t i).toLp _
  let E := fun (w : Path) (i : Fin m) => (vectorInnovation U 0 i) w
  have hE : Measurable E := measurable_pi_iff.mpr fun i => (Lp.stronglyMeasurable (vectorInnovation U 0 i)).measurable
  let ψ := fun (w : Path) (t : ℤ) => E (timeShiftBy t w)
  let e := fun t ω => ψ (path ω) t
  have hψ : Measurable ψ := measurable_pi_iff.mpr fun t => hE.comp (measurable_timeShiftBy t)
  refine ⟨e, fun t => (hE.comp (measurable_timeShiftBy t)).comp hPath.measurable, ?_, ?_⟩
  · intro t i
    let H := (strictlyStationary_shiftBy hStrict t).comp hPath
    let L : Lp ℝ 2 Q →ₗᵢ[ℝ] Lp ℝ 2 P := Lp.compMeasurePreservingₗᵢ ℝ (timeShiftBy t ∘ path) H
    have hOne : L (constantOneL2 Q) = constantOneL2 P := by
      change Lp.compMeasurePreserving _ H _ = _
      rw [constantOneL2, Lp.toLp_compMeasurePreserving]
      rfl
    have hXY (s : ℤ) (j : Fin m) : L (U s j) = X (s + t) j := by
      change Lp.compMeasurePreserving _ H ((hQ s j).toLp _) = _
      rw [Lp.toLp_compMeasurePreserving]
      rfl
    have h := map_vectorInnovation L hOne t hXY i
    rw [← h]
    exact Lp.coeFn_compMeasurePreserving _ H
  · have hMap : processLaw P e = Q.map ψ := by
      change P.map (ψ ∘ path) = (P.map path).map ψ
      rw [Measure.map_map hψ hPath.measurable]
    have hComp : (timeShift ∘ ψ) = ψ ∘ timeShift := by
      funext z t
      change E (timeShiftBy (t + 1) z) = E (timeShiftBy t (timeShift z))
      congr 1
      funext s
      change z (s + (t + 1)) = z ((s + t) + 1)
      rw [add_assoc]
    refine ⟨measurable_timeShift, ?_⟩
    rw [hMap, Measure.map_map measurable_timeShift hψ, hComp,
      ← Measure.map_map hψ measurable_timeShift, hStrict.map_eq]

set_option maxHeartbeats 1200000 in
/-- ECON Theorem 15.1.
Projection on the joint linear past yields mean-zero vector innovations
with a common covariance and orthogonality across dates. A strictly
stationary outcome process yields strictly stationary innovation versions. -/
theorem theorem_15_1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ} (Y : ℤ → Ω → Fin m → ℝ) (hY : ∀ t, Measurable (Y t))
    (hL : ∀ t i, MemLp (fun ω => Y t ω i) 2 P)
    (hMean : ∀ t i, (∫ ω, Y t ω i ∂P) = ∫ ω, Y 0 ω i ∂P)
    (hCov : ∀ s t i j a, (∫ ω, Y (s + a) ω i * Y (t + a) ω j ∂P) =
      ∫ ω, Y s ω i * Y t ω j ∂P) :
    let X := fun t i => (hL t i).toLp _
    let eL := vectorInnovation X
    (∀ t i, X t i = (vectorLinearPast X (t - 1)).toSubmodule.starProjection (X t i) + eL t i) ∧
    (∀ t i, ⟪eL t i, constantOneL2 P⟫ = 0) ∧
    (∀ s t i j, s < t → ⟪eL s i, eL t j⟫ = 0) ∧
    (∀ t i j, ⟪eL t i, eL t j⟫ = ⟪eL 0 i, eL 0 j⟫) ∧
    (StrictlyStationary P Y → ∃ e : ℤ → Ω → Fin m → ℝ, (∀ t, Measurable (e t)) ∧
      (∀ t i, ⇑(eL t i) =ᵐ[P] fun ω => e t ω i) ∧ StrictlyStationary P e) := by
  intro X eL
  refine ⟨?_, ?_, ?_, ?_, fun hS => stationary_vector_innovation_version hY hS hL⟩
  · intro t i
    unfold eL vectorInnovation
    abel
  · exact fun t i => vectorInnovation_orthogonal X t i (vectorPast_one X (t - 1))
  · intro s t i j hst
    rw [real_inner_comm]
    exact vectorInnovation_orthogonal X t j (vectorPast_mono X (by omega) (vectorInnovation_mem_current X s i))
  · apply vectorInnovation_cov_shift X
    · intro t i
      simp only [constantOneL2, X, inner_vector_obs, one_mul, hMean]
    · intro s t i j a
      simp only [X, inner_vector_obs, hCov]

end Hansen_METRICS.Ch15
