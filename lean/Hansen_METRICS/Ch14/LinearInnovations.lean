import Hansen_METRICS.Ch14.SecondMoments
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.Subspace

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Hansen_METRICS.Ch14

/-- ECON Theorem 14.16. The L² class of the constant one. -/
def constantOneL2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] :
    Lp ℝ 2 P :=
  (memLp_const (μ := P) (p := 2) (1 : ℝ)).toLp (fun _ => 1)

/-- ECON Theorem 14.16. The closed span of the constant and the observations
up to and including date `t`. -/
def closedLinearPast {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (Y : ℤ → Lp ℝ 2 P) (t : ℤ) : ClosedSubmodule ℝ (Lp ℝ 2 P) :=
  (Submodule.span ℝ (insert (constantOneL2 P) (Y '' Iic t))).closure

/-- ECON Theorem 14.16. The linear innovation is the orthogonal projection
error from predicting the current observation with its past. -/
def linearInnovation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (Y : ℤ → Lp ℝ 2 P) (t : ℤ) : Lp ℝ 2 P :=
  Y t - (closedLinearPast Y (t - 1)).toSubmodule.starProjection (Y t)

/-- ECON Theorem 14.16. The constant lies in every closed linear history. -/
theorem mem_closedLinearPast_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (Y : ℤ → Lp ℝ 2 P) (t : ℤ) :
    constantOneL2 P ∈ closedLinearPast Y t :=
  subset_closure (Submodule.subset_span (mem_insert _ _))

/-- ECON Theorem 14.16. Every earlier observation lies in the closed linear history. -/
theorem mem_closedLinearPast_obs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (Y : ℤ → Lp ℝ 2 P) {s t : ℤ} (h : s ≤ t) :
    Y s ∈ closedLinearPast Y t :=
  subset_closure (Submodule.subset_span (mem_insert_of_mem _ ⟨s, h, rfl⟩))

/-- ECON Theorem 14.16. The closed prediction spaces increase with time. -/
theorem closedLinearPast_mono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (Y : ℤ → Lp ℝ 2 P) : Monotone (closedLinearPast Y) := by
  intro s t h
  exact Submodule.topologicalClosure_mono (Submodule.span_mono
    (insert_subset_insert (image_mono (Iic_subset_Iic.mpr h))))

/-- ECON Theorem 14.16. An innovation is orthogonal to every earlier
linear predictor, including the constant and all earlier observations. -/
theorem linearInnovation_orthogonal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (Y : ℤ → Lp ℝ 2 P) {t : ℤ} {w : Lp ℝ 2 P}
    (hw : w ∈ closedLinearPast Y (t - 1)) : ⟪linearInnovation Y t, w⟫ = 0 :=
  Submodule.starProjection_inner_eq_zero (Y t) w hw

/-- ECON Theorem 14.16. Innovations have zero mean. -/
theorem linearInnovation_mean_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (Y : ℤ → Lp ℝ 2 P) (t : ℤ) :
    (∫ ω, linearInnovation Y t ω ∂P) = 0 := by
  have h := linearInnovation_orthogonal Y (mem_closedLinearPast_one Y (t - 1))
  rw [MeasureTheory.L2.inner_def] at h
  refine (integral_congr_ae ?_).trans h
  filter_upwards [(memLp_const (μ := P) (p := 2) (1 : ℝ)).coeFn_toLp] with ω hω
  rw [Real.inner_apply, show constantOneL2 P ω = 1 from hω, mul_one]

/-- ECON Theorem 14.16. The innovation is in its contemporaneous prediction space. -/
theorem linearInnovation_mem {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (Y : ℤ → Lp ℝ 2 P) (t : ℤ) :
    linearInnovation Y t ∈ closedLinearPast Y t :=
  (closedLinearPast Y t).toSubmodule.sub_mem (mem_closedLinearPast_obs Y le_rfl)
    (closedLinearPast_mono Y (show t - 1 ≤ t by omega)
      (Submodule.starProjection_apply_mem (closedLinearPast Y (t - 1)).toSubmodule (Y t)))

/-- ECON Theorem 14.16. Innovations at distinct dates are orthogonal. -/
theorem linearInnovation_orthogonal_of_lt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (Y : ℤ → Lp ℝ 2 P) {s t : ℤ} (h : s < t) :
    ⟪linearInnovation Y t, linearInnovation Y s⟫ = 0 :=
  linearInnovation_orthogonal Y
    (closedLinearPast_mono Y (show s ≤ t - 1 by omega) (linearInnovation_mem Y s))

/-- ECON Theorem 14.16. The second moment of the innovation is bounded by
the second moment of the observation. -/
theorem linearInnovation_norm_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (Y : ℤ → Lp ℝ 2 P) (t : ℤ) :
    ‖linearInnovation Y t‖ ≤ ‖Y t‖ := by
  let U := (closedLinearPast Y (t - 1)).toSubmodule
  have h := U.starProjection_minimal (Y t)
  change ‖linearInnovation Y t‖ = _ at h
  rw [h]
  exact (ciInf_le ⟨0, fun _ ⟨x, hx⟩ => hx ▸ norm_nonneg (Y t - (x : Lp ℝ 2 P))⟩
    (0 : U)).trans_eq (by simp)

/-- ECON Theorem 14.16. The inner product of the observation with its own
innovation equals the innovation's second moment. -/
theorem inner_observation_linearInnovation {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (Y : ℤ → Lp ℝ 2 P) (t : ℤ) :
    ⟪Y t, linearInnovation Y t⟫ = ‖linearInnovation Y t‖ ^ 2 := by
  let U := (closedLinearPast Y (t - 1)).toSubmodule
  have he : Y t = linearInnovation Y t + U.starProjection (Y t) := by
    simp [linearInnovation, U]
  have h₀ := linearInnovation_orthogonal Y (Submodule.starProjection_apply_mem U (Y t))
  calc
    ⟪Y t, linearInnovation Y t⟫ =
        ⟪linearInnovation Y t + U.starProjection (Y t), linearInnovation Y t⟫ := congrArg
      (fun x : Lp ℝ 2 P => ⟪x, linearInnovation Y t⟫) he
    _ = _ := by rw [inner_add_left, real_inner_self_eq_norm_sq, ← real_inner_comm (U.starProjection (Y t)),
      h₀, add_zero]

set_option maxHeartbeats 1100000 in
/-- ECON Theorem 14.17. Increasing the information date by one adds the
scalar orthogonal projection onto that date's innovation. -/
theorem closedLinearPast_projection_succ {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (Y : ℤ → Lp ℝ 2 P) (s : ℤ) (x : Lp ℝ 2 P) :
    (closedLinearPast Y s).toSubmodule.starProjection x =
    (closedLinearPast Y (s - 1)).toSubmodule.starProjection x +
      (⟪x, linearInnovation Y s⟫ / ‖linearInnovation Y s‖ ^ 2) • linearInnovation Y s := by
  let U := (closedLinearPast Y (s - 1)).toSubmodule
  let V := (closedLinearPast Y s).toSubmodule
  let e := linearInnovation Y s
  let a := ⟪x, e⟫ / ‖e‖ ^ 2
  let p := U.starProjection x + a • e
  have hv : U ≤ V := closedLinearPast_mono Y (by omega)
  have hp : p ∈ V :=
    V.add_mem (hv (U.starProjection_apply_mem x)) (V.smul_mem _ (linearInnovation_mem Y s))
  apply V.eq_starProjection_of_mem_of_inner_eq_zero hp
  have hPast (w : Lp ℝ 2 P) (hw : w ∈ U) : ⟪x - p, w⟫ = 0 := by
    rw [show x - p = (x - U.starProjection x) - a • e by simp only [p, sub_add_eq_sub_sub],
      inner_sub_left, U.starProjection_inner_eq_zero x w hw,
      real_inner_smul_left, linearInnovation_orthogonal Y hw, mul_zero, sub_zero]
  have hNew : ⟪x - p, e⟫ = 0 := by
    by_cases h : e = 0
    · rw [h, inner_zero_right]
    have he : ‖e‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr h)
    change ⟪x - (U.starProjection x + a • e), e⟫ = 0
    rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hProj : ⟪U.starProjection x, e⟫ = 0 :=
      inner_eq_zero_symm.mp (linearInnovation_orthogonal Y (U.starProjection_apply_mem x))
    dsimp [a]
    rw [hProj, zero_add, div_mul_cancel₀ _ he, sub_self]
  have he : Y s = U.starProjection (Y s) + e := by
    simp [e, linearInnovation, U]
  let W := LinearMap.ker (innerSL ℝ (x - p)).toLinearMap
  have hW : IsClosed (W : Set (Lp ℝ 2 P)) := (innerSL ℝ (x - p)).isClosed_ker
  have hspan : Submodule.span ℝ (insert (constantOneL2 P) (Y '' Iic s)) ≤ W := by
    apply Submodule.span_le.mpr
    rintro w (rfl | ⟨r, hr, rfl⟩)
    · exact hPast _ (mem_closedLinearPast_one Y _)
    rcases eq_or_lt_of_le (show r ≤ s from hr) with heq | hlt
    · subst r
      change ⟪x - p, Y s⟫ = 0
      rw [he, inner_add_right, hPast _ (U.starProjection_apply_mem _), hNew, add_zero]
    · exact hPast _ (mem_closedLinearPast_obs Y (show r ≤ s - 1 by omega))
  intro w hw
  exact (closure_minimal (show (↑(Submodule.span ℝ (insert (constantOneL2 P) (Y '' Iic s))) :
    Set (Lp ℝ 2 P)) ⊆ W from hspan) hW hw : w ∈ W)

set_option maxHeartbeats 1500000 in
/-- ECON Theorem 14.17. At a given date the one-step projection identities
telescope, and the orthonormalized innovations give Bessel summability. -/
theorem linearInnovation_wold_at {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (Y : ℤ → Lp ℝ 2 P) {σ : ℝ} (hσ : 0 < σ)
    (hNorm : ∀ s, ‖linearInnovation Y s‖ = σ) (t : ℤ) :
    let e := linearInnovation Y
    let b := fun (j : ℕ) => ⟪Y t, e (t - j)⟫ / σ ^ 2
    b 0 = 1 ∧ Summable (fun j => b j ^ 2) ∧
      ∃ μ : Lp ℝ 2 P,
        Tendsto (fun m : ℕ => (closedLinearPast Y (t - m)).toSubmodule.starProjection (Y t))
          atTop (𝓝 μ) ∧
        HasSum (fun j : ℕ => b j • e (t - j)) (Y t - μ) := by
  intro e b
  let v := fun j : ℕ => σ⁻¹ • e (t - j)
  have hv : Orthonormal ℝ v := by
    constructor
    · intro j
      rw [show ‖v j‖ = |σ⁻¹| * ‖e (t - j)‖ by simp [v, norm_smul, Real.norm_eq_abs],
        abs_of_pos (inv_pos.mpr hσ), hNorm, inv_mul_cancel₀ hσ.ne']
    · intro i j hij
      have hDate : t - (i : ℤ) ≠ t - (j : ℤ) := by omega
      have hOrtho : ⟪e (t - i), e (t - j)⟫ = 0 := by
        rcases lt_or_gt_of_ne hDate with h | h
        · exact inner_eq_zero_symm.mp (linearInnovation_orthogonal_of_lt Y h)
        · exact linearInnovation_orthogonal_of_lt Y h
      simp [v, real_inner_smul_left, real_inner_smul_right, hOrtho]
  let c := fun j => ⟪v j, Y t⟫
  have hc : Summable (fun j => c j ^ 2) := by
    simpa only [Real.norm_eq_abs, sq_abs, c] using hv.inner_products_summable (Y t)
  have hCoeff (j : ℕ) : b j = σ⁻¹ * c j := by
    change ⟪Y t, e (t - j)⟫ / σ ^ 2 = σ⁻¹ * ⟪σ⁻¹ • e (t - j), Y t⟫
    rw [real_inner_smul_left, real_inner_comm (Y t)]
    field_simp [hσ.ne']
  have hb : Summable (fun j => b j ^ 2) := by
    simpa only [hCoeff, mul_pow] using hc.mul_left ((σ⁻¹) ^ 2)
  have hTerm (j : ℕ) : c j • v j = b j • e (t - j) := by
    rw [hCoeff]
    simp [v, smul_smul, mul_comm]
  have hSum : Summable (fun j => b j • e (t - j)) := by
    have h := (hv.orthogonalFamily.summable_iff_norm_sq_summable c).mpr (by
      simpa only [Real.norm_eq_abs, sq_abs] using hc)
    simpa only [LinearIsometry.toSpanSingleton_apply, hTerm] using h
  let P₀ := fun s => (closedLinearPast Y s).toSubmodule.starProjection (Y t)
  have telescope (m : ℕ) :
      Y t = P₀ (t - m) + ∑ j ∈ Finset.range m, b j • e (t - j) := by
    induction m with
    | zero =>
      simp only [Nat.cast_zero, sub_zero, Finset.range_zero, Finset.sum_empty, add_zero, P₀]
      exact (Submodule.starProjection_eq_self_iff.mpr (mem_closedLinearPast_obs Y le_rfl)).symm
    | succ m ih =>
      have hStep : P₀ (t - (m : ℤ)) = P₀ (t - (m + 1 : ℕ)) + b m • e (t - m) := by
        have h := closedLinearPast_projection_succ Y (t - (m : ℤ)) (Y t)
        rw [hNorm] at h
        simpa only [P₀, b, e, Nat.cast_succ, sub_sub] using h
      rw [ih, hStep, Finset.sum_range_succ, add_assoc]
      ac_rfl
  refine ⟨?_, hb, Y t - ∑' j, b j • e (t - j), ?_, ?_⟩
  · change ⟪Y t, e (t - (0 : ℕ))⟫ / σ ^ 2 = 1
    rw [Nat.cast_zero, sub_zero, inner_observation_linearInnovation, hNorm, div_self (pow_ne_zero _ hσ.ne')]
  · have hlim := (tendsto_const_nhds (x := Y t)).sub hSum.hasSum.tendsto_sum_nat
    refine hlim.congr fun m => ?_
    exact eq_sub_of_add_eq (telescope m).symm |>.symm
  · simpa only [sub_sub_cancel] using hSum.hasSum

end Hansen_METRICS.Ch14
