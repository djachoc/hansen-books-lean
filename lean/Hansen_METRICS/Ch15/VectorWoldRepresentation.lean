import Hansen_METRICS.Ch15.VectorInnovations
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # ECON Chapter 15: Vector Wold Representation -/


set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Set
open Hansen_METRICS.Ch14
open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace ENNReal Topology
noncomputable section
namespace Hansen_METRICS.Ch15



private lemma vector_wold_inner {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a b : Ω → ℝ} (ha : MemLp a 2 P) (hb : MemLp b 2 P) :
    ⟪ha.toLp a, hb.toLp b⟫ = ∫ ω, a ω * b ω ∂P := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with ω hω hw
  rw [Real.inner_apply, hω, hw]

private lemma vector_wold_past_mono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {m : ℕ} (X : ℤ → Fin m → Lp ℝ 2 P) :
    Monotone (vectorLinearPast X) := by
  intro s t hst
  apply Submodule.topologicalClosure_mono
  exact Submodule.span_mono (Set.insert_subset_insert (Set.image_mono fun k hk => hk.trans hst))

private lemma vector_wold_mem {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {m : ℕ} (X : ℤ → Fin m → Lp ℝ 2 P) {s t : ℤ}
    (hst : s ≤ t) (i : Fin m) : X s i ∈ vectorLinearPast X t :=
  subset_closure (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨⟨s, i⟩, hst, rfl⟩))

set_option maxHeartbeats 850000 in
private lemma vector_wold_cross_shift {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {m : ℕ} (X : ℤ → Fin m → Lp ℝ 2 P)
    (hMean : ∀ t i, ⟪constantOneL2 P, X t i⟫ = ⟪constantOneL2 P, X 0 i⟫)
    (hCross : ∀ s t i j a, ⟪X (s + a) i, X (t + a) j⟫ = ⟪X s i, X t j⟫)
    (a t : ℤ) (i j : Fin m) :
    ⟪X (t + a) i, vectorInnovation X a j⟫ = ⟪X t i, vectorInnovation X 0 j⟫ := by
  let obs := fun (b : ℤ) (k : Option (ℤ × Fin m)) => match k with
    | none => constantOneL2 P
    | some k => X (k.1 + b) k.2
  let S : Set (Option (ℤ × Fin m)) := {k | k = none ∨ ∃ s i, k = some (s, i) ∧ s ≤ -1}
  have hGram (k l : Option (ℤ × Fin m)) : ⟪obs a k, obs a l⟫ = ⟪obs 0 k, obs 0 l⟫ := by
    cases k with
    | none => cases l <;> simp only [obs, add_zero, hMean]
    | some k =>
      cases l with
      | none =>
        rw [real_inner_comm (obs a none) (obs a (some k)),
          real_inner_comm (obs 0 none) (obs 0 (some k))]
        simp only [obs, add_zero, hMean]
      | some l => simp only [obs, add_zero, hCross]
  have hPast (b : ℤ) : closedSpan14 (obs b '' S) = vectorLinearPast X (b - 1) := by
    unfold vectorLinearPast
    congr 1
    ext w
    constructor
    · rintro ⟨k, hk, rfl⟩
      rcases hk with rfl | ⟨s, i, rfl, hs⟩
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ ⟨⟨s + b, i⟩, by dsimp; omega, rfl⟩
    · intro hw
      rcases Set.mem_insert_iff.mp hw with rfl | ⟨⟨s, i⟩, hs, rfl⟩
      · exact ⟨none, Or.inl rfl, rfl⟩
      · refine ⟨some (s - b, i), Or.inr ⟨s - b, i, rfl, by dsimp at hs; omega⟩, ?_⟩
        simp [obs]
  have h := inner_projection_residual_congr_gram (obs 0) (obs a) hGram S (some (t, i)) (some (0, j))
  rw [hPast a, hPast 0] at h
  simpa only [obs, add_zero, zero_add, vectorInnovation] using h

set_option maxHeartbeats 850000 in
private lemma vector_wold_projection_step {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {m : ℕ} (X : ℤ → Fin m → Lp ℝ 2 P) (t : ℤ) (x : Lp ℝ 2 P)
    {S : Matrix (Fin m) (Fin m) ℝ} (hS : IsUnit S.det)
    (hGram : ∀ i j, ⟪vectorInnovation X t i, vectorInnovation X t j⟫ = S i j) :
    let c := (fun j => ⟪x, vectorInnovation X t j⟫) ᵥ* S⁻¹
    (vectorLinearPast X t).toSubmodule.starProjection x =
      (vectorLinearPast X (t - 1)).toSubmodule.starProjection x +
        ∑ j, c j • vectorInnovation X t j := by
  intro c
  let U := (vectorLinearPast X (t - 1)).toSubmodule
  let V := (vectorLinearPast X t).toSubmodule
  let e := vectorInnovation X t
  let p := U.starProjection x + ∑ j, c j • e j
  have hUV : U ≤ V := vector_wold_past_mono X (by omega)
  have he (j : Fin m) : e j ∈ V :=
    V.sub_mem (vector_wold_mem X le_rfl j) (hUV (U.starProjection_apply_mem (X t j)))
  have hEU (j : Fin m) {w : Lp ℝ 2 P} (hw : w ∈ U) : ⟪e j, w⟫ = 0 :=
    U.starProjection_inner_eq_zero (X t j) w hw
  have hp : p ∈ V := V.add_mem (hUV (U.starProjection_apply_mem x))
    (V.sum_mem fun j _ => V.smul_mem (c j) (he j))
  apply V.eq_starProjection_of_mem_of_inner_eq_zero hp
  have hOld (w : Lp ℝ 2 P) (hw : w ∈ U) : ⟪x - p, w⟫ = 0 := by
    rw [show x - p = (x - U.starProjection x) - ∑ j, c j • e j by
      simp only [p, sub_add_eq_sub_sub],
      inner_sub_left, U.starProjection_inner_eq_zero x w hw, sum_inner]
    simp only [real_inner_smul_left, hEU _ hw, mul_zero, Finset.sum_const_zero, sub_zero]
  have hCoeff : c ᵥ* S = fun j => ⟪x, e j⟫ := by
    rw [show c = (fun j => ⟪x, e j⟫) ᵥ* S⁻¹ from rfl, Matrix.vecMul_vecMul,
      Matrix.nonsing_inv_mul _ hS, Matrix.vecMul_one]
  have hNew (j : Fin m) : ⟪x - p, e j⟫ = 0 := by
    have hOrth : ⟪U.starProjection x, e j⟫ = 0 :=
      inner_eq_zero_symm.mp (hEU j (U.starProjection_apply_mem x))
    change ⟪x - (U.starProjection x + ∑ i, c i • e i), e j⟫ = 0
    rw [inner_sub_left, inner_add_left, hOrth, zero_add, sum_inner]
    have heGram (l k : Fin m) : ⟪e l, e k⟫ = S l k := hGram l k
    simp only [real_inner_smul_left, heGram]
    change ⟪x, e j⟫ - (c ᵥ* S) j = 0
    rw [hCoeff, sub_self]
  let W := LinearMap.ker (innerSL ℝ (x - p)).toLinearMap
  have hW : IsClosed (W : Set (Lp ℝ 2 P)) := (innerSL ℝ (x - p)).isClosed_ker
  have hSpan : Submodule.span ℝ
      (insert (constantOneL2 P) ((fun k : ℤ × Fin m => X k.1 k.2) '' {k | k.1 ≤ t})) ≤ W := by
    apply Submodule.span_le.mpr
    rintro w (rfl | ⟨⟨s, i⟩, hs, rfl⟩)
    · exact hOld _ (subset_closure (Submodule.subset_span (Set.mem_insert _ _)))
    · change s ≤ t at hs
      rcases eq_or_lt_of_le hs with hEq | hlt
      · subst s
        change ⟪x - p, X t i⟫ = 0
        rw [show X t i = U.starProjection (X t i) + e i by
          change _ = _ + (_ - _)
          abel, inner_add_right, hOld _ (U.starProjection_apply_mem _), hNew, add_zero]
      · exact hOld _ (vector_wold_mem X (show s ≤ t - 1 by omega) i)
  intro w hw
  exact (closure_minimal (show (↑(Submodule.span ℝ
    (insert (constantOneL2 P) ((fun k : ℤ × Fin m => X k.1 k.2) '' {k | k.1 ≤ t}))) :
      Set (Lp ℝ 2 P)) ⊆ W from hSpan) hW hw : w ∈ W)


private lemma normalized_date_orthonormal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : ℕ → E) {σ : ℝ} (hσ : 0 < σ) (hv : ∀ n, ‖v n‖ = σ)
    (hOrtho : Pairwise fun n m => ⟪v n, v m⟫ = 0) :
    Orthonormal ℝ (fun n => σ⁻¹ • v n) := by
  constructor
  · intro n
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hσ), hv, inv_mul_cancel₀ hσ.ne']
  · intro n m hnm
    simp only [real_inner_smul_left, real_inner_smul_right, hOrtho hnm, mul_zero]

private lemma orthogonal_inner_sq_summable {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : ℕ → E) (hv : ∀ n, ‖v n‖ = ‖v 0‖)
    (hOrtho : Pairwise fun n m => ⟪v n, v m⟫ = 0) (x : E) :
    Summable (fun n => ⟪x, v n⟫ ^ 2) := by
  let σ := ‖v 0‖
  rcases eq_or_lt_of_le (norm_nonneg (v 0)) with hZero | hσ
  · have hV (n : ℕ) : v n = 0 := norm_eq_zero.mp ((hv n).trans hZero.symm)
    simp [hV]
  · have hON := normalized_date_orthonormal v hσ hv hOrtho
    have h := (hON.inner_products_summable x).mul_left (σ ^ 2)
    have hTerm (n : ℕ) : σ ^ 2 * ‖⟪σ⁻¹ • v n, x⟫‖ ^ 2 = ⟪x, v n⟫ ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs, real_inner_smul_left, real_inner_comm (v n)]
      field_simp [show σ ≠ 0 from hσ.ne']
    change Summable (fun n => σ ^ 2 * ‖⟪σ⁻¹ • v n, x⟫‖ ^ 2) at h
    exact h.congr hTerm

private lemma summable_smul_orthogonal_dates {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (v : ℕ → E)
    (hv : ∀ n, ‖v n‖ = ‖v 0‖) (hOrtho : Pairwise fun n m => ⟪v n, v m⟫ = 0)
    {c : ℕ → ℝ} (hc : Summable (fun n => c n ^ 2)) :
    Summable (fun n => c n • v n) := by
  let σ := ‖v 0‖
  rcases eq_or_lt_of_le (norm_nonneg (v 0)) with hZero | hσ
  · have hV (n : ℕ) : v n = 0 := norm_eq_zero.mp ((hv n).trans hZero.symm)
    simp [hV]
  · have hON := normalized_date_orthonormal v hσ hv hOrtho
    have hScaled : Summable (fun n => ‖σ * c n‖ ^ 2) := by
      simpa only [Real.norm_eq_abs, sq_abs, mul_pow] using hc.mul_left (σ ^ 2)
    have h := (hON.orthogonalFamily.summable_iff_norm_sq_summable (fun n => σ * c n)).mpr hScaled
    have hTerm (n : ℕ) : (σ * c n) • (σ⁻¹ • v n) = c n • v n := by
      rw [smul_smul]
      congr 1
      field_simp [show σ ≠ 0 from hσ.ne']
    simp only [LinearIsometry.toSpanSingleton_apply] at h
    change Summable (fun n => (σ * c n) • (σ⁻¹ • v n)) at h
    exact h.congr hTerm


set_option maxHeartbeats 1300000 in
/-- ECON Theorem 15.2.
A purely nondeterministic stationary vector process has a square-summable
causal Wold representation whose coefficients are innovation cross moments
times the inverse innovation covariance. -/
theorem theorem_15_2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ} (Y : ℤ → Ω → Fin m → ℝ) (hY : ∀ t i, MemLp (fun ω => Y t ω i) 2 P)
    (hMean : ∀ t i, (∫ ω, Y t ω i ∂P) = ∫ ω, Y 0 ω i ∂P)
    (hCov : ∀ s t i j d, (∫ ω, Y (s + d) ω i * Y (t + d) ω j ∂P) =
      ∫ ω, Y s ω i * Y t ω j ∂P) :
    let X := fun t i => (hY t i).toLp _
    let e := vectorInnovation X
    let μ := fun i => (∫ ω, Y 0 ω i ∂P) • constantOneL2 P
    let innovationCov := Matrix.of fun i j => ⟪e 0 i, e 0 j⟫
    innovationCov.PosDef →
    (∀ t i, Tendsto
      (fun (n : ℕ) => (vectorLinearPast X (t - n)).toSubmodule.starProjection (X t i))
      atTop (𝓝 (μ i))) →
    ∃ Θ : ℕ → Matrix (Fin m) (Fin m) ℝ,
      Θ 0 = 1 ∧ Summable (fun j => ‖Θ j‖ ^ 2) ∧
      (∀ (j : ℕ) (t : ℤ), Θ j =
        (Matrix.of fun a b => ⟪X t a, e (t - (j : ℤ)) b⟫) * innovationCov⁻¹) ∧
      (∀ t i, HasSum (fun j : ℕ => ∑ k, Θ j i k • e (t - j) k) (X t i - μ i)) := by
  intro X e μ S hS hRemote
  let H := Lp ℝ 2 P
  have hSUnit : IsUnit S.det := Ne.isUnit (ne_of_gt hS.det_pos)
  have hMeanInner (t : ℤ) (i : Fin m) : ⟪constantOneL2 P, X t i⟫ = ⟪constantOneL2 P, X 0 i⟫ := by
    simp only [constantOneL2, X, vector_wold_inner, one_mul, hMean]
  have hCovInner (s t : ℤ) (i j : Fin m) (d : ℤ) : ⟪X (s + d) i, X (t + d) j⟫ =
      ⟪X s i, X t j⟫ := by
    simp only [X, vector_wold_inner, hCov]
  have hOrtho (t : ℤ) (i : Fin m) {w : H} (hw : w ∈ vectorLinearPast X (t - 1)) : ⟪e t i, w⟫ = 0 :=
    (vectorLinearPast X (t - 1)).toSubmodule.starProjection_inner_eq_zero _ _ hw
  have hMem (t : ℤ) (i : Fin m) : e t i ∈ vectorLinearPast X t :=
    (vectorLinearPast X t).toSubmodule.sub_mem (vector_wold_mem X le_rfl i)
      (vector_wold_past_mono X (by omega)
        ((vectorLinearPast X (t - 1)).toSubmodule.starProjection_apply_mem (X t i)))
  have hSame (t : ℤ) (i j : Fin m) : ⟪X t i, e t j⟫ = ⟪e t i, e t j⟫ := by
    have hp : ⟪(vectorLinearPast X (t - 1)).toSubmodule.starProjection (X t i), e t j⟫ = 0 :=
      inner_eq_zero_symm.mp (hOrtho t j ((vectorLinearPast X (t - 1)).toSubmodule.starProjection_apply_mem _))
    change _ = ⟪X t i - (vectorLinearPast X (t - 1)).toSubmodule.starProjection (X t i), e t j⟫
    rw [inner_sub_left, hp, sub_zero]
  have hGram (t : ℤ) (i j : Fin m) : ⟪e t i, e t j⟫ = S i j := by
    have hShift := vector_wold_cross_shift X hMeanInner hCovInner t 0 i j
    rw [zero_add] at hShift
    change ⟪X t i, e t j⟫ = ⟪X 0 i, e 0 j⟫ at hShift
    rw [← hSame, hShift, hSame]
    rfl
  have hPair (s t : ℤ) (hst : s ≠ t) (i j : Fin m) : ⟪e s i, e t j⟫ = 0 := by
    rcases lt_or_gt_of_ne hst with hlt | hgt
    · rw [real_inner_comm]
      exact hOrtho t j (vector_wold_past_mono X (by omega) (hMem s i))
    · exact hOrtho s i (vector_wold_past_mono X (by omega) (hMem t j))
  let Θ (n : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
    (Matrix.of fun i j => ⟪X 0 i, e (-(n : ℤ)) j⟫) * S⁻¹
  have hDate (n : ℕ) (t : ℤ) : Θ n =
      (Matrix.of fun i j => ⟪X t i, e (t - (n : ℤ)) j⟫) * S⁻¹ := by
    change (Matrix.of fun i j => ⟪X 0 i, e (-(n : ℤ)) j⟫) * S⁻¹ =
      (Matrix.of fun i j => ⟪X t i, e (t - (n : ℤ)) j⟫) * S⁻¹
    refine congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M * S⁻¹) ?_
    ext i j
    change ⟪X 0 i, e (-(n : ℤ)) j⟫ = ⟪X t i, e (t - (n : ℤ)) j⟫
    have h₀ := vector_wold_cross_shift X hMeanInner hCovInner (-(n : ℤ)) n i j
    have ht := vector_wold_cross_shift X hMeanInner hCovInner (t - (n : ℤ)) n i j
    rw [add_neg_cancel] at h₀
    rw [show (n : ℤ) + (t - (n : ℤ)) = t by omega] at ht
    exact h₀.trans ht.symm
  have hZero : Θ 0 = 1 := by
    have h : (Matrix.of fun (i j : Fin m) => ⟪X 0 i, e (-(0 : ℤ)) j⟫) = S := by
      ext i j
      simpa only [Matrix.of_apply, neg_zero, hSame] using hGram 0 i j
    change (Matrix.of fun (i j : Fin m) => ⟪X 0 i, e (-(0 : ℤ)) j⟫) * S⁻¹ = 1
    rw [h, Matrix.mul_nonsing_inv _ hSUnit]
  let d := fun t j => ∑ a, S⁻¹ a j • e t a
  have hDualPair (s t : ℤ) (hst : s ≠ t) (i j : Fin m) : ⟪d s i, d t j⟫ = 0 := by
    simp [d, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, hPair _ _ hst]
  have hDualNorm (t : ℤ) (j : Fin m) : ‖d t j‖ = ‖d 0 j‖ := by
    have h : ⟪d t j, d t j⟫ = ⟪d 0 j, d 0 j⟫ := by
      simp only [d, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, hGram]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    nlinarith only [h, norm_nonneg (d t j), norm_nonneg (d 0 j)]
  have hCoord (i j : Fin m) : Summable (fun n : ℕ => (Θ n i j) ^ 2) := by
    have heq (n : ℕ) : Θ n i j = ⟪X 0 i, d (-(n : ℤ)) j⟫ := by
      simp only [Θ, Matrix.mul_apply, Matrix.of_apply, d, inner_sum, real_inner_smul_right, mul_comm]
    simp_rw [heq]
    apply orthogonal_inner_sq_summable (fun n => d (-(n : ℤ)) j)
    · intro n
      simpa only [Nat.cast_zero, neg_zero] using hDualNorm (-(n : ℤ)) j
    · intro n l hn
      exact hDualPair _ _ (by omega) _ _
  have hSquare : Summable (fun n : ℕ => ‖Θ n‖ ^ 2) := by
    have hEq (n : ℕ) : ‖Θ n‖ ^ 2 = ∑ i, ∑ j, (Θ n i j) ^ 2 := by
      rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
      simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
    simp_rw [hEq]
    exact summable_sum fun i _ => summable_sum fun j _ => hCoord i j
  refine ⟨Θ, hZero, hSquare, hDate, ?_⟩
  intro t i
  let f := fun (n : ℕ) => ∑ j, Θ n i j • e (t - (n : ℤ)) j
  have hENorm (s : ℤ) (j : Fin m) : ‖e s j‖ = ‖e 0 j‖ := by
    have h : ⟪e s j, e s j⟫ = ⟪e 0 j, e 0 j⟫ := hGram s j j
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    nlinarith only [h, norm_nonneg (e s j), norm_nonneg (e 0 j)]
  have hf : Summable f := by
    refine summable_sum fun j _ => ?_
    refine summable_smul_orthogonal_dates (fun n => e (t - (n : ℤ)) j) (fun n => ?_)
      (fun n l hn => hPair _ _ (by omega) _ _) (hCoord i j)
    simp only [Nat.cast_zero, sub_zero]
    exact (hENorm (t - (n : ℤ)) j).trans (hENorm t j).symm
  let p := fun s => (vectorLinearPast X s).toSubmodule.starProjection (X t i)
  have hStep (n : ℕ) : p (t - (n : ℤ)) = p (t - (n + 1 : ℕ)) + f n := by
    have h := vector_wold_projection_step X (t - (n : ℤ)) (X t i)
      hSUnit (hGram (t - (n : ℤ)))
    have hc : (fun j => ⟪X t i, e (t - (n : ℤ)) j⟫) ᵥ* S⁻¹ =
        fun j => Θ n i j := by
      funext j
      rw [hDate n t]
      rfl
    change p (t - (n : ℤ)) = p ((t - (n : ℤ)) - 1) +
      ∑ j, (((fun l => ⟪X t i, e (t - (n : ℤ)) l⟫) ᵥ* S⁻¹) j) •
        e (t - (n : ℤ)) j at h
    rw [hc] at h
    simpa only [f, Nat.cast_succ, sub_sub] using h
  have hTel (n : ℕ) : X t i = p (t - (n : ℤ)) + ∑ j ∈ Finset.range n, f j := by
    induction n with
    | zero =>
      simp only [Nat.cast_zero, sub_zero, Finset.range_zero, Finset.sum_empty, add_zero, p]
      exact (Submodule.starProjection_eq_self_iff.mpr (vector_wold_mem X le_rfl i)).symm
    | succ n ih =>
      rw [ih, hStep n, Finset.sum_range_succ, add_assoc]
      ac_rfl
  have hLim : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, f j) atTop (𝓝 (X t i - μ i)) := by
    refine (tendsto_const_nhds.sub (hRemote t i)).congr fun n => ?_
    exact sub_eq_of_eq_add (by
      change X t i = (∑ j ∈ Finset.range n, f j) + p (t - (n : ℤ))
      rw [add_comm]
      exact hTel n)
  have hTotal := tendsto_nhds_unique hf.hasSum.tendsto_sum_nat hLim
  rw [← hTotal]
  exact hf.hasSum

end Hansen_METRICS.Ch15
