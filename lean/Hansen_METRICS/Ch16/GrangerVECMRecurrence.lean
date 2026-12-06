import Hansen_METRICS.Ch16.GrangerVECMTransfer

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Matrix MeasureTheory Filter
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace Hansen_METRICS.Ch16

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}

theorem granger_filter_norm_summable {A : ℕ → Matrix (Fin m) (Fin m) ℝ}
    (hA : Summable (fun n => ‖A n‖)) {U : ℤ → TimeSeriesL2 P m}
    {C : ℝ} (hU : ∀ t, ‖U t‖ ≤ C) (t : ℤ) :
    Summable (fun n : ℕ => ‖woldApply (A n) (U (t-n))‖) :=
  (hA.mul_right C).of_nonneg_of_le (fun _ => norm_nonneg _) (fun n =>
    (granger_wold_norm (A n) (U (t-n))).trans (mul_le_mul_of_nonneg_left (hU _) (norm_nonneg _)))

/-- ECON Theorem 16.18. The bounded state variable carries the levels in the cointegrating
coordinates and differences in the complementary coordinates. -/
def grangerRotatedState (B : Matrix (Fin m) (Fin m) ℝ)
    (Bp : Matrix (Fin m) (Fin m) ℝ) (Y : ℤ → TimeSeriesL2 P m) (t : ℤ) :
    TimeSeriesL2 P m :=
  woldApply B (Y t) + woldApply Bp (Y t - Y (t-1))

theorem granger_rotated_difference {r : ℕ} (hr : r ≤ m)
    (B : Matrix (Fin m) (Fin r) ℝ) (Bp : Matrix (Fin m) (Fin (m-r)) ℝ)
    (hB : B.rank = r) (hBp : Bp.rank = m-r) (hOrth : Bᵀ * Bp = 0)
    (Y : ℤ → TimeSeriesL2 P m) (t : ℤ) :
    let V := grangerRotatedState (grangerProjection B) (grangerProjection Bp) Y
    V t - woldApply (grangerProjection B) (V (t-1)) = Y t - Y (t-1) := by
  dsimp only [grangerRotatedState]
  rw [granger_wold_map_add, ← granger_wold_mul, ← granger_wold_mul,
    granger_proj_idem B hB, granger_proj_orthogonal B Bp hOrth, granger_wold_zero, add_zero]
  calc
    _ = woldApply (grangerProjection B) (Y t - Y (t-1)) +
        woldApply (grangerProjection Bp) (Y t - Y (t-1)) := by
      simp only [granger_wold_map_sub]
      abel
    _ = _ := by
      rw [← woldApply_add, (show grangerProjection B + grangerProjection Bp = 1 from
        granger_complement_resolution hr B Bp hB hBp hOrth), granger_wold_one]

theorem granger_rotated_read {r : ℕ}
    (A B : Matrix (Fin m) (Fin r) ℝ) (Bp : Matrix (Fin m) (Fin (m-r)) ℝ)
    (hB : B.rank = r) (hOrth : Bᵀ * Bp = 0) (Y : ℤ → TimeSeriesL2 P m) (t : ℤ) :
    woldApply (A * Bᵀ) (grangerRotatedState (grangerProjection B) (grangerProjection Bp) Y t) =
      woldApply (A * Bᵀ) (Y t) := by
  rw [grangerRotatedState, granger_wold_map_add, ← granger_wold_mul, ← granger_wold_mul,
    Matrix.mul_assoc A, Matrix.mul_assoc A,
    granger_read_proj_self B hB, granger_read_proj_other B Bp hOrth,
    Matrix.mul_zero, granger_wold_zero, add_zero]

theorem granger_rotated_state_ae {r : ℕ} (hr : r ≤ m)
    (B : Matrix (Fin m) (Fin r) ℝ) (Bp : Matrix (Fin m) (Fin (m-r)) ℝ)
    (hB : B.rank = r) (hBp : Bp.rank = m-r) (hOrth : Bᵀ * Bp = 0)
    (Y : ℤ → TimeSeriesL2 P m) (t : ℤ) :
    woldApply (grangerRowStack hr B Bp)
      (grangerRotatedState (grangerProjection B) (grangerProjection Bp) Y t) =ᵐ[P]
      cointegrationBlocks hr B Bp (fun u ω => Y u ω) t := by
  let F := grangerRowStack hr B Bp
  let A := grangerProjection B
  let Ap := grangerProjection Bp
  let p := woldApply (F * A) (Y t)
  let q := woldApply (F * Ap) (Y t - Y (t-1))
  have hEq : woldApply F (grangerRotatedState A Ap Y t) = p + q := by
    simp only [grangerRotatedState, p, q, granger_wold_map_add, granger_wold_mul]
  rw [hEq]
  have h₁ := (Matrix.toEuclideanCLM (𝕜 := ℝ) (F*A)).coeFn_compLp (Y t)
  have h₂ := (Matrix.toEuclideanCLM (𝕜 := ℝ) (F*Ap)).coeFn_compLp (Y t - Y (t-1))
  filter_upwards [h₁, h₂, Lp.coeFn_add p q, Lp.coeFn_sub (Y t) (Y (t-1))] with ω hp hq hsum hdiff
  apply PiLp.ext
  intro j
  change p ω = _ at hp
  change q ω = _ at hq
  change (Y t - Y (t-1)) ω = Y t ω - Y (t-1) ω at hdiff
  have hsum' : ((p+q) ω).ofLp j = (p ω).ofLp j + (q ω).ofLp j := by rw [hsum]; rfl
  rw [hsum', hp, hq, hdiff, Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM]
  dsimp only [cointegrationBlocks, WithLp.ofLp_toLp]
  by_cases h : (j : ℕ) < r
  · simp only [h, dite_true]
    have hrow₁ (i : Fin m) : (F*A) j i = (Bᵀ * A) ⟨j.val,h⟩ i := by
      simp [Matrix.mul_apply, F, grangerRowStack, h]
    have hrow₂ (i : Fin m) : (F*Ap) j i = (Bᵀ * Ap) ⟨j.val,h⟩ i := by
      simp [Matrix.mul_apply, F, grangerRowStack, h]
    simp only [Matrix.mulVec, dotProduct, hrow₁, hrow₂, A, Ap,
      granger_read_proj_self B hB, granger_read_proj_other B Bp hOrth, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero]
  · simp only [h, dite_false]
    have hrow₁ (i : Fin m) : (F*A) j i = (Bpᵀ * A) ⟨j.val-r,by omega⟩ i := by
      simp [Matrix.mul_apply, F, grangerRowStack, h]
    have hrow₂ (i : Fin m) : (F*Ap) j i = (Bpᵀ * Ap) ⟨j.val-r,by omega⟩ i := by
      simp [Matrix.mul_apply, F, grangerRowStack, h]
    simp only [Matrix.mulVec, dotProduct, hrow₁, hrow₂, A, Ap, granger_read_proj_self Bp hBp,
      granger_read_proj_other Bp B (granger_transpose_orthogonal B Bp hOrth), Matrix.zero_apply,
      zero_mul, Finset.sum_const_zero, zero_add]

theorem granger_rotated_state_bounded {r : ℕ} (hr : r ≤ m)
    (B : Matrix (Fin m) (Fin r) ℝ) (Bp : Matrix (Fin m) (Fin (m-r)) ℝ)
    (hB : B.rank = r) (hBp : Bp.rank = m-r) (hOrth : Bᵀ * Bp = 0)
    (Y : ℤ → TimeSeriesL2 P m)
    (hBound : ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ t : ℤ,
      eLpNorm (cointegrationBlocks hr B Bp (fun s ω => Y s ω) t) 2 P ≤ C) :
    ∃ C : ℝ, ∀ t : ℤ, ‖grangerRotatedState (grangerProjection B) (grangerProjection Bp) Y t‖ ≤ C := by
  obtain ⟨C, hC, hL⟩ := hBound
  let F := grangerRowStack hr B Bp
  let V := grangerRotatedState (grangerProjection B) (grangerProjection Bp) Y
  have hU : IsUnit F.det := (Matrix.isUnit_iff_isUnit_det _).mp
    (granger_rowStack_isUnit hr B Bp hB hBp hOrth)
  refine ⟨‖F⁻¹‖ * C.toReal, fun t => ?_⟩
  have hN : ‖woldApply F (V t)‖ ≤ C.toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae (granger_rotated_state_ae hr B Bp hB hBp hOrth Y t)]
    exact ENNReal.toReal_mono hC.ne (hL t)
  have hInv : woldApply (F⁻¹) (woldApply F (V t)) = V t := by
    rw [← granger_wold_mul, Matrix.nonsing_inv_mul _ hU, granger_wold_one]
  change ‖V t‖ ≤ ‖F⁻¹‖ * C.toReal
  rw [← hInv]
  exact (granger_wold_norm (F⁻¹) (woldApply F (V t))).trans
    (mul_le_mul_of_nonneg_left hN (norm_nonneg _))

private theorem granger_difference_filter_sum {G : ℕ → Matrix (Fin m) (Fin m) ℝ}
    {U : ℤ → TimeSeriesL2 P m} {t : ℤ} {x : TimeSeriesL2 P m}
    (h : HasSum (fun j : ℕ => woldApply (G j) (U (t-j-1))) x) :
    HasSum (fun j : ℕ => woldApply (grangerDifferenceFactor G j) (U (t-j))) (U t-x) := by
  have h' := granger_sum_filter_delay (t := t) (h.congr_fun fun n => by
    rw [show t - (n : ℤ) - 1 = t - 1 - (n : ℤ) by omega])
  simpa only [grangerDifferenceFactor, woldApply_sub, granger_wold_one] using
    (granger_sum_filter_current 1 U t).sub h'

set_option maxHeartbeats 1000000 in
/-- ECON Theorem 16.18. The level VECM induces a stable recurrence for the rotated state. -/
theorem granger_rotated_recurrence [IsFiniteMeasure P] {r : ℕ} (hr : r ≤ m)
    (A B : Matrix (Fin m) (Fin r) ℝ) (Bp : Matrix (Fin m) (Fin (m-r)) ℝ)
    (hB : B.rank = r) (hBp : Bp.rank = m-r) (hOrth : Bᵀ * Bp = 0)
    (Y e : ℤ → TimeSeriesL2 P m) (a : EuclideanSpace ℝ (Fin m))
    {G : ℕ → Matrix (Fin m) (Fin m) ℝ}
    (hG : Summable (fun j => ‖G j‖))
    (hR : satisfiesVECM P Y e A B G a)
    (hBound : ∃ C : ℝ, ∀ t : ℤ,
      ‖grangerRotatedState (grangerProjection B) (grangerProjection Bp) Y t‖ ≤ C) :
    ∀ t : ℤ, HasSum (fun j : ℕ =>
      woldApply (grangerRotatedCoefficients (grangerProjection B) (A*Bᵀ) G j)
        (grangerRotatedState (grangerProjection B) (grangerProjection Bp) Y (t-j)))
      (constantTimeSeriesL2 P a + e t) := by
  obtain ⟨C,hC⟩ := hBound
  let M := grangerProjection B
  let M' := grangerProjection Bp
  let L := A * Bᵀ
  let V := grangerRotatedState M M' Y
  let W := fun t => woldApply M (V t)
  let Q := fun t => Y t - Y (t-1)
  let K := grangerDifferenceFactor G
  have hW t : ‖W t‖ ≤ ‖M‖ * C := (granger_wold_norm _ _).trans
    (mul_le_mul_of_nonneg_left (hC t) (norm_nonneg _))
  have hp (t : ℤ) : V t - W (t-1) = Q t :=
    granger_rotated_difference hr B Bp hB hBp hOrth Y t
  have hl (t : ℤ) : woldApply L (V t) = woldApply L (Y t) :=
    granger_rotated_read A B Bp hB hOrth Y t
  intro t
  have hs (U : ℤ → TimeSeriesL2 P m) (q : ℤ) {D : ℝ} (hU : ∀ t, ‖U t‖ ≤ D) :
      ∃ x, HasSum (fun j : ℕ => woldApply (G j) (U (q-j-1))) x := by
    have hu := (granger_filter_norm_summable hG hU (q-1)).of_norm.hasSum
    exact ⟨_, hu.congr_fun fun n => by rw [show q - (n : ℤ) - 1 = q - 1 - (n : ℤ) by omega]⟩
  obtain ⟨v,hv⟩ := hs V t hC
  obtain ⟨w,hw⟩ := hs W (t-1) hW
  have hK₁ := granger_difference_filter_sum hv
  have hK₂ := granger_difference_filter_sum hw
  have hKdiff := (hK₁.sub hK₂).congr_fun fun n => by
    change woldApply (K n) (Q (t-n)) =
      woldApply (K n) (V (t-n)) - woldApply (K n) (W (t-1-n))
    rw [← granger_wold_map_sub, show t - 1 - (n : ℤ) = t - (n : ℤ) - 1 by omega, hp]
  have hQ : HasSum (fun j : ℕ => woldApply (G j) (Q (t-j-1)))
      (Q t - woldApply L (Y (t-1)) - constantTimeSeriesL2 P a - e t) := by
    refine (hR t).congr_fun fun n => ?_
    dsimp only [Q]
    rw [show t - (n : ℤ) - 1 - 1 = t - (n : ℤ) - 2 by omega]
  have hConclusion := granger_difference_filter_sum hQ
  have hvalue : (V t-v) - (W (t-1)-w) = woldApply L (Y (t-1)) + constantTimeSeriesL2 P a + e t := by
    rw [← hKdiff.tsum_eq, hConclusion.tsum_eq]
    abel
  have hK₂' : HasSum (fun j : ℕ => woldApply (K j * M) (V (t-1-j))) (W (t-1)-w) := by
    simpa only [granger_wold_mul, W] using hK₂
  have hLag := granger_sum_filter_delay (granger_sum_filter_current L V (t-1))
  have h := (hK₁.sub (granger_sum_filter_delay hK₂')).sub hLag
  have hRhs : (V t-v) - (W (t-1)-w) - woldApply L (V (t-1)) =
      constantTimeSeriesL2 P a + e t := by
    rw [hvalue, hl]
    abel
  simpa only [grangerRotatedCoefficients, woldApply_sub, hRhs] using h

end Hansen_METRICS.Ch16
