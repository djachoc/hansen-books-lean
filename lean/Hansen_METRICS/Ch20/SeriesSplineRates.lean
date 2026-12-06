import Hansen_METRICS.Ch20.SeriesSplineApproximation
import Hansen_METRICS.Ch20.SeriesSplinePrimitives

noncomputable section

open Set Filter MeasureTheory
open scoped Topology Interval ContDiff

namespace Hansen_METRICS.Ch20

private theorem series_uniformMesh_tendsto_zero (C : ℝ) :
    Tendsto (fun n : ℕ => C / (n : ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa only [div_eq_mul_inv, mul_zero] using (tendsto_const_nhds (x := C)).mul h

private theorem series_spline_intervals_rate {a b : ℝ} (hab : a < b) (m : ℝ → ℝ) :
    ∀ α s : ℕ, α ≤ s → ContDiffOn ℝ α m (Icc a b) → ∀ ε > (0 : ℝ),
      ∀ᶠ N : ℕ in atTop, ∃ g : ℝ → ℝ, SeriesSplineOn (seriesUniformKnots a b N) s g ∧
        ∀ x ∈ Icc a b, (N : ℝ)^α * |m x - g x| ≤ ε := by
  intro α
  induction α generalizing m with
  | zero =>
    intro s _ hm ε hε
    have hU := isCompact_Icc.uniformContinuousOn_of_continuous hm.continuousOn
    obtain ⟨δ,hδ,hNear⟩ := (Metric.uniformContinuousOn_iff.mp hU) ε hε
    have hMesh := (series_uniformMesh_tendsto_zero (((s : ℝ)+1)*(b-a))).eventually (Iio_mem_nhds hδ)
    filter_upwards [eventually_gt_atTop (0 : ℕ), hMesh] with N hN hMesh
    have hE : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
        |x-y| ≤ ((s : ℝ)+1)*((b-a)/N) → |m x - m y| ≤ ε := by
      intro x hx y hy hxy
      have hDist : dist x y < δ := by
        rw [Real.dist_eq]
        exact hxy.trans_lt (by simpa only [mem_Iio, mul_div_assoc] using hMesh)
      exact (by simpa only [Real.dist_eq] using (hNear x hx y hy hDist).le)
    obtain ⟨g,hg,he⟩ := series_spline_oscillation hab hN s m hE
    exact ⟨g,hg,by simpa only [pow_zero, one_mul] using he⟩
  | succ α ih =>
    intro s hOrder hm ε hε
    cases s with
    | zero => omega
    | succ d =>
      let C := ((((d+1 : ℕ) : ℝ))+1)*(b-a)
      have hC : 0 < C := mul_pos (by positivity) (sub_pos.mpr hab)
      let η := ε / C
      have hη : 0 < η := div_pos hε hC
      let D := derivWithin m (Icc a b)
      have hD : ContDiffOn ℝ α D (Icc a b) :=
        ((contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hab)).mp (by exact hm)).2.2
      have hm₁ : ContDiffOn ℝ 1 m (Icc a b) := hm.of_le (by exact_mod_cast (show 1 ≤ α+1 by omega))
      filter_upwards [eventually_gt_atTop (0 : ℕ), ih D d (by omega) hD η hη] with N hN hApprox
      obtain ⟨g,hg,he⟩ := hApprox
      have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
      have hDerr : ∀ x ∈ Icc a b, |D x - g x| ≤ η / (N : ℝ)^α := by
        intro x hx
        exact (le_div_iff₀ (pow_pos hn _)).mpr (by simpa only [mul_comm] using he x hx)
      let G (x : ℝ) := ∫ t in a..x, g t
      let r (x : ℝ) := m x - G x
      have hR := series_primitive_residual_bound hab hm₁ (series_spline_intervalIntegrable hab hN hg) hDerr
      have hLocal : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
          |x-y| ≤ (((d+1 : ℕ) : ℝ)+1)*((b-a)/N) → |r x-r y| ≤ ε / (N : ℝ)^(α+1) := by
        intro x hx y hy hXY
        calc
          _ ≤ (η / (N : ℝ)^α) * |x-y| := hR x hx y hy
          _ ≤ (η / (N : ℝ)^α) * (C / (N : ℝ)) :=
            mul_le_mul_of_nonneg_left (by simpa only [C, mul_div_assoc] using hXY)
              (div_nonneg hη.le (pow_nonneg hn.le _))
          _ = _ := by
            dsimp only [η]
            rw [pow_succ]
            field_simp [hn.ne', hC.ne']
      obtain ⟨p,hp,hE⟩ := series_spline_oscillation hab hN (d+1) r hLocal
      have hG : SeriesSplineOn (seriesUniformKnots a b N) (d+1) G := series_spline_primitive hab hN hg
      refine ⟨fun x => p x + G x, series_spline_add hp hG, fun x hx => ?_⟩
      have hEq : m x - (p x + G x) = r x - p x := by dsimp only [r]; ring
      rw [hEq]
      simpa only [mul_comm] using (le_div_iff₀ (pow_pos hn _)).mp (hE x hx)

/-- ECON Theorem 20.1. Degree-s uniform splines approximate a function with
α continuous derivatives at a little-o rate of order α when α is at most s. -/
theorem series_spline_littleO {a b : ℝ} (hab : a < b) (m : ℝ → ℝ) (α s : ℕ)
    (hOrder : α ≤ s) (hm : ContDiffOn ℝ α m (Icc a b)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∃ g : ℝ → ℝ, SeriesSplineOn (seriesUniformKnots a b N) s g ∧
      ∀ x ∈ Icc a b, ((N+s : ℕ) : ℝ)^α * |m x-g x| ≤ ε := by
  let C := ((s : ℝ)+1)^α
  have hC : 0 < C := pow_pos (by positivity) _
  have h := series_spline_intervals_rate hab m α s hOrder hm (ε/C) (div_pos hε hC)
  filter_upwards [eventually_gt_atTop (0 : ℕ), h] with N hN h
  obtain ⟨g,hg,hE⟩ := h
  refine ⟨g,hg,fun x hx => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hSum : ((N+s : ℕ) : ℝ) ≤ ((s : ℝ)+1)*(N : ℝ) := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hN1 (Nat.cast_nonneg (α := ℝ) s)]
  calc
    _ ≤ (((s : ℝ)+1)*(N : ℝ))^α * |m x-g x| :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hSum _) (abs_nonneg _)
    _ = C * ((N : ℝ)^α * |m x-g x|) := by rw [mul_pow, mul_assoc]
    _ ≤ C * (ε/C) := mul_le_mul_of_nonneg_left (hE x hx) hC.le
    _ = ε := by rw [← mul_div_assoc, mul_div_cancel_left₀ _ hC.ne']

end Hansen_METRICS.Ch20
