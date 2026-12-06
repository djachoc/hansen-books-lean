import Hansen_METRICS.Ch14.WienerAlgebra
import Hansen_METRICS.Ch14.Wold

noncomputable section

open Filter MeasureTheory Function Finset
open scoped Topology ENNReal

namespace Hansen_METRICS.Ch14

private theorem summable_abs_of_weighted (s : ℕ) {b : ℕ → ℝ}
    (hb : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ s * |b k|)) :
    Summable (fun k => |b k|) :=
  hb.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k =>
    le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg k))))

private theorem inverse_real_coefficients {a : ℕ → ℂ} {b : ℕ → ℝ}
    (h : PowerSeries.mk a * PowerSeries.mk (fun n => (b n : ℂ)) = 1) :
    ∀ n, ((a n).re : ℂ) = a n := by
  let A := PowerSeries.mk a
  let B := PowerSeries.mk (fun n => (b n : ℂ))
  let C := PowerSeries.map (starRingEnd ℂ)
  have hB : C B = B := by
    ext n
    simp [C, B, PowerSeries.coeff_map]
  have hCB : C A * B = 1 := by
    have h' := congrArg C h
    change C (A * B) = C 1 at h'
    rw [map_mul, map_one, hB] at h'
    exact h'
  have hA : C A = A := calc
    C A = (C A) * (B * A) := by rw [mul_comm B A, show A * B = 1 from h, mul_one]
    _ = _ := by rw [← mul_assoc, hCB, one_mul]
  intro n
  have he : star (a n) = a n := by
    have hn := congrArg (fun f : PowerSeries ℂ => PowerSeries.coeff n f) hA
    simpa [C, A, PowerSeries.coeff_map] using hn
  have hi : (a n).im = 0 := by
    have h' := congrArg Complex.im he
    simp only [Complex.star_def, Complex.conj_im] at h'
    linarith
  exact Complex.ext (by simp) (by simp [hi])

private theorem eval_causal_cauchy {a b : ℕ → ℝ} (ha : Summable (fun n => |a n|))
    (hb : Summable (fun n => |b n|))
    (h : PowerSeries.mk (fun n => (a n : ℂ)) * PowerSeries.mk (fun n => (b n : ℂ)) = 1)
    (z : ℂ) (hz : ‖z‖ ≤ 1) :
    (∑' n : ℕ, (a n : ℂ) * z ^ n) * (∑' n : ℕ, (b n : ℂ) * z ^ n) = 1 := by
  have hDom (u : ℕ → ℝ) (hu : Summable (fun n => |u n|)) :
      Summable (fun n : ℕ => ‖(u n : ℂ) * z ^ n‖) := by
    apply hu.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro n
    rw [norm_mul, Complex.norm_real, norm_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hDom a ha) (hDom b hb)]
  have hCoeff (n : ℕ) :
      (∑ ij ∈ antidiagonal n, (a ij.1 : ℂ) * (b ij.2 : ℂ)) = if n = 0 then 1 else 0 := by
    have hn := congrArg (fun f : PowerSeries ℂ => PowerSeries.coeff n f) h
    simpa only [PowerSeries.coeff_mul, PowerSeries.coeff_mk, PowerSeries.coeff_one] using hn
  have he (n : ℕ) : (∑ ij ∈ antidiagonal n,
      ((a ij.1 : ℂ) * z ^ ij.1) * ((b ij.2 : ℂ) * z ^ ij.2)) =
      (if n = 0 then (1 : ℂ) else 0) * z ^ n := by
    rw [← hCoeff n, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro ij hij
    rw [← Finset.mem_antidiagonal.mp hij, pow_add]
    ring
  simp_rw [he]
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    simp [hn]

set_option maxHeartbeats 2200000 in
private theorem causal_convolution_L2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a b : ℕ → ℝ} (ha : Summable (fun n => |a n|)) (hb : Summable (fun n => |b n|))
    (h₁ : ∀ n : ℕ, (∑ ij ∈ antidiagonal n, a ij.1 * b ij.2) = if n = 0 then 1 else 0)
    {X e : ℤ → Lp ℝ 2 P} {σ : ℝ} (he : ∀ t, ‖e t‖ = σ)
    (hX : ∀ t : ℤ, HasSum (fun j : ℕ => b j • e (t - j)) (X t)) (t : ℤ) :
    HasSum (fun k : ℕ => a k • X (t - k)) (e t) := by
  let f := fun p : ℕ × ℕ => (a p.1 * b p.2) • e (t - (p.1 : ℤ) - (p.2 : ℤ))
  have hN : Summable (fun p => ‖f p‖) := by
    have h := (ha.mul_of_nonneg hb (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)).mul_right σ
    simpa only [f, norm_smul, he, Real.norm_eq_abs, abs_mul] using h
  have hs : Summable f := hN.of_norm
  have hRow (k : ℕ) : HasSum (fun j => f (k, j)) (a k • X (t - k)) := by
    simpa only [f, smul_smul] using (hX (t - k)).const_smul (a k)
  have hOuter : HasSum (fun k : ℕ => a k • X (t - k)) (∑' p, f p) := by
    exact hs.hasSum.prod_fiberwise hRow
  let κ := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd :
    (Σ n : ℕ, ↥(antidiagonal n)) ≃ ℕ × ℕ)
  have hκ : Summable (fun p => f (κ p)) := κ.summable_iff.mpr hs
  have hTotal : (∑' p, f p) = e t := by
    rw [← κ.tsum_eq f, hκ.tsum_sigma' (fun _ => (hasSum_fintype _).summable)]
    have hInside (n : ℕ) : (∑' ij : ↥(antidiagonal n), f (κ ⟨n, ij⟩)) = if n = 0 then e t else 0 := by
      rw [tsum_fintype]
      change (∑ ij : ↥(antidiagonal n), f (ij : ℕ × ℕ)) = _
      rw [Finset.sum_coe_sort]
      calc
        _ = (∑ ij ∈ antidiagonal n, a ij.1 * b ij.2) • e (t - n) := by
          rw [Finset.sum_smul]
          apply Finset.sum_congr rfl
          intro ij hij
          change (a ij.1 * b ij.2) • e (t - (ij.1 : ℤ) - (ij.2 : ℤ)) = _
          rw [show t - (ij.1 : ℤ) - (ij.2 : ℤ) = t - (n : ℤ) by
            have hn := Finset.mem_antidiagonal.mp hij
            omega]
        _ = _ := by
          rw [h₁ n]
          by_cases hn : n = 0 <;> simp [hn]
    simp_rw [hInside]
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      simp [hn]
  rwa [hTotal] at hOuter

set_option maxHeartbeats 2200000 in
/-- ECON Theorem 14.19. The weighted causal inverse of an invertible Wold
filter supplies an absolutely summable infinite autoregression in L²,
with intercept equal to the process mean times the inverse filter at one. -/
theorem theorem_14_19 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℤ → Ω → ℝ} (hY : CovarianceStationary P Y)
    {b : ℕ → ℝ} (hb₀ : b 0 = 1) {s : ℕ} (hb : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ s * |b k|))
    {δ : ℝ} (hδ : 0 < δ) (hInv : ∀ z : ℂ, ‖z‖ ≤ 1 →
      δ ≤ ‖∑' k : ℕ, (b k : ℂ) * z ^ k‖)
    (hWold : ∀ t : ℤ,
      HasSum (fun j : ℕ => b j • linearInnovation (fun u => (hY.memLp u).toLp (Y u)) (t - j))
        ((hY.memLp t).toLp (Y t) - (∫ ω, Y 0 ω ∂P) • constantOneL2 P)) :
    let Y₂ := fun t => (hY.memLp t).toLp (Y t)
    let e := linearInnovation Y₂
    ∃ a : ℕ → ℝ, a 0 = 1 ∧ Summable (fun k : ℕ => ((k : ℝ) + 1) ^ s * |a k|) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 →
        (∑' k : ℕ, (a k : ℂ) * z ^ k) * (∑' k : ℕ, (b k : ℂ) * z ^ k) = 1) ∧
      ∀ t : ℤ, HasSum (fun k : ℕ => a k • Y₂ (t - k))
        (((∑' k : ℕ, a k) * ∫ ω, Y 0 ω ∂P) • constantOneL2 P + e t) := by
  intro Y₂ e
  have hbC : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ s * ‖(b n : ℂ)‖) := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hb
  obtain ⟨aC, hA, hAB⟩ := exists_weighted_causal_inverse s (fun n => (b n : ℂ)) hbC (by
    intro z hz h
    have hc := hInv z hz
    rw [h, norm_zero] at hc
    exact hδ.not_ge hc)
  let a := fun n => (aC n).re
  have hReal (n : ℕ) : (a n : ℂ) = aC n := inverse_real_coefficients hAB n
  have hAB' :
      PowerSeries.mk (fun n => (a n : ℂ)) * PowerSeries.mk (fun n => (b n : ℂ)) = 1 := by
    simp_rw [hReal]
    exact hAB
  have ha : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ s * |a n|) := by
    simpa only [← hReal, Complex.norm_real, Real.norm_eq_abs] using hA
  have haAbs := summable_abs_of_weighted s ha
  have hbAbs := summable_abs_of_weighted s hb
  have hCoeff (n : ℕ) : (∑ ij ∈ antidiagonal n, a ij.1 * b ij.2) = if n = 0 then 1 else 0 := by
    have h := congrArg (fun f : PowerSeries ℂ => PowerSeries.coeff n f) hAB'
    simp only [PowerSeries.coeff_mul, PowerSeries.coeff_mk, PowerSeries.coeff_one] at h
    by_cases hn : n = 0
    · simp only [hn, ↓reduceIte] at h ⊢
      exact_mod_cast h
    · simp only [hn, ↓reduceIte] at h ⊢
      exact_mod_cast h
  have ha₀ : a 0 = 1 := by simpa [hb₀] using hCoeff 0
  refine ⟨a, ha₀, ha, eval_causal_cauchy haAbs hbAbs hAB', fun t => ?_⟩
  let μ := ∫ ω, Y 0 ω ∂P
  let m := μ • constantOneL2 P
  let X := fun t => Y₂ t - m
  have he (t : ℤ) : ‖e t‖ = ‖e 0‖ := linearInnovation_norm_date hY t
  have hX : HasSum (fun k : ℕ => a k • X (t - k)) (e t) := causal_convolution_L2
    haAbs hbAbs hCoeff he hWold t
  have hM := ((summable_abs_iff.mp haAbs).hasSum.smul_const m)
  have hSum := hX.add hM
  have hPoint (k : ℕ) : a k • X (t - k) + a k • m = a k • Y₂ (t - k) := by
    rw [← smul_add]
    simp [X]
  change HasSum (fun k : ℕ => a k • X (t - k) + a k • m) (e t + (∑' k : ℕ, a k) • m) at hSum
  rw [show (fun k : ℕ => a k • X (t - k) + a k • m) = _ from funext hPoint] at hSum
  simpa only [m, smul_smul, add_comm (e t)] using hSum

end Hansen_METRICS.Ch14
