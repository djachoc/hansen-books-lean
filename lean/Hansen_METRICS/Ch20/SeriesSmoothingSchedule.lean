import Hansen_METRICS.Ch20.SeriesOracleScore
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal Matrix MatrixOrder

namespace Hansen_METRICS.Ch20

private theorem gaussian_smoothing_inverse_cube_step {a b h : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hh : 0 < h) (hSq : b^2 - a^2 = h) :
    b⁻¹ ^ 3 ≤ (2 / h) * (a⁻¹ - b⁻¹) := by
  have hb := ha.trans_le hab
  have he : (2 / h) * (a⁻¹ - b⁻¹) * b^3 = 2 * b^2 * (b - a) / (h * a) := by
    field_simp [ha.ne', hb.ne', hh.ne']
  rw [inv_pow, ← one_div]
  apply (div_le_iff₀ (pow_pos hb 3)).mpr
  rw [he]
  apply (le_div_iff₀ (mul_pos hh ha)).mpr
  rw [one_mul]
  have ht : 0 ≤ a+2*b := by positivity
  have haux : (b+a)*a ≤ 2*b^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hab) ht]
  calc
    _ = (b-a)*((b+a)*a) := by rw [← hSq]; ring
    _ ≤ (b-a)*(2*b^2) := mul_le_mul_of_nonneg_left haux (sub_nonneg.mpr hab)
    _ = _ := by ring

/-- ECON Result (20.21 Gaussian strong approximation for series process).
The sum of the inverse-cubed Gaussian widths along the hybrid comparison
is bounded by the initial inverse cube plus a telescoping inverse-width term. -/
theorem series_inverse_cube_smoothing_sum (n : ℕ) (σ : ℝ) (hσ : 0 < σ) :
    (∑ j ∈ Finset.range n, (Real.sqrt (σ^2 + (j : ℝ) / n))⁻¹ ^ 3) ≤
      σ⁻¹ ^ 3 + (2 * (n : ℝ)) * σ⁻¹ := by
  cases n with
  | zero => simp [hσ.le]
  | succ m =>
    let n : ℕ := m+1
    have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.succ_pos m
    let w (j : ℕ) := Real.sqrt (σ^2 + (j : ℝ) / n)
    let f (j : ℕ) := (w j)⁻¹
    have hw (j : ℕ) : 0 < w j := Real.sqrt_pos.mpr (by positivity)
    have h0 : f 0 = σ⁻¹ := by simp [f, w, Real.sqrt_sq hσ.le]
    have hstep (j : ℕ) : (f (j+1))^3 ≤ (2*(n : ℝ)) * (f j - f (j+1)) := by
      have hmono : w j ≤ w (j+1) := by
        unfold w
        apply Real.sqrt_le_sqrt
        have haux : (j : ℝ) ≤ ((j+1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ j
        exact add_le_add le_rfl (div_le_div_of_nonneg_right haux hn.le)
      have hs : w (j+1)^2 - w j^2 = (n : ℝ)⁻¹ := by
        unfold w
        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Nat.cast_add, Nat.cast_one]
        field_simp
        ring
      have hh := gaussian_smoothing_inverse_cube_step (hw j) hmono (inv_pos.mpr hn) hs
      simpa [f, div_eq_mul_inv, hn.ne'] using hh
    change (∑ j ∈ Finset.range (m+1), (f j)^3) ≤ _
    rw [Finset.sum_range_succ']
    have htail : ∑ j ∈ Finset.range m, f (j+1)^3 ≤ (2*(n : ℝ))*f 0 := by
      calc
        _ ≤ ∑ j ∈ Finset.range m, (2*(n : ℝ))*(f j - f (j+1)) :=
          Finset.sum_le_sum fun j _ => hstep j
        _ = (2*(n : ℝ)) * (f 0 - f m) := by rw [← Finset.mul_sum, Finset.sum_range_sub' f]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (sub_le_self _ (inv_nonneg.mpr (hw m).le)) (by positivity)
    rw [← h0]
    linarith only [htail]

/-- ECON Result (20.21 Gaussian strong approximation for series process).
Whitening makes the population basis envelope at least one in every
nonzero dimension. -/
theorem series_unit_le_envelope_of_posDim {Ω Ξ S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace S]
    {P : Measure Ω} {μ : Measure Ξ} {k : ℕ → ℕ} [IsProbabilityMeasure P]
    (R : SeriesRegression Ω Ξ S P μ k) {d : ℕ} (hd : 0 < d)
    (hQ : (seriesGram (P.map R.regressor) (R.basis d)).PosDef) :
    1 ≤ seriesEnvelope (P.map R.regressor) (R.basis d) := by
  let Q := P.map R.regressor
  let : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff R.measurable_regressor.aemeasurable).2 inferInstance
  let ζ := seriesEnvelope Q (R.basis d)
  let W (x : S) := (whitenedSeries Q (R.basis d) x).ofLp
  let j : Fin d := ⟨0, hd⟩
  have hpoint (x : S) : |W x j| ≤ ζ := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (whitenedSeries Q (R.basis d) x) j).trans
      (R.toSeriesDesign.norm_whitened_basis_le_envelope d x)
  have hζ : 0 ≤ ζ :=
    (abs_nonneg _).trans (hpoint (R.regressor (Classical.choice (nonempty_of_isProbabilityMeasure P))))
  have hG : seriesGram Q W = 1 := whitenedSeries_orthonormal hQ
    (series_memLp_of_posDef (R.measurable_basis d) hQ)
  have h1 : (∫ x, (W x j)^2 ∂Q) = 1 := by
    simpa [seriesGram,pow_two] using congrFun (congrFun hG j) j
  have hsq := integral_mono (series_whitened_memLp R d hQ j).integrable_sq (integrable_const (ζ^2))
    (fun x => sq_le_sq.mpr (by simpa [abs_of_nonneg hζ] using hpoint x))
  change (∫ x, (W x j)^2 ∂Q) ≤ _ at hsq
  rw [h1] at hsq
  have hsq' : 1 ≤ ζ^2 := by
    change 1 ≤ ∫ _ : S, ζ^2 ∂Q at hsq
    simpa [integral_const, measureReal_def, measure_univ] using hsq
  change 1 ≤ ζ
  by_contra! ht
  have hpos : 0 < 1+ζ := by positivity
  nlinarith [mul_pos (sub_pos.mpr ht) hpos]

/-- ECON Result (20.21 Gaussian strong approximation for series process).
For noise width 1/d, the Gaussian tail scale log(d)/d vanishes, and the
third-moment rate forces both parts of the hybrid TV error to zero. -/
theorem series_smoothing_schedule_rates {k : ℕ → ℕ}
    (hk : Tendsto k atTop atTop) (ζ : ℕ → ℝ)
    (hζ : ∀ᶠ n in atTop, 1 ≤ ζ n)
    (hRate : Tendsto (fun n =>
      ζ n * (k n : ℝ)^2 * (Real.sqrt (Real.log (k n : ℝ)))^3 / Real.sqrt n)
        atTop (𝓝 0)) :
    Tendsto (fun n => Real.log (k n : ℝ) / (k n : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun n => (ζ n * (k n : ℝ) / Real.sqrt n) *
      ((k n : ℝ)^3 / n + 2 * (k n : ℝ))) atTop (𝓝 0) := by
  have hkR : Tendsto (fun n => (k n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hk
  refine ⟨Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hkR, ?_⟩
  let T (n : ℕ) := ζ n * (k n : ℝ)^2 / Real.sqrt n
  have hT : Tendsto T atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hRate ?_ ?_
    · filter_upwards [hζ] with n hn
      dsimp [T]
      positivity
    · filter_upwards [hζ, (tendsto_atTop.1 hkR) (Real.exp 1)] with n hn hkN
      have hlog : 1 ≤ Real.log (k n : ℝ) := by
        simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hkN
      have hs : 1 ≤ Real.sqrt (Real.log (k n : ℝ)) := by
        simpa using Real.sqrt_le_sqrt hlog
      have hs3 : 1 ≤ (Real.sqrt (Real.log (k n : ℝ)))^3 := one_le_pow₀ hs
      dsimp [T]
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hs3 (by positivity)
  have hkn : Tendsto (fun n => (k n : ℝ)^2 / n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT
      (Eventually.of_forall (fun _ => by positivity)) ?_
    filter_upwards [hζ, eventually_ge_atTop (1 : ℕ)] with n hn hN
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hN
    have hsqrt : Real.sqrt (n : ℝ) ≤ n := by
      apply (Real.sqrt_le_iff).2
      exact ⟨by positivity, by nlinarith⟩
    have hmult : (k n : ℝ)^2 ≤ ζ n * (k n : ℝ)^2 := by
      simpa only [one_mul] using (mul_le_mul_of_nonneg_right hn (sq_nonneg (k n : ℝ)))
    have hnPos : 0 < (n : ℝ) := by positivity
    exact (div_le_div_of_nonneg_left (sq_nonneg _) (Real.sqrt_pos.mpr hnPos) hsqrt).trans
      (div_le_div_of_nonneg_right hmult (Real.sqrt_nonneg _))
  have H := hT.mul (hkn.add (tendsto_const_nhds (x := (2 : ℝ))))
  refine (by simpa only [zero_add, zero_mul] using H : Tendsto
    (fun n => T n * ((k n : ℝ)^2 / n + 2)) atTop (𝓝 0)).congr fun n => ?_
  dsimp [T]
  ring

end Hansen_METRICS.Ch20
