import Hansen_METRICS.Ch20.SeriesRateInputs
import Hansen_METRICS.Ch20.SeriesRisk

/-! Pointwise bounds for series 2SLS with population projection bias and
directional control of the sample inverse. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Matrix Topology

namespace Hansen_METRICS.Ch20

/-- The weighted left inverse of the series IV cross-moment matrix. -/
def npivInverse {d l : ℕ} (G : Matrix (Fin l) (Fin d) ℝ)
    (Q : Matrix (Fin l) (Fin l) ℝ) : Matrix (Fin d) (Fin l) ℝ :=
  (Gᵀ * Q⁻¹ * G)⁻¹ * (Gᵀ * Q⁻¹)

private theorem npiv_fit_error {d l : ℕ} (G : Matrix (Fin l) (Fin d) ℝ)
    (Q : Matrix (Fin l) (Fin l) ℝ) (a b : Fin d → ℝ) (ρ : Fin l → ℝ)
    (h : IsUnit (Gᵀ * Q⁻¹ * G).det) :
    a ⬝ᵥ (npivInverse G Q *ᵥ ρ) - a ⬝ᵥ b =
      (a ᵥ* npivInverse G Q) ⬝ᵥ (ρ - G *ᵥ b) := by
  have hLeft : npivInverse G Q * G = 1 := by
    rw [npivInverse, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h]
  rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_sub, dotProduct_sub,
    Matrix.mulVec_mulVec, hLeft, Matrix.one_mulVec]

private theorem npiv_abs_dotProduct_le {d : ℕ} (a b : Fin d → ℝ) :
    |a ⬝ᵥ b| ≤ ‖WithLp.toLp 2 a‖ * ‖WithLp.toLp 2 b‖ := by
  simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
    abs_real_inner_le_norm (WithLp.toLp 2 a : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 b)

/-- Coordinatewise bounded evaluation can amplify coefficient error by
the square root of the sieve dimension. Constant vectors attain the bound. -/
theorem series_pointwise_evaluation_amplification (d : ℕ) :
    let a : Fin d → ℝ := fun _ => 1
    a ⬝ᵥ a = Real.sqrt d * ‖WithLp.toLp 2 a‖ := by
  intro a
  have hnorm : ‖WithLp.toLp 2 a‖^2 = (d : ℝ) := by
    simp [EuclideanSpace.real_norm_sq_eq, a]
  have hroot : ‖WithLp.toLp 2 a‖ = Real.sqrt d := by
    rw [← hnorm, Real.sqrt_sq (norm_nonneg _)]
  rw [hroot, ← pow_two, Real.sq_sqrt (Nat.cast_nonneg _)]
  simp [a, dotProduct]

private theorem npiv_centered_score_norm {Ξ : Type*} [MeasurableSpace Ξ]
    {μ : Measure Ξ} {l : ℕ} (u : Ξ → Fin l → ℝ) {c : ℝ}
    (h : ∀ v : Fin l → ℝ, Integrable (fun ξ => (v ⬝ᵥ u ξ)^2) μ ∧
      (∫ ξ, (v ⬝ᵥ u ξ)^2 ∂μ) ≤ c * ‖WithLp.toLp 2 v‖^2) :
    Integrable (fun ξ => ‖WithLp.toLp 2 (u ξ)‖^2) μ ∧
      (∫ ξ, ‖WithLp.toLp 2 (u ξ)‖^2 ∂μ) ≤ c * l := by
  classical
  have hcoord (j : Fin l) := h (Pi.single j 1)
  have hj (j : Fin l) (ξ : Ξ) : (Pi.single j 1 : Fin l → ℝ) ⬝ᵥ u ξ = u ξ j := by
    simp [dotProduct, Pi.single_apply]
  have he (j : Fin l) : ‖WithLp.toLp 2 (Pi.single j 1 : Fin l → ℝ)‖^2 = 1 := by
    simp
  have hI (j : Fin l) : Integrable (fun ξ => (u ξ j)^2) μ := by
    simpa only [hj] using (hcoord j).1
  have hB (j : Fin l) : (∫ ξ, (u ξ j)^2 ∂μ) ≤ c := by
    simpa only [hj, he, mul_one] using (hcoord j).2
  simp only [EuclideanSpace.real_norm_sq_eq]
  refine ⟨integrable_finsetSum _ (fun j _ => hI j), ?_⟩
  rw [integral_finsetSum _ (fun j _ => hI j)]
  calc
    _ ≤ ∑ _j : Fin l, c := Finset.sum_le_sum (fun j _ => hB j)
    _ = c * l := by simp [mul_comm]

set_option maxHeartbeats 1000000 in
/-- A pointwise series-IV bound in terms of the population projection bias,
the population moment mismatch, and the error in the evaluation row of the
sample inverse. The centered moments may be dependent on the sample inverse. -/
theorem npiv_pointwise_rate {Ξ : Type*} [MeasurableSpace Ξ]
    (μ : Measure Ξ) [IsProbabilityMeasure μ] {k l : ℕ → ℕ}
    (G : (n : ℕ) → Ξ → Matrix (Fin (l n)) (Fin (k n)) ℝ)
    (Q : (n : ℕ) → Ξ → Matrix (Fin (l n)) (Fin (l n)) ℝ)
    (ρ : (n : ℕ) → Ξ → Fin (l n) → ℝ)
    (a b : (n : ℕ) → Fin (k n) → ℝ) (m : ℝ)
    (w g : (n : ℕ) → Fin (l n) → ℝ)
    (bias inv : ℕ → ℝ) (bad : ℕ → Set Ξ)
    (hBias0 : ∀ n, 0 ≤ bias n) (hInv0 : ∀ n, 0 ≤ inv n)
    (hPositive : ∀ᶠ n in atTop, 0 < bias n + inv n * Real.sqrt ((k n : ℝ) / n))
    {C : ℝ} (hC : 0 ≤ C)
    (hDim : ∀ᶠ n in atTop, (l n : ℝ) ≤ C * k n)
    (hBias : ∀ n, |a n ⬝ᵥ b n - m| ≤ C * bias n)
    (hMean : ∀ n, inv n * ‖WithLp.toLp 2 (g n)‖ ≤ C * bias n)
    (hNormal : ∀ n, w n ⬝ᵥ g n = 0)
    (hOracle : ∀ n, ‖WithLp.toLp 2 (w n)‖ ≤ C * inv n * Real.sqrt (k n))
    (hGood : Tendsto (fun n => μ.real (bad n)) atTop (𝓝 0))
    (hFit : ∀ n ξ, ξ ∉ bad n →
      IsUnit ((G n ξ)ᵀ * (Q n ξ)⁻¹ * G n ξ).det ∧
      ‖WithLp.toLp 2 (a n ᵥ* npivInverse (G n ξ) (Q n ξ) - w n)‖ ≤ C * inv n)
    (hScore : let u := fun n ξ => ρ n ξ - G n ξ *ᵥ b n - g n
      ∀ n (v : Fin (l n) → ℝ),
        Integrable (fun ξ => (v ⬝ᵥ u n ξ)^2) μ ∧
        (∫ ξ, (v ⬝ᵥ u n ξ)^2 ∂μ) ≤ (C / n) * ‖WithLp.toLp 2 v‖^2) :
    SeriesIsBigOInProb μ (fun n ξ => a n ⬝ᵥ (npivInverse (G n ξ) (Q n ξ) *ᵥ ρ n ξ) - m)
      (fun n => bias n + inv n * Real.sqrt ((k n : ℝ) / n)) := by
  let f := fun n ξ => a n ⬝ᵥ (npivInverse (G n ξ) (Q n ξ) *ᵥ ρ n ξ) - m
  let r := fun n => bias n + inv n * Real.sqrt ((k n : ℝ) / n)
  let u := fun n ξ => ρ n ξ - G n ξ *ᵥ b n - g n
  let U := fun n ξ => (w n ⬝ᵥ u n ξ)^2
  let V := fun n ξ => (C * inv n)^2 * ‖WithLp.toLp 2 (u n ξ)‖^2
  let L := 3 * (C + C * C)^2 + 1
  have hL : 1 ≤ L := le_add_of_nonneg_left (by positivity)
  have hRate (n : ℕ) : 0 ≤ r n :=
    add_nonneg (hBias0 n) (mul_nonneg (hInv0 n) (Real.sqrt_nonneg _))
  have hBiasRate (n : ℕ) : bias n ≤ r n :=
    le_add_of_nonneg_right (mul_nonneg (hInv0 n) (Real.sqrt_nonneg _))
  have hU (n : ℕ) := hScore n (w n)
  have hV (n : ℕ) := npiv_centered_score_norm (u n) (hScore n)
  have hbound n ξ (hξ : ξ ∉ bad n) :
      (f n ξ)^2 ≤ L * (r n)^2 + 3 * (U n ξ + V n ξ) := by
    let d := a n ᵥ* npivInverse (G n ξ) (Q n ξ) - w n
    let b₀ := (a n ⬝ᵥ b n - m) + d ⬝ᵥ g n
    have hG : |d ⬝ᵥ g n| ≤ C*C*bias n := calc
      _ ≤ ‖WithLp.toLp 2 d‖ * ‖WithLp.toLp 2 (g n)‖ := npiv_abs_dotProduct_le _ _
      _ ≤ (C * inv n) * ‖WithLp.toLp 2 (g n)‖ :=
        mul_le_mul_of_nonneg_right (hFit n ξ hξ).2 (norm_nonneg _)
      _ = C * (inv n * ‖WithLp.toLp 2 (g n)‖) := by ring
      _ ≤ _ := by simpa [mul_assoc] using mul_le_mul_of_nonneg_left (hMean n) hC
    have hB : |b₀| ≤ (C + C*C) * bias n :=
      (abs_add_le _ _).trans ((add_le_add (hBias n) hG).trans_eq (by ring))
    have hD : |d ⬝ᵥ u n ξ| ≤ (C * inv n) * ‖WithLp.toLp 2 (u n ξ)‖ :=
      (npiv_abs_dotProduct_le _ _).trans
        (mul_le_mul_of_nonneg_right (hFit n ξ hξ).2 (norm_nonneg _))
    have hb : b₀^2 ≤ (C + C*C)^2 * (r n)^2 := by
      have ht := hB.trans (mul_le_mul_of_nonneg_left (hBiasRate n) (by positivity : 0 ≤ C + C*C))
      simpa only [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) ht 2
    have hd : (d ⬝ᵥ u n ξ)^2 ≤ V n ξ := by
      simpa only [sq_abs, mul_pow, V] using pow_le_pow_left₀ (abs_nonneg _) hD 2
    have hsplit : f n ξ = b₀ + w n ⬝ᵥ u n ξ + d ⬝ᵥ u n ξ := by
      have heq := npiv_fit_error (G n ξ) (Q n ξ) (a n) (b n) (ρ n ξ) (hFit n ξ hξ).1
      have hd' : a n ᵥ* npivInverse (G n ξ) (Q n ξ) = w n + d := by dsimp [d]; abel
      have hu' : ρ n ξ - G n ξ *ᵥ b n = u n ξ + g n := by dsimp [u]; abel
      rw [hd', hu', add_dotProduct, dotProduct_add, dotProduct_add, hNormal, add_zero] at heq
      change a n ⬝ᵥ (npivInverse (G n ξ) (Q n ξ) *ᵥ ρ n ξ) - m = _
      dsimp [b₀]
      linarith only [heq]
    rw [hsplit]
    dsimp only [L, U]
    nlinarith only [hb, hd, sq_nonneg (b₀ - w n ⬝ᵥ u n ξ),
      sq_nonneg (b₀ - d ⬝ᵥ u n ξ), sq_nonneg (w n ⬝ᵥ u n ξ - d ⬝ᵥ u n ξ), sq_nonneg (r n)]
  have hpos : ∀ᶠ n in atTop, 0 < L * (r n)^2 :=
    hPositive.mono fun n hn => mul_pos (by linarith) (sq_pos_of_pos hn)
  have hIntegral : ∀ᶠ n in atTop, (∫ ξ, 3 * (U n ξ + V n ξ) ∂μ) ≤
      (3 * (C^3 + C^4)) * (L * (r n)^2) := by
    filter_upwards [hDim] with n hn
    have hn' : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    have hk' : 0 ≤ (k n : ℝ) := Nat.cast_nonneg _
    have hSquare : (inv n)^2 * ((k n : ℝ)/n) ≤ (r n)^2 := by
      rw [← Real.sq_sqrt (div_nonneg hk' hn'), ← mul_pow]
      apply pow_le_pow_left₀ (mul_nonneg (hInv0 n) (Real.sqrt_nonneg _)) _ 2
      exact le_add_of_nonneg_left (hBias0 n)
    have hU' : (∫ ξ, U n ξ ∂μ) ≤ C^3 * ((inv n)^2 * ((k n : ℝ)/n)) := by
      calc
        _ ≤ (C/n) * ‖WithLp.toLp 2 (w n)‖^2 := (hU n).2
        _ ≤ (C/n) * (C * inv n * Real.sqrt (k n))^2 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (hOracle n) 2) (div_nonneg hC hn')
        _ = _ := by rw [mul_pow, Real.sq_sqrt hk']; ring
    have hV' : (∫ ξ, V n ξ ∂μ) ≤ C^4 * ((inv n)^2 * ((k n : ℝ)/n)) := calc
      _ = (C * inv n)^2 * ∫ ξ, ‖WithLp.toLp 2 (u n ξ)‖^2 ∂μ := integral_const_mul _ _
      _ ≤ (C * inv n)^2 * ((C / n) * l n) :=
        mul_le_mul_of_nonneg_left (hV n).2 (sq_nonneg _)
      _ ≤ (C * inv n)^2 * ((C / n) * (C * k n)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn (div_nonneg hC hn')) (sq_nonneg _)
      _ = C^4 * ((inv n)^2 * ((k n : ℝ)/n)) := by ring
    rw [integral_const_mul, integral_add (hU n).1 ((hV n).1.const_mul _)]
    calc
      _ ≤ 3 * (C^3 * ((inv n)^2 * ((k n : ℝ)/n)) +
          C^4 * ((inv n)^2 * ((k n : ℝ)/n))) :=
        mul_le_mul_of_nonneg_left (add_le_add hU' hV') (by norm_num)
      _ = (3 * (C^3 + C^4)) * ((inv n)^2 * ((k n : ℝ)/n)) := by ring
      _ ≤ (3 * (C^3 + C^4)) * (L * (r n)^2) := by
        exact mul_le_mul_of_nonneg_left
          (hSquare.trans (le_mul_of_one_le_left (sq_nonneg _) hL)) (by positivity)
  have hsq := series_rate_from_estimation_bound μ (fun n ξ => (f n ξ)^2)
    (fun n ξ => 3 * (U n ξ + V n ξ)) (fun n => L * (r n)^2) bad
    (fun _ _ => sq_nonneg _) (fun _ _ => by dsimp [U, V]; positivity)
    (fun n => ((hU n).1.add ((hV n).1.const_mul _)).const_mul _)
    hGood hbound hpos (by positivity) hIntegral
  intro ε hε
  obtain ⟨M, hM, hTail⟩ := hsq ε hε
  refine ⟨Real.sqrt (M*L), Real.sqrt_nonneg _, ?_⟩
  filter_upwards [hTail] with n hn
  refine (measureReal_mono ?_).trans hn
  intro ξ hξ
  change Real.sqrt (M*L)*r n < |f n ξ| at hξ
  change M * (L * (r n)^2) < |(f n ξ)^2|
  have h := pow_lt_pow_left₀ hξ (mul_nonneg (Real.sqrt_nonneg _) (hRate n)) (by decide : 2 ≠ 0)
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hM (by linarith : 0 ≤ L)), sq_abs] at h
  simpa only [mul_assoc, abs_of_nonneg (sq_nonneg (f n ξ))] using h

end Hansen_METRICS.Ch20
