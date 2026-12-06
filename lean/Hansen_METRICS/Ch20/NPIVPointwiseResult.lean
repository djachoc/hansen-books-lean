import Hansen_METRICS.Ch20.NPIVPointwiseRate

noncomputable section

open Filter MeasureTheory Set
open scoped Matrix Topology

namespace Hansen_METRICS.Ch20

/-- Sample instrument-regressor cross moment. Taking both arguments equal
gives the sample instrument Gram. -/
def npivSampleCross {n d l : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (Z : Matrix (Fin n) (Fin l) ℝ) : Matrix (Fin l) (Fin d) ℝ :=
  (n : ℝ)⁻¹ • (Zᵀ * X)

/-- Sample instrument-outcome cross moment. -/
def npivSampleOutcomeMoment {n l : ℕ} (Z : Matrix (Fin n) (Fin l) ℝ)
    (Y : Fin n → ℝ) : Fin l → ℝ :=
  (n : ℝ)⁻¹ • (Zᵀ *ᵥ Y)

/-- ECON Result (20.28 NPIV pointwise convergence rate).
The corrected pointwise rate for series 2SLS requires a bound on the
population sieve projection evaluated at the target point and
directional control of the sample inverse. Here `a n` evaluates the sieve at
that point, `b n` solves the population normal equations for an orthonormal
instrument basis, and `g n` is its instrument moment mismatch. The centered
sample residual score has uniformly bounded directional second moments. -/
theorem result_20_28_npiv_pointwise_convergence_rate
    {Ξ : Type*} [MeasurableSpace Ξ] {μ : Measure Ξ} [IsProbabilityMeasure μ]
    {k l : ℕ → ℕ} (hK : ∀ n, 0 < k n)
    (X : (n : ℕ) → Ξ → Matrix (Fin n) (Fin (k n)) ℝ)
    (Z : (n : ℕ) → Ξ → Matrix (Fin n) (Fin (l n)) ℝ)
    (Y : (n : ℕ) → Ξ → Fin n → ℝ)
    (a b : (n : ℕ) → Fin (k n) → ℝ) (mx : ℝ)
    (G₀ : (n : ℕ) → Matrix (Fin (l n)) (Fin (k n)) ℝ)
    (ρ₀ : (n : ℕ) → Fin (l n) → ℝ)
    {s r : ℝ} (hs : 0 < s) (hr : 0 ≤ r)
    {C : ℝ} (hC : 0 ≤ C)
    (hDimension : ∀ᶠ n in atTop, (l n : ℝ) ≤ C * k n)
    (hBias : ∀ n, |a n ⬝ᵥ b n - mx| ≤ C * (k n : ℝ)^(-s))
    (hNormal : ∀ n, (G₀ n)ᵀ *ᵥ (ρ₀ n - G₀ n *ᵥ b n) = 0)
    (hMean : ∀ n, (k n : ℝ)^r * ‖WithLp.toLp 2 (ρ₀ n - G₀ n *ᵥ b n)‖ ≤ C * (k n : ℝ)^(-s))
    (hOracle : ∀ n, ‖WithLp.toLp 2 (a n ᵥ* npivInverse (G₀ n) 1)‖ ≤
      C * (k n : ℝ)^r * Real.sqrt (k n))
    (hSample : Tendsto (fun n => μ.real {ξ |
      let G := npivSampleCross (X n ξ) (Z n ξ)
      let Q := npivSampleCross (Z n ξ) (Z n ξ)
      ¬ (IsUnit (Gᵀ * Q⁻¹ * G).det ∧
          ‖WithLp.toLp 2 (a n ᵥ* npivInverse G Q - a n ᵥ* npivInverse (G₀ n) 1)‖ ≤
            C * (k n : ℝ)^r)}) atTop (𝓝 0))
    (hScore : ∀ n (v : Fin (l n) → ℝ),
      let u := fun ξ => npivSampleOutcomeMoment (Z n ξ) (Y n ξ) -
        npivSampleCross (X n ξ) (Z n ξ) *ᵥ b n - (if n = 0 then 0 else ρ₀ n - G₀ n *ᵥ b n)
      Integrable (fun ξ => (v ⬝ᵥ u ξ)^2) μ ∧
        (∫ ξ, (v ⬝ᵥ u ξ)^2 ∂μ) ≤ (C / n) * ‖WithLp.toLp 2 v‖^2) :
    let err := fun n ξ => a n ⬝ᵥ
      (npivInverse (npivSampleCross (X n ξ) (Z n ξ)) (npivSampleCross (Z n ξ) (Z n ξ)) *ᵥ
        npivSampleOutcomeMoment (Z n ξ) (Y n ξ)) - mx
    let p := 2*r + 2*s + 1
    SeriesIsBigOInProb μ err (fun n => (k n : ℝ)^(-s) + (k n : ℝ)^r * Real.sqrt ((k n : ℝ)/n)) ∧
    ((∃ c C' : ℝ, 0 < c ∧ 0 < C' ∧ ∀ᶠ (n : ℕ) in atTop,
        c * (n : ℝ)^(1/p) ≤ k n ∧ (k n : ℝ) ≤ C' * (n : ℝ)^(1/p)) →
      SeriesIsBigOInProb μ err (fun (n : ℕ) => (n : ℝ)^(-s/p))) := by
  intro err p
  suffices hRate : SeriesIsBigOInProb μ err
      (fun n => (k n : ℝ)^(-s) + (k n : ℝ)^r * Real.sqrt ((k n : ℝ)/n)) by
    refine ⟨hRate, ?_⟩
    rintro ⟨c, C, hc, hC, hk⟩
    let E : ℝ := r + 1/2
    have he : 0 ≤ E := by dsimp [E]; positivity
    refine seriesIsBigOInProb_mono_rate hRate
      (show 0 ≤ c^(-s) + C^E from add_nonneg (Real.rpow_nonneg hc.le _) (Real.rpow_nonneg hC.le _)) ?_
    filter_upwards [hk, eventually_gt_atTop (0 : ℕ)] with n hn hn₀
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn₀
    have hz : 0 < (n : ℝ)^(1/p) := Real.rpow_pos_of_pos hn' _
    have hk' : 0 < (k n : ℝ) := (mul_pos hc hz).trans_le hn.1
    have hPN : 0 < p := by dsimp [p]; positivity
    have he₁ : (1/p)*(-s) = -s/p := by ring
    have he₂ : (1/p)*E - (1/2 : ℝ) = -s/p := by
      dsimp [E, p]
      field_simp [show 2*r+2*s+1 ≠ 0 from hPN.ne']
      ring
    have hBias : (k n : ℝ)^(-s) ≤ c^(-s) * (n : ℝ)^(-s/p) := calc
      _ ≤ (c * (n : ℝ)^(1/p))^(-s) :=
        Real.rpow_le_rpow_of_nonpos (mul_pos hc hz) hn.1 (neg_nonpos.mpr hs.le)
      _ = _ := by rw [Real.mul_rpow hc.le hz.le, ← Real.rpow_mul hn'.le, he₁]
    have hNoise : (k n : ℝ)^r * Real.sqrt ((k n : ℝ)/n) ≤ C^E * (n : ℝ)^(-s/p) := calc
      _ = (k n : ℝ)^E / (n : ℝ)^(1/2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, Real.div_rpow hk'.le hn'.le, ← mul_div_assoc,
          ← Real.rpow_add hk']
      _ ≤ (C * (n : ℝ)^(1/p))^E / (n : ℝ)^(1/2 : ℝ) :=
        div_le_div_of_nonneg_right (Real.rpow_le_rpow hk'.le hn.2 he) (Real.rpow_nonneg hn'.le _)
      _ = _ := by
        rw [Real.mul_rpow hC.le hz.le, ← Real.rpow_mul hn'.le, mul_div_assoc,
          ← Real.rpow_sub hn', he₂]
    exact (add_le_add hBias hNoise).trans_eq (by ring)
  let G := fun n ξ => npivSampleCross (X n ξ) (Z n ξ)
  let Q := fun n ξ => npivSampleCross (Z n ξ) (Z n ξ)
  let ρ := fun n ξ => npivSampleOutcomeMoment (Z n ξ) (Y n ξ)
  let w := fun n => a n ᵥ* npivInverse (G₀ n) 1
  let g := fun n => if n = 0 then 0 else ρ₀ n - G₀ n *ᵥ b n
  let bad := fun n => {ξ | ¬ (IsUnit ((G n ξ)ᵀ * (Q n ξ)⁻¹ * G n ξ).det ∧
    ‖WithLp.toLp 2 (a n ᵥ* npivInverse (G n ξ) (Q n ξ) - w n)‖ ≤ C * (k n : ℝ)^r)}
  refine npiv_pointwise_rate μ G Q ρ a b mx w g (fun n => (k n : ℝ)^(-s))
    (fun n => (k n : ℝ)^r) bad
    (fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _) ?_ hC hDimension hBias ?_ ?_
    hOracle hSample (fun n ξ hξ => not_not.mp hξ) hScore
  · exact Eventually.of_forall fun n =>
      add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hK n)) _)
        (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.sqrt_nonneg _))
  · intro n
    by_cases hn : n = 0
    · simpa [g, hn] using mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg (k n)) (-s))
    · simpa [g, hn] using hMean n
  · intro n
    by_cases hn : n = 0
    · simp [g, hn]
    · rw [show g n = ρ₀ n - G₀ n *ᵥ b n by simp [g, hn]]
      rw [show w n = a n ᵥ* npivInverse (G₀ n) 1 from rfl, ← Matrix.dotProduct_mulVec]
      simp [npivInverse, ← Matrix.mulVec_mulVec, hNormal n]

end Hansen_METRICS.Ch20
