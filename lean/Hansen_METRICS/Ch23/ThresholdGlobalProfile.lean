import Hansen_METRICS.Ch23.ThresholdSampleCrossMoment
import Hansen_METRICS.Ch23.ThresholdProjectionScale

noncomputable section

open Matrix
open scoped BigOperators Matrix

namespace Hansen_METRICS.Ch23

local notation "E[" k "]" => EuclideanSpace ℝ (Fin k)

private theorem thresholdGramScoreGain_smul {κ : Type*}
    [Fintype κ] [DecidableEq κ] (G : Matrix κ κ ℝ) (u : κ → ℝ) (δ : ℝ) :
    thresholdGramScoreGain G (δ • u) = δ^2 * thresholdGramScoreGain G u := by
  rw [thresholdGramScoreGain, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct]
  simp only [smul_eq_mul, thresholdGramScoreGain]
  ring

private theorem thresholdProjectionGain_avg {n k₁ k₂ : ℕ}
    (hn : 0 < n) (x₁ : ℕ → E[k₁]) (x₂ : ℕ → E[k₂])
    (q w : ℕ → ℝ) (γ δ : ℝ)
    (hGram : ((thresholdDesign (n := n) x₁ x₂ q γ)ᵀ * thresholdDesign x₁ x₂ q γ).PosDef) :
    (n : ℝ)⁻¹ * thresholdProjectionGain (thresholdDesign (n := n) x₁ x₂ q γ)
      (δ • fun i : Fin n => w i) = δ^2 *
      thresholdGramScoreGain (thresholdNormalizedSampleGram (n := n) x₁ x₂ q γ)
        (thresholdNormalizedSampleCrossMoment (n := n) x₁ x₂ q w γ) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs := Real.sqrt_pos.mpr hn'
  have hEq : (Real.sqrt (n : ℝ))⁻¹ * δ =
      (Real.sqrt (n : ℝ) * δ) * (n : ℝ)⁻¹ := by
    field_simp [hs.ne', hn'.ne']
    rw [Real.sq_sqrt hn'.le, mul_comm]
  let X := thresholdDesign (n := n) x₁ x₂ q γ
  let W : Fin n → ℝ := fun i => w i
  change (n : ℝ)⁻¹ * thresholdProjectionGain X (δ • W) = _
  rw [thresholdProjectionGain_scaled hGram _ hn']
  change (n : ℝ)⁻¹ * thresholdGramScoreGain (thresholdNormalizedSampleGram (n := n) x₁ x₂ q γ)
    ((Real.sqrt (n : ℝ))⁻¹ • (Xᵀ *ᵥ (δ • W))) = _
  rw [Matrix.mulVec_smul, smul_smul, hEq, ← smul_smul,
    thresholdGramScoreGain_smul, ← mul_assoc, mul_pow, Real.sq_sqrt hn'.le,
    ← mul_assoc, inv_mul_cancel₀ hn'.ne', one_mul]
  rfl

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). Subtracting the profile evaluated at two cutoffs cancels the common
residual-square term when both coefficient references are (a, 0). -/
theorem profiledThresholdLoss_global_difference {n k₁ k₂ : ℕ}
    (hn : 0 < n) (x₁ : ℕ → E[k₁]) (x₂ : ℕ → E[k₂]) (q y w : ℕ → ℝ)
    (γ₀ γ : ℝ) (a : E[k₁]) (δ : ℝ)
    (hy : ∀ i, y i = inner ℝ a (x₁ i) + δ * w i)
    (hG₀ : ((thresholdDesign (n := n) x₁ x₂ q γ₀)ᵀ * thresholdDesign x₁ x₂ q γ₀).PosDef)
    (hG : ((thresholdDesign (n := n) x₁ x₂ q γ)ᵀ * thresholdDesign x₁ x₂ q γ).PosDef) :
    let gain (t : ℝ) := thresholdGramScoreGain (thresholdNormalizedSampleGram (n := n) x₁ x₂ q t)
      (thresholdNormalizedSampleCrossMoment (n := n) x₁ x₂ q w t)
    profiledThresholdLoss n x₁ x₂ q y γ - profiledThresholdLoss n x₁ x₂ q y γ₀ =
      δ^2 * (gain γ₀ - gain γ) := by
  let W : Fin n → ℝ := fun i => w i
  let Y : Fin n → ℝ := fun i => y i
  let v : Fin n → ℝ := δ • W
  let b₀ : Fin k₁ ⊕ Fin k₂ → ℝ := thresholdCoefficients (a, (0 : E[k₂]))
  have hY (t : ℝ) : Y = thresholdDesign (n := n) x₁ x₂ q t *ᵥ b₀ + v := by
    funext i
    change y i = (thresholdDesign (n := n) x₁ x₂ q t *ᵥ thresholdCoefficients (a, (0 : E[k₂]))) i +
      δ * w i
    rw [thresholdDesign_mulVec, hy]
    simp [thresholdFit]
  let G (t : ℝ) := thresholdNormalizedSampleGram (n := n) x₁ x₂ q t
  let u (t : ℝ) := thresholdNormalizedSampleCrossMoment (n := n) x₁ x₂ q w t
  have hLoss (t : ℝ) (hGt : ((thresholdDesign (n := n) x₁ x₂ q t)ᵀ *
      thresholdDesign x₁ x₂ q t).PosDef) :
      profiledThresholdLoss n x₁ x₂ q y t =
        (n : ℝ)⁻¹ * (v ⬝ᵥ v) - δ^2 * thresholdGramScoreGain (G t) (u t) := by
    rw [profiledThresholdLoss_eq_sse x₁ x₂ q y t hGt]
    change (n : ℝ)⁻¹ * thresholdProfileSSE (thresholdDesign (n := n) x₁ x₂ q t) Y = _
    rw [hY t, thresholdProfileSSE_eq_residual_sub_gain hGt, mul_sub,
      thresholdProjectionGain_avg hn x₁ x₂ q w t δ hGt]
  dsimp only
  rw [hLoss γ hG, hLoss γ₀ hG₀]
  change _ = δ^2 * (thresholdGramScoreGain (G γ₀) (u γ₀) - thresholdGramScoreGain (G γ) (u γ))
  ring

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). The normalized sample cross moment is linear in its scalar mark. -/
theorem thresholdNormalizedSampleCrossMoment_linear {n k₁ k₂ : ℕ}
    (x₁ : ℕ → E[k₁]) (x₂ : ℕ → E[k₂]) (q z e : ℕ → ℝ) (γ δ : ℝ) :
    thresholdNormalizedSampleCrossMoment (n := n) x₁ x₂ q (fun i => z i + δ * e i) γ =
      thresholdNormalizedSampleCrossMoment (n := n) x₁ x₂ q z γ +
        δ • thresholdNormalizedSampleCrossMoment (n := n) x₁ x₂ q e γ := by
  have heq : (fun i : Fin n => z i + δ * e i) = (fun i : Fin n => z i) + δ • fun i : Fin n => e i := rfl
  simp only [thresholdNormalizedSampleCrossMoment, heq, Matrix.mulVec_add, Matrix.mulVec_smul, smul_add,
    smul_comm ((n : ℝ)⁻¹) δ]

end Hansen_METRICS.Ch23
