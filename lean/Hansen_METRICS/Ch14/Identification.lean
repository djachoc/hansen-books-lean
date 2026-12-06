import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Analysis.SpecificLimits.Normed

/-! # ECON Chapter 14: Identification of Scalar ARMA Models -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Hansen_METRICS.Ch14

/-- Autocorrelation for an MA(1) with unit innovation variance. -/
def maOneAcf (a : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 1 else if k = 1 then a / (1 + a ^ 2) else 0

/-- The autocovariance of an MA(2) factored as `(1 + az)(1 + bz)`, with unit
innovation variance. -/
def maTwoAcvf (a b : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 1 + (a + b) ^ 2 + (a * b) ^ 2 else
  if k = 1 then (a + b) * (1 + a * b) else if k = 2 then a * b else 0

/-- The corresponding normalized autocorrelation for the factored MA(2). -/
def maTwoAcf (a b : ℝ) (k : ℕ) : ℝ :=
  maTwoAcvf a b k / maTwoAcvf a b 0

private lemma maTwoAcf_flip_left (a b : ℝ) (ha : a ≠ 0) :
    maTwoAcf a⁻¹ b = maTwoAcf a b := by
  have hCov (k : ℕ) : maTwoAcvf a⁻¹ b k = (a ^ 2)⁻¹ * maTwoAcvf a b k := by
    unfold maTwoAcvf
    split
    · field_simp [ha]
      ring
    · split
      · field_simp [ha]
      · split
        · field_simp [ha]
        · simp
  funext k
  simp only [maTwoAcf, hCov, mul_div_mul_left _ _ (inv_ne_zero (pow_ne_zero 2 ha))]

private lemma maTwoAcf_swap (a b : ℝ) : maTwoAcf a b = maTwoAcf b a := by
  funext k
  simp only [maTwoAcf, maTwoAcvf, add_comm a b, mul_comm a b]

/-- Autocorrelation obtained from the coefficients of an ARMA transfer
series. -/
def transferAcf (s : PowerSeries ℝ) (k : ℕ) : ℝ :=
  (∑' j : ℕ, PowerSeries.coeff j s * PowerSeries.coeff (j + k) s) /
    ∑' j : ℕ, (PowerSeries.coeff j s) ^ 2

private lemma cancel_transfer_factor (A B G : PowerSeries ℝ)
    (hA : PowerSeries.constantCoeff A ≠ 0) (hG : PowerSeries.constantCoeff G ≠ 0) :
    (B * G) * (A * G)⁻¹ = B * A⁻¹ := by
  have hAG : PowerSeries.constantCoeff (A * G) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero hA hG
  have hNZ : A * G ≠ 0 := fun h => hAG (by rw [h, map_zero])
  apply mul_right_cancel₀ hNZ
  calc
    _ = B * G := by rw [mul_assoc, PowerSeries.inv_mul_cancel _ hAG, mul_one]
    _ = (B * A⁻¹) * (A * G) := by
      rw [mul_assoc, ← mul_assoc A⁻¹, PowerSeries.inv_mul_cancel _ hA, one_mul]

/-- ECON Result (14.29 non-identification of MA and ARMA models).
Reciprocal roots preserve the MA autocorrelation functions. A common
factor preserves every ARMA transfer coefficient and hence the full
autocorrelation function. -/
theorem result_14_29_non_identification_ma_arma (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    maOneAcf a = maOneAcf a⁻¹ ∧
    maTwoAcf a b = maTwoAcf a⁻¹ b ∧ maTwoAcf a b = maTwoAcf a b⁻¹ ∧
    maTwoAcf a b = maTwoAcf a⁻¹ b⁻¹ ∧
    (∀ A B G : PowerSeries ℝ, PowerSeries.constantCoeff A ≠ 0 →
      PowerSeries.constantCoeff G ≠ 0 →
      transferAcf ((B * G) * (A * G)⁻¹) = transferAcf (B * A⁻¹)) := by
  have hRight (x : ℝ) : maTwoAcf x b = maTwoAcf x b⁻¹ :=
    (maTwoAcf_swap x b).trans ((maTwoAcf_flip_left b x hb).symm.trans (maTwoAcf_swap _ _))
  have hLeft := (maTwoAcf_flip_left a b ha).symm
  refine ⟨?_, hLeft, hRight a, hLeft.trans (hRight a⁻¹), ?_⟩
  · funext k
    unfold maOneAcf
    split
    · rfl
    · split
      · have h₁ : 1 + a ^ 2 ≠ 0 := by positivity
        have h₂ : 1 + a⁻¹ ^ 2 ≠ 0 := by positivity
        field_simp [h₁, h₂, ha]
        ring
      · rfl
  · intro A B G hA hG
    rw [cancel_transfer_factor A B G hA hG]

end Hansen_METRICS.Ch14
