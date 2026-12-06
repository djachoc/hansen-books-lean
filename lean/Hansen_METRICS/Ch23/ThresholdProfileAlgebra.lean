import Hansen_METRICS.Ch03.LeastSquaresAlgebra

/-!
Finite-sample threshold profile decomposition.

The change in the profiled loss splits into the threshold signal, the marked
error, and the difference between two quadratic least-squares corrections.
-/

noncomputable section

open Matrix
open scoped BigOperators Matrix

namespace Hansen_METRICS.Ch23

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Sum of squared errors minimized over the coefficient vector. -/
def thresholdProfileSSE (X : Matrix ι κ ℝ) (y : ι → ℝ) : ℝ :=
  ⨅ b : κ → ℝ, Ch03.olsSSE X y b

/-- The quadratic improvement from projecting a residual onto the design. -/
def thresholdProjectionGain (X : Matrix ι κ ℝ) (v : ι → ℝ) : ℝ :=
  (Xᵀ *ᵥ v) ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ v))

/-- Closed form for the profiled residual sum of squares relative to any
specified coefficient vector. -/
theorem thresholdProfileSSE_eq_residual_sub_gain {X : Matrix ι κ ℝ}
    (hX : (Xᵀ * X).PosDef) (b : κ → ℝ) (v : ι → ℝ) :
    thresholdProfileSSE X (X *ᵥ b + v) = v ⬝ᵥ v - thresholdProjectionGain X v := by
  let y := X *ᵥ b + v
  have hMin (β : κ → ℝ) :
      Ch03.olsSSE X y (Ch03.olsCoef X y) ≤ Ch03.olsSSE X y β :=
    Ch03.isMinOn_olsSSE_olsCoef hX y (Set.mem_univ β)
  have hi : thresholdProfileSSE X y = Ch03.olsSSE X y (Ch03.olsCoef X y) := by
    apply le_antisymm
    · exact ciInf_le ⟨_, Set.forall_mem_range.2 hMin⟩ _
    · exact le_ciInf hMin
  have hrel : Ch03.olsSSE X y b = v ⬝ᵥ v := by
    rw [Ch03.olsSSE_eq_dotProduct, show y - X *ᵥ b = v by dsimp only [y]; abel]
  have hCoef : b - Ch03.olsCoef X y = -Ch03.olsCoef X v := by
    rw [show Ch03.olsCoef X y = b + Ch03.olsCoef X v from Ch03.olsCoef_linear_model hX b v]
    abel
  have hGain : (b - Ch03.olsCoef X y) ⬝ᵥ ((Xᵀ * X) *ᵥ (b - Ch03.olsCoef X y)) =
      thresholdProjectionGain X v := by
    rw [hCoef, Matrix.mulVec_neg, Ch03.normal_eq_olsCoef hX, neg_dotProduct, dotProduct_neg,
      neg_neg, dotProduct_comm]
    rfl
  have h := Ch03.olsSSE_eq_olsSSE_olsCoef_add hX y b
  rw [hrel, hGain] at h
  change thresholdProfileSSE X y = _
  rw [hi]
  linarith

/-- Exact change in the profile criterion between the true and candidate
threshold designs. The residual discrepancy is the omitted threshold signal. -/
theorem thresholdProfileSSE_difference {X₀ X : Matrix ι κ ℝ}
    (hX₀ : (X₀ᵀ * X₀).PosDef) (hX : (Xᵀ * X).PosDef)
    (b : κ → ℝ) (e : ι → ℝ) :
    let y := X₀ *ᵥ b + e
    let r := X₀ *ᵥ b - X *ᵥ b
    thresholdProfileSSE X y - thresholdProfileSSE X₀ y =
      r ⬝ᵥ r + 2 * (e ⬝ᵥ r) - thresholdProjectionGain X (e + r) +
        thresholdProjectionGain X₀ e := by
  dsimp only
  let r := X₀ *ᵥ b - X *ᵥ b
  have hrewrite : X₀ *ᵥ b + e = X *ᵥ b + (e + r) := by
    dsimp only [r]
    abel
  rw [thresholdProfileSSE_eq_residual_sub_gain hX₀ b e, hrewrite,
    thresholdProfileSSE_eq_residual_sub_gain hX b (e + r)]
  rw [add_dotProduct, dotProduct_add e, dotProduct_add r, dotProduct_comm r e]
  ring

end Hansen_METRICS.Ch23
