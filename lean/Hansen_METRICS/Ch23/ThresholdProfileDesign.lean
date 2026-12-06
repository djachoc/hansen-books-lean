import Hansen_METRICS.Ch23.ThresholdProfileAlgebra
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
The two-block sample threshold design.

Relates the sample loss obtained by profiling the book's two coefficient
blocks to the finite least-squares projection formula.
-/

noncomputable section

open Matrix
open scoped BigOperators Matrix

namespace Hansen_METRICS.Ch23

local notation "E[" k "]" => EuclideanSpace ℝ (Fin k)

/-- Fitted value in the two-block threshold regression. -/
def thresholdFit {k₁ k₂ : ℕ} (a : E[k₁]) (b : E[k₂])
    (x₁ : E[k₁]) (x₂ : E[k₂]) (q γ : ℝ) : ℝ :=
  inner ℝ a x₁ + if γ ≤ q then inner ℝ b x₂ else 0

/-- Threshold sample loss profiled over the two coefficient blocks. -/
def profiledThresholdLoss {k₁ k₂ : ℕ} (n : ℕ)
    (x₁ : ℕ → E[k₁]) (x₂ : ℕ → E[k₂]) (q y : ℕ → ℝ) (γ : ℝ) : ℝ :=
  ⨅ b : E[k₁] × E[k₂], (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
    (y i - thresholdFit b.1 b.2 (x₁ i) (x₂ i) (q i) γ) ^ 2

/-- The design appends the thresholded second block to the first block. -/
def thresholdDesign {n k₁ k₂ : ℕ}
    (x₁ : ℕ → E[k₁]) (x₂ : ℕ → E[k₂]) (q : ℕ → ℝ) (γ : ℝ) :
    Matrix (Fin n) (Fin k₁ ⊕ Fin k₂) ℝ :=
  Matrix.of fun i => Sum.elim (x₁ i).ofLp (fun j => if γ ≤ q i then (x₂ i).ofLp j else 0)

/-- Coordinate vector joining the two blocks of regression coefficients. -/
def thresholdCoefficients {k₁ k₂ : ℕ} (b : E[k₁] × E[k₂]) : Fin k₁ ⊕ Fin k₂ → ℝ :=
  Sum.elim b.1.ofLp b.2.ofLp

theorem thresholdCoefficients_surjective {k₁ k₂ : ℕ} :
    Function.Surjective (thresholdCoefficients (k₁ := k₁) (k₂ := k₂)) := by
  intro z
  refine ⟨(WithLp.toLp 2 (z ∘ Sum.inl), WithLp.toLp 2 (z ∘ Sum.inr)), ?_⟩
  funext i
  cases i <;> rfl

theorem thresholdDesign_mulVec {n k₁ k₂ : ℕ}
    (x₁ : ℕ → E[k₁]) (x₂ : ℕ → E[k₂]) (q : ℕ → ℝ) (γ : ℝ)
    (b : E[k₁] × E[k₂]) (i : Fin n) :
    (thresholdDesign x₁ x₂ q γ *ᵥ thresholdCoefficients b) i =
      thresholdFit b.1 b.2 (x₁ i) (x₂ i) (q i) γ := by
  by_cases h : γ ≤ q i <;>
    simp [thresholdDesign, thresholdCoefficients, thresholdFit, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, PiLp.inner_apply, RCLike.inner_apply, h]

/-- Expression of the profiled average loss as a normalized projection SSE. -/
theorem profiledThresholdLoss_eq_sse {n k₁ k₂ : ℕ}
    (x₁ : ℕ → E[k₁]) (x₂ : ℕ → E[k₂]) (q y : ℕ → ℝ) (γ : ℝ)
    (hG : ((thresholdDesign (n := n) x₁ x₂ q γ)ᵀ * thresholdDesign x₁ x₂ q γ).PosDef) :
    profiledThresholdLoss n x₁ x₂ q y γ =
      (n : ℝ)⁻¹ * thresholdProfileSSE (thresholdDesign (n := n) x₁ x₂ q γ) (fun i => y i) := by
  let X := thresholdDesign (n := n) x₁ x₂ q γ
  let Y : Fin n → ℝ := fun i => y i
  let obj (b : E[k₁] × E[k₂]) := (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
    (y i - thresholdFit b.1 b.2 (x₁ i) (x₂ i) (q i) γ) ^ 2
  have hObj (b : E[k₁] × E[k₂]) :
      obj b = (n : ℝ)⁻¹ * Ch03.olsSSE X Y (thresholdCoefficients b) := by
    simp only [obj, Ch03.olsSSE, X, Y, thresholdDesign_mulVec]
    exact congrArg ((n : ℝ)⁻¹ * ·)
      (Fin.sum_univ_eq_sum_range
        (fun i : ℕ => (y i - thresholdFit b.1 b.2 (x₁ i) (x₂ i) (q i) γ) ^ 2) n).symm
  obtain ⟨b₀, hb₀⟩ := thresholdCoefficients_surjective (Ch03.olsCoef X Y)
  have hm (β : Fin k₁ ⊕ Fin k₂ → ℝ) :
      Ch03.olsSSE X Y (Ch03.olsCoef X Y) ≤ Ch03.olsSSE X Y β :=
    Ch03.isMinOn_olsSSE_olsCoef hG Y (Set.mem_univ β)
  have hm₀ (b : E[k₁] × E[k₂]) : obj b₀ ≤ obj b := by
    rw [hObj, hObj, hb₀]
    exact mul_le_mul_of_nonneg_left (hm _) (by positivity)
  have hLeft : (⨅ b, obj b) = obj b₀ :=
    le_antisymm (ciInf_le ⟨_, Set.forall_mem_range.2 hm₀⟩ _) (le_ciInf hm₀)
  have hRight : thresholdProfileSSE X Y = Ch03.olsSSE X Y (Ch03.olsCoef X Y) :=
    le_antisymm (ciInf_le ⟨_, Set.forall_mem_range.2 hm⟩ _) (le_ciInf hm)
  change (⨅ b, obj b) = (n : ℝ)⁻¹ * thresholdProfileSSE X Y
  rw [hLeft, hObj, hb₀, hRight]

/-- In a two-block threshold sample, multiplying the average profile loss
change by the sample size gives the unnormalized signal, score, and projection
gain decomposition. -/
theorem profiledThresholdLoss_difference {n k₁ k₂ : ℕ}
    (hn : 0 < n) (x₁ : ℕ → E[k₁]) (x₂ : ℕ → E[k₂]) (q y e : ℕ → ℝ)
    (γ₀ γ : ℝ) (a : E[k₁]) (c : E[k₂]) (δ : ℝ)
    (hy : ∀ i, y i = thresholdFit a (δ • c) (x₁ i) (x₂ i) (q i) γ₀ + e i)
    (hG₀ : ((thresholdDesign (n := n) x₁ x₂ q γ₀)ᵀ * thresholdDesign x₁ x₂ q γ₀).PosDef)
    (hG : ((thresholdDesign (n := n) x₁ x₂ q γ)ᵀ * thresholdDesign x₁ x₂ q γ).PosDef) :
    let X₀ := thresholdDesign (n := n) x₁ x₂ q γ₀
    let X := thresholdDesign (n := n) x₁ x₂ q γ
    let E : Fin n → ℝ := fun i => e i
    let r : Fin n → ℝ := fun i =>
      ((if γ₀ ≤ q i then 1 else 0) - (if γ ≤ q i then 1 else 0)) *
        (δ * inner ℝ c (x₂ i))
    (n : ℝ) * (profiledThresholdLoss n x₁ x₂ q y γ - profiledThresholdLoss n x₁ x₂ q y γ₀) =
      r ⬝ᵥ r + 2 * (E ⬝ᵥ r) - thresholdProjectionGain X (E + r) +
        thresholdProjectionGain X₀ E := by
  let X₀ := thresholdDesign (n := n) x₁ x₂ q γ₀
  let X := thresholdDesign (n := n) x₁ x₂ q γ
  let E : Fin n → ℝ := fun i => e i
  let Y : Fin n → ℝ := fun i => y i
  let b₀ := thresholdCoefficients (a, δ • c)
  let r : Fin n → ℝ := fun i =>
    ((if γ₀ ≤ q i then 1 else 0) - (if γ ≤ q i then 1 else 0)) *
      (δ * inner ℝ c (x₂ i))
  have hY : Y = X₀ *ᵥ b₀ + E := by
    funext i
    simpa only [Y, X₀, E, b₀, Pi.add_apply, thresholdDesign_mulVec] using hy i.val
  have hr : r = X₀ *ᵥ b₀ - X *ᵥ b₀ := by
    funext i
    simp only [r, X₀, X, b₀, Pi.sub_apply, thresholdDesign_mulVec, thresholdFit,
      real_inner_smul_left]
    by_cases h₁ : γ₀ ≤ q i <;> by_cases h₂ : γ ≤ q i <;> simp [h₁, h₂]
  change _ = r ⬝ᵥ r + 2 * (E ⬝ᵥ r) - thresholdProjectionGain X (E + r) +
    thresholdProjectionGain X₀ E
  rw [profiledThresholdLoss_eq_sse x₁ x₂ q y γ hG,
    profiledThresholdLoss_eq_sse x₁ x₂ q y γ₀ hG₀]
  change (n : ℝ) * ((n : ℝ)⁻¹ * thresholdProfileSSE X Y -
    (n : ℝ)⁻¹ * thresholdProfileSSE X₀ Y) = _
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  rw [← mul_sub, ← mul_assoc, mul_inv_cancel₀ hn', one_mul, hY, hr]
  exact thresholdProfileSSE_difference hG₀ hG b₀ E

end Hansen_METRICS.Ch23
