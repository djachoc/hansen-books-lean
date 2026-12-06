import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section

open Set MeasureTheory Complex
open scoped InnerProductSpace

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. The complex extension of a real projection characteristic phase. -/
def edgeworthComplexPhase {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (t v : E) (z : ℂ) (x : E) : ℂ :=
  ((⟪t,x⟫_ℝ : ℂ) + z * (⟪v,x⟫_ℝ : ℂ)) * I

/-- PSE Theorem 9.11. The fourth-moment truncated characteristic function on a directional disk. -/
def edgeworthClippedDiskCharacteristic {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : Measure Ω) (X : Ω → E) (n : ℕ) (t v : E) (z : ℂ) : ℂ :=
  ∫ x, exp ({x | ‖X x‖ ≤ Real.sqrt (n : ℝ)}.indicator
    (fun y => (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ) * edgeworthComplexPhase t v z (X y)) x) ∂μ

end Hansen_PSE.Ch09.SmoothEdgeworth
