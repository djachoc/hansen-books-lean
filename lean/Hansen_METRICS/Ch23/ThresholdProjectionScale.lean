import Hansen_METRICS.Ch23.ThresholdProfileAlgebra
import Mathlib.Topology.Instances.Matrix

/-!
Normalized least-squares correction in a threshold profile.
-/

noncomputable section

open Matrix
open scoped BigOperators Matrix

namespace Hansen_METRICS.Ch23

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). Quadratic profiling correction as a function of the Gram matrix and
score. -/
def thresholdGramScoreGain (G : Matrix κ κ ℝ) (u : κ → ℝ) : ℝ :=
  u ⬝ᵥ (G⁻¹ *ᵥ u)

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). Normalizing the Gram by sample size and the score by its square root
preserves the projection correction exactly. -/
theorem thresholdProjectionGain_scaled {X : Matrix ι κ ℝ} (hX : (Xᵀ * X).PosDef)
    (v : ι → ℝ) {r : ℝ} (hr : 0 < r) :
    thresholdProjectionGain X v =
      thresholdGramScoreGain (r⁻¹ • (Xᵀ * X)) ((Real.sqrt r)⁻¹ • (Xᵀ *ᵥ v)) := by
  have hU := (Matrix.isUnit_iff_isUnit_det _).mp hX.isUnit
  let : Invertible r⁻¹ := invertibleOfNonzero (inv_ne_zero hr.ne')
  have heq : (r⁻¹ • (Xᵀ * X))⁻¹ = r • (Xᵀ * X)⁻¹ := by
    rw [Matrix.inv_smul (Xᵀ * X) _ hU, invOf_eq_inv, inv_inv]
  rw [thresholdGramScoreGain, heq, Matrix.smul_mulVec, Matrix.mulVec_smul, dotProduct_smul,
    dotProduct_smul, smul_dotProduct]
  simp only [smul_eq_mul, thresholdProjectionGain]
  have hs : (Real.sqrt r)⁻¹ * (Real.sqrt r)⁻¹ * r = 1 := by
    rw [← pow_two, inv_pow, Real.sq_sqrt hr.le, inv_mul_cancel₀ hr.ne']
  linear_combination -hs * ((Xᵀ *ᵥ v) ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ v)))

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). The normalized correction is jointly continuous at any nonsingular
population Gram and every score value. -/
theorem continuousAt_thresholdGramScoreGain {G : Matrix κ κ ℝ} (hG : IsUnit G.det)
    (u : κ → ℝ) :
    ContinuousAt (fun p : Matrix κ κ ℝ × (κ → ℝ) => thresholdGramScoreGain p.1 p.2) (G, u) := by
  have hM : ContinuousAt Inv.inv G := by
    apply continuousAt_matrix_inv
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ hG.ne_zero
  have hinv : ContinuousAt (fun p : Matrix κ κ ℝ × (κ → ℝ) => p.1⁻¹) (G, u) :=
    hM.comp continuousAt_fst
  have hQ : Continuous (fun p : Matrix κ κ ℝ × (κ → ℝ) => p.2 ⬝ᵥ (p.1 *ᵥ p.2)) :=
    continuous_snd.dotProduct (continuous_fst.matrix_mulVec continuous_snd)
  exact hQ.continuousAt.comp (hinv.prodMk continuousAt_snd)

end Hansen_METRICS.Ch23
