import StatLean.HypothesisTesting.ForMathlib.BivariateEdgeworth
import Mathlib.MeasureTheory.Function.L1Space.Integrable

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace Hansen_PSE.Ch09.SmoothEdgeworth

open StatLean.HypothesisTesting

/-- PSE Theorem 9.11.
A centered law with a positive uniform directional variance bound and a
third moment admits Gaussian damping on a fixed neighborhood of the
origin. The window depends only on its moment bounds. -/
theorem edgeworth_charFun_gaussian_window
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {v₀ A B : ℝ} (hv₀ : 0 < v₀) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h3 : MemLp id 3 μ) (hmean : ∀ u : E, (∫ x, ⟪x,u⟫ ∂μ) = 0)
    (hvar : ∀ u : E, ‖u‖ = 1 → v₀ ≤ ∫ x, ⟪x,u⟫^2 ∂μ)
    (hMom₂ : (∫ x, ‖x‖^2 ∂μ) ≤ A) (hMom₃ : (∫ x, ‖x‖^3 ∂μ) ≤ B) :
    let δ := min (Real.sqrt (2/(A+1))) (3*v₀/(2*(B+1)))
    0 < δ ∧ ∀ t : E, ‖t‖ ≤ δ → ‖charFun μ t‖ ≤ Real.exp (-(v₀*‖t‖^2/4)) := by
  intro δ
  have hAp : 0 < A + 1 := by linarith
  have hBp : 0 < B + 1 := by linarith
  refine ⟨lt_min (Real.sqrt_pos.mpr (by positivity)) (by positivity), ?_⟩
  intro t ht
  by_cases ht₀ : t = 0
  · subst t
    simp [charFun_zero]
  let s := ‖t‖
  let u := s⁻¹ • t
  let V := ∫ y, ⟪y,u⟫^2 ∂μ
  let Γ := ∫ y, |⟪y,u⟫|^3 ∂μ
  have hs : 0 < s := norm_pos_iff.mpr ht₀
  have hu : ‖u‖ = 1 := by
    simp only [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
    exact inv_mul_cancel₀ hs.ne'
  have hu' : s • u = t := by
    dsimp [u]
    rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  have hv : v₀ ≤ V := hvar u hu
  have huAbs (x : E) : |⟪x,u⟫| ≤ ‖x‖ := by
    simpa only [hu, mul_one] using abs_real_inner_le_norm x u
  have hint (j : ℕ) (hj : j ≤ 3) : Integrable (fun x : E => ‖x‖^j) μ :=
    (h3.mono_exponent (by exact_mod_cast hj)).integrable_norm_pow'
  have hi1 : Integrable (fun x : E => ⟪x,u⟫) μ :=
    ((hint 1 (by decide)).congr (Filter.Eventually.of_forall fun x => pow_one ‖x‖)).mono'
      (by fun_prop) (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using huAbs x)
  have hbound₂ (x : E) : ⟪x,u⟫^2 ≤ ‖x‖^2 := by
    rw [← sq_abs (⟪x,u⟫ : ℝ)]
    exact pow_le_pow_left₀ (abs_nonneg _) (huAbs x) 2
  have hi2 : Integrable (fun x : E => ⟪x,u⟫^2) μ :=
    (hint 2 (by decide)).mono' (by fun_prop) (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hbound₂ x)
  have hbound₃ (x : E) : |⟪x,u⟫|^3 ≤ ‖x‖^3 := pow_le_pow_left₀ (abs_nonneg _) (huAbs x) 3
  have hi3 : Integrable (fun x : E => |⟪x,u⟫|^3) μ :=
    (hint 3 (by decide)).mono' (by fun_prop) (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact hbound₃ x)
  have hV : V ≤ A := (integral_mono hi2 (hint 2 (by decide)) hbound₂).trans hMom₂
  have hΓ : Γ ≤ B := (integral_mono hi3 (hint 3 (by decide)) hbound₃).trans hMom₃
  have hδA : s ≤ Real.sqrt (2/(A+1)) := ht.trans (min_le_left _ _)
  have hδB : s ≤ 3*v₀/(2*(B+1)) := ht.trans (min_le_right _ _)
  have hs2 : V*s^2 ≤ 2 := calc
    _ ≤ (A+1) * (Real.sqrt (2/(A+1)))^2 := by
      gcongr
      exact hV.trans (by linarith)
    _ = _ := by rw [Real.sq_sqrt (by positivity)]; field_simp
  have hs3 : Γ*|s| ≤ 3*V/2 := calc
    _ ≤ (B+1) * (3*v₀/(2*(B+1))) := by
      rw [abs_of_pos hs]
      gcongr
      exact hΓ.trans (by linarith)
    _ = 3*v₀/2 := by field_simp
    _ ≤ _ := by gcongr
  have hMaj := norm_charFun_smul_le_exp_neg_sq μ hi1 hi2 hi3 (hmean u) (show _ = V from rfl) hs2 hs3
  rw [hu'] at hMaj
  exact hMaj.trans (Real.exp_le_exp.2 (by gcongr))

end Hansen_PSE.Ch09.SmoothEdgeworth
