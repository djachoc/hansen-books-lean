import Hansen_METRICS.Ch03.LeastSquaresAlgebra
import Mathlib.Basic.Real.Sign
import Mathlib.Tactic

noncomputable section

open Matrix Set

namespace Hansen_METRICS.Ch29

/-- ECON Result (29.8 dual constrained Lasso minimization). The finite-sample
criterion in Hansen's penalty normalization. -/
def lassoCriterion {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (Y : ι → ℝ) (lam : ℝ) (b : κ → ℝ) : ℝ :=
  Ch03.olsSSE X Y b + lam * ∑ i, |b i|

/-- ECON Result (29.8 dual constrained Lasso minimization). A Lasso minimizer
minimizes unpenalized least squares on the ball with its own ℓ¹ radius. -/
theorem result_29_8_dual_constrained_lasso_minimization {ι κ : Type*}
    [Fintype ι] [Fintype κ] (X : Matrix ι κ ℝ) (Y : ι → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    {b : κ → ℝ} (hb : IsMinOn (lassoCriterion X Y lam) univ b) :
    IsMinOn (Ch03.olsSSE X Y) {v : κ → ℝ | (∑ i, |v i|) ≤ ∑ i, |b i|} b := by
  intro v hv
  have h := hb (mem_univ v)
  change lassoCriterion X Y lam b ≤ lassoCriterion X Y lam v at h
  change (∑ i, |v i|) ≤ ∑ i, |b i| at hv
  change Ch03.olsSSE X Y b ≤ Ch03.olsSSE X Y v
  unfold lassoCriterion at h
  linarith [mul_le_mul_of_nonneg_left hv hlam]

/-- ECON Result (29.8 Lasso under orthogonal regressors). Scalar soft threshold
for a nonnegative threshold. -/
def orthogonalSoftThreshold (a t : ℝ) : ℝ :=
  Real.sign a * max (|a| - t) 0

private theorem square_le_thresholdGap {lam : ℝ} (hlam : 0 ≤ lam) (a x : ℝ) :
    let b := orthogonalSoftThreshold a (lam / 2)
    (x - b) ^ 2 ≤ (x - a) ^ 2 + lam * |x| - ((b - a) ^ 2 + lam * |b|) := by
  let b := orthogonalSoftThreshold a (lam / 2)
  change (x - b) ^ 2 ≤ (x - a) ^ 2 + lam * |x| - ((b - a) ^ 2 + lam * |b|)
  by_cases hp : lam / 2 < a
  · have ha : 0 < a := by linarith
    have hb : b = a - lam / 2 := by
      simp [b, orthogonalSoftThreshold, abs_of_pos ha, Real.sign_of_pos ha,
        max_eq_left (sub_nonneg.mpr hp.le)]
    have hxb := mul_le_mul_of_nonneg_left (le_abs_self x) hlam
    rw [hb, abs_of_nonneg (sub_nonneg.mpr hp.le)]
    nlinarith
  · by_cases hn : a < -(lam / 2)
    · have ha : a < 0 := by linarith
      have hb : b = a + lam / 2 := by
        simp [b, orthogonalSoftThreshold, abs_of_neg ha, Real.sign_of_neg ha,
          max_eq_left (show 0 ≤ -a - lam / 2 by linarith)]
        ring
      have hxb := mul_le_mul_of_nonneg_left (neg_le_abs x) hlam
      rw [hb, abs_of_nonpos (by linarith : a + lam / 2 ≤ 0)]
      nlinarith
    · have habs : |a| ≤ lam / 2 := abs_le.mpr ⟨le_of_not_gt hn, le_of_not_gt hp⟩
      have hb : b = 0 := by
        simp [b, orthogonalSoftThreshold, max_eq_right (sub_nonpos.mpr habs)]
      rw [hb]
      have hax : a * x ≤ |a| * |x| := by rw [← abs_mul]; exact le_abs_self _
      have hax' := mul_le_mul_of_nonneg_right habs (abs_nonneg x)
      simp only [sub_zero, zero_sub, abs_zero, mul_zero, add_zero]
      nlinarith

/-- ECON Result (29.8 Lasso under orthogonal regressors). With an orthonormal
design the Lasso is uniquely the coordinatewise soft-thresholded OLS coefficient. -/
theorem result_29_8_lasso_orthogonal_regressors {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ] (X : Matrix ι κ ℝ) (Y : ι → ℝ)
    (hX : Xᵀ * X = 1) {lam : ℝ} (hlam : 0 ≤ lam) :
    let a := Xᵀ *ᵥ Y
    let b := fun i => orthogonalSoftThreshold (a i) (lam / 2)
    IsMinOn (lassoCriterion X Y lam) univ b ∧
      ∀ v : κ → ℝ, IsMinOn (lassoCriterion X Y lam) univ v → v = b := by
  let a := Xᵀ *ᵥ Y
  let b := fun i => orthogonalSoftThreshold (a i) (lam / 2)
  have hPD : (Xᵀ * X).PosDef := by rw [hX]; exact Matrix.PosDef.one
  have hOLS : Ch03.olsCoef X Y = a := by simp [a, Ch03.olsCoef, hX]
  have hForm (v : κ → ℝ) : lassoCriterion X Y lam v =
      Ch03.olsSSE X Y a + ∑ i, ((v i - a i) ^ 2 + lam * |v i|) := by
    rw [lassoCriterion, Ch03.olsSSE_eq_olsSSE_olsCoef_add hPD, hOLS, hX, one_mulVec]
    simp only [dotProduct, Pi.sub_apply, Finset.sum_add_distrib, ← Finset.mul_sum, sq]
    ring
  have hGap (v : κ → ℝ) : (∑ i, (v i - b i) ^ 2) ≤
      lassoCriterion X Y lam v - lassoCriterion X Y lam b := by
    rw [hForm v, hForm b, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ => square_le_thresholdGap hlam (a i) (v i)
  refine ⟨?_, ?_⟩
  · intro v _
    change lassoCriterion X Y lam b ≤ lassoCriterion X Y lam v
    have hnn : 0 ≤ ∑ i, (v i - b i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith [hGap v]
  · intro v hv
    have hle := hv (mem_univ b)
    change lassoCriterion X Y lam v ≤ lassoCriterion X Y lam b at hle
    funext i
    have hi : (v i - b i) ^ 2 ≤ ∑ j, (v j - b j) ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (v j - b j)) (Finset.mem_univ i)
    have h0 := hGap v
    nlinarith [sq_nonneg (v i - b i)]

end Hansen_METRICS.Ch29
