import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

noncomputable section

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11.
The second-order cutoff for the map (z mapsto z + t A(z) + t^2 B(z))
leaves a cubic residual. The bound is uniform wherever the two Taylor
moduli are uniform. -/
theorem edgeworth_curved_threshold_cubic_residual
    {A B : ℝ → ℝ} {t x D K L : ℝ}
    (hK : 0 ≤ K) (hL : 0 ≤ L)
    (c : ℝ) (hc : c = D * A x - B x)
    (z : ℝ) (hz : z = x - t * A x + t^2 * c)
    (hA : |A z - A x - D*(z-x)| ≤ K*(z-x)^2)
    (hB : |B z - B x| ≤ L*|z-x|) :
    |z + t*A z + t^2*B z - x| ≤
      |t|^3 * (|D*c| + K*(|A x| + |t| * |c|)^2 + L*(|A x| + |t| * |c|)) := by
  let S := |A x| + |t| * |c|
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hzbound : |z - x| ≤ |t| * S := by
    rw [show z - x = -(t * A x) + t^2 * c by rw [hz]; ring]
    calc
      _ ≤ |-(t * A x)| + |t^2 * c| := abs_add_le _ _
      _ = _ := by simp only [abs_neg, abs_mul, abs_pow, S]; ring
  have hzsq : (z-x)^2 ≤ (|t| * S)^2 := by
    rw [← sq_abs (z-x)]
    exact pow_le_pow_left₀ (abs_nonneg _) hzbound 2
  have hsplit : z + t*A z + t^2*B z - x =
      t^3*(D*c) + t*(A z - A x - D*(z-x)) + t^2*(B z - B x) := by
    nth_rewrite 1 [show z = x - t * A x + t^2*c from hz]
    have hk : z-x = -t*A x + t^2*c := by rw [hz]; ring
    rw [hk]
    have he : c - D*A x + B x = 0 := by rw [hc]; ring
    linear_combination t^2 * he
  rw [hsplit]
  calc
    _ ≤ |t^3*(D*c)| + |t*(A z - A x - D*(z-x))| + |t^2*(B z - B x)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ |t|^3*|D*c| + |t| * (K*(|t| * S)^2) + |t|^2*(L*(|t| * S)) := by
      simp only [abs_mul, abs_pow]
      gcongr
      · exact hA.trans (mul_le_mul_of_nonneg_left hzsq hK)
      · exact hB.trans (mul_le_mul_of_nonneg_left hzbound hL)
    _ = _ := by dsimp [S]; ring

/-- PSE Theorem 9.11.
On a branch with slope bounded below by a positive constant, the residual
of an approximate cutoff controls the error in the cutoff location. -/
theorem edgeworth_threshold_distance_of_residual
    {F : ℝ → ℝ} {a b α x r z ε : ℝ}
    (hα : 0 < α)
    (hr : r ∈ Set.Icc a b) (hz : z ∈ Set.Icc a b)
    (hF : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b, u ≤ v → α*(v-u) ≤ F v - F u)
    (hroot : F r = x) (hε : |F z - x| ≤ ε) :
    |r-z| ≤ ε / α := by
  apply (le_div_iff₀ hα).2
  rcases le_total r z with h | h
  · have hS := hF r hr z hz h
    rw [hroot] at hS
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith [le_abs_self (F z - x)]
  · have hS := hF z hz r hr h
    rw [hroot] at hS
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith [neg_le_abs (F z - x)]

end Hansen_PSE.Ch09.SmoothEdgeworth
