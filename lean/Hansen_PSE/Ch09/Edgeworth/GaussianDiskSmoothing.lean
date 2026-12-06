import Hansen_PSE.Ch09.Edgeworth.ComplexGaussianFactor

noncomputable section

open Complex
open scoped InnerProductSpace

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. The analytic extension, within one complex directional disk, of the
characteristic function of isotropic Gaussian smoothing. -/
def edgeworthGaussianDiskSmoothing {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (σ : ℝ) (t v : E) (z : ℂ) : ℂ :=
  exp (((σ^2 : ℝ) : ℂ) *
    (-(‖t‖^2/2 : ℝ) - z*(⟪t,v⟫_ℝ : ℂ) - z^2*((‖v‖^2/2 : ℝ) : ℂ)))

/-- PSE Theorem 9.11. Gaussian smoothing damps the far field on a
complex directional disk, and its discrepancy from one is quadratic
in the bandwidth with a uniform polynomial frequency factor. -/
theorem edgeworth_gaussian_smoothing_complex_disk_bounds
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {σ : ℝ} (hσ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (t v : E) (hv : ‖v‖ ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖edgeworthGaussianDiskSmoothing σ t v z‖ ≤
        Real.exp (3/2) * Real.exp (-(σ^2*‖t‖^2/4)) ∧
      ‖edgeworthGaussianDiskSmoothing σ t v z-1‖ ≤
        (2+Real.exp (3/2))*σ^2*(1+‖t‖)^2 := by
  let Q : ℂ := -(‖t‖^2/2 : ℝ) - z * (⟪t,v⟫_ℝ : ℂ) - z^2 * ((‖v‖^2/2 : ℝ) : ℂ)
  let W : ℂ := ((σ^2 : ℝ) : ℂ) * Q
  change ‖exp W‖ ≤ _ ∧ ‖exp W-1‖ ≤ _
  have hv' : ‖σ • v‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg hσ]
    exact (mul_le_of_le_one_left (norm_nonneg _) hσ₁).trans hv
  have hEq : -(‖σ • t‖^2/2 : ℝ) - z * (⟪σ • t,σ • v⟫_ℝ : ℂ) -
      z^2 * ((‖σ • v‖^2/2 : ℝ) : ℂ) = W := by
    dsimp [W,Q]
    rw [real_inner_smul_left,real_inner_smul_right]
    simp only [norm_smul, Real.norm_of_nonneg hσ]
    push_cast
    ring
  have hDamp := edgeworth_gaussian_complex_directional_decay (σ • t) (σ • v) hv' hz
  dsimp only at hDamp
  rw [hEq, norm_smul, Real.norm_of_nonneg hσ, mul_pow] at hDamp
  rw [show -(σ^2*‖t‖^2)/4 = -(σ^2*‖t‖^2/4) by ring] at hDamp
  refine ⟨hDamp,?_⟩
  have hCross : ‖z * (⟪t,v⟫_ℝ : ℂ)‖ ≤ ‖t‖ := by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact ((mul_le_of_le_one_left (abs_nonneg _) hz).trans (abs_real_inner_le_norm t v)).trans
      (mul_le_of_le_one_right (norm_nonneg t) hv)
  have hLast : ‖z^2 * ((‖v‖^2/2 : ℝ) : ℂ)‖ ≤ 1/2 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) hz)).trans
      (div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hv) (by norm_num))
  have hQ : ‖Q‖ ≤ (1+‖t‖)^2/2 := by
    dsimp [Q]
    have hb : ‖(-(‖t‖^2/2 : ℝ) : ℂ)‖ = ‖t‖^2/2 := by
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ ‖(-(‖t‖^2/2 : ℝ) : ℂ) - z * (⟪t,v⟫_ℝ : ℂ)‖ +
          ‖z^2*((‖v‖^2/2 : ℝ) : ℂ)‖ := norm_sub_le _ _
      _ ≤ (‖t‖^2/2+‖t‖)+1/2 := by
        refine add_le_add ((norm_sub_le _ _).trans ?_) hLast
        rw [hb]
        exact add_le_add le_rfl hCross
      _ = _ := by ring
  have hW : ‖W‖ ≤ σ^2*(1+‖t‖)^2/2 := by
    dsimp [W]
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hQ (by positivity)
  let K := 2+Real.exp (3/2)
  have hK : 0 ≤ K := by positivity
  have hDiff : ‖exp W - 1‖ ≤ K*‖W‖ := by
    by_cases hsmall : ‖W‖ ≤ 1
    · refine (Complex.norm_exp_sub_one_le hsmall).trans ?_
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.exp_nonneg _))
        (norm_nonneg _)
    · have hN : 1 ≤ ‖W‖ := le_of_lt (lt_of_not_ge hsmall)
      have hAll : ‖exp W‖ ≤ Real.exp (3/2) := hDamp.trans
        (mul_le_of_le_one_right (Real.exp_nonneg _) (Real.exp_le_one_iff.2 (neg_nonpos.mpr (by positivity))))
      calc
        _ ≤ ‖exp W‖+‖(1 : ℂ)‖ := norm_sub_le _ _
        _ ≤ Real.exp (3/2)+1 := by rw [norm_one]; exact add_le_add hAll le_rfl
        _ ≤ K*1 := by dsimp [K]; linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left hN hK
  calc
    _ ≤ K*‖W‖ := hDiff
    _ ≤ K*(σ^2*(1+‖t‖)^2/2) := mul_le_mul_of_nonneg_left hW hK
    _ = (K*σ^2*(1+‖t‖)^2)/2 := by ring
    _ ≤ _ := div_le_self (by positivity) (by norm_num)

end Hansen_PSE.Ch09.SmoothEdgeworth
