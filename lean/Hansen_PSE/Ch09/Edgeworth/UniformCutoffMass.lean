import Hansen_PSE.Ch09.Edgeworth.WeightedBoundaryTaylor

noncomputable section

open Set MeasureTheory

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. A single local polynomial envelope controls the full second-order
signed conditional mass expansion at a curved cutoff. -/
theorem edgeworth_weighted_cutoff_uniform_numeric_bound
    {f₀ f₁ f₂ : ℝ → ℝ} (hI₀ : Integrable f₀) (hI₁ : Integrable f₁) (hI₂ : Integrable f₂)
    {x h u v D M : ℝ} (hh : 0 ≤ h) (hh₁ : h ≤ 1) (hM : 1 ≤ M)
    (hu : |u| ≤ M) (hv : |v| ≤ 2*M^2) (hD : |D| ≤ M) (hf : |f₁ x| ≤ M)
    (hLocal₀ : ∀ t, |t-x| ≤ 3*h*M^2 → |f₀ t-f₀ x-D*(t-x)| ≤ M*(t-x)^2)
    (hLocal₁ : ∀ t, |t-x| ≤ 3*h*M^2 → |f₁ t-f₁ x| ≤ M*|t-x|)
    (hLocal₂ : ∀ t, |t-x| ≤ 3*h*M^2 → |f₂ t| ≤ M) :
    let F₀ := fun y => ∫ t in Iic y, f₀ t
    let F₁ := fun y => ∫ t in Iic y, f₁ t
    let F₂ := fun y => ∫ t in Iic y, f₂ t
    let d := h*u+h^2*v
    |F₀ (x+d)+h*F₁ (x+d)+h^2*F₂ (x+d) -
      (F₀ x+h*(F₁ x+f₀ x*u)+h^2*(F₂ x+f₁ x*u+f₀ x*v+D*u^2/2))| ≤
      45*h^3*M^7 := by
  intro F₀ F₁ F₂ d
  have hM₀ : 0 ≤ M := by linarith
  have hM₂ : M ≤ M^2 := by
    nlinarith [mul_nonneg hM₀ (show 0 ≤ M-1 by linarith)]
  let S := |u|+h*|v|
  have hS₀ : 0 ≤ S := by dsimp [S]; positivity
  have hS : S ≤ 3*M^2 := by
    have hV := mul_le_of_le_one_left (abs_nonneg v) hh₁
    dsimp [S]
    linarith
  have hd : |d| ≤ 3*h*M^2 := by
    dsimp only [d]
    calc
      _ ≤ |h*u|+|h^2*v| := abs_add_le _ _
      _ = h*S := by rw [abs_mul,abs_mul (h^2),abs_pow,abs_of_nonneg hh]; dsimp [S]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hS hh).trans_eq (by ring)
  have hEstimate := edgeworth_weighted_sublevel_shift_two_terms hI₀ hI₁ hI₂ hM₀ hM₀ hM₀
    (fun t ht => hLocal₀ t (ht.trans hd)) (fun t ht => hLocal₁ t (ht.trans hd))
    (fun t ht => hLocal₂ t (ht.trans hd))
  rw [abs_of_nonneg hh] at hEstimate
  change _ ≤ h^3*(M*S^3+M*S^2+M*S+|D|/2*(|v| *(2*|u|+h*|v|))+|f₁ x*v|) at hEstimate
  have hSmall : 2*|u|+h*|v| ≤ 4*M^2 := by
    have hV := mul_le_of_le_one_left (abs_nonneg v) hh₁
    linarith
  have hProd : |v| *(2*|u|+h*|v|) ≤ (2*M^2)*(4*M^2) :=
    mul_le_mul hv hSmall (by positivity) (by positivity)
  have hCross : |D|/2*(|v| *(2*|u|+h*|v|)) ≤ 4*M^5 := by
    exact (mul_le_mul (div_le_div_of_nonneg_right hD (by norm_num)) hProd
      (by positivity) (by positivity)).trans_eq (by ring)
  have hFinal : |f₁ x*v| ≤ 2*M^3 := by
    rw [abs_mul]
    exact (mul_le_mul hf hv (abs_nonneg _) hM₀).trans_eq (by ring)
  have hS₃ : M*S^3 ≤ 27*M^7 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hS₀ hS 3) hM₀).trans_eq (by ring)
  have hS₂ : M*S^2 ≤ 9*M^5 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hS₀ hS 2) hM₀).trans_eq (by ring)
  have hS₁ : M*S ≤ 3*M^3 := (mul_le_mul_of_nonneg_left hS hM₀).trans_eq (by ring)
  have hPow₃ : M^3 ≤ M^7 := pow_le_pow_right₀ hM (by decide)
  have hPow₅ : M^5 ≤ M^7 := pow_le_pow_right₀ hM (by decide)
  have hSum : M*S^3+M*S^2+M*S+|D|/2*(|v| *(2*|u|+h*|v|))+|f₁ x*v| ≤ 45*M^7 := by
    linarith
  exact hEstimate.trans ((mul_le_mul_of_nonneg_left hSum (by positivity)).trans_eq (by ring))

end Hansen_PSE.Ch09.SmoothEdgeworth
