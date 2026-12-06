import Hansen_PSE.Ch09.Edgeworth.SublevelBoundaryShift

noncomputable section

open Set MeasureTheory
open scoped Interval

namespace Hansen_PSE.Ch09.SmoothEdgeworth

private theorem edgeworth_abs_inside_shift_interval {x d t : ℝ} (ht : t ∈ Ι x (x+d)) :
    |t-x| ≤ |d| := by
  have hu : t ∈ [[x,x+d]] := uIoc_subset_uIcc ht
  by_cases hd : 0 ≤ d
  · rw [uIcc_of_le (by linarith : x ≤ x+d)] at hu
    rw [abs_of_nonneg hd,abs_of_nonneg (sub_nonneg.2 hu.1)]
    linarith [hu.2]
  · have hd' : d ≤ 0 := le_of_not_ge hd
    rw [uIcc_of_ge (by linarith : x+d ≤ x)] at hu
    rw [abs_of_nonpos hd',abs_of_nonpos (sub_nonpos.2 hu.2)]
    linarith [hu.1]

private theorem edgeworth_interval_first_shift_bound {f : ℝ → ℝ} (hi : Integrable f)
    {x d L : ℝ} (hL : 0 ≤ L)
    (h : ∀ t, |t-x| ≤ |d| → |f t-f x| ≤ L*|t-x|) :
    |(∫ t in Iic (x+d), f t) - (∫ t in Iic x, f t) - f x*d| ≤ L*|d|^2 := by
  have hPoint (t : ℝ) (ht : t ∈ Ι x (x+d)) : ‖f t-f x‖ ≤ L*|d| := by
    rw [Real.norm_eq_abs]
    have hx := edgeworth_abs_inside_shift_interval ht
    exact (h t hx).trans (mul_le_mul_of_nonneg_left hx hL)
  have hBound := intervalIntegral.norm_integral_le_of_norm_le_const hPoint
  rw [intervalIntegral.integral_sub hi.intervalIntegrable intervalIntegrable_const,
    intervalIntegral.integral_const] at hBound
  simp only [smul_eq_mul,Real.norm_eq_abs] at hBound
  have hSet := intervalIntegral.integral_Iic_sub_Iic (a := x) (b := x+d)
    hi.integrableOn hi.integrableOn
  rw [show x+d-x=d by ring] at hBound
  rw [hSet]
  convert hBound using 1 <;> ring

private theorem edgeworth_interval_zeroth_shift_bound {f : ℝ → ℝ} (hi : Integrable f)
    {x d M : ℝ} (h : ∀ t, |t-x| ≤ |d| → |f t| ≤ M) :
    |(∫ t in Iic (x+d), f t) - (∫ t in Iic x, f t)| ≤ M*|d| := by
  have hPoint (t : ℝ) (ht : t ∈ Ι x (x+d)) : ‖f t‖ ≤ M := by
    rw [Real.norm_eq_abs]
    exact h t (edgeworth_abs_inside_shift_interval ht)
  have hBound := intervalIntegral.norm_integral_le_of_norm_le_const hPoint
  simp only [Real.norm_eq_abs] at hBound
  have hSet := intervalIntegral.integral_Iic_sub_Iic (a := x) (b := x+d)
    hi.integrableOn hi.integrableOn
  rw [show x+d-x=d by ring] at hBound
  rwa [hSet]

/-- PSE Theorem 9.11. The exact second-order expansion for shifting
the three conditional density terms by the same curved cutoff. This
isolates the scalar calculation before integration in the orthogonal
Gaussian coordinates. -/
theorem edgeworth_weighted_sublevel_shift_two_terms
    {f₀ f₁ f₂ : ℝ → ℝ} (hI₀ : Integrable f₀) (hI₁ : Integrable f₁) (hI₂ : Integrable f₂)
    {x h u v D K L M : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hLocal₀ : ∀ t, |t-x| ≤ |h*u+h^2*v| → |f₀ t-f₀ x-D*(t-x)| ≤ K*(t-x)^2)
    (hLocal₁ : ∀ t, |t-x| ≤ |h*u+h^2*v| → |f₁ t-f₁ x| ≤ L*|t-x|)
    (hLocal₂ : ∀ t, |t-x| ≤ |h*u+h^2*v| → |f₂ t| ≤ M) :
    let F₀ := fun y => ∫ t in Iic y, f₀ t
    let F₁ := fun y => ∫ t in Iic y, f₁ t
    let F₂ := fun y => ∫ t in Iic y, f₂ t
    let d := h*u+h^2*v
    let S := |u|+|h| *|v|
    |F₀ (x+d)+h*F₁ (x+d)+h^2*F₂ (x+d) -
      (F₀ x+h*(F₁ x+f₀ x*u)+h^2*(F₂ x+f₁ x*u+f₀ x*v+D*u^2/2))| ≤
        |h|^3*(K*S^3+L*S^2+M*S+|D|/2*(|v| *(2*|u|+|h| *|v|))+|f₁ x*v|) := by
  intro F₀ F₁ F₂ d S
  let R₀ := F₀ (x+d)-F₀ x-f₀ x*d-D*d^2/2
  let R₁ := F₁ (x+d)-F₁ x-f₁ x*d
  let R₂ := F₂ (x+d)-F₂ x
  have h₀ : |R₀| ≤ K*|d|^3 :=
    edgeworth_sublevel_boundary_shift_taylor hI₀ hK hLocal₀
  have h₁ : |R₁| ≤ L*|d|^2 :=
    edgeworth_interval_first_shift_bound hI₁ hL hLocal₁
  have h₂ : |R₂| ≤ M*|d| :=
    edgeworth_interval_zeroth_shift_bound hI₂ hLocal₂
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hd : |d| ≤ |h| *S := by
    dsimp [d,S]
    calc
      _ ≤ |h*u|+|h^2*v| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_mul (h^2) v, abs_pow]; ring
  let V := (D/2)*(d^2-h^2*u^2)
  have hV : |V| ≤ |h|^3 * (|D|/2*(|v| *(2*|u|+|h| *|v|))) := by
    have hEq : d^2-h^2*u^2 = h^3*v*(2*u+h*v) := by dsimp [d]; ring
    dsimp [V]
    rw [hEq,abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_mul,abs_mul (h^3) v,abs_pow]
    have hV' : |2*u+h*v| ≤ 2*|u|+|h| *|v| := by
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_mul,abs_mul h v,show |(2 : ℝ)| = 2 by norm_num]
    calc
      _ ≤ |D|/2*(|h|^3*|v| *(2*|u|+|h| *|v|)) := by gcongr
      _ = _ := by ring
  have hSplit :
      F₀ (x+d)+h*F₁ (x+d)+h^2*F₂ (x+d) -
        (F₀ x+h*(F₁ x+f₀ x*u)+h^2*(F₂ x+f₁ x*u+f₀ x*v+D*u^2/2)) =
      R₀+h*R₁+h^2*R₂+V+h^3*(f₁ x*v) := by
    dsimp [R₀,R₁,R₂,V,d]
    ring
  rw [hSplit]
  calc
    _ ≤ |R₀+h*R₁+h^2*R₂+V|+|h^3*(f₁ x*v)| := abs_add_le _ _
    _ ≤ |R₀+h*R₁+h^2*R₂|+|V|+|h^3*(f₁ x*v)| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ |R₀+h*R₁|+|h^2*R₂|+|V|+|h^3*(f₁ x*v)| :=
      add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
    _ ≤ |R₀|+|h*R₁|+|h^2*R₂|+|V|+|h^3*(f₁ x*v)| :=
      add_le_add (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl) le_rfl
    _ ≤ K*(|h| *S)^3+|h| *(L*(|h| *S)^2)+|h|^2*(M*(|h| *S))+
        |h|^3*(|D|/2*(|v| *(2*|u|+|h| *|v|)))+|h|^3*|f₁ x*v| := by
      simp only [abs_mul,abs_pow]
      gcongr
      · exact h₀.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg _) hd 3) hK)
      · exact h₁.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg _) hd 2) hL)
      · exact h₂.trans (mul_le_mul_of_nonneg_left hd hM)
    _ = _ := by ring

end Hansen_PSE.Ch09.SmoothEdgeworth
