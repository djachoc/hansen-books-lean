import Hansen_PSE.Ch09.Edgeworth.UniformRemainderAlgebra
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section

open Complex

namespace Hansen_PSE.Ch09.SmoothEdgeworth

set_option maxHeartbeats 1000000 in
/-- PSE Theorem 9.11. Polynomial moment bounds turn the explicit logarithm
and exponential error into a Gaussian-weighted error separated by scale. -/
theorem edgeworth_complex_power_gaussian_envelope
    (n : ℕ) (a b c r : ℂ) {D x e : ℝ}
    (hD : 1 ≤ D) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (_he₀ : 0 ≤ e) (he₁ : e ≤ 1)
    (ha : ‖a‖ ≤ D*x^2) (hb : ‖b‖ ≤ D*x^3) (hc : ‖c‖ ≤ D*x^4)
    (hr : ‖r‖ ≤ e*x^4) (hsmall : 4*D*x^2 ≤ 1/2)
    (hwindow : 105*D^3*(n : ℝ)*x^3 ≤ 1) :
    ‖(1+(a+b+c+r))^n - exp ((n : ℂ)*a) *
        (1+(n : ℂ)*b+(n : ℂ)*(c-a^2/2)+((n : ℂ)*b)^2/2)‖ ≤
      Real.exp (((n : ℂ)*a).re) *
        (e*(n : ℝ)*x^4 + 100*D^3*(n : ℝ)*x^5 +
          5500*D^6*(n : ℝ)^2*x^7 + 1200000*D^9*(n : ℝ)^3*x^9) := by
  let N : ℝ := n
  let B := ‖(n : ℂ)*b‖
  let C := ‖(n : ℂ)*(c-a^2/2)‖
  let Z := ‖a+b+c+r‖
  let E := N * (‖r‖ + (‖b‖+‖c‖+‖r‖)*(Z+‖a‖)/2 + Z^3)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hx32 : x^3 ≤ x^2 := pow_le_pow_of_le_one hx₀ hx₁ (by omega)
  have hx43 : x^4 ≤ x^3 := pow_le_pow_of_le_one hx₀ hx₁ (by omega)
  have hx65 : x^6 ≤ x^5 := pow_le_pow_of_le_one hx₀ hx₁ (by omega)
  have hx54 : x^5 ≤ x^4 := pow_le_pow_of_le_one hx₀ hx₁ (by omega)
  have heD : e ≤ D := he₁.trans hD
  have hDsq : D ≤ D^2 := by nlinarith
  have hDcube : D^2 ≤ D^3 := by
    nlinarith [mul_le_mul_of_nonneg_right hD (sq_nonneg D)]
  have hRest : ‖b‖+‖c‖+‖r‖ ≤ 3*D*x^3 := by
    have hb' := hc.trans (mul_le_mul_of_nonneg_left hx43 hD₀)
    have hr' := hr.trans (mul_le_mul heD hx43 (by positivity) hD₀)
    linarith
  have hZ : Z ≤ 4*D*x^2 := by
    have h : ‖a+b+c+r‖ ≤ ‖a‖+‖b‖+‖c‖+‖r‖ := calc
      _ ≤ ‖a+b+c‖+‖r‖ := norm_add_le _ _
      _ ≤ ‖a+b‖+‖c‖+‖r‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ _ := add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
    have hz' := mul_le_mul_of_nonneg_left hx32 (show 0 ≤ 3*D by positivity)
    dsimp [Z]
    linarith
  have hB : B ≤ D*N*x^3 := by
    dsimp [B]
    rw [norm_mul, Complex.norm_natCast]
    convert mul_le_mul_of_nonneg_left hb hN using 1
    ring
  have hC : C ≤ 2*D^2*N*x^4 := by
    dsimp [C]
    rw [norm_mul, Complex.norm_natCast]
    have h : ‖c-a^2/2‖ ≤ 2*D^2*x^4 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_div, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num]
      have hpow := pow_le_pow_left₀ (norm_nonneg a) ha 2
      have h' := mul_le_mul_of_nonneg_right hDsq (show 0 ≤ x^4 by positivity)
      nlinarith
    convert mul_le_mul_of_nonneg_left h hN using 1
    ring
  have hE : E ≤ N*(e*x^4+100*D^3*x^5) := by
    dsimp [E]
    apply mul_le_mul_of_nonneg_left _ hN
    have hZpos : 0 ≤ Z := norm_nonneg _
    have hMid : (‖b‖+‖c‖+‖r‖)*(Z+‖a‖)/2 ≤ (3*D*x^3)*(5*D*x^2)/2 := by
      exact div_le_div_of_nonneg_right (mul_le_mul hRest (by linarith) (by positivity)
        (by positivity)) (by norm_num)
    have hCube : Z^3 ≤ (4*D*x^2)^3 := pow_le_pow_left₀ hZpos hZ 3
    have hTail := mul_le_mul_of_nonneg_left hx65 (show 0 ≤ 64*D^3 by positivity)
    have hDtail := mul_le_mul_of_nonneg_right hDcube (show 0 ≤ x^5 by positivity)
    nlinarith
  have hE₀ : 0 ≤ E := by dsimp [E,Z]; positivity
  have hE₄ : E ≤ 101*D^3*N*x^4 := by
    have hEpart : e*x^4 ≤ D^3*x^4 := mul_le_mul_of_nonneg_right
      (heD.trans (hDsq.trans hDcube)) (by positivity)
    have hOther := mul_le_mul_of_nonneg_left hx54 (show 0 ≤ 100*D^3 by positivity)
    calc
      E ≤ N*(e*x^4+100*D^3*x^5) := hE
      _ ≤ N*(D^3*x^4+100*D^3*x^4) :=
        mul_le_mul_of_nonneg_left (add_le_add hEpart hOther) hN
      _ = _ := by ring
  have hDpow : D ≤ D^3 := hDsq.trans hDcube
  have hCE : C+E ≤ 103*D^3*N*x^4 := by
    have h := mul_le_mul_of_nonneg_right hDcube (show 0 ≤ 2*N*x^4 by positivity)
    nlinarith
  have h2BCE : 2*B+C+E ≤ 105*D^3*N*x^3 := by
    have h := mul_le_mul_of_nonneg_right hDpow (show 0 ≤ 2*N*x^3 by positivity)
    have h' := mul_le_mul_of_nonneg_left hx43 (show 0 ≤ 103*D^3*N by positivity)
    nlinarith
  have hBCE : B+C+E ≤ 105*D^3*N*x^3 := by
    exact (show B+C+E ≤ 2*B+C+E by nlinarith [show 0 ≤ B from norm_nonneg _]).trans h2BCE
  refine (edgeworth_characteristic_power_uniform_complex_residual n a b c r
    (hZ.trans hsmall) (hBCE.trans hwindow)).trans ?_
  change Real.exp (((n : ℂ)*a).re) *
    (E+(C+E)*(2*B+C+E)/2+(B+C+E)^3) ≤ _
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  have hCross := div_le_div_of_nonneg_right
    (mul_le_mul hCE h2BCE (by positivity) (by positivity)) (show (0 : ℝ) ≤ 2 by norm_num)
  have hCube := pow_le_pow_left₀ (show 0 ≤ B+C+E from add_nonneg
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) hE₀) hBCE 3
  nlinarith [show 0 ≤ D^6*N^2*x^7 by positivity, show 0 ≤ D^9*N^3*x^9 by positivity]


/-- PSE Theorem 9.11. With frequency scale x = L / √n, all terms in
the power-envelope error are controlled by the same polynomial weight.
The only potentially slower coefficient is the vanishing fourth-moment
remainder from the clipped characteristic expansion. -/
theorem edgeworth_complex_power_normalized_envelope
    {N D L e : ℝ} (hN : 0 < N) (hD : 0 ≤ D) (hL : 1 ≤ L) (he : 0 ≤ e) :
    let x := L / Real.sqrt N
    e*N*x^4 + 100*D^3*N*x^5 + 5500*D^6*N^2*x^7 + 1200000*D^9*N^3*x^9 ≤
      (e+(100*D^3+5500*D^6+1200000*D^9)/(Real.sqrt N))*L^9/N := by
  intro x
  let S := Real.sqrt N
  have hS : 0 < S := Real.sqrt_pos.2 hN
  have hSsq : S^2 = N := Real.sq_sqrt hN.le
  have h4 : S^4 = N^2 := by rw [show (4 : ℕ) = 2*2 by norm_num, pow_mul, hSsq]
  have h5 : S^5 = N^2*S := by rw [show (5 : ℕ) = 4+1 by norm_num, pow_succ, h4]
  have h7 : S^7 = N^3*S := by
    rw [show (7 : ℕ) = 2*3+1 by norm_num, pow_succ, pow_mul, hSsq]
  have h9 : S^9 = N^4*S := by
    rw [show (9 : ℕ) = 2*4+1 by norm_num, pow_succ, pow_mul, hSsq]
  have h₄ : N*x^4 = L^4/N := by
    change N*(L/S)^4 = _
    rw [div_pow, h4]
    field_simp [hN.ne']
  have h₅ : N*x^5 = L^5/(N*S) := by
    change N*(L/S)^5 = _
    rw [div_pow, h5]
    field_simp
  have h₇ : N^2*x^7 = L^7/(N*S) := by
    change N^2*(L/S)^7 = _
    rw [div_pow, h7]
    field_simp
  have h₉ : N^3*x^9 = L^9/(N*S) := by
    change N^3*(L/S)^9 = _
    rw [div_pow, h9]
    field_simp
  have hX : e*N*x^4 + 100*D^3*N*x^5 + 5500*D^6*N^2*x^7 + 1200000*D^9*N^3*x^9 =
      e*(N*x^4) + (100*D^3)*(N*x^5) + (5500*D^6)*(N^2*x^7) + (1200000*D^9)*(N^3*x^9) := by
    ring
  rw [hX,h₄,h₅,h₇,h₉]
  calc
    _ ≤ e*(L^9/N)+(100*D^3)*(L^9/(N*S))+
        (5500*D^6)*(L^9/(N*S))+(1200000*D^9)*(L^9/(N*S)) := by
      have hL₄ : L^4 ≤ L^9 := pow_le_pow_right₀ hL (by norm_num)
      have hL₅ : L^5 ≤ L^9 := pow_le_pow_right₀ hL (by norm_num)
      have hL₇ : L^7 ≤ L^9 := pow_le_pow_right₀ hL (by norm_num)
      gcongr
    _ = _ := by
      change _ = (e+(100*D^3+5500*D^6+1200000*D^9)/S)*L^9/N
      field_simp
      ring


end Hansen_PSE.Ch09.SmoothEdgeworth
