import Hansen_PSE.Ch09.Edgeworth.ActualLowFrequency

noncomputable section

open Complex MeasureTheory
open scoped InnerProductSpace

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. The two-term characteristic comparator has a single polynomial
Gaussian bound on every unit complex directional disk. -/
theorem edgeworth_complex_two_terms_disk_envelope
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (t v : E)
    (hv : ‖v‖ ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ 1) (n : ℕ) (hn : 0 < n)
    (a b c : ℂ)
    (hA : (n : ℂ)*a = -(‖t‖^2/2 : ℝ) - z * (⟪t,v⟫_ℝ : ℂ) -
      z^2 * ((‖v‖^2/2 : ℝ) : ℂ))
    {D : ℝ} (hD : 0 ≤ D)
    (ha : ‖a‖ ≤ D*((Real.sqrt (n : ℝ))⁻¹*(1+‖t‖))^2)
    (hb : ‖b‖ ≤ D*((Real.sqrt (n : ℝ))⁻¹*(1+‖t‖))^3)
    (hc : ‖c‖ ≤ D*((Real.sqrt (n : ℝ))⁻¹*(1+‖t‖))^4) :
    ‖exp ((n : ℂ)*a) *
        (1+(n : ℂ)*b+(n : ℂ)*(c-a^2/2)+((n : ℂ)*b)^2/2)‖ ≤
      (Real.exp (3/2)*(1+2*D+D^2)) * ((1+‖t‖)^6 * Real.exp (-‖t‖^2/4)) := by
  let N : ℝ := n
  let s := (Real.sqrt N)⁻¹
  let L := 1+‖t‖
  let B := (n : ℂ)*b
  let C := (n : ℂ)*(c-a^2/2)
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ N := Nat.one_le_cast.2 hn
  have hs0 : 0 ≤ s := by dsimp [s]; positivity
  have hs1 : s ≤ 1 := by
    refine inv_le_one_of_one_le₀ ?_
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hN₁
  have hL : 1 ≤ L := le_add_of_nonneg_right (norm_nonneg _)
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hsN : N*s^2 = 1 := by
    dsimp [s]
    rw [inv_pow,Real.sq_sqrt hN.le,mul_inv_cancel₀ hN.ne']
  have hScale (j : ℕ) (hj : 2 ≤ j) : N*(s*L)^j ≤ L^j := by
    rw [mul_pow, ← mul_assoc]
    have hsPow := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs0 hs1 hj) hN.le
    rw [hsN] at hsPow
    exact mul_le_of_le_one_left (by positivity) hsPow
  have hB : ‖B‖ ≤ D*L^3 := by
    dsimp [B]
    rw [norm_mul, Complex.norm_natCast]
    have h := mul_le_mul_of_nonneg_left hb hN.le
    change N*‖b‖ ≤ N*(D*(s*L)^3) at h
    rw [mul_left_comm N D] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hScale 3 (by decide)) hD)
  have hC : ‖C‖ ≤ (D+D^2/2)*L^4 := by
    dsimp [C]
    rw [norm_mul, Complex.norm_natCast]
    have ha' := pow_le_pow_left₀ (norm_nonneg a) ha 2
    have hUp : ‖c-a^2/2‖ ≤ (D+D^2/2)*(s*L)^4 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_div, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num]
      have hAp := div_le_div_of_nonneg_right ha' (show (0 : ℝ) ≤ 2 by norm_num)
      change ‖c‖ ≤ D*(s*L)^4 at hc
      change ‖a‖^2 / 2 ≤ (D*(s*L)^2)^2 / 2 at hAp
      linarith [hAp, hc]
    have h := mul_le_mul_of_nonneg_left hUp hN.le
    rw [mul_left_comm N (D+D^2/2)] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hScale 4 (by decide)) (by positivity))
  have hLast : ‖B^2/2‖ ≤ (D^2/2)*L^6 := by
    rw [norm_div,norm_pow,show ‖(2 : ℂ)‖ = 2 by norm_num]
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg B) hB 2)
      (show (0 : ℝ) ≤ 2 by norm_num)).trans_eq (by ring)
  have hSum : ‖1+B+C+B^2/2‖ ≤ (1+2*D+D^2)*L^6 := by
    have h₀ : 1 ≤ L^6 := one_le_pow₀ hL
    have h₃ : L^3 ≤ L^6 := pow_le_pow_right₀ hL (by decide)
    have h₄ : L^4 ≤ L^6 := pow_le_pow_right₀ hL (by decide)
    calc
      _ ≤ ‖1+B+C‖+‖B^2/2‖ := norm_add_le _ _
      _ ≤ ‖1+B‖+‖C‖+‖B^2/2‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ‖(1 : ℂ)‖+‖B‖+‖C‖+‖B^2/2‖ :=
        add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
      _ ≤ 1+D*L^3+(D+D^2/2)*L^4+(D^2/2)*L^6 := by
        rw [norm_one]
        exact add_le_add (add_le_add (add_le_add le_rfl hB) hC) hLast
      _ ≤ L^6+D*L^6+(D+D^2/2)*L^6+(D^2/2)*L^6 :=
        add_le_add (add_le_add (add_le_add h₀ (mul_le_mul_of_nonneg_left h₃ hD))
          (mul_le_mul_of_nonneg_left h₄ (by positivity))) le_rfl
      _ = _ := by ring
  have hGauss : ‖exp ((n : ℂ)*a)‖ ≤ Real.exp (3/2)*Real.exp (-‖t‖^2/4) := by
    rw [hA]
    exact edgeworth_gaussian_complex_directional_decay t v hv hz
  rw [norm_mul]
  exact (mul_le_mul hGauss hSum (norm_nonneg _) (by positivity)).trans_eq (by dsimp [L]; ring)

end Hansen_PSE.Ch09.SmoothEdgeworth
