import Hansen_METRICS.Ch14.ARMAStability

/-! # ECON Chapter 14: Second-Order Autoregressive Stability -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open StatLean.TimeSeries
noncomputable section
namespace Hansen_METRICS.Ch14

private lemma ar2_real_triangle {x y a b : ℝ} (hs : x + y = a) (hp : x * y = -b) :
    (|x| < 1 ∧ |y| < 1) ↔ a + b < 1 ∧ b - a < 1 ∧ -1 < b := by
  simp only [abs_lt]
  constructor
  · rintro ⟨⟨hxL, hxU⟩, ⟨hyL, hyU⟩⟩
    have h₁ := mul_pos (sub_pos.mpr hxU) (sub_pos.mpr hyU)
    have h₂ := mul_pos (show 0 < 1 + x by linarith) (show 0 < 1 + y by linarith)
    have h₃ := mul_pos (sub_pos.mpr hxU) (show 0 < 1 + y by linarith)
    have h₄ := mul_pos (sub_pos.mpr hyU) (show 0 < 1 + x by linarith)
    exact ⟨by nlinarith only [h₁, hs, hp], by nlinarith only [h₂, hs, hp],
      by nlinarith only [h₃, h₄, hp]⟩
  · rintro ⟨h₁, h₂, h₃⟩
    have hp₁ : 0 < (1 - x) * (1 - y) := by nlinarith only [h₁, hs, hp]
    have hp₂ : 0 < (1 + x) * (1 + y) := by nlinarith only [h₂, hs, hp]
    rcases (mul_pos_iff.mp hp₁) with h | h
    · rcases (mul_pos_iff.mp hp₂) with h' | h'
      · exact ⟨⟨by linarith [h'.1], by linarith [h.1]⟩,
          ⟨by linarith [h'.2], by linarith [h.2]⟩⟩
      · have hProd := mul_pos_of_neg_of_neg h'.1 h'.2
        nlinarith only [hProd, h'.1, h'.2, h₃, hp]
    · have hProd := mul_pos_of_neg_of_neg h.1 h.2
      nlinarith only [hProd, h.1, h.2, h₃, hp]

private lemma ar2_triangle {u v : ℂ} {a b : ℝ}
    (hs : u + v = (a : ℂ)) (hp : u * v = (-b : ℝ)) :
    (‖u‖ < 1 ∧ ‖v‖ < 1) ↔ a + b < 1 ∧ b - a < 1 ∧ -1 < b := by
  have hsR : u.re + v.re = a := by simpa using congrArg Complex.re hs
  have hsI : u.im + v.im = 0 := by simpa using congrArg Complex.im hs
  have hpR : u.re * v.re - u.im * v.im = -b := by simpa [Complex.mul_re] using congrArg Complex.re hp
  have hpI : u.re * v.im + u.im * v.re = 0 := by
    simpa [Complex.mul_im] using congrArg Complex.im hp
  have hvI : v.im = -u.im := by linarith
  by_cases hu : u.im = 0
  · have huR : u = (u.re : ℂ) := Complex.ext rfl (by simpa using hu)
    have hvR : v = (v.re : ℂ) := Complex.ext rfl (by simp [hvI, hu])
    have hUn : ‖u‖ = |u.re| := by conv_lhs => rw [huR, Complex.norm_real, Real.norm_eq_abs]
    have hVn : ‖v‖ = |v.re| := by conv_lhs => rw [hvR, Complex.norm_real, Real.norm_eq_abs]
    rw [hUn, hVn]
    exact ar2_real_triangle hsR (by simpa [hu] using hpR)
  · have hRe : v.re = u.re := by
      have hz : u.im * (v.re - u.re) = 0 := by rw [hvI] at hpI; nlinarith only [hpI]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hu)
    have hSq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have hU : ‖u‖ ^ 2 = -b := by
      rw [hSq]
      rw [hRe, hvI] at hpR
      nlinarith only [hpR]
    have hV : ‖v‖ ^ 2 = -b := by
      rw [hSq, hRe, hvI, neg_sq, ← hSq, hU]
    constructor
    · rintro ⟨huNorm, _⟩
      have huSq : ‖u‖ ^ 2 < 1 := by nlinarith [norm_nonneg u]
      have huISq : 0 < u.im ^ 2 := sq_pos_of_ne_zero hu
      have hs' : a = 2 * u.re := by linarith [hsR, hRe]
      have hp' := hU
      rw [hSq] at hp'
      exact ⟨by nlinarith only [hs', hp', huISq, sq_nonneg (1 - u.re)],
        by nlinarith only [hs', hp', huISq, sq_nonneg (1 + u.re)],
        by linarith [hU, huSq]⟩
    · rintro ⟨_, _, hb⟩
      exact ⟨by nlinarith [norm_nonneg u], by nlinarith [norm_nonneg v]⟩

private lemma ar2_no_root {u v : ℂ} {a b : ℝ}
    (hs : u + v = (a : ℂ)) (hp : u * v = (-b : ℝ))
    (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) : NoRootClosedDisc ![a, b] := by
  intro z hz
  have hE : Polynomial.aeval z (arPoly ![a, b]) = (1 - u * z) * (1 - v * z) := by
    simp [arPoly, Fin.sum_univ_two]
    rw [← hs, ← neg_neg ((b : ℝ) : ℂ), ← Complex.ofReal_neg, ← hp]
    ring
  have huZ : ‖u * z‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg u) hz).trans_lt hu
  have hvZ : ‖v * z‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg v) hz).trans_lt hv
  rw [hE]
  apply mul_ne_zero
  · intro h
    have h' : u * z = 1 := (sub_eq_zero.mp h).symm
    simp [h'] at huZ
  · intro h
    have h' : v * z = 1 := (sub_eq_zero.mp h).symm
    simp [h'] at hvZ

/-- ECON Theorem 14.22.
The two AR(2) characteristic roots lie inside the unit disc exactly when
the three real stability inequalities hold. Under these conditions the
causal AR(2) solution is absolutely convergent, strictly stationary and ergodic. -/
theorem theorem_14_22 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {e : ℤ → Ω → ℝ} (hMeas : ∀ t, Measurable (e t)) (hErg : ErgodicProcess P e)
    (hInt : Integrable (e 0) P) (c a b : ℝ) (u v : ℂ)
    (hs : u + v = (a : ℂ)) (hp : u * v = (-b : ℝ)) :
    ((‖u‖ < 1 ∧ ‖v‖ < 1) ↔ a + b < 1 ∧ b - a < 1 ∧ -1 < b) ∧
    (‖u‖ < 1 ∧ ‖v‖ < 1 →
      let w := armaPsi ![a, b] (Fin.elim0 : Fin 0 → ℝ)
      let Y := fun t ω => c / (1 - a - b) + linearFilter w e t ω
      (∀ᵐ ω ∂P, ∀ t : ℤ, Summable (fun j : ℕ => w j * e (t - j) ω)) ∧
      StrictlyStationary P Y ∧ ErgodicProcess P Y ∧ SatisfiesARMA P ![a, b] Fin.elim0 c Y e) := by
  refine ⟨ar2_triangle hs hp, ?_⟩
  rintro ⟨hu, hv⟩
  obtain ⟨hS, hStat, hE, hR, _⟩ :=
    theorem_14_25 hMeas hErg hInt (ar2_no_root hs hp hu hv) (Fin.elim0 : Fin 0 → ℝ) c
  have hDen : 1 - (∑ i, (![a, b] : Fin 2 → ℝ) i) = 1 - a - b := by
    simp [Fin.sum_univ_two]
    ring
  rw [hDen] at hStat hE hR
  exact ⟨hS, hStat, hE, hR⟩

end Hansen_METRICS.Ch14
