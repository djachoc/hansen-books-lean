import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Order.Filter.Extr
import Mathlib.Data.EReal.Basic

/-!
PSE Chapter 12: Numerical Optimization.

Lean 4 formalization of the in-scope results of Hansen (2022), *Probability and Statistics for
Economists*, Chapter 12: (1) `Result (12.4 golden-section bracket length)` and
(2) `Result (12.8 principle of nested minimization)`.
-/

noncomputable section

open Set

namespace Hansen_PSE.Ch12

/-- Left interior golden-section test point `c = b - (b - a) / φ`. -/
def goldenLeft (a b : ℝ) : ℝ :=
  b - (b - a) / Real.goldenRatio

/-- Right interior golden-section test point `d = a + (b - a) / φ`. -/
def goldenRight (a b : ℝ) : ℝ :=
  a + (b - a) / Real.goldenRatio

/-- Single golden-section bracket update on `[a, b]`, parameterized by `tieLeft : Bool`
so that a tie `f c = f d` may be broken toward `[a, d]` (`tieLeft = true`) or `[c, b]`
(`tieLeft = false`). -/
def goldenSectionStep (tieLeft : Bool) (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let a := p.1
  let b := p.2
  let c := goldenLeft a b
  let d := goldenRight a b
  open Classical in
  if (tieLeft = true ∧ f c ≤ f d) ∨ f c < f d then (a, d) else (c, b)

/-- Recursive `N`-step golden-section bracket sequence `(a_N, b_N)` starting from `(a, b)`. -/
def goldenSectionBracket (tieLeft : Bool) (f : ℝ → ℝ) (a b : ℝ) : ℕ → ℝ × ℝ
  | 0 => (a, b)
  | n + 1 => goldenSectionStep tieLeft f (goldenSectionBracket tieLeft f a b n)

/-- PSE Result (12.4 golden-section bracket length).
Interior ordering `a < c < d < b` of the golden-section test points for `a < b`. -/
theorem result_12_4_golden_section_bracket_length_part1 {a b : ℝ} (hab : a < b) :
    a < goldenLeft a b ∧ goldenLeft a b < goldenRight a b ∧ goldenRight a b < b := by
  unfold goldenLeft goldenRight
  have hpos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hgt1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hlt2 : Real.goldenRatio < 2 := Real.goldenRatio_lt_two
  have hdiv_lt : (b - a) / Real.goldenRatio < b - a := by
    rw [div_lt_iff₀ hpos]
    nlinarith
  have hhalf_lt : (b - a) / 2 < (b - a) / Real.goldenRatio := by
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hpos]
    nlinarith
  have hdiv_pos : 0 < (b - a) / Real.goldenRatio := div_pos (sub_pos.mpr hab) hpos
  refine ⟨by linarith, by linarith, by linarith⟩

/-- PSE Result (12.4 golden-section bracket length).
Sub-bracket lengths, contraction identity `1 - φ⁻¹ = φ⁻² = (3 - √5) / 2`, and numeric enclosure
`(3 - √5) / 2 ∈ (0.38, 0.39)`. -/
theorem result_12_4_golden_section_bracket_length_part2 (a b : ℝ) :
    goldenRight a b - a = (b - a) / Real.goldenRatio ∧
    b - goldenLeft a b = (b - a) / Real.goldenRatio ∧
    1 - Real.goldenRatio⁻¹ = Real.goldenRatio ^ (-2 : ℤ) ∧
    Real.goldenRatio ^ (-2 : ℤ) = (3 - Real.sqrt 5) / 2 ∧
    (0.38 : ℝ) < (3 - Real.sqrt 5) / 2 ∧ (3 - Real.sqrt 5) / 2 < (0.39 : ℝ) := by
  have hne : Real.goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
  have hinv : Real.goldenRatio⁻¹ = -Real.goldenConj := Real.inv_goldenRatio
  have hzpow : Real.goldenRatio ^ (-2 : ℤ) = (Real.goldenRatio ^ 2)⁻¹ := by simp
  have h5sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5nn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have h5_gt : (2.22 : ℝ) < Real.sqrt 5 := by
    by_contra hle
    have hle' : Real.sqrt 5 ≤ 2.22 := not_lt.mp hle
    nlinarith
  have h5_lt : Real.sqrt 5 < (2.24 : ℝ) := by
    by_contra hge
    have hge' : (2.24 : ℝ) ≤ Real.sqrt 5 := not_lt.mp hge
    nlinarith
  refine ⟨by unfold goldenRight; ring, by unfold goldenLeft; ring, ?_, ?_, by linarith, by linarith⟩
  · rw [hzpow]
    field_simp [hne]
    nlinarith [h5sq]
  · calc
      Real.goldenRatio ^ (-2 : ℤ) = 1 - Real.goldenRatio⁻¹ := by
        rw [hzpow]
        field_simp [hne]
        nlinarith [h5sq]
      _ = 1 - -Real.goldenConj := by rw [hinv]
      _ = (3 - Real.sqrt 5) / 2 := by
        unfold Real.goldenConj
        ring

/-- PSE Result (12.4 golden-section bracket length).
Interior point reuse: the right test point of `[a, d]` is `c`, and the left test point of `[c, b]` is `d`. -/
theorem result_12_4_golden_section_bracket_length_part3 (a b : ℝ) :
    goldenRight a (goldenRight a b) = goldenLeft a b ∧
    goldenLeft (goldenLeft a b) b = goldenRight a b := by
  unfold goldenLeft goldenRight
  have hne : Real.goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
  have h5sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hba : (b - a) * (Real.sqrt 5 ^ 2 - 5) = 0 := by rw [h5sq]; ring
  constructor <;> { field_simp [hne]; linarith [hba] }

/-- PSE Result (12.4 golden-section bracket length).
Exact bracket length `b_N - a_N = (b - a) * φ ^ (-N)` after `N` golden-section reductions. -/
theorem result_12_4_golden_section_bracket_length (tieLeft : Bool) (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) :
    (goldenSectionBracket tieLeft f a b N).2 - (goldenSectionBracket tieLeft f a b N).1 =
      (b - a) * Real.goldenRatio ^ (-(N : ℤ)) := by
  induction N with
  | zero =>
    simp [goldenSectionBracket]
  | succ n ih =>
    simp only [goldenSectionBracket, goldenSectionStep]
    have hne : Real.goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
    have hz : Real.goldenRatio ^ (-((n + 1 : ℕ) : ℤ)) =
        Real.goldenRatio ^ (-(n : ℤ)) / Real.goldenRatio := by
      rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ hne, zpow_neg_one, div_eq_mul_inv]
    split_ifs with hcond
    · dsimp only
      calc
        goldenRight (goldenSectionBracket tieLeft f a b n).1 (goldenSectionBracket tieLeft f a b n).2 -
            (goldenSectionBracket tieLeft f a b n).1
          = ((goldenSectionBracket tieLeft f a b n).2 -
              (goldenSectionBracket tieLeft f a b n).1) / Real.goldenRatio := by
              unfold goldenRight; ring
        _ = ((b - a) * Real.goldenRatio ^ (-(n : ℤ))) / Real.goldenRatio := by rw [ih]
        _ = (b - a) * Real.goldenRatio ^ (-((n + 1 : ℕ) : ℤ)) := by rw [hz]; ring
    · dsimp only
      calc
        (goldenSectionBracket tieLeft f a b n).2 -
            goldenLeft (goldenSectionBracket tieLeft f a b n).1 (goldenSectionBracket tieLeft f a b n).2
          = ((goldenSectionBracket tieLeft f a b n).2 -
              (goldenSectionBracket tieLeft f a b n).1) / Real.goldenRatio := by
              unfold goldenLeft; ring
        _ = ((b - a) * Real.goldenRatio ^ (-(n : ℤ))) / Real.goldenRatio := by rw [ih]
        _ = (b - a) * Real.goldenRatio ^ (-((n + 1 : ℕ) : ℤ)) := by rw [hz]; ring

private theorem goldenSectionBracket_invariant (tieLeft : Bool) {f : ℝ → ℝ} {a b x₀ : ℝ}
    (hab : a < b) (hanti : StrictAntiOn f (Icc a x₀)) (hmono : StrictMonoOn f (Icc x₀ b))
    (hx₀ : x₀ ∈ Icc a b) (N : ℕ) :
    a ≤ (goldenSectionBracket tieLeft f a b N).1 ∧
    (goldenSectionBracket tieLeft f a b N).2 ≤ b ∧
    (goldenSectionBracket tieLeft f a b N).1 < (goldenSectionBracket tieLeft f a b N).2 ∧
    x₀ ∈ Icc (goldenSectionBracket tieLeft f a b N).1 (goldenSectionBracket tieLeft f a b N).2 := by
  induction N with
  | zero =>
    dsimp only [goldenSectionBracket]
    exact ⟨le_rfl, le_rfl, hab, hx₀⟩
  | succ n ih =>
    rcases ih with ⟨ha_le, hb_le, hlt, hx_in⟩
    set p := goldenSectionBracket tieLeft f a b n
    set c := goldenLeft p.1 p.2
    set d := goldenRight p.1 p.2
    have hord := result_12_4_golden_section_bracket_length_part1 hlt
    have hac : p.1 < c := hord.1
    have hcd : c < d := hord.2.1
    have hdb : d < p.2 := hord.2.2
    simp only [goldenSectionBracket, goldenSectionStep]
    split_ifs with hcond
    · dsimp only
      have hf_le : f c ≤ f d := by
        rcases hcond with ⟨_, hle⟩ | hlt_f
        · exact hle
        · exact le_of_lt hlt_f
      have hx_le_d : x₀ ≤ d := by
        by_contra hgt
        have hgt' : d < x₀ := not_le.mp hgt
        have hc_mem : c ∈ Icc a x₀ := ⟨le_trans ha_le (le_of_lt hac), le_of_lt (lt_trans hcd hgt')⟩
        have hd_mem : d ∈ Icc a x₀ := ⟨le_trans ha_le (le_of_lt (lt_trans hac hcd)), le_of_lt hgt'⟩
        exact not_lt_of_ge hf_le (hanti hc_mem hd_mem hcd)
      exact ⟨ha_le, le_trans (le_of_lt hdb) hb_le, lt_trans hac hcd, ⟨hx_in.1, hx_le_d⟩⟩
    · dsimp only
      have hf_ge : f d ≤ f c := le_of_not_gt fun hlt_f => hcond (Or.inr hlt_f)
      have hc_le_x : c ≤ x₀ := by
        by_contra hlt_x
        have hlt_x' : x₀ < c := not_le.mp hlt_x
        have hc_mem : c ∈ Icc x₀ b := ⟨le_of_lt hlt_x', le_trans (le_of_lt (lt_trans hcd hdb)) hb_le⟩
        have hd_mem : d ∈ Icc x₀ b := ⟨le_of_lt (lt_trans hlt_x' hcd), le_trans (le_of_lt hdb) hb_le⟩
        exact not_lt_of_ge hf_ge (hmono hc_mem hd_mem hcd)
      exact ⟨le_trans ha_le (le_of_lt hac), hb_le, lt_trans hcd hdb, ⟨hc_le_x, hx_in.2⟩⟩

/-- PSE Result (12.4 golden-section bracket length).
Under strict unimodality on `[a, b]` (`StrictAntiOn f (Icc a x₀)` and `StrictMonoOn f (Icc x₀ b)`),
every golden-section bracket `[a_N, b_N]` retains `x₀`, regardless of how ties `f c = f d` are broken. -/
theorem result_12_4_golden_section_bracket_length_part5 (tieLeft : Bool) {f : ℝ → ℝ} {a b x₀ : ℝ}
    (hab : a < b) (hanti : StrictAntiOn f (Icc a x₀)) (hmono : StrictMonoOn f (Icc x₀ b))
    (hx₀ : x₀ ∈ Icc a b) (N : ℕ) :
    x₀ ∈ Icc (goldenSectionBracket tieLeft f a b N).1 (goldenSectionBracket tieLeft f a b N).2 :=
  (goldenSectionBracket_invariant tieLeft hab hanti hmono hx₀ N).2.2.2

/-- PSE Result (12.4 golden-section bracket length).
Error bounds after `N` reductions under strict unimodality: both endpoints of `[a_N, b_N]` lie
within `(b - a) * φ ^ (-N)` of `x₀`, and the midpoint lies within half of that. -/
theorem result_12_4_golden_section_bracket_length_part6 (tieLeft : Bool) {f : ℝ → ℝ}
    {a b x₀ : ℝ} (hab : a < b) (hanti : StrictAntiOn f (Icc a x₀))
    (hmono : StrictMonoOn f (Icc x₀ b)) (hx₀ : x₀ ∈ Icc a b) (N : ℕ) :
    max |(goldenSectionBracket tieLeft f a b N).1 - x₀|
        |(goldenSectionBracket tieLeft f a b N).2 - x₀| ≤
      (b - a) * Real.goldenRatio ^ (-(N : ℤ)) ∧
    |((goldenSectionBracket tieLeft f a b N).1 + (goldenSectionBracket tieLeft f a b N).2) / 2 -
        x₀| ≤ (b - a) * Real.goldenRatio ^ (-(N : ℤ)) / 2 := by
  have hin := result_12_4_golden_section_bracket_length_part5 tieLeft hab hanti hmono hx₀ N
  have hlen := result_12_4_golden_section_bracket_length tieLeft f a b N
  rw [mem_Icc] at hin
  rw [← hlen]
  refine ⟨max_le ?_ ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith [hin.1, hin.2]

/-- Concentrated criterion `f*(x) = ⨅_{y : (x, y) ∈ Ω} (f (x, y) : EReal)` valued in `EReal` so
unbounded-below or empty fibres need no attainment hypothesis. -/
def concentratedCriterion {X Y : Type*} (Ω : Set (X × Y)) (f : X × Y → ℝ) (x : X) : EReal :=
  ⨅ (y : Y) (_ : (x, y) ∈ Ω), (f (x, y) : EReal)

/-- PSE Result (12.8 principle of nested minimization).
Joint global optimality of `(x₀, y₀) ∈ Ω` for `f` on `Ω` is equivalent to `(x₀, y₀) ∈ Ω`,
optimality of `x₀` for the `EReal`-valued concentrated criterion `f*` on `Prod.fst '' Ω`,
and optimality of `y₀` for `y ↦ f (x₀, y)` on `{y | (x₀, y) ∈ Ω}`. -/
theorem result_12_8_principle_nested_minimization {X Y : Type*} (Ω : Set (X × Y))
    (f : X × Y → ℝ) (x₀ : X) (y₀ : Y) :
    ((x₀, y₀) ∈ Ω ∧ IsMinOn f Ω (x₀, y₀)) ↔
      (x₀, y₀) ∈ Ω ∧
      IsMinOn (concentratedCriterion Ω f) (Prod.fst '' Ω) x₀ ∧
      IsMinOn (fun y => f (x₀, y)) {y | (x₀, y) ∈ Ω} y₀ := by
  constructor
  · rintro ⟨hmem, hmin⟩
    refine ⟨hmem, ?_, ?_⟩
    · rw [isMinOn_iff] at hmin ⊢
      rintro x ⟨⟨x', y'⟩, hp, rfl⟩
      have hfx₀ : concentratedCriterion Ω f x₀ ≤ (f (x₀, y₀) : EReal) :=
        iInf₂_le y₀ hmem
      refine le_trans hfx₀ (le_iInf₂ fun y hy => ?_)
      exact EReal.coe_le_coe_iff.mpr (hmin (x', y) hy)
    · rw [isMinOn_iff] at hmin ⊢
      intro y hy
      exact hmin (x₀, y) hy
  · rintro ⟨hmem, hx, hy⟩
    refine ⟨hmem, ?_⟩
    rw [isMinOn_iff] at hx hy ⊢
    rintro ⟨x, y⟩ hxy
    have h1 : (f (x₀, y₀) : EReal) ≤ concentratedCriterion Ω f x₀ :=
      le_iInf₂ fun y' hy' => EReal.coe_le_coe_iff.mpr (hy y' hy')
    have h2 : concentratedCriterion Ω f x₀ ≤ concentratedCriterion Ω f x :=
      hx x ⟨(x, y), hxy, rfl⟩
    have h3 : concentratedCriterion Ω f x ≤ (f (x, y) : EReal) :=
      iInf₂_le y hxy
    exact EReal.coe_le_coe_iff.mp (le_trans h1 (le_trans h2 h3))

/-- PSE Result (12.8 principle of nested minimization).
When `y₀` attains the inner minimum of `y ↦ f (x, y)` on `{y | (x, y) ∈ Ω}`, the concentrated
criterion equals `(f (x, y₀) : EReal)`. -/
theorem result_12_8_concentrated_eq_of_inner_min {X Y : Type*} (Ω : Set (X × Y))
    (f : X × Y → ℝ) (x : X) (y₀ : Y) (hmem : (x, y₀) ∈ Ω)
    (hy : IsMinOn (fun y => f (x, y)) {y | (x, y) ∈ Ω} y₀) :
    concentratedCriterion Ω f x = (f (x, y₀) : EReal) := by
  apply le_antisymm
  · exact iInf₂_le y₀ hmem
  · exact le_iInf₂ fun y hy' => EReal.coe_le_coe_iff.mpr (isMinOn_iff.mp hy y hy')

end Hansen_PSE.Ch12
