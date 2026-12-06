import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Probability.Moments.Covariance
import Hansen_PSE.Ch01
import Hansen_PSE.Ch02.MomentsAndInequalities
import Hansen_PSE.Ch04.IndependenceAndCovariance
import Hansen_PSE.Ch04.RandomVectorsAndCE

/-!
ECON Appendix B, Part A: Algebraic, Vector, Matrix, Event, and Moment Inequalities (`B.1`-`B.35`).

Lean 4 formalization of the first 32 in-scope results (`Result (Triangle Inequality B.1)` through
`Result (Lyapunov's Inequality B.35)`) of Bruce E. Hansen (2022), *Econometrics*, Appendix B.
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Hansen_METRICS.AppB

/-! ### Section B.1: Inequalities for Real Numbers (`B.1`-`B.8`) -/

/-- ECON Result (Triangle Inequality B.1).
Triangle inequality for finite sums of real numbers: `|∑ j ∈ s, x j| ≤ ∑ j ∈ s, |x j|`. -/
theorem result_triangle_inequality_b_1 {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    |∑ j ∈ s, x j| ≤ ∑ j ∈ s, |x j| :=
  Finset.abs_sum_le_sum_abs x s

/-- ECON Result (Triangle Inequality B.1).
Equality case: `|∑ j ∈ s, x j| = ∑ j ∈ s, |x j|` iff all summands are nonnegative or all are
nonpositive. -/
theorem result_triangle_inequality_b_1_eq_iff {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    |∑ j ∈ s, x j| = ∑ j ∈ s, |x j| ↔ (∀ j ∈ s, 0 ≤ x j) ∨ (∀ j ∈ s, x j ≤ 0) := by
  constructor
  · intro h
    rcases le_or_gt 0 (∑ j ∈ s, x j) with hs | hs
    · left
      rw [abs_of_nonneg hs] at h
      have h0 : ∑ j ∈ s, (|x j| - x j) = 0 := by
        rw [Finset.sum_sub_distrib, h, sub_self]
      have hz := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => sub_nonneg.mpr (le_abs_self (x j)))).mp h0
      intro j hj
      have hj0 := hz j hj
      have := abs_nonneg (x j)
      linarith
    · right
      rw [abs_of_neg hs] at h
      have h0 : ∑ j ∈ s, (|x j| + x j) = 0 := by
        rw [Finset.sum_add_distrib, ← h]; ring
      have hz := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => by have := neg_abs_le (x j); linarith)).mp h0
      intro j hj
      have hj0 := hz j hj
      have := abs_nonneg (x j)
      linarith
  · rintro (h | h)
    · rw [abs_of_nonneg (Finset.sum_nonneg h)]
      exact Finset.sum_congr rfl fun j hj => (abs_of_nonneg (h j hj)).symm
    · rw [abs_of_nonpos (Finset.sum_nonpos h), ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j hj => (abs_of_nonpos (h j hj)).symm

/-- ECON Result (Triangle Inequality B.1).
Equality case in the remark's pairwise form: `|∑ j ∈ s, x j| = ∑ j ∈ s, |x j|` iff
`0 ≤ x i * x j` for all `i, j ∈ s`. -/
theorem result_triangle_inequality_b_1_eq_iff_mul_nonneg {ι : Type*} (s : Finset ι)
    (x : ι → ℝ) :
    |∑ j ∈ s, x j| = ∑ j ∈ s, |x j| ↔ ∀ i ∈ s, ∀ j ∈ s, 0 ≤ x i * x j := by
  rw [result_triangle_inequality_b_1_eq_iff]
  constructor
  · rintro (h | h) i hi j hj
    · exact mul_nonneg (h i hi) (h j hj)
    · nlinarith [h i hi, h j hj]
  · intro h
    by_contra hne
    simp only [not_or, not_forall, not_le, exists_prop] at hne
    obtain ⟨⟨i, hi, hxi⟩, ⟨j, hj, hxj⟩⟩ := hne
    have := h i hi j hj
    nlinarith

/-- ECON Result (Jensen's Inequality B.2).
Discrete weighted Jensen's inequality (convex case, equation B.2): if `g` is convex on a convex
set `I ⊆ ℝ`, `a j ≥ 0`, `∑ j ∈ s, a j = 1`, and `x j ∈ I` for `j ∈ s`, then
`g (∑ j ∈ s, a j * x j) ≤ ∑ j ∈ s, a j * g (x j)`. -/
theorem result_jensen_s_inequality_b_convex {ι : Type*} (s : Finset ι) {I : Set ℝ} {g : ℝ → ℝ}
    {a x : ι → ℝ} (hg : ConvexOn ℝ I g) (ha0 : ∀ j ∈ s, 0 ≤ a j) (ha1 : ∑ j ∈ s, a j = 1)
    (hx : ∀ j ∈ s, x j ∈ I) :
    g (∑ j ∈ s, a j * x j) ≤ ∑ j ∈ s, a j * g (x j) := by
  simpa only [smul_eq_mul] using hg.map_sum_le ha0 ha1 hx

/-- ECON Result (Jensen's Inequality B.2).
Discrete weighted Jensen's inequality (concave case): if `g` is concave on `I ⊆ ℝ`, `a j ≥ 0`,
`∑ j ∈ s, a j = 1`, and `x j ∈ I` for `j ∈ s`, then
`∑ j ∈ s, a j * g (x j) ≤ g (∑ j ∈ s, a j * x j)`. -/
theorem result_jensen_s_inequality_b_concave {ι : Type*} (s : Finset ι) {I : Set ℝ} {g : ℝ → ℝ}
    {a x : ι → ℝ} (hg : ConcaveOn ℝ I g) (ha0 : ∀ j ∈ s, 0 ≤ a j) (ha1 : ∑ j ∈ s, a j = 1)
    (hx : ∀ j ∈ s, x j ∈ I) :
    ∑ j ∈ s, a j * g (x j) ≤ g (∑ j ∈ s, a j * x j) := by
  simpa only [smul_eq_mul] using hg.le_map_sum ha0 ha1 hx

/-- ECON Result (Jensen's Inequality B.2).
Unweighted average specialization (equation B.3) on a nonempty finite index set `s`:
`g ((#s : ℝ)⁻¹ * ∑ j ∈ s, x j) ≤ (#s : ℝ)⁻¹ * ∑ j ∈ s, g (x j)` for convex `g`, and reversed for
concave `g`. -/
theorem result_jensen_s_inequality_b_avg {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {I : Set ℝ} {g : ℝ → ℝ} {x : ι → ℝ} (hx : ∀ j ∈ s, x j ∈ I) :
    (ConvexOn ℝ I g →
      g ((#s : ℝ)⁻¹ * ∑ j ∈ s, x j) ≤ (#s : ℝ)⁻¹ * ∑ j ∈ s, g (x j)) ∧
    (ConcaveOn ℝ I g →
      (#s : ℝ)⁻¹ * ∑ j ∈ s, g (x j) ≤ g ((#s : ℝ)⁻¹ * ∑ j ∈ s, x j)) := by
  have hcard_pos : (0 : ℝ) < (#s : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have ha0 : ∀ j ∈ s, 0 ≤ (#s : ℝ)⁻¹ := fun _ _ => inv_nonneg.mpr hcard_pos.le
  have ha1 : ∑ _j ∈ s, (#s : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, hcard_pos.ne']
  refine ⟨fun hg => ?_, fun hg => ?_⟩
  · have h := result_jensen_s_inequality_b_convex s hg ha0 ha1 hx
    rwa [← Finset.mul_sum, ← Finset.mul_sum] at h
  · have h := result_jensen_s_inequality_b_concave s hg ha0 ha1 hx
    rwa [← Finset.mul_sum, ← Finset.mul_sum] at h

/-- ECON Result (Jensen's Inequality B.2).
Discrete Jensen's inequality in both convex (`g (∑ a_j x_j) ≤ ∑ a_j g(x_j)`) and concave
(`∑ a_j g(x_j) ≤ g (∑ a_j x_j)`) directions on a convex set `I ⊆ ℝ`. -/
theorem result_jensen_s_inequality_b {ι : Type*} (s : Finset ι) {I : Set ℝ} {g : ℝ → ℝ}
    {a x : ι → ℝ} (ha0 : ∀ j ∈ s, 0 ≤ a j) (ha1 : ∑ j ∈ s, a j = 1) (hx : ∀ j ∈ s, x j ∈ I) :
    (ConvexOn ℝ I g → g (∑ j ∈ s, a j * x j) ≤ ∑ j ∈ s, a j * g (x j)) ∧
      (ConcaveOn ℝ I g → ∑ j ∈ s, a j * g (x j) ≤ g (∑ j ∈ s, a j * x j)) :=
  ⟨fun hg => result_jensen_s_inequality_b_convex s hg ha0 ha1 hx,
   fun hg => result_jensen_s_inequality_b_concave s hg ha0 ha1 hx⟩

/-- ECON Result (Jensen's Inequality B.2).
Equality case for strictly convex `g` on `I`: equality holds in (B.2) iff `x` is constant on
`{j ∈ s : a j ≠ 0}`. -/
theorem result_jensen_s_inequality_b_strict_eq_iff {ι : Type*} (s : Finset ι) {I : Set ℝ}
    {g : ℝ → ℝ} {a x : ι → ℝ} (hg : StrictConvexOn ℝ I g) (ha0 : ∀ j ∈ s, 0 ≤ a j)
    (ha1 : ∑ j ∈ s, a j = 1) (hx : ∀ j ∈ s, x j ∈ I) :
    g (∑ j ∈ s, a j * x j) = ∑ j ∈ s, a j * g (x j) ↔
      ∀ i ∈ s, a i ≠ 0 → ∀ j ∈ s, a j ≠ 0 → x i = x j := by
  have h := hg.map_sum_eq_iff_of_nonneg ha0 ha1 hx
  simp only [smul_eq_mul] at h
  exact h

/-- ECON Result (Geometric Mean Inequality B.4).
Weighted arithmetic-geometric mean inequality (`∏ j ∈ s, x j ^ a j ≤ ∑ j ∈ s, a j * x j`, with
`0 ^ 0 = 1`) for nonnegative weights summing to `1` and nonnegative `x j`. -/
theorem result_geometric_mean_inequality_b {ι : Type*} (s : Finset ι) {a x : ι → ℝ}
    (ha0 : ∀ j ∈ s, 0 ≤ a j) (ha1 : ∑ j ∈ s, a j = 1) (hx0 : ∀ j ∈ s, 0 ≤ x j) :
    ∏ j ∈ s, x j ^ a j ≤ ∑ j ∈ s, a j * x j :=
  Hansen_PSE.Ch02.theorem_2_13 s ha0 ha1 hx0

/-- ECON Result (Geometric Mean Inequality B.4).
Equality case: `∏ j ∈ s, x j ^ a j = ∑ j ∈ s, a j * x j` iff `x` is constant on
`{j ∈ s : a j ≠ 0}`. -/
theorem result_geometric_mean_inequality_b_eq_iff {ι : Type*} (s : Finset ι) {a x : ι → ℝ}
    (ha0 : ∀ j ∈ s, 0 ≤ a j) (ha1 : ∑ j ∈ s, a j = 1) (hx0 : ∀ j ∈ s, 0 ≤ x j) :
    ∏ j ∈ s, x j ^ a j = ∑ j ∈ s, a j * x j ↔
      ∀ i ∈ s, a i ≠ 0 → ∀ j ∈ s, a j ≠ 0 → x i = x j :=
  Real.geom_mean_eq_arith_mean_weighted_iff_of_nonneg s a x ha0 ha1 hx0

/-- ECON Result (Loève's cr Inequality B.5).
Loève's `c_r` inequality for `0 < r ≤ 1` (equation B.5):
`|∑ j ∈ s, x j| ^ r ≤ ∑ j ∈ s, |x j| ^ r`. -/
theorem result_lo_ve_s_cr_le_one {ι : Type*} (s : Finset ι) (x : ι → ℝ) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) :
    |∑ j ∈ s, x j| ^ r ≤ ∑ j ∈ s, |x j| ^ r :=
  Hansen_PSE.Ch02.theorem_2_14_le_one s x hr0 hr1

/-- ECON Result (Loève's cr Inequality B.5).
Loève's `c_r` inequality for `1 ≤ r` (equation B.6):
`|∑ j ∈ s, x j| ^ r ≤ (#s : ℝ) ^ (r - 1) * ∑ j ∈ s, |x j| ^ r`. -/
theorem result_lo_ve_s_cr_one_le {ι : Type*} (s : Finset ι) (x : ι → ℝ) {r : ℝ} (hr1 : 1 ≤ r) :
    |∑ j ∈ s, x j| ^ r ≤ (#s : ℝ) ^ (r - 1) * ∑ j ∈ s, |x j| ^ r :=
  Hansen_PSE.Ch02.theorem_2_14_one_le s x hr1

/-- ECON Result (Loève's cr Inequality B.5).
Two-term `C_r = max 1 (2 ^ (r - 1))` specialization (equation B.7): for any `0 < r`,
`|a + b| ^ r ≤ max 1 (2 ^ (r - 1)) * (|a| ^ r + |b| ^ r)`. -/
theorem result_lo_ve_s_cr_two (a b : ℝ) {r : ℝ} (hr0 : 0 < r) :
    |a + b| ^ r ≤ max (1 : ℝ) ((2 : ℝ) ^ (r - 1)) * (|a| ^ r + |b| ^ r) :=
  Hansen_PSE.Ch02.theorem_2_14_two a b hr0

/-- ECON Result (Loève's cr Inequality B.5).
Combined Loève's `c_r` inequality covering equations (B.5) (`0 < r ≤ 1`), (B.6) (`1 ≤ r`), and
the two-term `C_r = max 1 (2 ^ (r - 1))` bound (B.7). -/
theorem result_lo_ve_s_cr {ι : Type*} (s : Finset ι) (x : ι → ℝ) {r : ℝ} (hr0 : 0 < r) :
    (r ≤ 1 → |∑ j ∈ s, x j| ^ r ≤ ∑ j ∈ s, |x j| ^ r) ∧
      (1 ≤ r → |∑ j ∈ s, x j| ^ r ≤ (#s : ℝ) ^ (r - 1) * ∑ j ∈ s, |x j| ^ r) ∧
      (∀ a b : ℝ, |a + b| ^ r ≤ max (1 : ℝ) ((2 : ℝ) ^ (r - 1)) * (|a| ^ r + |b| ^ r)) :=
  ⟨Hansen_PSE.Ch02.theorem_2_14_le_one s x hr0,
   Hansen_PSE.Ch02.theorem_2_14_one_le s x,
   fun a b => Hansen_PSE.Ch02.theorem_2_14_two a b hr0⟩

/-- ECON Result (Norm Monotonicity B.8).
Finite `ℓ_p` norm and quasi-norm monotonicity: for `0 < t ≤ s`,
`(∑ j ∈ u, |x j| ^ s) ^ (1 / s) ≤ (∑ j ∈ u, |x j| ^ t) ^ (1 / t)`. -/
theorem result_norm_monotonicity_b_8 {ι : Type*} (u : Finset ι) (x : ι → ℝ) {t s : ℝ}
    (ht : 0 < t) (hts : t ≤ s) :
    (∑ j ∈ u, |x j| ^ s) ^ (1 / s) ≤ (∑ j ∈ u, |x j| ^ t) ^ (1 / t) :=
  Hansen_PSE.Ch02.theorem_2_15 u x ht hts

/-- ECON Result (Norm Monotonicity B.8).
Equality case of the `c_r` step behind (B.8): for `y j ≥ 0` and `0 < r < 1`,
`(∑ j ∈ u, y j) ^ r = ∑ j ∈ u, y j ^ r` iff at most one `y j` (`j ∈ u`) is nonzero. -/
theorem result_norm_monotonicity_b_8_rpow_sum_eq_iff {ι : Type*} (u : Finset ι) {y : ι → ℝ}
    (hy : ∀ j ∈ u, 0 ≤ y j) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (∑ j ∈ u, y j) ^ r = ∑ j ∈ u, y j ^ r ↔ ∀ i ∈ u, ∀ j ∈ u, i ≠ j → y i * y j = 0 := by
  classical
  have strict2 : ∀ a b : ℝ, 0 < a → 0 < b → (a + b) ^ r < a ^ r + b ^ r := by
    intro a b ha hb
    have hc : 0 < a + b := add_pos ha hb
    have e : ∀ z : ℝ, 0 < z → z ^ r = z * z ^ (r - 1) := fun z hz => by
      have h := Real.rpow_add hz 1 (r - 1)
      rw [Real.rpow_one, show (1 : ℝ) + (r - 1) = r by ring] at h
      exact h
    have h1 : (a + b) ^ (r - 1) < a ^ (r - 1) :=
      Real.rpow_lt_rpow_of_neg ha (by linarith) (by linarith)
    have h2 : (a + b) ^ (r - 1) < b ^ (r - 1) :=
      Real.rpow_lt_rpow_of_neg hb (by linarith) (by linarith)
    rw [e a ha, e b hb, e (a + b) hc, add_mul]
    linarith [mul_lt_mul_of_pos_left h1 ha, mul_lt_mul_of_pos_left h2 hb]
  constructor
  · intro h i hi j hj hij
    by_contra hne
    have hyi : 0 < y i := lt_of_le_of_ne (hy i hi) (fun e => hne (by rw [← e, zero_mul]))
    have hyj : 0 < y j := lt_of_le_of_ne (hy j hj) (fun e => hne (by rw [← e, mul_zero]))
    have hjmem : j ∈ u.erase i := Finset.mem_erase.mpr ⟨fun e => hij e.symm, hj⟩
    have hrest : ∀ l ∈ u.erase i, 0 ≤ y l := fun l hl => hy l (Finset.mem_of_mem_erase hl)
    have hB : 0 < ∑ l ∈ u.erase i, y l :=
      lt_of_lt_of_le hyj (Finset.single_le_sum hrest hjmem)
    have hcr := result_lo_ve_s_cr_le_one (u.erase i) y hr0 hr1.le
    have hsumabs : ∑ l ∈ u.erase i, |y l| ^ r = ∑ l ∈ u.erase i, y l ^ r :=
      Finset.sum_congr rfl fun l hl => by rw [abs_of_nonneg (hrest l hl)]
    rw [abs_of_nonneg (Finset.sum_nonneg hrest), hsumabs] at hcr
    have hlt := strict2 (y i) _ hyi hB
    rw [Finset.add_sum_erase u y hi] at hlt
    rw [← Finset.add_sum_erase u (fun l => y l ^ r) hi] at h
    linarith
  · intro h
    by_cases hall : ∀ j ∈ u, y j = 0
    · rw [Finset.sum_eq_zero hall, Real.zero_rpow hr0.ne']
      exact (Finset.sum_eq_zero fun j hj => by rw [hall j hj, Real.zero_rpow hr0.ne']).symm
    · simp only [not_forall, exists_prop] at hall
      obtain ⟨k, hk, hyk⟩ := hall
      have hother : ∀ j ∈ u, j ≠ k → y j = 0 := fun j hj hjk =>
        (mul_eq_zero.mp (h k hk j hj (Ne.symm hjk))).resolve_left hyk
      rw [Finset.sum_eq_single_of_mem k hk hother,
        Finset.sum_eq_single_of_mem k hk fun j hj hjk => by
          rw [hother j hj hjk, Real.zero_rpow hr0.ne']]

/-- ECON Result (Norm Monotonicity B.8).
Equality case: for `0 < t < s`,
`(∑ j ∈ u, |x j| ^ s) ^ (1 / s) = (∑ j ∈ u, |x j| ^ t) ^ (1 / t)` iff at most one coordinate
`x j` (`j ∈ u`) is nonzero. -/
theorem result_norm_monotonicity_b_8_eq_iff {ι : Type*} (u : Finset ι) (x : ι → ℝ) {t s : ℝ}
    (ht : 0 < t) (hts : t < s) :
    (∑ j ∈ u, |x j| ^ s) ^ (1 / s) = (∑ j ∈ u, |x j| ^ t) ^ (1 / t) ↔
      ∀ i ∈ u, ∀ j ∈ u, i ≠ j → x i * x j = 0 := by
  have hs : 0 < s := ht.trans hts
  have hsne : s ≠ 0 := hs.ne'
  have htne : t ≠ 0 := ht.ne'
  have hy : ∀ j ∈ u, 0 ≤ |x j| ^ s := fun j _ => Real.rpow_nonneg (abs_nonneg _) _
  have hA : 0 ≤ ∑ j ∈ u, |x j| ^ s := Finset.sum_nonneg hy
  have hC : 0 ≤ ∑ j ∈ u, |x j| ^ t :=
    Finset.sum_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg _) _
  have hpow : ∀ j, (|x j| ^ s) ^ (t / s) = |x j| ^ t := fun j => by
    rw [← Real.rpow_mul (abs_nonneg _), show s * (t / s) = t by field_simp]
  rw [← Real.rpow_left_inj (Real.rpow_nonneg hA _) (Real.rpow_nonneg hC _) htne,
    ← Real.rpow_mul hA, ← Real.rpow_mul hC, show (1 / s) * t = t / s by ring,
    show (1 / t) * t = (1 : ℝ) by field_simp, Real.rpow_one]
  rw [show (∑ j ∈ u, |x j| ^ t) = ∑ j ∈ u, (|x j| ^ s) ^ (t / s) from
    Finset.sum_congr rfl fun j _ => (hpow j).symm]
  rw [result_norm_monotonicity_b_8_rpow_sum_eq_iff u hy (div_pos ht hs)
    ((div_lt_one hs).mpr hts)]
  refine forall₂_congr fun i _ => forall₂_congr fun j _ => imp_congr_right fun _ => ?_
  rw [← Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
    Real.rpow_eq_zero (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hsne, ← abs_mul, abs_eq_zero]

/-! ### Section B.2: Inequalities for Vectors (`B.9`-`B.14`) -/

/-- ECON Result (Triangle Inequality B.9).
Euclidean norm bounded above by the `ℓ₁` coordinate sum: for `a : EuclideanSpace ℝ (Fin m)`,
`‖a‖ ≤ ∑ j : Fin m, |a j|`. -/
theorem result_triangle_inequality_b_9 {m : ℕ} (a : EuclideanSpace ℝ (Fin m)) :
    ‖a‖ ≤ ∑ j : Fin m, |a j| :=
  Hansen_PSE.Ch04.theorem_4_18 a

/-- ECON Result (Triangle Inequality B.9).
Companion reverse bound: `∑ j, |a j| ≤ √m * ‖a‖`. -/
theorem result_triangle_inequality_b_9_reverse {m : ℕ} (a : EuclideanSpace ℝ (Fin m)) :
    ∑ j : Fin m, |a j| ≤ Real.sqrt m * ‖a‖ := by
  refine (sq_le_sq₀ (Finset.sum_nonneg fun j _ => abs_nonneg (a j))
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg a))).mp ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), EuclideanSpace.norm_sq_eq]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin m => (1 : ℝ))
    (fun j => |a j|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h
  simpa only [Real.norm_eq_abs] using h

/-- ECON Result (Triangle Inequality B.9).
Equality case: `‖a‖ = ∑ j, |a j|` iff at most one coordinate of `a` is nonzero. -/
theorem result_triangle_inequality_b_9_eq_iff {m : ℕ} (a : EuclideanSpace ℝ (Fin m)) :
    ‖a‖ = ∑ j : Fin m, |a j| ↔ ∀ i j : Fin m, i ≠ j → a i * a j = 0 := by
  have hS : 0 ≤ ∑ j : Fin m, |a j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  have e : ∀ u v : ℝ, u = u + v ↔ v = 0 := fun u v => by
    constructor <;> intro h <;> linarith
  rw [← sq_eq_sq₀ (norm_nonneg a) hS, EuclideanSpace.norm_sq_eq, sq, Finset.sum_mul_sum]
  have hdiag : ∀ i : Fin m, ∑ j : Fin m, |a i| * |a j| =
      ‖a i‖ ^ 2 + ∑ j ∈ Finset.univ.erase i, |a i| * |a j| := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Real.norm_eq_abs, sq]
  simp_rw [hdiag]
  rw [Finset.sum_add_distrib, e, Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))]
  refine ⟨fun h i j hij => ?_, fun h i _ => ?_⟩
  · have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      mul_nonneg (abs_nonneg (a i)) (abs_nonneg (a j)))).mp (h i (Finset.mem_univ i)) j
      (Finset.mem_erase.mpr ⟨fun e => hij e.symm, Finset.mem_univ j⟩)
    rw [← abs_mul, abs_eq_zero] at hi
    exact hi
  · refine Finset.sum_eq_zero fun j hj => ?_
    rw [← abs_mul, abs_eq_zero]
    exact h i j (fun e => (Finset.mem_erase.mp hj).1 e.symm)

/-- ECON Result (c2 Inequality B.10).
`c₂` inequality on `EuclideanSpace ℝ (Fin m)`: `‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2`. -/
theorem result_c2_inequality_b_10 {m : ℕ} (a b : EuclideanSpace ℝ (Fin m)) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have hp := parallelogram_law_with_norm ℝ a b
  have hsub : 0 ≤ ‖a - b‖ ^ 2 := sq_nonneg _
  nlinarith

/-- ECON Result (c2 Inequality B.10).
Dot-product form of the `c₂` inequality on `Fin m → ℝ`:
`(a + b) ⬝ᵥ (a + b) ≤ 2 * (a ⬝ᵥ a) + 2 * (b ⬝ᵥ b)`. -/
theorem result_c2_inequality_b_10_dotProduct {m : ℕ} (a b : Fin m → ℝ) :
    (a + b) ⬝ᵥ (a + b) ≤ 2 * (a ⬝ᵥ a) + 2 * (b ⬝ᵥ b) := by
  simp only [dotProduct, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (a i - b i)]

/-- ECON Result (c2 Inequality B.10).
Equality case: `‖a + b‖ ^ 2 = 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2` iff `a = b`. -/
theorem result_c2_inequality_b_10_eq_iff {m : ℕ} (a b : EuclideanSpace ℝ (Fin m)) :
    ‖a + b‖ ^ 2 = 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 ↔ a = b := by
  have hp := parallelogram_law_with_norm ℝ a b
  constructor
  · intro h
    have h0 : ‖a - b‖ ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h0))
  · rintro rfl
    rw [← two_smul ℝ a, norm_smul, Real.norm_eq_abs, abs_two]
    ring

/-- ECON Result (Hölder's Inequality B.11).
Hölder's inequality for finite vectors/sums: for conjugate exponents `p.HolderConjugate q`
(`p > 1`, `q > 1`, `1 / p + 1 / q = 1`),
`|∑ j ∈ s, a j * b j| ≤ (∑ j ∈ s, |a j| ^ p) ^ (1 / p) * (∑ j ∈ s, |b j| ^ q) ^ (1 / q)`. -/
theorem result_h_lder_s_inequality {ι : Type*} (s : Finset ι) {p q : ℝ}
    (hpq : p.HolderConjugate q) (a b : ι → ℝ) :
    |∑ j ∈ s, a j * b j| ≤
      (∑ j ∈ s, |a j| ^ p) ^ (1 / p) * (∑ j ∈ s, |b j| ^ q) ^ (1 / q) := by
  calc |∑ j ∈ s, a j * b j|
      ≤ ∑ j ∈ s, |a j * b j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ s, |a j| * |b j| := by
        refine Finset.sum_congr rfl fun j _ => abs_mul (a j) (b j)
    _ ≤ (∑ j ∈ s, |(|a j|)| ^ p) ^ (1 / p) * (∑ j ∈ s, |(|b j|)| ^ q) ^ (1 / q) :=
        Real.inner_le_Lp_mul_Lq s (fun j => |a j|) (fun j => |b j|) hpq
    _ = (∑ j ∈ s, |a j| ^ p) ^ (1 / p) * (∑ j ∈ s, |b j| ^ q) ^ (1 / q) := by
        simp only [abs_abs]

/-- ECON Result (Hölder's Inequality B.11).
Dot-product specialization of Hölder's inequality on `Fin m → ℝ`:
`|a ⬝ᵥ b| ≤ (∑ j : Fin m, |a j| ^ p) ^ (1 / p) * (∑ j : Fin m, |b j| ^ q) ^ (1 / q)`. -/
theorem result_h_lder_s_inequality_dotProduct {m : ℕ} {p q : ℝ}
    (hpq : p.HolderConjugate q) (a b : Fin m → ℝ) :
    |a ⬝ᵥ b| ≤ (∑ j : Fin m, |a j| ^ p) ^ (1 / p) * (∑ j : Fin m, |b j| ^ q) ^ (1 / q) :=
  result_h_lder_s_inequality Finset.univ hpq a b

/-- ECON Result (Hölder's Inequality B.11).
Boundary pair `p = 1`, `q = ∞`: `|∑ j ∈ s, a j * b j| ≤ (∑ j ∈ s, |a j|) * max_{j ∈ s} |b j|`. -/
theorem result_h_lder_s_inequality_one_top {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (a b : ι → ℝ) :
    |∑ j ∈ s, a j * b j| ≤ (∑ j ∈ s, |a j|) * s.sup' hs (fun j => |b j|) := by
  calc |∑ j ∈ s, a j * b j|
      ≤ ∑ j ∈ s, |a j * b j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ s, |a j| * |b j| := Finset.sum_congr rfl fun j _ => abs_mul _ _
    _ ≤ ∑ j ∈ s, |a j| * s.sup' hs (fun j => |b j|) :=
        Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun j => |b j|) hj) (abs_nonneg _)
    _ = (∑ j ∈ s, |a j|) * s.sup' hs (fun j => |b j|) := by rw [Finset.sum_mul]

/-- ECON Result (Schwarz Inequality B.12).
Cauchy-Schwarz inequality on `EuclideanSpace ℝ (Fin m)`: `|⟪a, b⟫| ≤ ‖a‖ * ‖b‖`. -/
theorem result_schwarz_inequality_b_12 {m : ℕ} (a b : EuclideanSpace ℝ (Fin m)) :
    |⟪a, b⟫| ≤ ‖a‖ * ‖b‖ :=
  abs_real_inner_le_norm a b

/-- ECON Result (Schwarz Inequality B.12).
Equality case: `|⟪a, b⟫| = ‖a‖ * ‖b‖` iff `a = 0` or `b = c • a` for some real `c`. -/
theorem result_schwarz_inequality_b_12_eq_iff {m : ℕ} (a b : EuclideanSpace ℝ (Fin m)) :
    |⟪a, b⟫| = ‖a‖ * ‖b‖ ↔ a = 0 ∨ ∃ c : ℝ, b = c • a := by
  rw [← Real.norm_eq_abs]
  exact (norm_inner_eq_norm_tfae ℝ a b).out 1 3

/-- ECON Result (Minkowski's Inequality B.13).
Minkowski's `ℓ_p` triangle inequality for finite vectors: for `1 ≤ p`,
`(∑ j ∈ s, |a j + b j| ^ p) ^ (1 / p) ≤ (∑ j ∈ s, |a j| ^ p) ^ (1 / p) + (∑ j ∈ s, |b j| ^ p) ^ (1 / p)`. -/
theorem result_minkowski_s_inequality_b {ι : Type*} (s : Finset ι) {p : ℝ} (hp : 1 ≤ p)
    (a b : ι → ℝ) :
    (∑ j ∈ s, |a j + b j| ^ p) ^ (1 / p) ≤
      (∑ j ∈ s, |a j| ^ p) ^ (1 / p) + (∑ j ∈ s, |b j| ^ p) ^ (1 / p) :=
  Real.Lp_add_le s a b hp

/-- ECON Result (Minkowski's Inequality B.13).
The `p = ∞` counterpart: `max_j |a j + b j| ≤ max_j |a j| + max_j |b j|`. -/
theorem result_minkowski_s_inequality_b_top {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (a b : ι → ℝ) :
    s.sup' hs (fun j => |a j + b j|) ≤
      s.sup' hs (fun j => |a j|) + s.sup' hs (fun j => |b j|) :=
  Finset.sup'_le hs _ fun j hj => (abs_add_le (a j) (b j)).trans
    (add_le_add (Finset.le_sup' (fun j => |a j|) hj) (Finset.le_sup' (fun j => |b j|) hj))

/-- ECON Result (Triangle Inequality B.14).
Euclidean vector triangle inequality: `‖a + b‖ ≤ ‖a‖ + ‖b‖`. -/
theorem result_triangle_inequality_b_14 {m : ℕ} (a b : EuclideanSpace ℝ (Fin m)) :
    ‖a + b‖ ≤ ‖a‖ + ‖b‖ :=
  norm_add_le a b

/-- ECON Result (Triangle Inequality B.14).
Equality case: `‖a + b‖ = ‖a‖ + ‖b‖` iff `a = 0` or `b = c • a` for some `c ≥ 0`. -/
theorem result_triangle_inequality_b_14_eq_iff {m : ℕ} (a b : EuclideanSpace ℝ (Fin m)) :
    ‖a + b‖ = ‖a‖ + ‖b‖ ↔ a = 0 ∨ ∃ c : ℝ, 0 ≤ c ∧ b = c • a := by
  rw [norm_add_eq_iff_real]
  constructor
  · intro h
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
      refine ⟨‖b‖ / ‖a‖, div_nonneg (norm_nonneg b) (norm_nonneg a), ?_⟩
      rw [div_eq_inv_mul, mul_smul, h, smul_smul, inv_mul_cancel₀ hna, one_smul]
  · rintro (rfl | ⟨c, hc, rfl⟩)
    · simp
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, smul_smul, mul_comm]

/-! ### Section B.3: Inequalities for Matrices (`B.15`-`B.21`) -/

private theorem spectral_decomp_real {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix n n ℝ) *
      Matrix.diagonal hA.eigenvalues *
      (hA.eigenvectorUnitary : Matrix n n ℝ)ᵀ := by
  have hspec := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  have hcast : (RCLike.ofReal ∘ hA.eigenvalues : n → ℝ) = hA.eigenvalues := rfl
  rwa [hcast, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hspec

private theorem unitary_transpose_mul_self_real {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℝ) :
    (U : Matrix n n ℝ)ᵀ * (U : Matrix n n ℝ) = 1 := by
  have h := Unitary.coe_star_mul_self U
  rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h

private theorem unitary_mul_transpose_self_real {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℝ) :
    (U : Matrix n n ℝ) * (U : Matrix n n ℝ)ᵀ = 1 := by
  have h : (U : Matrix n n ℝ) * star (U : Matrix n n ℝ) = 1 := Unitary.coe_mul_star_self U
  rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h

private theorem unitary_col_dot_self {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℝ) (k : n) :
    (fun i => (U : Matrix n n ℝ) i k) ⬝ᵥ (fun i => (U : Matrix n n ℝ) i k) = 1 := by
  have h := congr_fun (congr_fun (unitary_transpose_mul_self_real U) k) k
  simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct] using h

private theorem rayleigh_bounds_real {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (b : n → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues * (b ⬝ᵥ b) ≤ b ⬝ᵥ (A *ᵥ b) ∧
      b ⬝ᵥ (A *ᵥ b) ≤ Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues * (b ⬝ᵥ b) := by
  let U : Matrix n n ℝ := (hA.eigenvectorUnitary : Matrix n n ℝ)
  let c : n → ℝ := Uᵀ *ᵥ b
  have hc_norm : c ⬝ᵥ c = b ⬝ᵥ b := by
    calc c ⬝ᵥ c
        = (b ᵥ* U) ⬝ᵥ (Uᵀ *ᵥ b) := by dsimp [c]; rw [Matrix.mulVec_transpose]
      _ = b ⬝ᵥ (U *ᵥ (Uᵀ *ᵥ b)) := (Matrix.dotProduct_mulVec b U (Uᵀ *ᵥ b)).symm
      _ = b ⬝ᵥ ((U * Uᵀ) *ᵥ b) := by rw [Matrix.mulVec_mulVec]
      _ = b ⬝ᵥ b := by
          rw [show U * Uᵀ = 1 from unitary_mul_transpose_self_real hA.eigenvectorUnitary,
            Matrix.one_mulVec]
  have hquad : b ⬝ᵥ (A *ᵥ b) = ∑ i : n, hA.eigenvalues i * (c i * c i) := by
    conv_lhs => rw [spectral_decomp_real hA]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    change c ⬝ᵥ (Matrix.diagonal hA.eigenvalues *ᵥ c) = _
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hc_sum : b ⬝ᵥ b = ∑ i : n, c i * c i := by
    rw [← hc_norm]
    rfl
  rw [hquad, hc_sum, Finset.mul_sum, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun i _ => ?_, Finset.sum_le_sum fun i _ => ?_⟩
  · exact mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) (mul_self_nonneg _)
  · exact mul_le_mul_of_nonneg_right (Finset.le_sup' _ (Finset.mem_univ i)) (mul_self_nonneg _)

private theorem trace_mul_psd_decomp {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) {B : Matrix n n ℝ} (hB : B.PosSemidef) :
    (A * B).trace =
      ∑ k : n, hB.isHermitian.eigenvalues k *
        ((fun i => (hB.isHermitian.eigenvectorUnitary : Matrix n n ℝ) i k) ⬝ᵥ
          (A *ᵥ fun i => (hB.isHermitian.eigenvectorUnitary : Matrix n n ℝ) i k)) := by
  let U : Matrix n n ℝ := (hB.isHermitian.eigenvectorUnitary : Matrix n n ℝ)
  let μ : n → ℝ := hB.isHermitian.eigenvalues
  have hB_eq : B = U * Matrix.diagonal μ * Uᵀ := spectral_decomp_real hB.isHermitian
  calc (A * B).trace
      = (A * (U * Matrix.diagonal μ * Uᵀ)).trace := by rw [hB_eq]
    _ = (Uᵀ * (A * (U * Matrix.diagonal μ))).trace := by
        rw [← Matrix.mul_assoc A (U * Matrix.diagonal μ) Uᵀ, Matrix.trace_mul_comm]
    _ = ((Uᵀ * A * U) * Matrix.diagonal μ).trace := by
        simp only [Matrix.mul_assoc]
    _ = ∑ k : n, (Uᵀ * A * U) k k * μ k := by
        simp [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]
    _ = ∑ k : n, μ k * ((fun i => U i k) ⬝ᵥ (A *ᵥ fun i => U i k)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_comm]
        congr 1
        simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
          Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring

section FrobeniusMatrixInequalities
open scoped Matrix.Norms.Frobenius

private theorem frob_sq_eq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, (A i j) ^ 2 := by
  have hnn : 0 ≤ ∑ i : m, ∑ j : n, (A i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Matrix.frobenius_norm_def]
  have h1 : (∑ i : m, ∑ j : n, ‖A i j‖ ^ (2 : ℝ)) = ∑ i : m, ∑ j : n, (A i j) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]
  rw [h1, ← Real.sqrt_eq_rpow, Real.sq_sqrt hnn]

/-- ECON Result (Schwarz Matrix Inequality B.15).
Submultiplicativity of the Frobenius matrix norm for rectangular real matrices
`A : Matrix m k ℝ` and `B : Matrix k n ℝ`: `‖A * B‖ ≤ ‖A‖ * ‖B‖`. -/
theorem result_schwarz_matrix_inequality_b_frobenius {m k n : Type*}
    [Fintype m] [Fintype k] [Fintype n]
    (A : Matrix m k ℝ) (B : Matrix k n ℝ) :
    ‖A * B‖ ≤ ‖A‖ * ‖B‖ :=
  Matrix.frobenius_norm_mul A B

/-- ECON Result (Triangle Inequality B.16).
Triangle inequality for the Frobenius matrix norm: `‖A + B‖ ≤ ‖A‖ + ‖B‖`. -/
theorem result_triangle_inequality_b_16_frobenius {m k : Type*} [Fintype m] [Fintype k]
    (A B : Matrix m k ℝ) :
    ‖A + B‖ ≤ ‖A‖ + ‖B‖ :=
  norm_add_le A B

/-- ECON Result (Strong Schwarz Matrix Inequality B.19).
Mixed spectral-Frobenius submultiplicativity: for conformable matrices `A : Matrix m k ℝ` and
`B : Matrix k n ℝ`, `‖A * B‖_F ≤ ‖A‖_op * ‖B‖_F`, where `‖·‖` is the Frobenius norm and
`‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖` is definitionally the `L²` operator (spectral)
norm of `A`. -/
theorem result_strong_schwarz_matrix_inequality {m k n : Type*}
    [Fintype m] [Fintype k] [Fintype n] [DecidableEq m] [DecidableEq k]
    (A : Matrix m k ℝ) (B : Matrix k n ℝ) :
    ‖A * B‖ ≤ ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ * ‖B‖ := by
  set opA : ℝ := ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖
  refine (sq_le_sq₀ (norm_nonneg (A * B)) (mul_nonneg (norm_nonneg _) (norm_nonneg B))).mp ?_
  rw [frob_sq_eq (A * B), mul_pow, frob_sq_eq B,
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ),
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun r j => (B r j) ^ 2),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  let bj : EuclideanSpace ℝ k := WithLp.toLp 2 (fun r => B r j)
  have hcol : ‖(Matrix.toEuclideanLin A).toContinuousLinearMap bj‖ ≤ opA * ‖bj‖ :=
    ContinuousLinearMap.le_opNorm _ bj
  have hcol_sq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg bj))).mpr hcol
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq] at hcol_sq
  convert hcol_sq using 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    change ((A * B) i j) ^ 2 = ‖((Matrix.toEuclideanLin A) bj) i‖ ^ 2
    rw [Real.norm_eq_abs, sq_abs]
    simp [Matrix.mul_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, bj]
  · congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    change (B r j) ^ 2 = ‖B r j‖ ^ 2
    rw [Real.norm_eq_abs, sq_abs]

/-- ECON Result (Norm Equivalence B.20).
Equivalence of the spectral (`L²` operator) and Frobenius norms for `A : Matrix m k ℝ`:
`‖A‖_op ≤ ‖A‖_F ≤ √(rank A) * ‖A‖_op`. -/
theorem result_norm_equivalence_b_20 {m k : Type*} [Fintype m] [Fintype k]
    [DecidableEq m] [DecidableEq k] (A : Matrix m k ℝ) :
    ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ ≤ ‖A‖ ∧
      ‖A‖ ≤ Real.sqrt (A.rank : ℝ) * ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ := by
  let T : EuclideanSpace ℝ k →L[ℝ] EuclideanSpace ℝ m :=
    (Matrix.toEuclideanLin A).toContinuousLinearMap
  change ‖T‖ ≤ ‖A‖ ∧ ‖A‖ ≤ Real.sqrt (A.rank : ℝ) * ‖T‖
  refine ⟨?_, ?_⟩
  · refine T.opNorm_le_bound (norm_nonneg A) fun x => ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg A) (norm_nonneg x))).mp ?_
    rw [EuclideanSpace.norm_sq_eq, mul_pow, frob_sq_eq A, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have hTx : (T x) i = ∑ j : k, A i j * x j := by
      simp [T, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [Real.norm_eq_abs, sq_abs, hTx]
    let ai : EuclideanSpace ℝ k := WithLp.toLp 2 (fun j => A i j)
    have hcs : |⟪ai, x⟫| ≤ ‖ai‖ * ‖x‖ := abs_real_inner_le_norm ai x
    have hcs_sq := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg ai) (norm_nonneg x))).mpr hcs
    rw [sq_abs, mul_pow, EuclideanSpace.norm_sq_eq, PiLp.inner_apply] at hcs_sq
    convert hcs_sq using 1
    · congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      change A i j * x j = x j * A i j
      ring
    · congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      change (A i j) ^ 2 = ‖A i j‖ ^ 2
      rw [Real.norm_eq_abs, sq_abs]
  · let G : Matrix k k ℝ := Aᵀ * A
    have hG_psd : G.PosSemidef := by
      simpa only [G, conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self A
    have hG : G.IsHermitian := hG_psd.isHermitian
    let TG : EuclideanSpace ℝ k →L[ℝ] EuclideanSpace ℝ k :=
      (Matrix.toEuclideanLin G).toContinuousLinearMap
    have hG_op : ‖TG‖ = ‖T‖ ^ 2 := by
      have h := Matrix.l2_opNorm_conjTranspose_mul_self A
      rw [conjTranspose_eq_transpose_of_trivial, ← sq] at h
      exact h
    have heig_le : ∀ j : k, hG.eigenvalues j ≤ ‖T‖ ^ 2 := fun j => by
      let uj : EuclideanSpace ℝ k := hG.eigenvectorBasis j
      have huj_norm : ‖uj‖ = 1 := hG.eigenvectorBasis.orthonormal.1 j
      have hmul : ‖TG uj‖ ≤ ‖TG‖ * ‖uj‖ := ContinuousLinearMap.le_opNorm TG uj
      have hev : TG uj = (hG.eigenvalues j) • uj := by
        ext i
        simpa [TG, Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
          congr_fun (hG.mulVec_eigenvectorBasis j) i
      rw [hev, norm_smul, huj_norm, mul_one, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (hG_psd.eigenvalues_nonneg j), hG_op] at hmul
      exact hmul
    have htrG : ‖A‖ ^ 2 = ∑ j : k, hG.eigenvalues j := by
      rw [frob_sq_eq A]
      have htr1 : G.trace = ∑ i : m, ∑ j : k, (A i j) ^ 2 := by
        rw [Finset.sum_comm]
        simp [G, Matrix.trace, Matrix.diag, Matrix.mul_apply, sq]
      have htr2 : G.trace = ∑ j : k, hG.eigenvalues j := by
        simpa using hG.trace_eq_sum_eigenvalues
      linarith
    let S : Finset k := Finset.univ.filter fun j => hG.eigenvalues j ≠ 0
    have hsum_S : (∑ j : k, hG.eigenvalues j) = ∑ j ∈ S, hG.eigenvalues j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj => ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
      exact hj
    have hcard_S : (#S : ℝ) = (A.rank : ℝ) := by
      have hc : #S = Fintype.card {j : k // hG.eigenvalues j ≠ 0} := by
        simpa [S] using (Fintype.card_subtype (fun j : k => hG.eigenvalues j ≠ 0)).symm
      rw [hc, ← hG.rank_eq_card_non_zero_eigs, Matrix.rank_transpose_mul_self]
    refine (sq_le_sq₀ (norm_nonneg A) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg T))).mp ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), htrG, hsum_S, ← hcard_S]
    calc ∑ j ∈ S, hG.eigenvalues j
        ≤ ∑ _j ∈ S, ‖T‖ ^ 2 := Finset.sum_le_sum fun j _ => heig_le j
      _ = (#S : ℝ) * ‖T‖ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]

end FrobeniusMatrixInequalities

section SpectralMatrixInequalities
open scoped Matrix.Norms.L2Operator

/-- ECON Result (Schwarz Matrix Inequality B.15).
Submultiplicativity of the spectral (`L²` operator) matrix norm for rectangular real matrices
`A : Matrix m k ℝ` and `B : Matrix k n ℝ`: `‖A * B‖ ≤ ‖A‖ * ‖B‖`. -/
theorem result_schwarz_matrix_inequality_b_spectral {m k n : Type*}
    [Fintype m] [Fintype k] [Fintype n] [DecidableEq m] [DecidableEq k] [DecidableEq n]
    (A : Matrix m k ℝ) (B : Matrix k n ℝ) :
    ‖A * B‖ ≤ ‖A‖ * ‖B‖ :=
  Matrix.l2_opNorm_mul A B

/-- ECON Result (Triangle Inequality B.16).
Triangle inequality for the spectral (`L²` operator) matrix norm: `‖A + B‖ ≤ ‖A‖ + ‖B‖`. -/
theorem result_triangle_inequality_b_16_spectral {m k : Type*}
    [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]
    (A B : Matrix m k ℝ) :
    ‖A + B‖ ≤ ‖A‖ + ‖B‖ :=
  norm_add_le A B

private theorem abs_quad_le_opNorm {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (b : n → ℝ) :
    |b ⬝ᵥ (A *ᵥ b)| ≤ ‖A‖ * (b ⬝ᵥ b) := by
  let x : EuclideanSpace ℝ n := WithLp.toLp 2 b
  have hinner : ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A x⟫ = b ⬝ᵥ (A *ᵥ b) :=
    Matrix.inner_toEuclideanCLM A x x
  have hnorm_sq : ‖x‖ * ‖x‖ = b ⬝ᵥ b := by
    rw [← sq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ‖b i‖ ^ 2 = b i * b i
    rw [Real.norm_eq_abs, sq_abs, sq]
  calc |b ⬝ᵥ (A *ᵥ b)|
      = |⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A x⟫| := by rw [hinner]
    _ ≤ ‖x‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A x‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = ‖A‖ * (‖x‖ * ‖x‖) := by rw [Matrix.l2_opNorm_toEuclideanCLM]; ring
    _ = ‖A‖ * (b ⬝ᵥ b) := by rw [hnorm_sq]

/-- ECON Result (Quadratic Inequality B.18).
Spectral-norm quadratic inequality valid for any square real matrix `A` (no symmetry required):
`|b ⬝ᵥ (A *ᵥ b)| ≤ ‖A‖ * (b ⬝ᵥ b)` and `b ⬝ᵥ (A *ᵥ b) ≤ ‖A‖ * (b ⬝ᵥ b)`. -/
theorem result_quadratic_inequality_b_18 {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (b : n → ℝ) :
    b ⬝ᵥ (A *ᵥ b) ≤ ‖A‖ * (b ⬝ᵥ b) ∧ |b ⬝ᵥ (A *ᵥ b)| ≤ ‖A‖ * (b ⬝ᵥ b) :=
  ⟨(le_abs_self _).trans (abs_quad_le_opNorm A b), abs_quad_le_opNorm A b⟩

/-- ECON Result (Quadratic Inequality B.18).
Two-sided Rayleigh-Ritz eigenvalue sandwich for a symmetric (`IsHermitian`) matrix `A` on a
nonempty index set `n`: `λ_min(A) * (b ⬝ᵥ b) ≤ b ⬝ᵥ (A *ᵥ b) ≤ λ_max(A) * (b ⬝ᵥ b)`. -/
theorem result_quadratic_inequality_b_18_symmetric {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsHermitian) (b : n → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues * (b ⬝ᵥ b) ≤ b ⬝ᵥ (A *ᵥ b) ∧
      b ⬝ᵥ (A *ᵥ b) ≤ Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues * (b ⬝ᵥ b) :=
  rayleigh_bounds_real hA b

/-- ECON Result (Quadratic Inequality B.18).
Equality case of the Rayleigh-Ritz sandwich for symmetric `A`: `b ⬝ᵥ (A *ᵥ b) = λ_max(A) * (b ⬝ᵥ b)`
iff `A *ᵥ b = λ_max(A) • b`, and `b ⬝ᵥ (A *ᵥ b) = λ_min(A) * (b ⬝ᵥ b)` iff `A *ᵥ b = λ_min(A) • b`. -/
theorem result_quadratic_inequality_b_18_symmetric_eq_iff {n : Type*} [Fintype n]
    [DecidableEq n] [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsHermitian) (b : n → ℝ) :
    (b ⬝ᵥ (A *ᵥ b) = Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues * (b ⬝ᵥ b) ↔
        A *ᵥ b = Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues • b) ∧
      (b ⬝ᵥ (A *ᵥ b) = Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues * (b ⬝ᵥ b) ↔
        A *ᵥ b = Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues • b) := by
  set M := Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues
  set L := Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues
  have hAt : Aᵀ = A := by
    have h := hA
    rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
  have hu : ∀ x : n → ℝ, x ⬝ᵥ ((M • (1 : Matrix n n ℝ) - A) *ᵥ x) =
      M * (x ⬝ᵥ x) - x ⬝ᵥ (A *ᵥ x) := fun x => by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
  have hl : ∀ x : n → ℝ, x ⬝ᵥ ((A - L • (1 : Matrix n n ℝ)) *ᵥ x) =
      x ⬝ᵥ (A *ᵥ x) - L * (x ⬝ᵥ x) := fun x => by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
  have hPu : (M • (1 : Matrix n n ℝ) - A).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
        Matrix.transpose_smul, Matrix.transpose_one, hAt]
    · have := (result_quadratic_inequality_b_18_symmetric hA x).2
      rw [star_trivial, hu]
      linarith
  have hPl : (A - L • (1 : Matrix n n ℝ)).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
        Matrix.transpose_smul, Matrix.transpose_one, hAt]
    · have := (result_quadratic_inequality_b_18_symmetric hA x).1
      rw [star_trivial, hl]
      linarith
  have hzu := hPu.dotProduct_mulVec_zero_iff (x := b)
  have hzl := hPl.dotProduct_mulVec_zero_iff (x := b)
  rw [star_trivial, hu, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    sub_eq_zero, sub_eq_zero] at hzu
  rw [star_trivial, hl, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    sub_eq_zero, sub_eq_zero] at hzl
  exact ⟨eq_comm.trans (hzu.trans eq_comm), hzl⟩

/-- ECON Result (Trace Inequality B.17).
Trace inequality for any square real matrix `A` (no symmetry required) and positive semidefinite
`B`: `(A * B).trace ≤ ‖A‖ * B.trace` and `|(A * B).trace| ≤ ‖A‖ * B.trace`. -/
theorem result_trace_inequality_b_17 {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) {B : Matrix n n ℝ} (hB : B.PosSemidef) :
    (A * B).trace ≤ ‖A‖ * B.trace ∧ |(A * B).trace| ≤ ‖A‖ * B.trace := by
  have habs : |(A * B).trace| ≤ ‖A‖ * B.trace := by
    let U := hB.isHermitian.eigenvectorUnitary
    let μ := hB.isHermitian.eigenvalues
    have htrB : B.trace = ∑ k : n, μ k := by
      simpa using hB.isHermitian.trace_eq_sum_eigenvalues
    rw [trace_mul_psd_decomp A hB, htrB, Finset.mul_sum]
    calc |∑ k : n, μ k * ((fun i => (U : Matrix n n ℝ) i k) ⬝ᵥ
            (A *ᵥ fun i => (U : Matrix n n ℝ) i k))|
        ≤ ∑ k : n, |μ k * ((fun i => (U : Matrix n n ℝ) i k) ⬝ᵥ
            (A *ᵥ fun i => (U : Matrix n n ℝ) i k))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : n, ‖A‖ * μ k := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hμ : 0 ≤ μ k := hB.eigenvalues_nonneg k
          rw [abs_mul, abs_of_nonneg hμ, mul_comm]
          have hq := abs_quad_le_opNorm A (fun i => (U : Matrix n n ℝ) i k)
          rw [unitary_col_dot_self U k, mul_one] at hq
          exact mul_le_mul_of_nonneg_right hq hμ
  exact ⟨(le_abs_self _).trans habs, habs⟩

/-- ECON Result (Trace Inequality B.17).
Two-sided eigenvalue trace inequality when `A` is symmetric (`A.IsHermitian`) and `B` is positive
semidefinite: `λ_min(A) * B.trace ≤ (A * B).trace ≤ λ_max(A) * B.trace`. -/
theorem result_trace_inequality_b_17_symmetric {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.PosSemidef) :
    Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues * B.trace ≤ (A * B).trace ∧
      (A * B).trace ≤ Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues * B.trace := by
  let U := hB.isHermitian.eigenvectorUnitary
  let μ := hB.isHermitian.eigenvalues
  have htrB : B.trace = ∑ k : n, μ k := by
    simpa using hB.isHermitian.trace_eq_sum_eigenvalues
  rw [trace_mul_psd_decomp A hB, htrB, Finset.mul_sum, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun k _ => ?_, Finset.sum_le_sum fun k _ => ?_⟩
  · have hμ : 0 ≤ μ k := hB.eigenvalues_nonneg k
    have hr := (rayleigh_bounds_real hA (fun i => (U : Matrix n n ℝ) i k)).1
    rw [unitary_col_dot_self U k, mul_one] at hr
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hr hμ
  · have hμ : 0 ≤ μ k := hB.eigenvalues_nonneg k
    have hr := (rayleigh_bounds_real hA (fun i => (U : Matrix n n ℝ) i k)).2
    rw [unitary_col_dot_self U k, mul_one] at hr
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hr hμ

/-- ECON Result (Strong Schwarz Matrix Inequality B.19).
The `L²` operator norm is invariant under transposition (rectangular real matrices). -/
theorem result_strong_schwarz_matrix_inequality_opNorm_transpose {k n : Type*}
    [Fintype k] [Fintype n] [DecidableEq k] [DecidableEq n] (B : Matrix k n ℝ) :
    ‖(Matrix.toEuclideanLin Bᵀ).toContinuousLinearMap‖ =
      ‖(Matrix.toEuclideanLin B).toContinuousLinearMap‖ := by
  have h : ‖Bᴴ‖ = ‖B‖ := Matrix.l2_opNorm_conjTranspose B
  rw [conjTranspose_eq_transpose_of_trivial] at h
  exact h

end SpectralMatrixInequalities

/-- ECON Result (Schwarz Matrix Inequality B.15).
Combined submultiplicativity `‖A * B‖ ≤ ‖A‖ * ‖B‖` for both the Frobenius norm
(`Matrix.frobeniusNormedAddCommGroup`) and the spectral (`L²` operator,
`Matrix.instL2OpNormedAddCommGroup`) norm on conformable rectangular matrices. -/
theorem result_schwarz_matrix_inequality_b {m k n : Type*}
    [Fintype m] [Fintype k] [Fintype n] [DecidableEq m] [DecidableEq k] [DecidableEq n]
    (A : Matrix m k ℝ) (B : Matrix k n ℝ) :
    @Norm.norm (Matrix m n ℝ) Matrix.frobeniusNormedAddCommGroup.toNorm (A * B) ≤
        @Norm.norm (Matrix m k ℝ) Matrix.frobeniusNormedAddCommGroup.toNorm A *
          @Norm.norm (Matrix k n ℝ) Matrix.frobeniusNormedAddCommGroup.toNorm B ∧
      @Norm.norm (Matrix m n ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm (A * B) ≤
        @Norm.norm (Matrix m k ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm A *
          @Norm.norm (Matrix k n ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm B :=
  ⟨result_schwarz_matrix_inequality_b_frobenius A B,
   result_schwarz_matrix_inequality_b_spectral A B⟩

/-- ECON Result (Triangle Inequality B.16).
Combined matrix triangle inequality `‖A + B‖ ≤ ‖A‖ + ‖B‖` for both the Frobenius norm and the
spectral (`L²` operator) norm. -/
theorem result_triangle_inequality_b_16 {m k : Type*}
    [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]
    (A B : Matrix m k ℝ) :
    @Norm.norm (Matrix m k ℝ) Matrix.frobeniusNormedAddCommGroup.toNorm (A + B) ≤
        @Norm.norm (Matrix m k ℝ) Matrix.frobeniusNormedAddCommGroup.toNorm A +
          @Norm.norm (Matrix m k ℝ) Matrix.frobeniusNormedAddCommGroup.toNorm B ∧
      @Norm.norm (Matrix m k ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm (A + B) ≤
        @Norm.norm (Matrix m k ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm A +
          @Norm.norm (Matrix m k ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm B :=
  ⟨result_triangle_inequality_b_16_frobenius A B,
   result_triangle_inequality_b_16_spectral A B⟩

section MatrixNormCompanions

open scoped Matrix.Norms.Frobenius

/-- ECON Result (Strong Schwarz Matrix Inequality B.19).
Companion right-hand form: `‖A * B‖_F ≤ ‖A‖_F * ‖B‖_op`. -/
theorem result_strong_schwarz_matrix_inequality_right {m k n : Type*}
    [Fintype m] [Fintype k] [Fintype n] [DecidableEq m] [DecidableEq k] [DecidableEq n]
    (A : Matrix m k ℝ) (B : Matrix k n ℝ) :
    ‖A * B‖ ≤ ‖A‖ * ‖(Matrix.toEuclideanLin B).toContinuousLinearMap‖ := by
  have h := result_strong_schwarz_matrix_inequality Bᵀ Aᵀ
  rw [← Matrix.transpose_mul, Matrix.frobenius_norm_transpose, Matrix.frobenius_norm_transpose,
    result_strong_schwarz_matrix_inequality_opNorm_transpose] at h
  rw [mul_comm]
  exact h

/-- ECON Result (Strong Schwarz Matrix Inequality B.19).
Two-sided form: `‖A * B‖_F ≤ min (‖A‖_op * ‖B‖_F) (‖A‖_F * ‖B‖_op)`. -/
theorem result_strong_schwarz_matrix_inequality_min {m k n : Type*}
    [Fintype m] [Fintype k] [Fintype n] [DecidableEq m] [DecidableEq k] [DecidableEq n]
    (A : Matrix m k ℝ) (B : Matrix k n ℝ) :
    ‖A * B‖ ≤ min (‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ * ‖B‖)
      (‖A‖ * ‖(Matrix.toEuclideanLin B).toContinuousLinearMap‖) :=
  le_min (result_strong_schwarz_matrix_inequality A B)
    (result_strong_schwarz_matrix_inequality_right A B)

/-- ECON Result (Norm Equivalence B.20).
Equality case of the left inequality: `‖A‖_op = ‖A‖_F ↔ rank A ≤ 1`. -/
theorem result_norm_equivalence_b_20_eq_iff_rank_le_one {m k : Type*} [Fintype m] [Fintype k]
    [DecidableEq m] [DecidableEq k] (A : Matrix m k ℝ) :
    ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ = ‖A‖ ↔ A.rank ≤ 1 := by
  let T : EuclideanSpace ℝ k →L[ℝ] EuclideanSpace ℝ m :=
    (Matrix.toEuclideanLin A).toContinuousLinearMap
  change ‖T‖ = ‖A‖ ↔ A.rank ≤ 1
  obtain ⟨h1, h2⟩ := result_norm_equivalence_b_20 A
  change ‖T‖ ≤ ‖A‖ at h1
  change ‖A‖ ≤ Real.sqrt (A.rank : ℝ) * ‖T‖ at h2
  constructor
  · intro heq
    by_contra hrank
    replace hrank := not_le.mp hrank
    let G : Matrix k k ℝ := Aᵀ * A
    have hG_psd : G.PosSemidef := by
      simpa only [G, conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self A
    have hG : G.IsHermitian := hG_psd.isHermitian
    have hfrob : ‖A‖ ^ 2 = ∑ i : m, ∑ j : k, (A i j) ^ 2 := by
      have hnn : 0 ≤ ∑ i : m, ∑ j : k, (A i j) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [Matrix.frobenius_norm_def]
      have h1' : (∑ i : m, ∑ j : k, ‖A i j‖ ^ (2 : ℝ)) = ∑ i : m, ∑ j : k, (A i j) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]
      rw [h1', ← Real.sqrt_eq_rpow, Real.sq_sqrt hnn]
    have htrG : ‖A‖ ^ 2 = ∑ j : k, hG.eigenvalues j := by
      rw [hfrob]
      have htr1 : G.trace = ∑ i : m, ∑ j : k, (A i j) ^ 2 := by
        rw [Finset.sum_comm]
        simp [G, Matrix.trace, Matrix.diag, Matrix.mul_apply, sq]
      have htr2 : G.trace = ∑ j : k, hG.eigenvalues j := by
        simpa using hG.trace_eq_sum_eigenvalues
      linarith
    let S : Finset k := Finset.univ.filter fun j => hG.eigenvalues j ≠ 0
    have hcard_S : #S = A.rank := by
      have hc : #S = Fintype.card {j : k // hG.eigenvalues j ≠ 0} := by
        simpa [S] using (Fintype.card_subtype (fun j : k => hG.eigenvalues j ≠ 0)).symm
      rw [hc, ← hG.rank_eq_card_non_zero_eigs, Matrix.rank_transpose_mul_self]
    have hS : 1 < #S := hcard_S ▸ hrank
    obtain ⟨jS, -⟩ := Finset.card_pos.mp (lt_trans zero_lt_one hS)
    have : Nonempty k := ⟨jS⟩
    set lmax : ℝ := Finset.univ.sup' Finset.univ_nonempty hG.eigenvalues with hlmax
    obtain ⟨j0, -, hj0⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hG.eigenvalues
    have hlmax_nn : 0 ≤ lmax := by rw [hlmax, hj0]; exact hG_psd.eigenvalues_nonneg j0
    have hTx : ∀ x : EuclideanSpace ℝ k, ‖T x‖ ≤ Real.sqrt lmax * ‖x‖ := by
      intro x
      have hq := (result_quadratic_inequality_b_18_symmetric hG x.ofLp).2
      have hTxi : ∀ i : m, (T x) i = (A *ᵥ x.ofLp) i := fun i => by
        simp [T, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      have hnTx : ‖T x‖ ^ 2 = x.ofLp ⬝ᵥ (G *ᵥ x.ofLp) := by
        rw [EuclideanSpace.norm_sq_eq]
        have hquad : x.ofLp ⬝ᵥ (G *ᵥ x.ofLp) = (A *ᵥ x.ofLp) ⬝ᵥ (A *ᵥ x.ofLp) := by
          calc x.ofLp ⬝ᵥ (G *ᵥ x.ofLp)
              = x.ofLp ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ x.ofLp)) := by rw [Matrix.mulVec_mulVec]
            _ = x.ofLp ⬝ᵥ ((A *ᵥ x.ofLp) ᵥ* A) := by rw [Matrix.mulVec_transpose]
            _ = (A *ᵥ x.ofLp) ⬝ᵥ (A *ᵥ x.ofLp) := by
                rw [dotProduct_comm, ← Matrix.dotProduct_mulVec]
        rw [hquad]
        simp only [dotProduct]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.norm_eq_abs, sq_abs, hTxi i, sq]
      have hnx : ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [dotProduct]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.norm_eq_abs, sq_abs, sq]
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
      rw [mul_pow, Real.sq_sqrt hlmax_nn, hnTx, hnx]
      exact hq
    have hT_le : ‖T‖ ≤ Real.sqrt lmax := T.opNorm_le_bound (Real.sqrt_nonneg _) hTx
    have hT_sq : ‖T‖ ^ 2 ≤ lmax := by
      have := pow_le_pow_left₀ (norm_nonneg T) hT_le 2
      rwa [Real.sq_sqrt hlmax_nn] at this
    obtain ⟨j1, hj1S, hj1ne⟩ := Finset.exists_mem_ne hS j0
    have hj1pos : 0 < hG.eigenvalues j1 := by
      have hne : hG.eigenvalues j1 ≠ 0 := by
        simpa [S] using hj1S
      exact lt_of_le_of_ne (hG_psd.eigenvalues_nonneg j1) (Ne.symm hne)
    have hpair : ∑ j ∈ ({j0, j1} : Finset k), hG.eigenvalues j ≤ ∑ j : k, hG.eigenvalues j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun j _ _ => hG_psd.eigenvalues_nonneg j)
    rw [Finset.sum_pair hj1ne.symm] at hpair
    have hTA : ‖T‖ ^ 2 = ‖A‖ ^ 2 := by rw [heq]
    linarith
  · intro hr
    refine le_antisymm h1 ?_
    have hs : Real.sqrt (A.rank : ℝ) ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hr)
    calc ‖A‖ ≤ Real.sqrt (A.rank : ℝ) * ‖T‖ := h2
      _ ≤ 1 * ‖T‖ := mul_le_mul_of_nonneg_right hs (norm_nonneg _)
      _ = ‖T‖ := one_mul _

/-- ECON Result (Norm Equivalence B.20).
Equality case of the right inequality: `‖A‖_F = √(rank A) * ‖A‖_op` iff every nonzero eigenvalue
of `A′A` (every nonzero squared singular value of `A`) equals `‖A‖_op ^ 2`, i.e. all nonzero
singular values of `A` are equal. -/
theorem result_norm_equivalence_b_20_eq_iff_singular_values_eq {m k : Type*}
    [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k] (A : Matrix m k ℝ)
    (hG : (Aᵀ * A).IsHermitian) :
    ‖A‖ = Real.sqrt (A.rank : ℝ) * ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ ↔
      ∀ j, hG.eigenvalues j ≠ 0 →
        hG.eigenvalues j = ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ ^ 2 := by
  let T : EuclideanSpace ℝ k →L[ℝ] EuclideanSpace ℝ m :=
    (Matrix.toEuclideanLin A).toContinuousLinearMap
  change ‖A‖ = Real.sqrt (A.rank : ℝ) * ‖T‖ ↔
    ∀ j, hG.eigenvalues j ≠ 0 → hG.eigenvalues j = ‖T‖ ^ 2
  let G : Matrix k k ℝ := Aᵀ * A
  have hG_psd : G.PosSemidef := by
    simpa only [G, conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self A
  have hnn : ∀ j, 0 ≤ hG.eigenvalues j := fun j => hG_psd.eigenvalues_nonneg j
  let TG : EuclideanSpace ℝ k →L[ℝ] EuclideanSpace ℝ k :=
    (Matrix.toEuclideanLin G).toContinuousLinearMap
  have hG_op : ‖TG‖ = ‖T‖ ^ 2 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self A
    rw [conjTranspose_eq_transpose_of_trivial, ← sq] at h
    exact h
  have heig_le : ∀ j : k, hG.eigenvalues j ≤ ‖T‖ ^ 2 := fun j => by
    let uj : EuclideanSpace ℝ k := hG.eigenvectorBasis j
    have huj_norm : ‖uj‖ = 1 := hG.eigenvectorBasis.orthonormal.1 j
    have hmul : ‖TG uj‖ ≤ ‖TG‖ * ‖uj‖ := ContinuousLinearMap.le_opNorm TG uj
    have hev : TG uj = (hG.eigenvalues j) • uj := by
      ext i
      simpa [TG, G, Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
        congr_fun (hG.mulVec_eigenvectorBasis j) i
    rw [hev, norm_smul, huj_norm, mul_one, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (hnn j), hG_op] at hmul
    exact hmul
  have hfrob : ‖A‖ ^ 2 = ∑ i : m, ∑ j : k, (A i j) ^ 2 := by
    have hnn' : 0 ≤ ∑ i : m, ∑ j : k, (A i j) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Matrix.frobenius_norm_def]
    have h1' : (∑ i : m, ∑ j : k, ‖A i j‖ ^ (2 : ℝ)) = ∑ i : m, ∑ j : k, (A i j) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]
    rw [h1', ← Real.sqrt_eq_rpow, Real.sq_sqrt hnn']
  have htrG : ‖A‖ ^ 2 = ∑ j : k, hG.eigenvalues j := by
    rw [hfrob]
    have htr1 : (Aᵀ * A).trace = ∑ i : m, ∑ j : k, (A i j) ^ 2 := by
      rw [Finset.sum_comm]
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, sq]
    have htr2 : (Aᵀ * A).trace = ∑ j : k, hG.eigenvalues j := by
      simpa using hG.trace_eq_sum_eigenvalues
    linarith
  let S : Finset k := Finset.univ.filter fun j => hG.eigenvalues j ≠ 0
  have hsum_S : (∑ j : k, hG.eigenvalues j) = ∑ j ∈ S, hG.eigenvalues j := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj => ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
    exact hj
  have hcard_S : (#S : ℝ) = (A.rank : ℝ) := by
    have hc : #S = Fintype.card {j : k // hG.eigenvalues j ≠ 0} := by
      simpa [S] using (Fintype.card_subtype (fun j : k => hG.eigenvalues j ≠ 0)).symm
    rw [hc, ← hG.rank_eq_card_non_zero_eigs, Matrix.rank_transpose_mul_self]
  constructor
  · intro heq
    have hsq : ‖A‖ ^ 2 = (A.rank : ℝ) * ‖T‖ ^ 2 := by
      rw [heq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hzero : ∑ j ∈ S, (‖T‖ ^ 2 - hG.eigenvalues j) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard_S, ← hsq, htrG, hsum_S,
        sub_self]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg
      fun j _ => sub_nonneg.mpr (heig_le j)).mp hzero
    intro j hj
    have := hall j (by simp [S, hj])
    linarith
  · intro hall
    have hS : ∑ j ∈ S, hG.eigenvalues j = (#S : ℝ) * ‖T‖ ^ 2 := by
      rw [Finset.sum_congr rfl fun j hj => hall j (by simpa [S] using hj), Finset.sum_const,
        nsmul_eq_mul]
    have hsq : ‖A‖ ^ 2 = (Real.sqrt (A.rank : ℝ) * ‖T‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), htrG, hsum_S, hS, hcard_S]
    exact (pow_left_inj₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      two_ne_zero).mp hsq

end MatrixNormCompanions

/-- ECON Result (Eigenvalue Product Inequality B.21).
Zhang-Zhang PSD eigenvalue product inequality: if `A` and `B` are real symmetric positive
semidefinite matrices on a nonempty finite index set `n`, then `(A * B).charpoly` splits over `ℝ`,
every complex eigenvalue `z ∈ ((A * B).map Complex.ofReal).charpoly.roots` is real (`z.im = 0`),
and `λ_min(A) * λ_min(B) ≤ z.re ≤ λ_max(A) * λ_max(B)`. -/
theorem result_eigenvalue_product_inequality_b {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A * B).charpoly.Splits ∧
      ∀ z ∈ ((A * B).map Complex.ofReal).charpoly.roots,
        z.im = 0 ∧
          Finset.univ.inf' Finset.univ_nonempty hA.isHermitian.eigenvalues *
              Finset.univ.inf' Finset.univ_nonempty hB.isHermitian.eigenvalues ≤ z.re ∧
          z.re ≤
            Finset.univ.sup' Finset.univ_nonempty hA.isHermitian.eigenvalues *
              Finset.univ.sup' Finset.univ_nonempty hB.isHermitian.eigenvalues := by
  let U : Matrix n n ℝ := (hA.isHermitian.eigenvectorUnitary : Matrix n n ℝ)
  let d : n → ℝ := fun i => Real.sqrt (hA.isHermitian.eigenvalues i)
  let S : Matrix n n ℝ := U * Matrix.diagonal d * Uᵀ
  have hS_symm : Sᵀ = S := by
    dsimp [S]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hSS : S * S = A := by
    have hDD : Matrix.diagonal d * Matrix.diagonal d = Matrix.diagonal hA.isHermitian.eigenvalues := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      ext i
      exact Real.mul_self_sqrt (hA.eigenvalues_nonneg i)
    calc S * S
        = U * Matrix.diagonal d * (Uᵀ * U) * Matrix.diagonal d * Uᵀ := by
            dsimp [S]; simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal d * Matrix.diagonal d) * Uᵀ := by
            rw [unitary_transpose_mul_self_real hA.isHermitian.eigenvectorUnitary, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = A := by rw [hDD, ← spectral_decomp_real hA.isHermitian]
  clear_value S
  let M : Matrix n n ℝ := S * B * S
  have hM : M.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    change (S * B * S)ᵀ = S * B * S
    have hBt : Bᵀ = B := by
      have hb := hB.isHermitian
      rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at hb
    rw [Matrix.transpose_mul (S * B) S, Matrix.transpose_mul S B, hS_symm, hBt, Matrix.mul_assoc]
  have hchar : (A * B).charpoly = M.charpoly := by
    rw [← hSS, Matrix.mul_assoc S S B, Matrix.charpoly_mul_comm S (S * B)]
  have hsplits : (A * B).charpoly.Splits := by
    rw [hchar]
    exact hM.splits_charpoly
  have heig_bounds : ∀ i : n,
      Finset.univ.inf' Finset.univ_nonempty hA.isHermitian.eigenvalues *
          Finset.univ.inf' Finset.univ_nonempty hB.isHermitian.eigenvalues ≤ hM.eigenvalues i ∧
        hM.eigenvalues i ≤
          Finset.univ.sup' Finset.univ_nonempty hA.isHermitian.eigenvalues *
            Finset.univ.sup' Finset.univ_nonempty hB.isHermitian.eigenvalues := by
    intro i
    let u : n → ℝ := ⇑(hM.eigenvectorBasis i)
    have hu_unit : u ⬝ᵥ u = 1 := by
      have hn1 : ‖hM.eigenvectorBasis i‖ = 1 := hM.eigenvectorBasis.orthonormal.1 i
      have hsq : ‖hM.eigenvectorBasis i‖ ^ 2 = 1 := by rw [hn1, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hsq
      convert hsq using 1
      refine Finset.sum_congr rfl fun k _ => ?_
      change u k * u k = ‖u k‖ ^ 2
      rw [Real.norm_eq_abs, sq_abs, sq]
    let y : n → ℝ := S *ᵥ u
    have hM_eq : hM.eigenvalues i = y ⬝ᵥ (B *ᵥ y) := by
      have he := hM.eigenvalues_eq i
      simp only [star_trivial, RCLike.re_to_real] at he
      rw [he]
      change u ⬝ᵥ ((S * B * S) *ᵥ u) = (S *ᵥ u) ⬝ᵥ (B *ᵥ (S *ᵥ u))
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS_symm]
    have hyy : y ⬝ᵥ y = u ⬝ᵥ (A *ᵥ u) := by
      dsimp [y]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS_symm,
        Matrix.mulVec_mulVec, hSS, dotProduct_comm]
    have hA_ray := rayleigh_bounds_real hA.isHermitian u
    rw [hu_unit, mul_one, mul_one, ← hyy] at hA_ray
    have hB_ray := rayleigh_bounds_real hB.isHermitian y
    have hB_min_nn : 0 ≤ Finset.univ.inf' Finset.univ_nonempty hB.isHermitian.eigenvalues :=
      (Finset.le_inf'_iff _ _).mpr fun k _ => hB.eigenvalues_nonneg k
    have hB_max_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty hB.isHermitian.eigenvalues := by
      obtain ⟨k₀, hk₀⟩ := Finset.univ_nonempty (α := n)
      exact (hB.eigenvalues_nonneg k₀).trans (Finset.le_sup' _ hk₀)
    rw [hM_eq]
    refine ⟨?_, ?_⟩
    · calc Finset.univ.inf' Finset.univ_nonempty hA.isHermitian.eigenvalues *
              Finset.univ.inf' Finset.univ_nonempty hB.isHermitian.eigenvalues
          ≤ (y ⬝ᵥ y) * Finset.univ.inf' Finset.univ_nonempty hB.isHermitian.eigenvalues :=
            mul_le_mul_of_nonneg_right hA_ray.1 hB_min_nn
        _ = Finset.univ.inf' Finset.univ_nonempty hB.isHermitian.eigenvalues * (y ⬝ᵥ y) :=
            mul_comm _ _
        _ ≤ y ⬝ᵥ (B *ᵥ y) := hB_ray.1
    · calc y ⬝ᵥ (B *ᵥ y)
          ≤ Finset.univ.sup' Finset.univ_nonempty hB.isHermitian.eigenvalues * (y ⬝ᵥ y) := hB_ray.2
        _ ≤ Finset.univ.sup' Finset.univ_nonempty hB.isHermitian.eigenvalues *
              Finset.univ.sup' Finset.univ_nonempty hA.isHermitian.eigenvalues :=
            mul_le_mul_of_nonneg_left hA_ray.2 hB_max_nn
        _ = Finset.univ.sup' Finset.univ_nonempty hA.isHermitian.eigenvalues *
              Finset.univ.sup' Finset.univ_nonempty hB.isHermitian.eigenvalues :=
            mul_comm _ _
  refine ⟨hsplits, fun z hz => ?_⟩
  have hmap : ((A * B).map (algebraMap ℝ ℂ)).charpoly =
      (A * B).charpoly.map (algebraMap ℝ ℂ) := Matrix.charpoly_map (A * B) (algebraMap ℝ ℂ)
  have hcast_fn : (Complex.ofReal : ℝ → ℂ) = algebraMap ℝ ℂ := rfl
  rw [hcast_fn, hmap, hchar, hM.charpoly_eq, Polynomial.map_prod] at hz
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] at hz
  rw [Polynomial.roots_prod] at hz
  · simp only [Polynomial.roots_X_sub_C, Multiset.mem_bind, Finset.mem_val, Finset.mem_univ,
      Multiset.mem_singleton, true_and] at hz
    obtain ⟨i, rfl⟩ := hz
    have hb := heig_bounds i
    exact ⟨Complex.ofReal_im _, by simpa using hb.1, by simpa using hb.2⟩
  · rw [Finset.prod_ne_zero_iff]
    intro i _
    exact Polynomial.X_sub_C_ne_zero _

/-! ### Section B.4 (Part 1): Event & Moment Inequalities (`B.22`-`B.35`) -/

/-- ECON Result (Monotone Probability Inequality B.22).
Monotonicity of probability: `A ⊆ B → μ A ≤ μ B`. -/
theorem result_monotone_probability_inequality_b {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {A B : Set Ω} (hAB : A ⊆ B) :
    μ A ≤ μ B :=
  Hansen_PSE.Ch01.theorem_1_2_part4 μ hAB

/-- ECON Result (Inclusion-Exclusion Principle B.23).
Two-event inclusion-exclusion principle in both additive `ℝ≥0∞` form
`μ (A ∪ B) + μ (A ∩ B) = μ A + μ B` and real subtraction form
`μ.real (A ∪ B) = μ.real A + μ.real B - μ.real (A ∩ B)`. -/
theorem result_inclusion_exclusion_principle_b {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {A B : Set Ω} (hB : MeasurableSet B) :
    μ (A ∪ B) + μ (A ∩ B) = μ A + μ B ∧
      μ.real (A ∪ B) = μ.real A + μ.real B - μ.real (A ∩ B) :=
  ⟨measure_union_add_inter A hB, Hansen_PSE.Ch01.theorem_1_2_part5 μ hB⟩

/-- ECON Result (Boole's Inequality (Union Bound) B.24).
Boole's two-event union bound: `μ (A ∪ B) ≤ μ A + μ B` (and `μ.real (A ∪ B) ≤ μ.real A + μ.real B`). -/
theorem result_boole_s_inequality_union {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A B : Set Ω) :
    μ (A ∪ B) ≤ μ A + μ B ∧ μ.real (A ∪ B) ≤ μ.real A + μ.real B :=
  ⟨Hansen_PSE.Ch01.theorem_1_2_part6 μ A B, measureReal_union_le A B⟩

/-- ECON Result (Boole's Inequality (Union Bound) B.24).
Equality case: `P[A ∪ B] = P[A] + P[B]` iff `P[A ∩ B] = 0`. -/
theorem result_boole_s_inequality_union_eq_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Set Ω) {B : Set Ω} (hB : MeasurableSet B) :
    μ.real (A ∪ B) = μ.real A + μ.real B ↔ μ (A ∩ B) = 0 := by
  have h := measureReal_union_add_inter (μ := μ) (s := A) hB
  rw [← measureReal_eq_zero_iff (measure_ne_top μ (A ∩ B))]
  constructor <;> intro h' <;> linarith

/-- ECON Result (Boole's Inequality (Union Bound) B.24).
Countable union bound `P[⋃ A_i] ≤ ∑' P[A_i]` (no measurability needed). -/
theorem result_boole_s_inequality_union_iUnion {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [Countable ι] (A : ι → Set Ω) :
    μ (⋃ i, A i) ≤ ∑' i, μ (A i) :=
  measure_iUnion_le A

/-- ECON Result (Boole's Inequality (Union Bound) B.24).
Finite union bound `P[⋃_{i ∈ s} A_i] ≤ ∑_{i ∈ s} P[A_i]` (no measurability needed). -/
theorem result_boole_s_inequality_union_finset {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Finset ι) (A : ι → Set Ω) :
    μ (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, μ (A i) :=
  measure_biUnion_finset_le s A

/-- ECON Result (Bonferroni's Inequality B.25).
Bonferroni's two-event lower bound: `μ.real A + μ.real B - 1 ≤ μ.real (A ∩ B)`. -/
theorem result_bonferroni_s_inequality_b {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {A B : Set Ω} (hB : MeasurableSet B) :
    μ.real A + μ.real B - 1 ≤ μ.real (A ∩ B) :=
  Hansen_PSE.Ch01.theorem_1_2_part7 μ hB

/-- ECON Result (Bonferroni's Inequality B.25).
Finite-family Bonferroni bound `P[⋂_{i ∈ s} A_i] ≥ ∑_{i ∈ s} P[A_i] - (#s - 1)`. -/
theorem result_bonferroni_s_inequality_b_finset {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (s : Finset ι) {A : ι → Set Ω}
    (hA : ∀ i ∈ s, MeasurableSet (A i)) :
    ∑ i ∈ s, μ.real (A i) - ((#s : ℝ) - 1) ≤ μ.real (⋂ i ∈ s, A i) := by
  have hmeas : MeasurableSet (⋂ i ∈ s, A i) := Finset.measurableSet_biInter s hA
  have hcompl : (⋂ i ∈ s, A i)ᶜ = ⋃ i ∈ s, (A i)ᶜ := by simp only [Set.compl_iInter]
  have hunion : μ.real (⋃ i ∈ s, (A i)ᶜ) ≤ ∑ i ∈ s, μ.real (A i)ᶜ :=
    measureReal_biUnion_finset_le s _
  rw [← hcompl, probReal_compl_eq_one_sub hmeas] at hunion
  have hsum : ∑ i ∈ s, μ.real (A i)ᶜ = (#s : ℝ) - ∑ i ∈ s, μ.real (A i) := by
    rw [Finset.sum_congr rfl fun i hi => probReal_compl_eq_one_sub (hA i hi),
      Finset.sum_sub_distrib]
    simp
  linarith

/-- ECON Result (Expectation Equality B.26).
Layer-cake tail-integral representation in `ℝ≥0∞` (no integrability assumption needed):
for `0 ≤ᵐ[μ] X` with `AEMeasurable X μ`,
`∫⁻ ω, ENNReal.ofReal (X ω) ∂μ = ∫⁻ u in Ioi 0, μ {ω | u < X ω}`. -/
theorem result_expectation_equality_b_26 {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {X : Ω → ℝ} (hX_nn : 0 ≤ᵐ[μ] X) (hX_meas : AEMeasurable X μ) :
    (∫⁻ ω, ENNReal.ofReal (X ω) ∂μ) = ∫⁻ u in Ioi (0 : ℝ), μ {ω | u < X ω} :=
  lintegral_eq_lintegral_meas_lt μ hX_nn hX_meas

/-- ECON Result (Expectation Equality B.26).
Bochner-integral form of the tail-integral expectation equality when `X` is integrable and
a.e. nonnegative: `∫ ω, X ω ∂μ = ∫ u in Ioi 0, μ.real {ω | u < X ω}`. -/
theorem result_expectation_equality_b_26_bochner {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {X : Ω → ℝ} (hX_int : Integrable X μ) (hX_nn : 0 ≤ᵐ[μ] X) :
    (∫ ω, X ω ∂μ) = ∫ u in Ioi (0 : ℝ), μ.real {ω | u < X ω} :=
  hX_int.integral_eq_integral_meas_lt hX_nn

/-- ECON Result (Jensen's Inequality B.27).
Multivariate Jensen's inequality (convex case) on `EuclideanSpace ℝ (Fin m)`: if `g` is convex on
`univ` (continuity is automatic in finite dimension) and `X` and `g ∘ X` are integrable on a
probability space, then `g (∫ ω, X ω ∂μ) ≤ ∫ ω, g (X ω) ∂μ`. -/
theorem result_jensen_s_inequality_b_2_convex {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ}
    {g : EuclideanSpace ℝ (Fin m) → ℝ} {X : Ω → EuclideanSpace ℝ (Fin m)}
    (hg : ConvexOn ℝ univ g) (hX : Integrable X μ) (hgX : Integrable (g ∘ X) μ) :
    g (∫ ω, X ω ∂μ) ≤ ∫ ω, g (X ω) ∂μ :=
  hg.map_integral_le hg.locallyLipschitz.continuous.continuousOn isClosed_univ
    (Eventually.of_forall fun _ => mem_univ _) hX hgX

/-- ECON Result (Jensen's Inequality B.27).
Multivariate Jensen's inequality (concave case) on `EuclideanSpace ℝ (Fin m)`: if `g` is concave
on `univ` and `X` and `g ∘ X` are integrable on a probability space, then
`∫ ω, g (X ω) ∂μ ≤ g (∫ ω, X ω ∂μ)`. -/
theorem result_jensen_s_inequality_b_2_concave {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ}
    {g : EuclideanSpace ℝ (Fin m) → ℝ} {X : Ω → EuclideanSpace ℝ (Fin m)}
    (hg : ConcaveOn ℝ univ g) (hX : Integrable X μ) (hgX : Integrable (g ∘ X) μ) :
    (∫ ω, g (X ω) ∂μ) ≤ g (∫ ω, X ω ∂μ) :=
  hg.le_map_integral hg.locallyLipschitz.continuous.continuousOn isClosed_univ
    (Eventually.of_forall fun _ => mem_univ _) hX hgX

/-- ECON Result (Jensen's Inequality B.27).
Multivariate Jensen's inequality on `EuclideanSpace ℝ (Fin m)` in both convex and concave
directions (continuity of `g` is derived automatically in finite dimension). -/
theorem result_jensen_s_inequality_b_2 {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ}
    {g : EuclideanSpace ℝ (Fin m) → ℝ} {X : Ω → EuclideanSpace ℝ (Fin m)}
    (hX : Integrable X μ) (hgX : Integrable (g ∘ X) μ) :
    (ConvexOn ℝ univ g → g (∫ ω, X ω ∂μ) ≤ ∫ ω, g (X ω) ∂μ) ∧
      (ConcaveOn ℝ univ g → (∫ ω, g (X ω) ∂μ) ≤ g (∫ ω, X ω ∂μ)) :=
  ⟨fun hg => result_jensen_s_inequality_b_2_convex hg hX hgX,
   fun hg => result_jensen_s_inequality_b_2_concave hg hX hgX⟩

/-- ECON Result (Jensen's Inequality B.27).
Equality case for strictly convex `g`: `g (E X) = E g(X)` iff `X = E X` a.s. -/
theorem result_jensen_s_inequality_b_2_strict_eq_iff {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ}
    {g : EuclideanSpace ℝ (Fin m) → ℝ} {X : Ω → EuclideanSpace ℝ (Fin m)}
    (hg : StrictConvexOn ℝ univ g) (hX : Integrable X μ) (hgX : Integrable (g ∘ X) μ) :
    g (∫ ω, X ω ∂μ) = ∫ ω, g (X ω) ∂μ ↔ X =ᵐ[μ] fun _ => ∫ ω, X ω ∂μ := by
  constructor
  · intro heq
    rcases hg.ae_eq_const_or_map_average_lt hg.convexOn.locallyLipschitz.continuous.continuousOn
        isClosed_univ (Eventually.of_forall fun _ => mem_univ _) hX hgX with h | h
    · have h' : X =ᵐ[μ] Function.const Ω (∫ ω, X ω ∂μ) := by rwa [average_eq_integral] at h
      exact h'
    · rw [average_eq_integral, average_eq_integral] at h
      exact absurd heq (ne_of_lt h)
  · intro hae
    have h2 : (fun ω => g (X ω)) =ᵐ[μ] fun _ => g (∫ ω, X ω ∂μ) := by
      filter_upwards [hae] with ω hω
      rw [hω]
    rw [integral_congr_ae h2]
    simp

/-- ECON Result (Conditional Jensen's Inequality B.28).
Multivariate conditional Jensen's inequality for a sub-`σ`-field `hm : m ≤ mΩ` on a probability
space: if `Y : Ω → EuclideanSpace ℝ (Fin k)` and `g ∘ Y` are integrable, then
`g ∘ μ[Y | m] ≤ᵐ[μ] μ[g ∘ Y | m]` for convex `g` and reversed for concave `g` (continuity is
derived automatically in finite dimension). -/
theorem result_conditional_jensen_s_inequality {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {μ : @Measure Ω mΩ} [@IsProbabilityMeasure Ω mΩ μ]
    {k : ℕ} {g : EuclideanSpace ℝ (Fin k) → ℝ} {Y : Ω → EuclideanSpace ℝ (Fin k)}
    (hY : Integrable Y μ) (hgY : Integrable (g ∘ Y) μ) :
    (ConvexOn ℝ univ g → g ∘ μ[Y | m] ≤ᵐ[μ] μ[g ∘ Y | m]) ∧
      (ConcaveOn ℝ univ g → μ[g ∘ Y | m] ≤ᵐ[μ] g ∘ μ[Y | m]) := by
  have : IsFiniteMeasure (μ.trim hm) := isFiniteMeasure_trim hm
  refine ⟨fun hg => ?_, fun hg => ?_⟩
  · exact hg.map_condExp_le_univ hm hg.locallyLipschitz.continuous.lowerSemicontinuous hY hgY
  · exact hg.condExp_map_le hm
      (upperSemicontinuousOn_univ_iff.mpr hg.locallyLipschitz.continuous.upperSemicontinuous)
      (Eventually.of_forall fun _ => mem_univ _) isClosed_univ hY hgY

private theorem toReal_eLpNorm_eq_integral_rpow {Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {μ : Measure Ω} {f : Ω → E} {p : ℝ}
    (hp : 0 < p) (hf : MemLp f (ENNReal.ofReal p) μ) :
    (eLpNorm f (ENNReal.ofReal p) μ).toReal = (∫ ω, ‖f ω‖ ^ p ∂μ) ^ (1 / p) := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => by positivity)
      (hf.aestronglyMeasurable.norm.aemeasurable.pow aemeasurable_const).aestronglyMeasurable,
    ENNReal.toReal_rpow]
  congr 1
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
      hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, one_div]
  congr 1
  refine lintegral_congr fun ω => ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]

/-- ECON Result (Conditional Expectation Inequality B.29).
`L^r` contraction property of conditional expectation in `ℝ≥0∞`: for `1 ≤ r`,
`eLpNorm (μ[Y | m]) r μ ≤ eLpNorm Y r μ`. -/
theorem result_conditional_expectation_inequality_b_eLpNorm {Ω : Type*}
    {m mΩ : MeasurableSpace Ω} (_hm : m ≤ mΩ) (μ : @Measure Ω mΩ)
    (Y : Ω → ℝ) {r : ℝ≥0∞} (hr : 1 ≤ r) :
    eLpNorm (μ[Y | m]) r μ ≤ eLpNorm Y r μ :=
  eLpNorm_condExp_le_eLpNorm (m := m) (m0 := mΩ) (μ := μ) Y hr

/-- ECON Result (Conditional Expectation Inequality B.29).
Conditional expectation `L^r` contraction (`1 ≤ r`, `MemLp Y (ENNReal.ofReal r) μ`):
`eLpNorm (μ[Y | m]) (ENNReal.ofReal r) μ ≤ eLpNorm Y (ENNReal.ofReal r) μ`,
`|μ[Y | m]| ^ r` is integrable (`𝔼|𝔼[Y | m]|^r < ∞`), and
`∫ ω, |μ[Y | m] ω| ^ r ∂μ ≤ ∫ ω, |Y ω| ^ r ∂μ`. -/
theorem result_conditional_expectation_inequality_b {Ω : Type*}
    {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ) {μ : @Measure Ω mΩ} [@IsProbabilityMeasure Ω mΩ μ]
    {Y : Ω → ℝ} {r : ℝ} (hr : 1 ≤ r) (hY : MemLp Y (ENNReal.ofReal r) μ) :
    eLpNorm (μ[Y | m]) (ENNReal.ofReal r) μ ≤ eLpNorm Y (ENNReal.ofReal r) μ ∧
      Integrable (fun ω => |μ[Y | m] ω| ^ r) μ ∧
      (∫ ω, |μ[Y | m] ω| ^ r ∂μ) ≤ ∫ ω, |Y ω| ^ r ∂μ := by
  let _ := hm
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hr_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := ENNReal.one_le_ofReal.mpr hr
  have hel := eLpNorm_condExp_le_eLpNorm (m := m) (m0 := mΩ) (μ := μ) Y hr_enn
  have hCE_lp : MemLp (μ[Y | m]) (ENNReal.ofReal r) μ := hY.condExp (m := m) hr_enn
  have hCE_int : Integrable (fun ω => |μ[Y | m] ω| ^ r) μ := by
    have h := hCE_lp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hr0).ne' ENNReal.ofReal_ne_top
    simpa only [ENNReal.toReal_ofReal hr0.le, Real.norm_eq_abs] using h
  refine ⟨hel, hCE_int, ?_⟩
  have htoReal : (eLpNorm (μ[Y | m]) (ENNReal.ofReal r) μ).toReal ≤
      (eLpNorm Y (ENNReal.ofReal r) μ).toReal :=
    ENNReal.toReal_mono hY.eLpNorm_ne_top hel
  rw [toReal_eLpNorm_eq_integral_rpow hr0 hCE_lp, toReal_eLpNorm_eq_integral_rpow hr0 hY] at htoReal
  have hlhs_nn : 0 ≤ ∫ ω, ‖μ[Y | m] ω‖ ^ r ∂μ := integral_nonneg fun _ => by positivity
  have hrhs_nn : 0 ≤ ∫ ω, ‖Y ω‖ ^ r ∂μ := integral_nonneg fun _ => by positivity
  have hpow := Real.rpow_le_rpow (by positivity) htoReal hr0.le
  rw [← Real.rpow_mul hlhs_nn, ← Real.rpow_mul hrhs_nn, one_div_mul_cancel hr0.ne',
    Real.rpow_one, Real.rpow_one] at hpow
  simpa only [Real.norm_eq_abs] using hpow

/-- ECON Result (Conditional Expectation Inequality B.29).
Banach-space-valued `L^r` contraction (`1 ≤ r`, `Y ∈ L^r`):
`eLpNorm (μ[Y | m]) r ≤ eLpNorm Y r` and `E‖E[Y | m]‖^r ≤ E‖Y‖^r`. -/
theorem result_conditional_expectation_inequality_b_vector {Ω E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {m mΩ : MeasurableSpace Ω} {μ : @Measure Ω mΩ} [@IsProbabilityMeasure Ω mΩ μ]
    {Y : Ω → E} {r : ℝ} (hr : 1 ≤ r) (hY : MemLp Y (ENNReal.ofReal r) μ) :
    eLpNorm (μ[Y | m]) (ENNReal.ofReal r) μ ≤ eLpNorm Y (ENNReal.ofReal r) μ ∧
      (∫ ω, ‖μ[Y | m] ω‖ ^ r ∂μ) ≤ ∫ ω, ‖Y ω‖ ^ r ∂μ := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hr_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := ENNReal.one_le_ofReal.mpr hr
  have hel := eLpNorm_condExp_le_eLpNorm (m := m) (m0 := mΩ) (μ := μ) Y hr_enn
  have hCE_lp : MemLp (μ[Y | m]) (ENNReal.ofReal r) μ := hY.condExp (m := m) hr_enn
  have key : ∀ f : Ω → E, MemLp f (ENNReal.ofReal r) μ →
      (eLpNorm f (ENNReal.ofReal r) μ).toReal = (∫ ω, ‖f ω‖ ^ r ∂μ) ^ (1 / r) := by
    intro f hf
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => by positivity)
        (hf.aestronglyMeasurable.norm.aemeasurable.pow aemeasurable_const).aestronglyMeasurable,
      ENNReal.toReal_rpow]
    congr 1
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hr0).ne'
        ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
      ENNReal.toReal_ofReal hr0.le, one_div]
    congr 1
    refine lintegral_congr fun ω => ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr0.le]
  refine ⟨hel, ?_⟩
  have htoReal := ENNReal.toReal_mono hY.eLpNorm_ne_top hel
  rw [key _ hCE_lp, key _ hY] at htoReal
  have hlhs_nn : 0 ≤ ∫ ω, ‖μ[Y | m] ω‖ ^ r ∂μ := integral_nonneg fun _ => by positivity
  have hrhs_nn : 0 ≤ ∫ ω, ‖Y ω‖ ^ r ∂μ := integral_nonneg fun _ => by positivity
  have hpow := Real.rpow_le_rpow (by positivity) htoReal hr0.le
  rw [← Real.rpow_mul hlhs_nn, ← Real.rpow_mul hrhs_nn, one_div_mul_cancel hr0.ne',
    Real.rpow_one, Real.rpow_one] at hpow
  exact hpow

/-- ECON Result (Expectation Inequality B.30).
Norm-of-expectation inequality `‖∫ ω, Y ω ∂μ‖ ≤ ∫ ω, ‖Y ω‖ ∂μ` for any real normed space `E`
(including `EuclideanSpace ℝ (Fin m)` and `Matrix` under either the Frobenius or spectral norm). -/
theorem result_expectation_inequality_b_30 {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure Ω) (Y : Ω → E) :
    ‖∫ ω, Y ω ∂μ‖ ≤ ∫ ω, ‖Y ω‖ ∂μ :=
  norm_integral_le_integral_norm Y

private theorem integrable_norm_mul_of_memLp {Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    {μ : Measure Ω} {p q : ℝ} (hpq : p.HolderConjugate q)
    {X : Ω → E} {Y : Ω → F}
    (hX : MemLp X (ENNReal.ofReal p) μ) (hY : MemLp Y (ENNReal.ofReal q) μ) :
    Integrable (fun ω => ‖X ω‖ * ‖Y ω‖) μ := by
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hXp : Integrable (fun ω => ‖X ω‖ ^ p) μ := by
    have h := hX.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal hp0.le] at h
  have hYq : Integrable (fun ω => ‖Y ω‖ ^ q) μ := by
    have h := hY.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal hq0.le] at h
  have hdom : Integrable (fun ω => p⁻¹ * ‖X ω‖ ^ p + q⁻¹ * ‖Y ω‖ ^ q) μ :=
    (hXp.const_mul p⁻¹).add (hYq.const_mul q⁻¹)
  refine hdom.mono' (hX.aestronglyMeasurable.norm.mul hY.aestronglyMeasurable.norm)
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hw := Real.geom_mean_le_arith_mean2_weighted (inv_nonneg.mpr hp0.le)
    (inv_nonneg.mpr hq0.le) (Real.rpow_nonneg (norm_nonneg (X ω)) p)
    (Real.rpow_nonneg (norm_nonneg (Y ω)) q) hpq.inv_add_inv_eq_one
  rwa [← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _),
    mul_inv_cancel₀ hp0.ne', mul_inv_cancel₀ hq0.ne', Real.rpow_one, Real.rpow_one] at hw

section FrobeniusRandomMatrices
open scoped Matrix.Norms.Frobenius

private theorem entry_aestronglyMeasurable_frob {Ω m n : Type*} [MeasurableSpace Ω]
    [Fintype m] [Fintype n] {μ : Measure Ω} {X : Ω → Matrix m n ℝ}
    (hX : AEStronglyMeasurable X μ) (i : m) (j : n) :
    AEStronglyMeasurable (fun ω => X ω i j) μ := by
  have hlip : LipschitzWith 1 (fun M : Matrix m n ℝ => M i j) :=
    LipschitzWith.of_dist_le_mul fun A B => by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, Real.norm_eq_abs]
      have hsq : |A i j - B i j| ^ 2 ≤ ‖A - B‖ ^ 2 := by
        rw [Matrix.frobenius_norm_def]
        have hnn : 0 ≤ ∑ r : m, ∑ s : n, ‖(A - B) r s‖ ^ (2 : ℝ) :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
        rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hnn]
        have hterm : |A i j - B i j| ^ 2 = ‖(A - B) i j‖ ^ (2 : ℝ) := by
          rw [Matrix.sub_apply, Real.norm_eq_abs, Real.rpow_two]
        rw [hterm]
        have h1 : ‖(A - B) i j‖ ^ (2 : ℝ) ≤ ∑ s : n, ‖(A - B) i s‖ ^ (2 : ℝ) :=
          Finset.single_le_sum (f := fun s : n => ‖(A - B) i s‖ ^ (2 : ℝ))
            (fun s _ => by positivity) (Finset.mem_univ j)
        exact h1.trans (Finset.single_le_sum
          (f := fun r : m => ∑ s : n, ‖(A - B) r s‖ ^ (2 : ℝ))
          (fun r _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ i))
      exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hsq
  exact hlip.continuous.comp_aestronglyMeasurable hX

/-- ECON Result (Hölder's Inequality B.31).
Random-matrix Hölder inequality under the Frobenius norm: for conjugate `p, q > 1` and
`X ∈ L^p(μ)`, `Y ∈ L^q(μ)`,
`∫ ω, ‖(X ω)ᵀ * Y ω‖ ∂μ ≤ (∫ ω, ‖X ω‖ ^ p ∂μ) ^ (1 / p) * (∫ ω, ‖Y ω‖ ^ q ∂μ) ^ (1 / q)`. -/
theorem result_h_lder_s_inequality_2_frobenius {Ω m n : Type*} [MeasurableSpace Ω]
    [Fintype m] [Fintype n] {μ : Measure Ω} {p q : ℝ} (hpq : p.HolderConjugate q)
    {X Y : Ω → Matrix m n ℝ}
    (hX : MemLp X (ENNReal.ofReal p) μ) (hY : MemLp Y (ENNReal.ofReal q) μ) :
    (∫ ω, ‖(X ω)ᵀ * Y ω‖ ∂μ) ≤
      (∫ ω, ‖X ω‖ ^ p ∂μ) ^ (1 / p) * (∫ ω, ‖Y ω‖ ^ q ∂μ) ^ (1 / q) := by
  have hpt : ∀ ω, ‖(X ω)ᵀ * Y ω‖ ≤ ‖X ω‖ * ‖Y ω‖ := fun ω => by
    calc ‖(X ω)ᵀ * Y ω‖ ≤ ‖(X ω)ᵀ‖ * ‖Y ω‖ := Matrix.frobenius_norm_mul _ _
      _ = ‖X ω‖ * ‖Y ω‖ := by rw [Matrix.frobenius_norm_transpose]
  have hdom : Integrable (fun ω => ‖X ω‖ * ‖Y ω‖) μ :=
    integrable_norm_mul_of_memLp hpq hX hY
  have hXij := entry_aestronglyMeasurable_frob hX.aestronglyMeasurable
  have hYij := entry_aestronglyMeasurable_frob hY.aestronglyMeasurable
  have hprod_entry : ∀ j k : n, AEStronglyMeasurable (fun ω => ((X ω)ᵀ * Y ω) j k) μ :=
    fun j k => by
      have hs := Finset.aestronglyMeasurable_sum (Finset.univ : Finset m) fun i _ =>
        (hXij i j).mul (hYij i k)
      convert hs using 1
      ext ω
      simp [Matrix.mul_apply, Matrix.transpose_apply]
  have hmeas_prod : AEStronglyMeasurable (fun ω => ‖(X ω)ᵀ * Y ω‖) μ := by
    have heq : (fun ω => ‖(X ω)ᵀ * Y ω‖) =
        fun ω => Real.sqrt (∑ j : n, ∑ k : n, (((X ω)ᵀ * Y ω) j k) ^ 2) := by
      ext ω
      rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
      congr 1
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]
    rw [heq]
    have hsum_meas : AEStronglyMeasurable
        (fun ω => ∑ j : n, ∑ k : n, (((X ω)ᵀ * Y ω) j k) ^ 2) μ := by
      have hs := Finset.aestronglyMeasurable_sum (Finset.univ : Finset n) fun j _ =>
        Finset.aestronglyMeasurable_sum (Finset.univ : Finset n) fun k _ =>
          (hprod_entry j k).pow 2
      convert hs using 1
      ext ω
      simp
    exact Real.continuous_sqrt.comp_aestronglyMeasurable hsum_meas
  have hint_lhs : Integrable (fun ω => ‖(X ω)ᵀ * Y ω‖) μ :=
    hdom.mono' hmeas_prod (Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hpt ω)
  exact (integral_mono hint_lhs hdom hpt).trans (integral_mul_norm_le_Lp_mul_Lq hpq hX hY)

/-- ECON Result (Cauchy-Schwarz Inequality B.32).
Random-matrix Cauchy-Schwarz inequality under the Frobenius norm (`p = q = 2`):
`∫ ω, ‖(X ω)ᵀ * Y ω‖ ∂μ ≤ (∫ ω, ‖X ω‖ ^ 2 ∂μ) ^ (1 / 2) * (∫ ω, ‖Y ω‖ ^ 2 ∂μ) ^ (1 / 2)`. -/
theorem result_cauchy_schwarz_inequality_b_frobenius {Ω m n : Type*} [MeasurableSpace Ω]
    [Fintype m] [Fintype n] {μ : Measure Ω} {X Y : Ω → Matrix m n ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    (∫ ω, ‖(X ω)ᵀ * Y ω‖ ∂μ) ≤
      (∫ ω, ‖X ω‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
        (∫ ω, ‖Y ω‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
  have htwo : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  exact result_h_lder_s_inequality_2_frobenius Real.HolderConjugate.two_two
    (htwo.symm ▸ hX) (htwo.symm ▸ hY)

end FrobeniusRandomMatrices

section SpectralRandomMatrices
open scoped Matrix.Norms.L2Operator

private theorem entry_aestronglyMeasurable_op {Ω m n : Type*} [MeasurableSpace Ω]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {μ : Measure Ω} {X : Ω → Matrix m n ℝ}
    (hX : AEStronglyMeasurable X μ) (i : m) (j : n) :
    AEStronglyMeasurable (fun ω => X ω i j) μ := by
  let ej : EuclideanSpace ℝ n := WithLp.toLp 2 (Pi.single j (1 : ℝ))
  have hej_norm : ‖ej‖ ≤ 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : (∑ k : n, ‖ej k‖ ^ 2) = 1 := by
      rw [Finset.sum_eq_single j]
      · simp [ej]
      · intro k _ hkj; simp [ej, hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hsum, Real.sqrt_one]
  have hlip : LipschitzWith 1 (fun M : Matrix m n ℝ => M i j) :=
    LipschitzWith.of_dist_le_mul fun A B => by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, Real.norm_eq_abs]
      have hval : A i j - B i j = ((EuclideanSpace.equiv m ℝ).symm ((A - B) *ᵥ ej)) i := by
        change (A - B) i j = ((A - B) *ᵥ ej.ofLp) i
        simp [ej]
      rw [hval, ← Real.norm_eq_abs]
      calc ‖((EuclideanSpace.equiv m ℝ).symm ((A - B) *ᵥ ej)) i‖
          ≤ ‖(EuclideanSpace.equiv m ℝ).symm ((A - B) *ᵥ ej)‖ :=
            PiLp.norm_apply_le _ i
        _ ≤ ‖A - B‖ * ‖ej‖ := Matrix.l2_opNorm_mulVec (A - B) ej
        _ ≤ ‖A - B‖ * 1 := mul_le_mul_of_nonneg_left hej_norm (norm_nonneg _)
        _ = ‖A - B‖ := mul_one _
  exact hlip.continuous.comp_aestronglyMeasurable hX

/-- ECON Result (Hölder's Inequality B.31).
Random-matrix Hölder inequality under the spectral (`L²` operator) norm: for conjugate `p, q > 1`
and `X ∈ L^p(μ)`, `Y ∈ L^q(μ)`,
`∫ ω, ‖(X ω)ᵀ * Y ω‖ ∂μ ≤ (∫ ω, ‖X ω‖ ^ p ∂μ) ^ (1 / p) * (∫ ω, ‖Y ω‖ ^ q ∂μ) ^ (1 / q)`. -/
theorem result_h_lder_s_inequality_2_spectral {Ω m n : Type*} [MeasurableSpace Ω]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {μ : Measure Ω} {p q : ℝ} (hpq : p.HolderConjugate q)
    {X Y : Ω → Matrix m n ℝ}
    (hX : MemLp X (ENNReal.ofReal p) μ) (hY : MemLp Y (ENNReal.ofReal q) μ) :
    (∫ ω, ‖(X ω)ᵀ * Y ω‖ ∂μ) ≤
      (∫ ω, ‖X ω‖ ^ p ∂μ) ^ (1 / p) * (∫ ω, ‖Y ω‖ ^ q ∂μ) ^ (1 / q) := by
  have hpt : ∀ ω, ‖(X ω)ᵀ * Y ω‖ ≤ ‖X ω‖ * ‖Y ω‖ := fun ω => by
    calc ‖(X ω)ᵀ * Y ω‖ ≤ ‖(X ω)ᵀ‖ * ‖Y ω‖ := Matrix.l2_opNorm_mul _ _
      _ = ‖X ω‖ * ‖Y ω‖ := by
          have htr : ‖(X ω)ᵀ‖ = ‖X ω‖ := by
            simpa only [conjTranspose_eq_transpose_of_trivial] using
              Matrix.l2_opNorm_conjTranspose (X ω)
          rw [htr]
  have hdom : Integrable (fun ω => ‖X ω‖ * ‖Y ω‖) μ :=
    integrable_norm_mul_of_memLp hpq hX hY
  have hXij := entry_aestronglyMeasurable_op hX.aestronglyMeasurable
  have hYij := entry_aestronglyMeasurable_op hY.aestronglyMeasurable
  have hprod_entry : ∀ j k : n, AEStronglyMeasurable (fun ω => ((X ω)ᵀ * Y ω) j k) μ :=
    fun j k => by
      have hs := Finset.aestronglyMeasurable_sum (Finset.univ : Finset m) fun i _ =>
        (hXij i j).mul (hYij i k)
      convert hs using 1
      ext ω
      simp [Matrix.mul_apply, Matrix.transpose_apply]
  have hmeas_mat : AEStronglyMeasurable (fun ω => (X ω)ᵀ * Y ω) μ := by
    have hdecomp : (fun ω => (X ω)ᵀ * Y ω) =
        ∑ j : n, ∑ k : n, fun ω => (((X ω)ᵀ * Y ω) j k) • Matrix.single j k (1 : ℝ) := by
      ext ω r s
      simp only [Finset.sum_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.single,
        Matrix.of_apply, smul_eq_mul]
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single s]
        · simp
        · intro k _ hks; simp [hks]
        · intro hs; exact absurd (Finset.mem_univ s) hs
      · intro j _ hjr
        refine Finset.sum_eq_zero fun k _ => ?_
        simp [hjr]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    rw [hdecomp]
    exact Finset.aestronglyMeasurable_sum Finset.univ fun j _ =>
      Finset.aestronglyMeasurable_sum Finset.univ fun k _ =>
        (hprod_entry j k).smul_const (Matrix.single j k (1 : ℝ))
  have hint_lhs : Integrable (fun ω => ‖(X ω)ᵀ * Y ω‖) μ :=
    hdom.mono' hmeas_mat.norm (Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hpt ω)
  exact (integral_mono hint_lhs hdom hpt).trans (integral_mul_norm_le_Lp_mul_Lq hpq hX hY)

/-- ECON Result (Cauchy-Schwarz Inequality B.32).
Random-matrix Cauchy-Schwarz inequality under the spectral (`L²` operator) norm (`p = q = 2`):
`∫ ω, ‖(X ω)ᵀ * Y ω‖ ∂μ ≤ (∫ ω, ‖X ω‖ ^ 2 ∂μ) ^ (1 / 2) * (∫ ω, ‖Y ω‖ ^ 2 ∂μ) ^ (1 / 2)`. -/
theorem result_cauchy_schwarz_inequality_b_spectral {Ω m n : Type*} [MeasurableSpace Ω]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {μ : Measure Ω} {X Y : Ω → Matrix m n ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    (∫ ω, ‖(X ω)ᵀ * Y ω‖ ∂μ) ≤
      (∫ ω, ‖X ω‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
        (∫ ω, ‖Y ω‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
  have htwo : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  exact result_h_lder_s_inequality_2_spectral Real.HolderConjugate.two_two
    (htwo.symm ▸ hX) (htwo.symm ▸ hY)

end SpectralRandomMatrices

/-- ECON Result (Hölder's Inequality B.31).
Combined random-matrix Hölder inequality `𝔼‖X′Y‖ ≤ (𝔼‖X‖^p)^(1/p) * (𝔼‖Y‖^q)^(1/q)` for both the
Frobenius norm (`Matrix.frobeniusNormedAddCommGroup`) and the spectral (`L²` operator,
`Matrix.instL2OpNormedAddCommGroup`) norm. -/
theorem result_h_lder_s_inequality_2 {Ω m n : Type*} [MeasurableSpace Ω]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {μ : Measure Ω} {p q : ℝ} (hpq : p.HolderConjugate q)
    {X Y : Ω → Matrix m n ℝ} :
    (letI : NormedAddCommGroup (Matrix m n ℝ) := Matrix.frobeniusNormedAddCommGroup
     letI : NormedAddCommGroup (Matrix n n ℝ) := Matrix.frobeniusNormedAddCommGroup
     MemLp X (ENNReal.ofReal p) μ → MemLp Y (ENNReal.ofReal q) μ →
       (∫ ω, ‖(X ω)ᵀ * Y ω‖ ∂μ) ≤
         (∫ ω, ‖X ω‖ ^ p ∂μ) ^ (1 / p) * (∫ ω, ‖Y ω‖ ^ q ∂μ) ^ (1 / q)) ∧
    (letI : NormedAddCommGroup (Matrix m n ℝ) := Matrix.instL2OpNormedAddCommGroup
     letI : NormedAddCommGroup (Matrix n n ℝ) := Matrix.instL2OpNormedAddCommGroup
     MemLp X (ENNReal.ofReal p) μ → MemLp Y (ENNReal.ofReal q) μ →
       (∫ ω, ‖(X ω)ᵀ * Y ω‖ ∂μ) ≤
         (∫ ω, ‖X ω‖ ^ p ∂μ) ^ (1 / p) * (∫ ω, ‖Y ω‖ ^ q ∂μ) ^ (1 / q)) :=
  ⟨fun hX hY => result_h_lder_s_inequality_2_frobenius hpq hX hY,
   fun hX hY => result_h_lder_s_inequality_2_spectral hpq hX hY⟩

/-- ECON Result (Cauchy-Schwarz Inequality B.32).
Combined random-matrix Cauchy-Schwarz inequality `𝔼‖X′Y‖ ≤ (𝔼‖X‖^2)^(1/2) * (𝔼‖Y‖^2)^(1/2)` for
both the Frobenius norm and the spectral (`L²` operator) norm. -/
theorem result_cauchy_schwarz_inequality_b {Ω m n : Type*} [MeasurableSpace Ω]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {μ : Measure Ω} {X Y : Ω → Matrix m n ℝ} :
    (letI : NormedAddCommGroup (Matrix m n ℝ) := Matrix.frobeniusNormedAddCommGroup
     letI : NormedAddCommGroup (Matrix n n ℝ) := Matrix.frobeniusNormedAddCommGroup
     MemLp X 2 μ → MemLp Y 2 μ →
       (∫ ω, ‖(X ω)ᵀ * Y ω‖ ∂μ) ≤
         (∫ ω, ‖X ω‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
           (∫ ω, ‖Y ω‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)) ∧
    (letI : NormedAddCommGroup (Matrix m n ℝ) := Matrix.instL2OpNormedAddCommGroup
     letI : NormedAddCommGroup (Matrix n n ℝ) := Matrix.instL2OpNormedAddCommGroup
     MemLp X 2 μ → MemLp Y 2 μ →
       (∫ ω, ‖(X ω)ᵀ * Y ω‖ ∂μ) ≤
         (∫ ω, ‖X ω‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
           (∫ ω, ‖Y ω‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)) :=
  ⟨fun hX hY => result_cauchy_schwarz_inequality_b_frobenius hX hY,
   fun hX hY => result_cauchy_schwarz_inequality_b_spectral hX hY⟩

/-- ECON Result (Matrix Cauchy-Schwarz Inequality B.33).
Generalized-inverse predicate (`A⁻`): a matrix `G : Matrix n m ℝ` is a generalized inverse of
`A : Matrix m n ℝ` if `A * G * A = A`. -/
def IsGeneralizedInverse {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (G : Matrix n m ℝ) : Prop :=
  A * G * A = A

private theorem integral_mul_linComb_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {m n : ℕ} {U : Ω → EuclideanSpace ℝ (Fin m)} {V : Ω → EuclideanSpace ℝ (Fin n)}
    (hU : MemLp U 2 μ) (hV : MemLp V 2 μ)
    (a : Fin m → ℝ) (b : Fin n → ℝ) :
    Integrable (fun ω => (∑ r : Fin m, a r * U ω r) * (∑ j : Fin n, b j * V ω j)) μ ∧
      (∫ ω, (∑ r : Fin m, a r * U ω r) * (∑ j : Fin n, b j * V ω j) ∂μ) =
        a ⬝ᵥ ((Matrix.of fun r j => ∫ ω, U ω r * V ω j ∂μ) *ᵥ b) := by
  have hUi : ∀ r : Fin m, MemLp (fun ω => U ω r) 2 μ := hU.eval_piLp
  have hVj : ∀ j : Fin n, MemLp (fun ω => V ω j) 2 μ := hV.eval_piLp
  have hint_UV : ∀ (r : Fin m) (j : Fin n), Integrable (fun ω => U ω r * V ω j) μ :=
    fun r j => (hUi r).integrable_mul (hVj j)
  have hexp : (fun ω => (∑ r : Fin m, a r * U ω r) * (∑ j : Fin n, b j * V ω j)) =
      fun ω => ∑ r : Fin m, ∑ j : Fin n, (a r * b j) * (U ω r * V ω j) := by
    ext ω
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hint : Integrable (fun ω => ∑ r : Fin m, ∑ j : Fin n, (a r * b j) * (U ω r * V ω j)) μ :=
    integrable_finsetSum _ fun r _ =>
      integrable_finsetSum _ fun j _ => (hint_UV r j).const_mul (a r * b j)
  rw [hexp]
  refine ⟨hint, ?_⟩
  rw [integral_finsetSum _ fun r _ =>
    integrable_finsetSum _ fun j _ => (hint_UV r j).const_mul (a r * b j)]
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [integral_finsetSum _ fun j _ => (hint_UV r j).const_mul (a r * b j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]
  ring

private theorem posSemidef_sub_ginv_of_ker {k ℓ : ℕ}
    {S_XX : Matrix (Fin k) (Fin k) ℝ} {S_YX : Matrix (Fin ℓ) (Fin k) ℝ}
    {S_XY : Matrix (Fin k) (Fin ℓ) ℝ} {S_YY : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    {G : Matrix (Fin k) (Fin k) ℝ}
    (hXX_symm : S_XXᵀ = S_XX) (hYY_symm : S_YYᵀ = S_YY) (hXY_eq : S_XY = S_YXᵀ)
    (hG : IsGeneralizedInverse S_XX G)
    (hker : ∀ v : Fin k → ℝ, S_XX *ᵥ v = 0 → S_YX *ᵥ v = 0)
    (hquad : ∀ (a : Fin ℓ → ℝ) (b : Fin k → ℝ),
      0 ≤ a ⬝ᵥ (S_YY *ᵥ a) - 2 * (a ⬝ᵥ (S_YX *ᵥ b)) + b ⬝ᵥ (S_XX *ᵥ b)) :
    (S_YY - S_YX * G * S_XY).PosSemidef := by
  have hG' : S_XX * G * S_XX = S_XX := hG
  have hYX_inv : S_YX * G * S_XX = S_YX := by
    apply Matrix.ext_of_mulVec_single
    intro j
    have hv : S_XX *ᵥ (((1 : Matrix (Fin k) (Fin k) ℝ) - G * S_XX) *ᵥ Pi.single j 1) = 0 := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hG',
        sub_self, Matrix.zero_mulVec]
    have hYXv := hker _ hv
    rw [Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
      Matrix.sub_mulVec, sub_eq_zero] at hYXv
    exact hYXv.symm
  have hXY_inv : S_XX * Gᵀ * S_XY = S_XY := by
    calc S_XX * Gᵀ * S_XY
        = (S_YX * G * S_XX)ᵀ := by
            rw [Matrix.transpose_mul, Matrix.transpose_mul, hXX_symm, ← hXY_eq, Matrix.mul_assoc]
      _ = S_XY := by rw [hYX_inv, hXY_eq]
  have hGt_eq : S_YX * Gᵀ * S_XY = S_YX * G * S_XY := by
    calc S_YX * Gᵀ * S_XY
        = (S_YX * G * S_XX) * Gᵀ * S_XY := by rw [hYX_inv]
      _ = S_YX * G * (S_XX * Gᵀ * S_XY) := by simp only [Matrix.mul_assoc]
      _ = S_YX * G * S_XY := by rw [hXY_inv]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun a => ?_⟩
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub, hYY_symm]
    congr 1
    calc (S_YX * G * S_XY)ᵀ
        = S_XYᵀ * Gᵀ * S_YXᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = S_YX * Gᵀ * S_XY := by rw [hXY_eq, Matrix.transpose_transpose]
      _ = S_YX * G * S_XY := hGt_eq
  · simp only [star_trivial]
    let b : Fin k → ℝ := Gᵀ *ᵥ (S_XY *ᵥ a)
    have hab_alg : a ⬝ᵥ (S_YX *ᵥ b) = a ⬝ᵥ ((S_YX * G * S_XY) *ᵥ a) := by
      dsimp [b]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hGt_eq]
    have hbb_alg : b ⬝ᵥ (S_XX *ᵥ b) = a ⬝ᵥ ((S_YX * G * S_XY) *ᵥ a) := by
      have hl : S_XY *ᵥ a = a ᵥ* S_YX := by rw [hXY_eq, Matrix.mulVec_transpose]
      calc b ⬝ᵥ (S_XX *ᵥ b)
          = (Gᵀ *ᵥ (S_XY *ᵥ a)) ⬝ᵥ (S_XX *ᵥ (Gᵀ *ᵥ (S_XY *ᵥ a))) := rfl
        _ = ((S_XY *ᵥ a) ᵥ* G) ⬝ᵥ (S_XX *ᵥ (Gᵀ *ᵥ (S_XY *ᵥ a))) := by
              rw [Matrix.mulVec_transpose G (S_XY *ᵥ a)]
        _ = (S_XY *ᵥ a) ⬝ᵥ (G *ᵥ (S_XX *ᵥ (Gᵀ *ᵥ (S_XY *ᵥ a)))) :=
              (Matrix.dotProduct_mulVec _ _ _).symm
        _ = (a ᵥ* S_YX) ⬝ᵥ ((G * (S_XX * Gᵀ * S_XY)) *ᵥ a) := by
              nth_rw 1 [hl]
              rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
              simp only [Matrix.mul_assoc]
        _ = a ⬝ᵥ ((S_YX * (G * S_XY)) *ᵥ a) := by
              rw [hXY_inv, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
        _ = a ⬝ᵥ ((S_YX * G * S_XY) *ᵥ a) := by rw [Matrix.mul_assoc]
    have hq := hquad a b
    rw [hab_alg, hbb_alg] at hq
    rw [Matrix.sub_mulVec, dotProduct_sub]
    linarith

/-- ECON Result (Matrix Cauchy-Schwarz Inequality B.33).
Tripathi (1999) matrix Cauchy-Schwarz inequality in Loewner order: for square-integrable random
vectors `X : Ω → EuclideanSpace ℝ (Fin k)` (`MemLp X 2 μ`) and `Y : Ω → EuclideanSpace ℝ (Fin ℓ)`
(`MemLp Y 2 μ`), and *any* generalized inverse `G` of `Σ_XX = 𝔼[X X′]` (`Σ_XX * G * Σ_XX = Σ_XX`,
symmetry of `G` not required), `Σ_YY - Σ_YX * G * Σ_XY` is positive semidefinite. -/
theorem result_matrix_cauchy_schwarz_inequality {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {k ℓ : ℕ} {X : Ω → EuclideanSpace ℝ (Fin k)} {Y : Ω → EuclideanSpace ℝ (Fin ℓ)}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (G : Matrix (Fin k) (Fin k) ℝ)
    (hG : IsGeneralizedInverse (Matrix.of fun i j => ∫ ω, X ω i * X ω j ∂μ) G) :
    ((Matrix.of fun r s => ∫ ω, Y ω r * Y ω s ∂μ) -
      (Matrix.of fun r j => ∫ ω, Y ω r * X ω j ∂μ) * G *
        (Matrix.of fun i s => ∫ ω, X ω i * Y ω s ∂μ)).PosSemidef := by
  refine posSemidef_sub_ginv_of_ker
    (by ext i j; simp [mul_comm])
    (by ext r s; simp [mul_comm])
    (by ext i r; simp [mul_comm])
    hG ?_ ?_
  · intro v hv
    obtain ⟨hint_vv, heq_vv⟩ := integral_mul_linComb_eq μ hX hX v v
    rw [hv, dotProduct_zero] at heq_vv
    have hae_sq : (fun ω => (∑ i : Fin k, v i * X ω i) * (∑ j : Fin k, v j * X ω j)) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun _ => mul_self_nonneg _) hint_vv).mp heq_vv
    have hae_v : ∀ᵐ ω ∂μ, ∑ i : Fin k, v i * X ω i = 0 := by
      filter_upwards [hae_sq] with ω hω
      exact mul_self_eq_zero.mp hω
    ext r
    have h_entry : Pi.single r (1 : ℝ) ⬝ᵥ
        ((Matrix.of fun r' j => ∫ ω, Y ω r' * X ω j ∂μ) *ᵥ v) =
        ((Matrix.of fun r' j => ∫ ω, Y ω r' * X ω j ∂μ) *ᵥ v) r := by simp
    rw [Pi.zero_apply, ← h_entry, ← (integral_mul_linComb_eq μ hY hX (Pi.single r 1) v).2]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hae_v] with ω hω
    simp [hω]
  · intro a b
    obtain ⟨hint_aa, heq_aa⟩ := integral_mul_linComb_eq μ hY hY a a
    obtain ⟨hint_ab, heq_ab⟩ := integral_mul_linComb_eq μ hY hX a b
    obtain ⟨hint_bb, heq_bb⟩ := integral_mul_linComb_eq μ hX hX b b
    let f_aa : Ω → ℝ := fun ω => (∑ r : Fin ℓ, a r * Y ω r) * (∑ s : Fin ℓ, a s * Y ω s)
    let f_ab : Ω → ℝ := fun ω => (∑ r : Fin ℓ, a r * Y ω r) * (∑ j : Fin k, b j * X ω j)
    let f_bb : Ω → ℝ := fun ω => (∑ i : Fin k, b i * X ω i) * (∑ j : Fin k, b j * X ω j)
    let f_sub : Ω → ℝ := fun ω => f_aa ω - 2 * f_ab ω
    have hint_sub : Integrable f_sub μ := hint_aa.sub (hint_ab.const_mul 2)
    have hresid_nn : 0 ≤ ∫ ω, f_sub ω + f_bb ω ∂μ := by
      refine integral_nonneg fun ω => ?_
      dsimp [f_sub, f_aa, f_ab, f_bb]
      have hsq : ((∑ r : Fin ℓ, a r * Y ω r) - (∑ i : Fin k, b i * X ω i)) ^ 2 =
          (∑ r : Fin ℓ, a r * Y ω r) * (∑ s : Fin ℓ, a s * Y ω s) -
            2 * ((∑ r : Fin ℓ, a r * Y ω r) * (∑ j : Fin k, b j * X ω j)) +
            (∑ i : Fin k, b i * X ω i) * (∑ j : Fin k, b j * X ω j) := by ring
      rw [← hsq]
      exact sq_nonneg _
    rw [integral_add hint_sub hint_bb] at hresid_nn
    dsimp [f_sub] at hresid_nn
    rwa [integral_sub hint_aa (hint_ab.const_mul 2), integral_const_mul,
      heq_aa, heq_ab, heq_bb] at hresid_nn

/-- ECON Result (Matrix Cauchy-Schwarz Inequality B.33).
Invariance to the choice of generalized inverse: for any two generalized inverses `G₁, G₂` of
`Σ_XX`, `Σ_YX G₁ Σ_XY = Σ_YX G₂ Σ_XY`. -/
theorem result_matrix_cauchy_schwarz_inequality_ginv_invariant {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {k ℓ : ℕ} {X : Ω → EuclideanSpace ℝ (Fin k)}
    {Y : Ω → EuclideanSpace ℝ (Fin ℓ)} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (G₁ G₂ : Matrix (Fin k) (Fin k) ℝ)
    (hG₁ : IsGeneralizedInverse (Matrix.of fun i j => ∫ ω, X ω i * X ω j ∂μ) G₁)
    (hG₂ : IsGeneralizedInverse (Matrix.of fun i j => ∫ ω, X ω i * X ω j ∂μ) G₂) :
    (Matrix.of fun r j => ∫ ω, Y ω r * X ω j ∂μ) * G₁ *
        (Matrix.of fun i s => ∫ ω, X ω i * Y ω s ∂μ) =
      (Matrix.of fun r j => ∫ ω, Y ω r * X ω j ∂μ) * G₂ *
        (Matrix.of fun i s => ∫ ω, X ω i * Y ω s ∂μ) := by
  have key : ∀ (C : Matrix (Fin ℓ) (Fin ℓ) ℝ) (M : Matrix (Fin ℓ) (Fin k) ℝ)
      (N : Matrix (Fin k) (Fin ℓ) ℝ),
      (∀ t : ℝ, (C - M * (G₁ + t • (G₂ - G₁)) * N).PosSemidef) →
        M * G₁ * N = M * G₂ * N := by
    intro C M N hPSD
    have hexp : ∀ t : ℝ, C - M * (G₁ + t • (G₂ - G₁)) * N =
        (C - M * G₁ * N) - t • (M * (G₂ - G₁) * N) := by
      intro t
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_sub, Matrix.sub_mul, smul_sub]
      abel
    have hPSD' : ∀ t : ℝ, ((C - M * G₁ * N) - t • (M * (G₂ - G₁) * N)).PosSemidef :=
      fun t => hexp t ▸ hPSD t
    have hDsymm : (M * (G₂ - G₁) * N)ᵀ = M * (G₂ - G₁) * N := by
      have h0 := (hPSD' 0).isHermitian
      have h1 := (hPSD' 1).isHermitian
      rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, zero_smul, sub_zero] at h0
      rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, one_smul,
        Matrix.transpose_sub, h0] at h1
      exact sub_right_injective h1
    have hlin : ∀ (t : ℝ) (a : Fin ℓ → ℝ),
        a ⬝ᵥ (((C - M * G₁ * N) - t • (M * (G₂ - G₁) * N)) *ᵥ a) =
          a ⬝ᵥ ((C - M * G₁ * N) *ᵥ a) - t * (a ⬝ᵥ ((M * (G₂ - G₁) * N) *ᵥ a)) := by
      intro t a
      rw [Matrix.sub_mulVec (C - M * G₁ * N), Matrix.smul_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul]
    have hquad : ∀ a : Fin ℓ → ℝ, a ⬝ᵥ ((M * (G₂ - G₁) * N) *ᵥ a) = 0 := by
      intro a
      by_contra hd
      have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp
        (hPSD' ((a ⬝ᵥ ((C - M * G₁ * N) *ᵥ a) + 1) /
          (a ⬝ᵥ ((M * (G₂ - G₁) * N) *ᵥ a))))).2 a
      rw [star_trivial, hlin, div_mul_cancel₀ _ hd] at h
      linarith
    have hD0 : M * (G₂ - G₁) * N = 0 := by
      ext i j
      have hji : (M * (G₂ - G₁) * N) j i = (M * (G₂ - G₁) * N) i j := by
        have := congr_fun (congr_fun hDsymm i) j
        simpa [Matrix.transpose_apply] using this
      have e1 := hquad (Pi.single i 1 + Pi.single j 1)
      have e2 := hquad (Pi.single i 1)
      have e3 := hquad (Pi.single j 1)
      simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add, single_dotProduct,
        one_mul] at e1 e2 e3
      simp only [Matrix.mulVec, dotProduct_single, mul_one] at e1 e2 e3
      simp only [Matrix.zero_apply]
      linarith
    have hsub : M * G₂ * N - M * G₁ * N = 0 := by
      rw [← hD0, Matrix.mul_sub, Matrix.sub_mul]
    exact (sub_eq_zero.mp hsub).symm
  refine key (Matrix.of fun r s => ∫ ω, Y ω r * Y ω s ∂μ) _ _ fun t => ?_
  refine result_matrix_cauchy_schwarz_inequality μ hX hY _ ?_
  unfold IsGeneralizedInverse at hG₁ hG₂ ⊢
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
    Matrix.sub_mul, hG₁, hG₂, sub_self, smul_zero, add_zero]

/-- ECON Result (Minkowski's Inequality B.34).
`L^p` Minkowski inequality in `ℝ≥0∞`: for `1 ≤ p` and any normed group `E` (including `Matrix`
under either the Frobenius or spectral norm),
`eLpNorm (X + Y) p μ ≤ eLpNorm X p μ + eLpNorm Y p μ`. -/
theorem result_minkowski_s_inequality_b_2_eLpNorm {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] (μ : Measure Ω) (X Y : Ω → E) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (X + Y) p μ ≤ eLpNorm X p μ + eLpNorm Y p μ :=
  eLpNorm_add_le hp

/-- ECON Result (Minkowski's Inequality B.34).
`L^p` Minkowski inequality for real `1 ≤ p` in both `eLpNorm` (`ℝ≥0∞`) and Bochner `rpow` forms
(`(𝔼‖X + Y‖^p)^(1/p) ≤ (𝔼‖X‖^p)^(1/p) + (𝔼‖Y‖^p)^(1/p)`), valid for any normed group `E`
(including `Matrix m n ℝ` equipped with either the Frobenius or spectral norm). -/
theorem result_minkowski_s_inequality_b_2 {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] (μ : Measure Ω) {p : ℝ} (hp : 1 ≤ p) (X Y : Ω → E) :
    eLpNorm (X + Y) (ENNReal.ofReal p) μ ≤
        eLpNorm X (ENNReal.ofReal p) μ + eLpNorm Y (ENNReal.ofReal p) μ ∧
      (MemLp X (ENNReal.ofReal p) μ → MemLp Y (ENNReal.ofReal p) μ →
        (∫ ω, ‖X ω + Y ω‖ ^ p ∂μ) ^ (1 / p) ≤
          (∫ ω, ‖X ω‖ ^ p ∂μ) ^ (1 / p) + (∫ ω, ‖Y ω‖ ^ p ∂μ) ^ (1 / p)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
  have hel : eLpNorm (X + Y) (ENNReal.ofReal p) μ ≤
      eLpNorm X (ENNReal.ofReal p) μ + eLpNorm Y (ENNReal.ofReal p) μ :=
    eLpNorm_add_le hp_enn
  refine ⟨hel, fun hX hY => ?_⟩
  have hXY : MemLp (X + Y) (ENNReal.ofReal p) μ := hX.add hY
  have htoReal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hX.eLpNorm_ne_top, hY.eLpNorm_ne_top⟩) hel
  rw [ENNReal.toReal_add hX.eLpNorm_ne_top hY.eLpNorm_ne_top,
    toReal_eLpNorm_eq_integral_rpow hp0 hXY,
    toReal_eLpNorm_eq_integral_rpow hp0 hX,
    toReal_eLpNorm_eq_integral_rpow hp0 hY] at htoReal
  exact htoReal

/-- ECON Result (Lyapunov's Inequality B.35).
Lyapunov's inequality in `ℝ≥0∞`: on a probability space, `r ≤ p` implies
`eLpNorm X r μ ≤ eLpNorm X p μ` for any normed group `E` (including `Matrix` under either norm). -/
theorem result_lyapunov_s_inequality_b_eLpNorm {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → E) {r p : ℝ≥0∞} (hrp : r ≤ p) :
    eLpNorm X r μ ≤ eLpNorm X p μ :=
  eLpNorm_le_eLpNorm_of_exponent_le hrp

/-- ECON Result (Lyapunov's Inequality B.35).
Lyapunov's inequality on a probability space for `0 < r ≤ p` in both `eLpNorm` (`ℝ≥0∞`) and
Bochner `rpow` forms (`(𝔼‖X‖^r)^(1/r) ≤ (𝔼‖X‖^p)^(1/p)`), valid for any normed group `E`
(including `Matrix m n ℝ` equipped with either the Frobenius or spectral norm). -/
theorem result_lyapunov_s_inequality_b {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {r p : ℝ} (hr : 0 < r) (hrp : r ≤ p) (X : Ω → E) :
    eLpNorm X (ENNReal.ofReal r) μ ≤ eLpNorm X (ENNReal.ofReal p) μ ∧
      (MemLp X (ENNReal.ofReal p) μ →
        (∫ ω, ‖X ω‖ ^ r ∂μ) ^ (1 / r) ≤ (∫ ω, ‖X ω‖ ^ p ∂μ) ^ (1 / p)) := by
  have hp : 0 < p := hr.trans_le hrp
  have hrp_enn : ENNReal.ofReal r ≤ ENNReal.ofReal p := ENNReal.ofReal_le_ofReal hrp
  have hel : eLpNorm X (ENNReal.ofReal r) μ ≤ eLpNorm X (ENNReal.ofReal p) μ :=
    eLpNorm_le_eLpNorm_of_exponent_le hrp_enn
  refine ⟨hel, fun hX => ?_⟩
  have hXr : MemLp X (ENNReal.ofReal r) μ := hX.mono_exponent hrp_enn
  have htoReal := ENNReal.toReal_mono hX.eLpNorm_ne_top hel
  rw [toReal_eLpNorm_eq_integral_rpow hr hXr, toReal_eLpNorm_eq_integral_rpow hp hX] at htoReal
  exact htoReal

end Hansen_METRICS.AppB
