import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.Taylor

/-!
PSE Appendix A, Part 2: Exponential, Logarithm, Differentiation, and Taylor's Theorem
(Sections A.4-A.7).
-/

noncomputable section

open Set Function Filter Finset Nat Asymptotics
open scoped Topology Nat

namespace Hansen_PSE.AppA

/-! ### Section A.4: Exponential Function -/

/-- PSE Theorem A.7.
Part 1 (corrected from `exp 0` to `exp 1`): `e = exp 1 = ∑_{i=0}^∞ 1 / i!`. -/
theorem theorem_A_7_part1 :
    HasSum (fun i : ℕ => (1 : ℝ) / (i ! : ℝ)) (Real.exp 1) ∧
      (∑' i : ℕ, (1 : ℝ) / (i ! : ℝ)) = Real.exp 1 := by
  have h : HasSum (fun i : ℕ => (1 : ℝ) / (i ! : ℝ)) (Real.exp 1) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa [one_pow] using NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)
  exact ⟨h, h.tsum_eq⟩

/-- PSE Theorem A.7.
Part 2: `exp x = lim_{n → ∞} (1 + x / n) ^ n`. -/
theorem theorem_A_7_part2 (x : ℝ) :
    Tendsto (fun n : ℕ => (1 + x / (n : ℝ)) ^ n) atTop (𝓝 (Real.exp x)) :=
  Real.tendsto_one_add_div_pow_exp x

/-- PSE Theorem A.7.
Part 3: `(exp a) ^ b = exp (a * b)` for all `a, b : ℝ`. -/
theorem theorem_A_7_part3 (a b : ℝ) :
    (Real.exp a) ^ b = Real.exp (a * b) :=
  (Real.exp_mul a b).symm

/-- PSE Theorem A.7.
Part 4: `exp (a + b) = exp a * exp b` for all `a, b : ℝ`. -/
theorem theorem_A_7_part4 (a b : ℝ) :
    Real.exp (a + b) = Real.exp a * Real.exp b :=
  Real.exp_add a b

/-- PSE Theorem A.7.
Part 5: `exp` is strictly increasing on `ℝ`, everywhere positive, and strictly convex. -/
theorem theorem_A_7_part5 :
    StrictMono Real.exp ∧ (∀ x : ℝ, 0 < Real.exp x) ∧
      StrictConvexOn ℝ univ Real.exp ∧ ConvexOn ℝ univ Real.exp :=
  ⟨Real.exp_strictMono, Real.exp_pos, strictConvexOn_exp, convexOn_exp⟩

/-- PSE Theorem A.7.
Combined properties of the exponential function. -/
theorem theorem_A_7 :
    HasSum (fun i : ℕ => (1 : ℝ) / (i ! : ℝ)) (Real.exp 1) ∧
    (∀ x : ℝ, Tendsto (fun n : ℕ => (1 + x / (n : ℝ)) ^ n) atTop (𝓝 (Real.exp x))) ∧
    (∀ a b : ℝ, (Real.exp a) ^ b = Real.exp (a * b)) ∧
    (∀ a b : ℝ, Real.exp (a + b) = Real.exp a * Real.exp b) ∧
    StrictMono Real.exp ∧ (∀ x : ℝ, 0 < Real.exp x) ∧ StrictConvexOn ℝ univ Real.exp :=
  ⟨theorem_A_7_part1.1, theorem_A_7_part2, theorem_A_7_part3, theorem_A_7_part4,
   Real.exp_strictMono, Real.exp_pos, strictConvexOn_exp⟩

/-! ### Section A.5: Logarithm -/

/-- PSE Theorem A.8.
Part 1: `log (a * b) = log a + log b` for `a > 0` and `b > 0`. -/
theorem theorem_A_8_part1 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log (a * b) = Real.log a + Real.log b :=
  Real.log_mul ha.ne' hb.ne'

/-- PSE Theorem A.8.
Part 2: `log (a ^ b) = b * log a` for `a > 0` and `b : ℝ`. -/
theorem theorem_A_8_part2 {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Real.log (a ^ b) = b * Real.log a :=
  Real.log_rpow ha b

/-- PSE Theorem A.8.
Part 3: `log 1 = 0`. -/
theorem theorem_A_8_part3 :
    Real.log 1 = 0 :=
  Real.log_one

/-- PSE Theorem A.8.
Part 4: `log e = log (exp 1) = 1`. -/
theorem theorem_A_8_part4 :
    Real.log (Real.exp 1) = 1 :=
  Real.log_exp 1

/-- PSE Theorem A.8.
Part 5: `log` is strictly increasing and strictly concave on `(0, ∞)`. -/
theorem theorem_A_8_part5 :
    StrictMonoOn Real.log (Ioi 0) ∧ StrictConcaveOn ℝ (Ioi 0) Real.log ∧
      ConcaveOn ℝ (Ioi 0) Real.log :=
  ⟨Real.strictMonoOn_log, strictConcaveOn_log_Ioi, strictConcaveOn_log_Ioi.concaveOn⟩

/-- PSE Theorem A.8.
Combined properties of the natural logarithm. -/
theorem theorem_A_8 :
    (∀ {a b : ℝ}, 0 < a → 0 < b → Real.log (a * b) = Real.log a + Real.log b) ∧
    (∀ {a : ℝ} (b : ℝ), 0 < a → Real.log (a ^ b) = b * Real.log a) ∧
    Real.log 1 = 0 ∧
    Real.log (Real.exp 1) = 1 ∧
    StrictMonoOn Real.log (Ioi 0) ∧ StrictConcaveOn ℝ (Ioi 0) Real.log :=
  ⟨fun ha hb => theorem_A_8_part1 ha hb,
   fun b ha => theorem_A_8_part2 ha b,
   theorem_A_8_part3, theorem_A_8_part4,
   Real.strictMonoOn_log, strictConcaveOn_log_Ioi⟩

/-! ### Section A.6: Differentiation -/

/-- PSE Theorem A.9.
Chain Rule of Differentiation: if `g` has derivative `g'` at `x` and `f` has derivative `f'` at
`g x`, then `f ∘ g` has derivative `f' * g'` at `x`. -/
theorem theorem_A_9 {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hg : HasDerivAt g g' x) (hf : HasDerivAt f f' (g x)) :
    HasDerivAt (f ∘ g) (f' * g') x :=
  hf.comp x hg

/-- PSE Theorem A.10.
Quotient Rule of Differentiation (titled "Derivative Rule" in the text): if `u` and `v` have
derivatives `u'` and `v'` at `x` and `v x ≠ 0`, then `u / v` has derivative
`(u' * v x - u x * v') / (v x) ^ 2` at `x`. -/
theorem theorem_A_10 {u v : ℝ → ℝ} {u' v' x : ℝ}
    (hu : HasDerivAt u u' x) (hv : HasDerivAt v v' x) (hvx : v x ≠ 0) :
    HasDerivAt (fun t => u t / v t) ((u' * v x - u x * v') / (v x) ^ 2) x :=
  hu.div hv hvx

/-- PSE Theorem A.11.
Linearity of Differentiation: `(a * g + b * f)'(x) = a * g'(x) + b * f'(x)`. -/
theorem theorem_A_11 {f g : ℝ → ℝ} {f' g' x : ℝ} (a b : ℝ)
    (hg : HasDerivAt g g' x) (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => a * g t + b * f t) (a * g' + b * f') x :=
  (hg.const_mul a).add (hf.const_mul b)

/-- PSE Theorem A.12.
L'Hôpital's Rule (corrected: assuming the limit of `f' / g'` exists along `𝓝[≠] c` rather than
the limit of `f / g`). -/
theorem theorem_A_12 {f g f' g' : ℝ → ℝ} {c : ℝ} {l : Filter ℝ}
    (hff' : ∀ᶠ x in 𝓝[≠] c, HasDerivAt f (f' x) x)
    (hgg' : ∀ᶠ x in 𝓝[≠] c, HasDerivAt g (g' x) x)
    (hg' : ∀ᶠ x in 𝓝[≠] c, g' x ≠ 0)
    (hf0 : Tendsto f (𝓝[≠] c) (𝓝 0))
    (hg0 : Tendsto g (𝓝[≠] c) (𝓝 0))
    (hdiv : Tendsto (fun x => f' x / g' x) (𝓝[≠] c) l) :
    Tendsto (fun x => f x / g x) (𝓝[≠] c) l :=
  HasDerivAt.lhopital_zero_nhdsNE hff' hgg' hg' hf0 hg0 hdiv

/-- PSE Theorem A.12.
L'Hôpital's Rule as `x → +∞`. -/
theorem theorem_A_12_atTop {f g f' g' : ℝ → ℝ} {l : Filter ℝ}
    (hff' : ∀ᶠ x in atTop, HasDerivAt f (f' x) x)
    (hgg' : ∀ᶠ x in atTop, HasDerivAt g (g' x) x)
    (hg' : ∀ᶠ x in atTop, g' x ≠ 0)
    (hf0 : Tendsto f atTop (𝓝 0))
    (hg0 : Tendsto g atTop (𝓝 0))
    (hdiv : Tendsto (fun x => f' x / g' x) atTop l) :
    Tendsto (fun x => f x / g x) atTop l :=
  HasDerivAt.lhopital_zero_atTop hff' hgg' hg' hf0 hg0 hdiv

/-- PSE Theorem A.12.
L'Hôpital's Rule as `x → -∞` (the case `c = -∞`). -/
theorem theorem_A_12_atBot {f g f' g' : ℝ → ℝ} {l : Filter ℝ}
    (hff' : ∀ᶠ x in atBot, HasDerivAt f (f' x) x)
    (hgg' : ∀ᶠ x in atBot, HasDerivAt g (g' x) x)
    (hg' : ∀ᶠ x in atBot, g' x ≠ 0)
    (hf0 : Tendsto f atBot (𝓝 0))
    (hg0 : Tendsto g atBot (𝓝 0))
    (hdiv : Tendsto (fun x => f' x / g' x) atBot l) :
    Tendsto (fun x => f x / g x) atBot l :=
  HasDerivAt.lhopital_zero_atBot hff' hgg' hg' hf0 hg0 hdiv

/-- PSE Theorem A.13.
Part 1: `(d/dx) c = 0`. -/
theorem theorem_A_13_part1 (c x : ℝ) :
    HasDerivAt (fun _ : ℝ => c) 0 x :=
  hasDerivAt_const x c

/-- PSE Theorem A.13.
Part 2: `(d/dx) x ^ a = a * x ^ (a - 1)` for `x > 0` (or `x ≠ 0 ∨ 1 ≤ a`). -/
theorem theorem_A_13_part2 {x : ℝ} (a : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => t ^ a) (a * x ^ (a - 1)) x :=
  Real.hasDerivAt_rpow_const (Or.inl hx.ne')

/-- PSE Theorem A.13.
Part 3: `(d/dx) exp x = exp x`. -/
theorem theorem_A_13_part3 (x : ℝ) :
    HasDerivAt Real.exp (Real.exp x) x :=
  Real.hasDerivAt_exp x

/-- PSE Theorem A.13.
Part 4: `(d/dx) log x = 1 / x` for `x ≠ 0`. -/
theorem theorem_A_13_part4 {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt Real.log (1 / x) x := by
  simpa only [one_div] using Real.hasDerivAt_log hx

/-- PSE Theorem A.13.
Part 5 (corrected from `a ^ x * log x` to `a ^ x * log a`): `(d/dx) a ^ x = a ^ x * log a` for
`a > 0`. -/
theorem theorem_A_13_part5 {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasDerivAt (fun t : ℝ => a ^ t) (a ^ x * Real.log a) x :=
  (Real.hasStrictDerivAt_const_rpow ha x).hasDerivAt

/-- PSE Theorem A.13.
Combined common derivatives. -/
theorem theorem_A_13 :
    (∀ c x : ℝ, HasDerivAt (fun _ : ℝ => c) 0 x) ∧
    (∀ {x : ℝ} (a : ℝ), 0 < x → HasDerivAt (fun t : ℝ => t ^ a) (a * x ^ (a - 1)) x) ∧
    (∀ x : ℝ, HasDerivAt Real.exp (Real.exp x) x) ∧
    (∀ {x : ℝ}, x ≠ 0 → HasDerivAt Real.log (1 / x) x) ∧
    (∀ {a : ℝ} (x : ℝ), 0 < a → HasDerivAt (fun t : ℝ => a ^ t) (a ^ x * Real.log a) x) :=
  ⟨theorem_A_13_part1, fun a hx => theorem_A_13_part2 a hx, theorem_A_13_part3,
   fun hx => theorem_A_13_part4 hx, fun x ha => theorem_A_13_part5 ha x⟩

/-! ### Section A.7: Mean Value Theorem and Taylor's Theorem -/

/-- PSE Theorem A.14.
Mean Value Theorem: if `a < b`, `f` is continuous on `[a, b]` and has derivative `f' x` at every
`x ∈ (a, b)`, then there exists `c ∈ (a, b)` such that `f' c = (f b - f a) / (b - a)`. -/
theorem theorem_A_14 {f f' : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hfc : ContinuousOn f (Icc a b))
    (hfd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) :
    ∃ c ∈ Ioo a b, f' c = (f b - f a) / (b - a) :=
  exists_hasDerivAt_eq_slope f f' hab hfc hfd

private lemma hasDerivAt_peano_poly (f : ℝ → ℝ) (a : ℝ) (m : ℕ) (x : ℝ) :
    HasDerivAt (fun t => ∑ k ∈ Finset.range (m + 2), iteratedDeriv k f a / (k ! : ℝ) * (t - a) ^ k)
      (∑ j ∈ Finset.range (m + 1), iteratedDeriv (j + 1) f a / (j ! : ℝ) * (x - a) ^ j) x := by
  have hpoly : ∀ t : ℝ,
      (∑ k ∈ Finset.range (m + 2), iteratedDeriv k f a / (k ! : ℝ) * (t - a) ^ k) =
      (∑ j ∈ Finset.range (m + 1),
        iteratedDeriv (j + 1) f a / ((j + 1)! : ℝ) * (t - a) ^ (j + 1)) + f a := by
    intro t
    rw [Finset.sum_range_succ']
    simp
  simp_rw [hpoly]
  have hterm : ∀ j : ℕ, HasDerivAt
      (fun t => iteratedDeriv (j + 1) f a / ((j + 1)! : ℝ) * (t - a) ^ (j + 1))
      (iteratedDeriv (j + 1) f a / (j ! : ℝ) * (x - a) ^ j) x := by
    intro j
    have hd := (((hasDerivAt_id' x).sub_const a).pow (j + 1)).const_mul
      (iteratedDeriv (j + 1) f a / ((j + 1)! : ℝ))
    refine hd.congr_deriv ?_
    have hj1 : (j + 1 : ℝ) ≠ 0 := by positivity
    have hjf : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    simp only [Nat.add_sub_cancel, mul_one]
    field_simp [hj1, hjf]
  simpa using (HasDerivAt.fun_sum (fun j _ => hterm j)).add_const (f a)

private lemma peano_taylor_succ {f : ℝ → ℝ} {a : ℝ} :
    ∀ n : ℕ,
      (∀ k < n, ∀ᶠ x in 𝓝 a, DifferentiableAt ℝ (iteratedDeriv k f) x) →
      DifferentiableAt ℝ (iteratedDeriv n f) a →
      (fun x => f x - ∑ k ∈ Finset.range (n + 2), iteratedDeriv k f a / (k ! : ℝ) * (x - a) ^ k)
        =o[𝓝 a] (fun x => (x - a) ^ (n + 1))
  | 0, _, h_at => by
    have hf : HasDerivAt f (deriv f a) a := by
      simpa only [iteratedDeriv_zero] using h_at.hasDerivAt
    have ho := hasDerivAt_iff_isLittleO.mp hf
    refine ho.congr' (Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · dsimp only
      rw [show 0 + 2 = 2 from rfl, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one,
        iteratedDeriv_one, Nat.factorial_one, pow_one, smul_eq_mul]
      ring
    · simp
  | n + 1, h_near, h_at => by
    have h_near' : ∀ k < n, ∀ᶠ x in 𝓝 a, DifferentiableAt ℝ (iteratedDeriv k (deriv f)) x := by
      intro k hk
      simpa only [← iteratedDeriv_succ'] using h_near (k + 1) (by omega)
    have h_at' : DifferentiableAt ℝ (iteratedDeriv n (deriv f)) a := by
      simpa only [← iteratedDeriv_succ'] using h_at
    have ih := peano_taylor_succ (f := deriv f) n h_near' h_at'
    simp_rw [← iteratedDeriv_succ'] at ih
    let R : ℝ → ℝ := fun x =>
      f x - ∑ k ∈ Finset.range (n + 3), iteratedDeriv k f a / (k ! : ℝ) * (x - a) ^ k
    let R' : ℝ → ℝ := fun x =>
      deriv f x - ∑ j ∈ Finset.range (n + 2), iteratedDeriv (j + 1) f a / (j ! : ℝ) * (x - a) ^ j
    let G : ℝ → ℝ := fun x => (x - a) ^ (n + 2)
    let G' : ℝ → ℝ := fun x => ((n + 2 : ℝ) * (x - a) ^ (n + 1))
    have hRa : R a = 0 := by
      dsimp only [R]
      rw [Finset.sum_range_succ']
      have h0 : ∑ k ∈ Finset.range (n + 2),
          iteratedDeriv (k + 1) f a / ((k + 1)! : ℝ) * (a - a) ^ (k + 1) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        simp
      rw [h0]
      simp
    have hf_ev : ∀ᶠ x in 𝓝 a, DifferentiableAt ℝ f x := by
      simpa only [iteratedDeriv_zero] using h_near 0 (Nat.zero_lt_succ n)
    have hR_deriv_nhds : ∀ᶠ x in 𝓝 a, HasDerivAt R (R' x) x := by
      filter_upwards [hf_ev] with x hx
      exact hx.hasDerivAt.sub (hasDerivAt_peano_poly f a (n + 1) x)
    have hR_cont : ContinuousAt R a := hR_deriv_nhds.self_of_nhds.continuousAt
    have hR_lim : Tendsto R (𝓝[≠] a) (𝓝 0) := by
      rw [← hRa]
      exact hR_cont.tendsto.mono_left nhdsWithin_le_nhds
    have hG_deriv : ∀ x : ℝ, HasDerivAt G (G' x) x := by
      intro x
      have hd := ((hasDerivAt_id' x).sub_const a).pow (n + 2)
      refine hd.congr_deriv ?_
      simp [G']
    have hG'_ne : ∀ᶠ x in 𝓝[≠] a, G' x ≠ 0 := by
      rw [eventually_nhdsWithin_iff]
      refine Eventually.of_forall fun x hx => ?_
      have hxa : x - a ≠ 0 := sub_ne_zero.mpr hx
      have hn2 : (n + 2 : ℝ) ≠ 0 := by positivity
      exact mul_ne_zero hn2 (pow_ne_zero _ hxa)
    have hG_lim : Tendsto G (𝓝[≠] a) (𝓝 0) := by
      have hGa : G a = 0 := by simp [G]
      rw [← hGa]
      exact (by fun_prop : Continuous G).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hdiv : Tendsto (fun x => R' x / G' x) (𝓝[≠] a) (𝓝 0) := by
      have h1 : Tendsto (fun x => R' x / (x - a) ^ (n + 1)) (𝓝 a) (𝓝 0) :=
        ih.tendsto_div_nhds_zero
      have h2 : Tendsto (fun x => (R' x / (x - a) ^ (n + 1)) / (n + 2 : ℝ)) (𝓝[≠] a) (𝓝 0) := by
        simpa using (h1.mono_left nhdsWithin_le_nhds).div_const (n + 2 : ℝ)
      refine h2.congr fun x => ?_
      dsimp only [G']
      rw [div_div, mul_comm ((x - a) ^ (n + 1))]
    have hlhop : Tendsto (fun x => R x / G x) (𝓝[≠] a) (𝓝 0) :=
      HasDerivAt.lhopital_zero_nhdsNE
        (eventually_nhdsWithin_of_eventually_nhds hR_deriv_nhds)
        (Eventually.of_forall hG_deriv) hG'_ne hR_lim hG_lim hdiv
    rw [isLittleO_iff_tendsto']
    · intro s hs
      rw [Filter.mem_map]
      have h1 := hlhop hs
      rw [Filter.mem_map, mem_nhdsWithin_iff_exists_mem_nhds_inter] at h1
      obtain ⟨u, hu, hus⟩ := h1
      filter_upwards [hu] with x hx
      by_cases hxa : x = a
      · have h0 : (0 : ℝ) ∈ s := mem_of_mem_nhds hs
        simpa [hxa, G] using h0
      · exact hus ⟨hx, hxa⟩
    · filter_upwards with x hx
      have hxa : x = a := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hx)
      rw [hxa]
      exact hRa

/-- PSE Theorem A.15.
Taylor's Theorem (pointwise Peano remainder): for any positive integer `s ≥ 1`, if `f` has
derivatives up to order `s - 1` on a neighborhood of `a` and `s`-th derivative at `a` itself
(`DifferentiableAt ℝ (iteratedDeriv (s - 1) f) a`), then the Taylor remainder is `o((x - a) ^ s)`
as `x → a`. -/
theorem theorem_A_15 {f : ℝ → ℝ} {a : ℝ} {s : ℕ} (hs : 1 ≤ s)
    (h_near : ∀ k < s - 1, ∀ᶠ x in 𝓝 a, DifferentiableAt ℝ (iteratedDeriv k f) x)
    (h_at : DifferentiableAt ℝ (iteratedDeriv (s - 1) f) a) :
    (fun x => f x - ∑ k ∈ Finset.range (s + 1), iteratedDeriv k f a / (k ! : ℝ) * (x - a) ^ k)
      =o[𝓝 a] (fun x => (x - a) ^ s) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hs
  simpa using peano_taylor_succ n h_near h_at

private lemma iteratedDerivWithin_Icc_eq_iteratedDeriv_of_mem_Ioo {f : ℝ → ℝ} {a b : ℝ} :
    ∀ (k : ℕ) {c : ℝ}, c ∈ Ioo a b → iteratedDerivWithin k f (Icc a b) c = iteratedDeriv k f c
  | 0, _, _ => rfl
  | k + 1, c, hc => by
    rw [iteratedDerivWithin_succ, iteratedDeriv_succ]
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hc.1 hc.2)]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Ioo_mem_nhds hc.1 hc.2] with y hy
    exact iteratedDerivWithin_Icc_eq_iteratedDeriv_of_mem_Ioo k hy

/-- PSE Theorem A.16.
Taylor's Theorem, Mean-Value (Lagrange) Form (with the printed slip `f'(a)(x - a)` corrected to
`f'(a)(b - a)`): for `s ≥ 1` and `a < b`, if `f` is `C^(s - 1)` on `[a, b]` and `f^(s - 1)` is
differentiable on `(a, b)`, then there exists `c ∈ (a, b)` such that
`f b = ∑_{k=0}^{s-1} f^(k)(a) / k! * (b - a)^k + f^(s)(c) / s! * (b - a)^s`. -/
theorem theorem_A_16 {f : ℝ → ℝ} {a b : ℝ} {s : ℕ} (hs : 1 ≤ s) (hab : a < b)
    (hf : ContDiffOn ℝ (s - 1 : ℕ) f (Icc a b))
    (hf' : DifferentiableOn ℝ (iteratedDerivWithin (s - 1) f (Icc a b)) (Ioo a b)) :
    ∃ c ∈ Ioo a b,
      f b = (∑ k ∈ Finset.range s,
          iteratedDerivWithin k f (Icc a b) a / (k ! : ℝ) * (b - a) ^ k) +
        iteratedDeriv s f c / (s ! : ℝ) * (b - a) ^ s := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hs
  simp only [Nat.add_sub_cancel] at hf hf'
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab.le
  have huIoo : uIoo a b = Ioo a b := uIoo_of_lt hab
  have hf_u : ContDiffOn ℝ n f (uIcc a b) := by rwa [huIcc]
  have hf'_u : DifferentiableOn ℝ (iteratedDerivWithin n f (uIcc a b)) (uIoo a b) := by
    rwa [huIcc, huIoo]
  obtain ⟨c, hc_mem, hc_eq⟩ := taylor_mean_remainder_lagrange hab.ne hf_u hf'_u
  rw [huIoo] at hc_mem
  rw [huIcc] at hc_eq
  refine ⟨c, hc_mem, ?_⟩
  have hc_int : iteratedDerivWithin (n + 1) f (Icc a b) c = iteratedDeriv (n + 1) f c :=
    iteratedDerivWithin_Icc_eq_iteratedDeriv_of_mem_Ioo (n + 1) hc_mem
  rw [hc_int, taylor_within_apply] at hc_eq
  have hsum : (∑ k ∈ Finset.range (n + 1),
        ((k ! : ℝ)⁻¹ * (b - a) ^ k) • iteratedDerivWithin k f (Icc a b) a) =
      ∑ k ∈ Finset.range (n + 1),
        iteratedDerivWithin k f (Icc a b) a / (k ! : ℝ) * (b - a) ^ k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [smul_eq_mul, div_eq_mul_inv]
    ring
  rw [hsum, sub_eq_iff_eq_add'] at hc_eq
  rw [hc_eq]
  ring

end Hansen_PSE.AppA
