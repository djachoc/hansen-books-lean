import Hansen_METRICS.Ch20.SeriesProjections
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.LocallyFinite
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

noncomputable section

open Set Filter
open scoped Topology ENNReal Polynomial

namespace Hansen_METRICS.Ch20

/-- ECON Theorem 20.1. On a knot interval, the chord interpolant has maximum
error at most the upper bound on absolute curvature times the squared
interval length divided by eight. -/
theorem linear_spline_cell_error {m : ℝ → ℝ} {a b M : ℝ}
    (hab : a < b) (hm : ContDiffOn ℝ 2 m (Icc a b))
    (hM : ∀ x ∈ Ioo a b, |deriv (deriv m) x| ≤ M)
    {x : ℝ} (hx : x ∈ Icc a b) :
    |m x - ((b-x)/(b-a)*m a + (x-a)/(b-a)*m b)| ≤ M*(b-a)^2/8 := by
  have hmI : ContDiffOn ℝ 2 m (Ioo a b) := hm.mono Ioo_subset_Icc_self
  have hm' : ContDiffOn ℝ 1 (deriv m) (Ioo a b) :=
    hmI.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hderiv (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt m (deriv m x) x :=
    ((hmI.differentiableOn (by norm_num) x hx).differentiableAt (Ioo_mem_nhds hx.1 hx.2)).hasDerivAt
  have hderiv2 (x : ℝ) (hx : x ∈ Ioo a b) :
      HasDerivAt (deriv m) (deriv (deriv m) x) x :=
    ((hm'.differentiableOn (by norm_num) x hx).differentiableAt (Ioo_mem_nhds hx.1 hx.2)).hasDerivAt
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM ((a+b)/2) ⟨by linarith, by linarith⟩)
  let p (x : ℝ) := M / 2 * x^2
  have hconv (c : ℝ) (hc : c = 1 ∨ c = -1) :
      ConvexOn ℝ (Icc a b) (fun y => p y + c * m y) := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc a b)
      (f' := fun y => M*y + c * deriv m y)
      (f'' := fun y => M + c * deriv (deriv m) y)
    · exact (by fun_prop : Continuous p).continuousOn.add (hm.continuousOn.const_mul c)
    · rw [interior_Icc]
      intro y hy
      apply HasDerivAt.hasDerivWithinAt
      have hh : HasDerivAt (fun z : ℝ => p z) (M*y) y := by
        unfold p
        convert (((hasDerivAt_id y).pow 2).const_mul (M/2)) using 1
        all_goals norm_num
        all_goals ring
      exact hh.add ((hderiv y hy).const_mul c)
    · rw [interior_Icc]
      intro y hy
      apply HasDerivAt.hasDerivWithinAt
      have hl : HasDerivAt (fun z : ℝ => M*z) M y := by
        have h' := (hasDerivAt_id y).const_mul M
        rw [mul_one] at h'
        exact h'
      exact hl.add ((hderiv2 y hy).const_mul c)
    · rw [interior_Icc]
      intro y hy
      have h := abs_le.mp (hM y hy)
      rcases hc with rfl | rfl <;> linarith only [h.1, h.2]
  let t := (b-x)/(b-a)
  let u := (x-a)/(b-a)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hab.le)
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hab.le)
  have hne : b-a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hsum : t + u = 1 := by dsimp [t,u]; field_simp [hne]; ring
  have hcomb : t • a + u • b = x := by
    change t*a + u*b = x
    dsimp [t,u]
    field_simp [hne]
    ring
  have hp : t*p a + u*p b - p x = M / 2 * (x-a)*(b-x) := by
    dsimp [t,u,p]
    field_simp [hne]
    ring
  have hpmax : t*p a + u*p b - p x ≤ M*(b-a)^2/8 := by
    rw [hp]
    have hcross : (x-a)*(b-x) ≤ (b-a)^2/4 := by nlinarith [sq_nonneg (2*x-a-b)]
    calc
      _ = M/2 * ((x-a)*(b-x)) := by ring
      _ ≤ M/2 * ((b-a)^2/4) := mul_le_mul_of_nonneg_left hcross (by positivity)
      _ = _ := by ring
  have h := (hconv 1 (Or.inl rfl)).2 (left_mem_Icc.mpr hab.le)
    (right_mem_Icc.mpr hab.le) ht hu hsum
  have h' := (hconv (-1) (Or.inr rfl)).2 (left_mem_Icc.mpr hab.le)
    (right_mem_Icc.mpr hab.le) ht hu hsum
  rw [hcomb] at h h'
  change p x + 1*m x ≤ t*(p a+1*m a)+u*(p b+1*m b) at h
  change p x + (-1)*m x ≤ t*(p a+(-1)*m a)+u*(p b+(-1)*m b) at h'
  apply abs_le.mpr
  change -(M*(b-a)^2/8) ≤ m x - (t*m a + u*m b) ∧
    m x - (t*m a + u*m b) ≤ M*(b-a)^2/8
  constructor <;> linarith only [h, h', hpmax]

/-- ECON Theorem 20.1. The polynomial basis spans all polynomials of degree
at most one less than its dimension. -/
def seriesPolynomialBasis (a b : ℝ) (K : ℕ) (x : Icc a b) (j : Fin K) : ℝ :=
  (x : ℝ)^(j : ℕ)

/-- ECON Theorem 20.1. A degree-s spline has degree at most s on each knot
interval and has s minus one continuous derivatives when s is positive.
The half-open knot convention also defines splines of degree zero. -/
def SeriesSplineOn {N : ℕ} (τ : Fin (N+1) → ℝ) (s : ℕ) (g : ℝ → ℝ) : Prop :=
  (s = 0 ∨ ContDiffOn ℝ (s-1 : ℕ) g (Icc (τ 0) (τ (Fin.last N)))) ∧
  ∀ i : Fin N, ∃ p : ℝ[X], p.degree ≤ s ∧ ∀ x : ℝ,
    τ i.castSucc ≤ x →
    (x < τ i.succ ∨ ((i : ℕ)+1 = N ∧ x = τ i.succ)) →
      g x = p.eval x

/-- ECON Theorem 20.1. Equally spaced knots on a nondegenerate compact interval. -/
def seriesUniformKnots (a b : ℝ) (N : ℕ) (i : Fin (N+1)) : ℝ :=
  a + (b-a) * i.val / N

/-- ECON Theorem 20.3. The largest gap in the knot grid is at most a fixed
multiple of its smallest gap. -/
def SeriesMeshRatio {N : ℕ} (τ : Fin (N+1) → ℝ) (C : ℝ) : Prop :=
  ∀ i j : Fin N, τ i.succ - τ i.castSucc ≤ C * (τ j.succ - τ j.castSucc)

/-- ECON Theorem 20.3. The coordinates span the spline space on the support
when they represent exactly the restrictions of the corresponding splines. -/
def SeriesSplineSpanning {a b : ℝ} {N p : ℕ} (τ : Fin (N+1) → ℝ)
    (X : Icc a b → Fin (N+p) → ℝ) : Prop :=
  ∀ g : Icc a b → ℝ, (∃ β, seriesPredictor X β = g) ↔
    ∃ F : ℝ → ℝ, SeriesSplineOn τ p F ∧ ∀ x : Icc a b, F x = g x

/-- ECON Theorem 20.1. Continuous targets have vanishing uniform polynomial
approximation error as the sieve dimension increases. -/
theorem series_continuous_polynomial_approximation {a b : ℝ} {m : ℝ → ℝ}
    (hm : ContinuousOn m (Icc a b)) :
    Tendsto (fun K => seriesUniformError (seriesPolynomialBasis a b K) (fun x => m x))
      atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  by_cases htop : ε = ⊤
  · simp [htop]
  have he : 0 < ε.toReal := ENNReal.toReal_pos (ne_of_gt hε) htop
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn a b m hm ε.toReal he
  filter_upwards [eventually_ge_atTop (p.natDegree+1)] with K hK
  unfold seriesUniformError
  refine (iInf_le _ (fun j : Fin K => p.coeff j)).trans ?_
  apply iSup_le
  intro x
  have hrep : seriesPredictor (seriesPolynomialBasis a b K) (fun j => p.coeff j) x =
      p.eval (x : ℝ) := by
    simp only [seriesPredictor, seriesPolynomialBasis]
    rw [Fin.sum_univ_eq_sum_range (fun j => (x : ℝ)^j * p.coeff j), Polynomial.eval_eq_sum_range]
    simp_rw [mul_comm ((x : ℝ)^_)]
    exact (Finset.sum_subset (f := fun j => p.coeff j * (x : ℝ)^j)
      (Finset.range_mono hK) (fun j _ hnot => by
      have hlt : p.natDegree < j := by
        simp only [Finset.mem_range, not_lt] at hnot
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_mul])).symm
  rw [hrep, abs_sub_comm]
  exact (ENNReal.ofReal_le_ofReal (hp x x.property).le).trans_eq (ENNReal.ofReal_toReal htop)

private theorem uniform_knots_interval_cover {N : ℕ} (hN : 0 < N)
    {x : ℝ} {τ : Fin (N+1) → ℝ} (hτ : StrictMono τ)
    (hx : x ∈ Icc (τ 0) (τ (Fin.last N))) :
    ∃ i : Fin N, x ∈ Icc (τ i.castSucc) (τ i.succ) := by
  classical
  let U := Finset.univ.filter (fun j : Fin (N+1) => x ≤ τ j)
  have hU : U.Nonempty := ⟨Fin.last N, by simp [U, hx.2]⟩
  let j := U.min' hU
  have hj : x ≤ τ j := by
    have hjU : j ∈ U := Finset.min'_mem _ _
    exact (Finset.mem_filter.mp hjU).2
  by_cases hj0 : j.val = 0
  · let i : Fin N := ⟨0, hN⟩
    have hjeq : j = 0 := Fin.ext hj0
    have hieq : i.castSucc = 0 := Fin.ext rfl
    rw [hjeq] at hj
    refine ⟨i, ?_, ?_⟩
    · rw [hieq]
      exact hx.1
    · exact hj.trans (hτ.monotone (by rw [← hieq]; exact Fin.castSucc_le_succ i))
  · let i : Fin N := ⟨j.val - 1, by omega⟩
    have his : i.succ = j := Fin.ext (by dsimp [i]; omega)
    have hil : i.castSucc < j := by rw [← his]; exact Fin.castSucc_lt_succ
    refine ⟨i, le_of_lt ?_, his ▸ hj⟩
    by_contra! he
    have hiU : i.castSucc ∈ U := by simp [U, he]
    exact (not_lt_of_ge (Finset.min'_le _ _ hiU)) hil

/-- ECON Theorem 20.1. Interpolation on a uniform grid supplies an admissible
linear spline with the explicit factor one eighth in the approximation bound. -/
theorem linear_spline_uniform_error {a b M : ℝ} {m : ℝ → ℝ} {N : ℕ}
    (hab : a < b) (hN : 0 < N) (hm : ContDiffOn ℝ 2 m (Icc a b))
    (hM : ∀ x ∈ Ioo a b, |deriv (deriv m) x| ≤ M) :
    ∃ g : ℝ → ℝ, SeriesSplineOn (seriesUniformKnots a b N) 1 g ∧
      ∀ x ∈ Icc a b, |m x - g x| ≤ (b-a)^2 * M / (8 * (N : ℝ)^2) := by
  classical
  let τ := seriesUniformKnots a b N
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hτ : StrictMono τ := by
    intro i j hij
    have hijr : (i.val : ℝ) < j.val := by exact_mod_cast (Fin.lt_def.mp hij)
    exact add_lt_add_right
      (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hijr (sub_pos.mpr hab)) hNr) _
  have hτ0 : τ 0 = a := by simp [τ, seriesUniformKnots]
  have hτN : τ (Fin.last N) = b := by
    simp [τ, seriesUniformKnots, hNr.ne', mul_div_cancel_right₀]
  let cell (i : Fin N) : Set ℝ := Icc (τ i.castSucc) (τ i.succ)
  let line (i : Fin N) (x : ℝ) :=
    (τ i.succ - x)/(τ i.succ - τ i.castSucc)*m (τ i.castSucc) +
      (x-τ i.castSucc)/(τ i.succ - τ i.castSucc)*m (τ i.succ)
  have hEnds (i : Fin N) : τ i.castSucc < τ i.succ := hτ Fin.castSucc_lt_succ
  have hleft (i : Fin N) : line i (τ i.castSucc) = m (τ i.castSucc) := by
    simp [line, (sub_pos.mpr (hEnds i)).ne']
  have hright (i : Fin N) : line i (τ i.succ) = m (τ i.succ) := by
    simp [line, (sub_pos.mpr (hEnds i)).ne']
  have hAgree (i j : Fin N) {x : ℝ} (hi : x ∈ cell i) (hj : x ∈ cell j) :
      line i x = line j x := by
    have hOne (i j : Fin N) (hij : i < j) (hi : x ∈ cell i) (hj : x ∈ cell j) :
        line i x = line j x := by
      have hc : i.succ ≤ j.castSucc := by
        simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc, Fin.lt_def] at *
        omega
      have hmid := hτ.monotone hc
      have hi' : x = τ i.succ := le_antisymm hi.2 (hmid.trans hj.1)
      have hj' : x = τ j.castSucc := le_antisymm (hi.2.trans hmid) hj.1
      calc
        line i x = m x := by rw [hi', hright]
        _ = line j x := by rw [hj', hleft]
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hOne i j hij hi hj
    · rfl
    · exact (hOne j i hji hj hi).symm
  let g (x : ℝ) := if h : ∃ i : Fin N, x ∈ cell i then line (Classical.choose h) x else 0
  have hg (i : Fin N) {x : ℝ} (hx : x ∈ cell i) : g x = line i x := by
    dsimp [g]
    have hc : ∃ j : Fin N, x ∈ cell j := ⟨i, hx⟩
    rw [dite_eq_left hc]
    exact hAgree _ i (Classical.choose_spec hc) hx
  have hCover : Icc a b ⊆ ⋃ i, cell i := by
    intro x hx
    have hx' : x ∈ Icc (τ 0) (τ (Fin.last N)) := by rwa [hτ0, hτN]
    exact mem_iUnion.mpr (uniform_knots_interval_cover hN hτ hx')
  refine ⟨g, ⟨Or.inr ?_, ?_⟩, ?_⟩
  · change ContDiffOn ℝ 0 g (Icc (τ 0) (τ (Fin.last N)))
    rw [contDiffOn_zero, hτ0, hτN]
    apply ContinuousOn.mono _ hCover
    apply LocallyFinite.continuousOn_iUnion (locallyFinite_of_finite cell) (fun _ => isClosed_Icc)
    intro i
    exact (by unfold line; fun_prop : Continuous (line i)).continuousOn.congr (fun _ hx => hg i hx)
  · intro i
    let p : ℝ[X] := Polynomial.C (m (τ i.castSucc)) +
      Polynomial.C ((m (τ i.succ) - m (τ i.castSucc))/(τ i.succ - τ i.castSucc)) *
        (Polynomial.X - Polynomial.C (τ i.castSucc))
    refine ⟨p, ?_, fun x hxl hxr => ?_⟩
    · unfold p
      compute_degree!
    · have hx : x ∈ cell i := ⟨hxl, hxr.elim le_of_lt (fun h => h.2.le)⟩
      rw [hg i hx]
      simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, line]
      field_simp [(sub_pos.mpr (hEnds i)).ne']
      ring
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hCover hx)
    have hSub : cell i ⊆ Icc a b := by
      intro z hz
      have h1 : a ≤ τ i.castSucc := hτ0 ▸ hτ.monotone (Fin.zero_le _)
      have h2 : τ i.succ ≤ b := hτN ▸ hτ.monotone (Fin.le_last _)
      exact ⟨h1.trans hz.1, hz.2.trans h2⟩
    have hSub' : Ioo (τ i.castSucc) (τ i.succ) ⊆ Ioo a b := by
      intro z hz
      have h1 : a ≤ τ i.castSucc := hτ0 ▸ hτ.monotone (Fin.zero_le _)
      have h2 : τ i.succ ≤ b := hτN ▸ hτ.monotone (Fin.le_last _)
      exact ⟨h1.trans_lt hz.1, hz.2.trans_le h2⟩
    have hw : τ i.succ - τ i.castSucc = (b-a)/N := by
      simp only [τ, seriesUniformKnots, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      ring
    rw [hg i hi]
    have ht := linear_spline_cell_error (hEnds i) (hm.mono hSub)
      (fun z hz => hM z (hSub' hz)) hi
    change |m x - line i x| ≤ M*(τ i.succ - τ i.castSucc)^2/8 at ht
    rw [hw] at ht
    convert ht using 1
    field_simp [hNr.ne']

end Hansen_METRICS.Ch20
