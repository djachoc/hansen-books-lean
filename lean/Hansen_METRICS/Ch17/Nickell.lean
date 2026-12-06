import Hansen_METRICS.Ch17.Within
import Mathlib.Probability.StrongLaw
import Mathlib.Tactic

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Hansen_METRICS.Ch17

def weightedGeom (m : ℕ) (α : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, ((m - j : ℕ) : ℝ) * α ^ j

private theorem weightedGeom_succ (m : ℕ) (α : ℝ) :
    weightedGeom (m + 1) α = weightedGeom m α + ∑ j ∈ Finset.range (m + 1), α ^ j := by
  unfold weightedGeom
  rw [Finset.sum_range_succ, Finset.sum_range_succ, ← add_assoc, ← Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    have h : j ≤ m := (Finset.mem_range.mp hj).le
    rw [Nat.cast_sub (show j ≤ m + 1 by omega), Nat.cast_sub h, Nat.cast_succ]
    ring
  · simp

private theorem weightedGeom_mul_sub (m : ℕ) (α : ℝ) :
    (1 - α) * weightedGeom m α = (m + 1 : ℕ) - ∑ j ∈ Finset.range (m + 1), α ^ j := by
  induction m with
  | zero => simp [weightedGeom]
  | succ m ih =>
    rw [weightedGeom_succ, mul_add, ih]
    have h := geom_sum_mul α (m + 1)
    have h' : (1 - α) * (∑ j ∈ Finset.range (m + 1), α ^ j) = 1 - α ^ (m + 1) := by
      rw [mul_comm, show 1 - α = -(α - 1) by ring, mul_neg, h]
      ring
    have hNext : (∑ j ∈ Finset.range (m + 1 + 1), α ^ j) =
        (∑ j ∈ Finset.range (m + 1), α ^ j) + α ^ (m + 1) :=
      Finset.sum_range_succ _ _
    rw [h', hNext]
    push_cast
    ring

/-- ECON Result (17.37 Nickell inconsistency of fixed effects in dynamic panel AR(1)).
The weighted autocovariance sum has the closed form appearing in the
Nickell bias expression. -/
theorem nickell_weightedGeom_formula (m : ℕ) {α : ℝ} (hα : α ≠ 1) :
    (1 - α) * weightedGeom m α =
      (m + 1 : ℕ) - (1 - α ^ (m + 1)) / (1 - α) := by
  have h₁ : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  have h : (∑ j ∈ Finset.range (m + 1), α ^ j) = (1 - α ^ (m + 1)) / (1 - α) := by
    apply (eq_div_iff h₁).mpr
    have hh := geom_sum_mul α (m + 1)
    rw [show 1 - α = -(α - 1) by ring, mul_neg, hh]
    ring
  rw [weightedGeom_mul_sub, h]

private theorem weightedGeom_eq_sum_prefix (m : ℕ) (α : ℝ) :
    weightedGeom m α = ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range i, α ^ j := by
  induction m with
  | zero => simp [weightedGeom]
  | succ m ih =>
    rw [weightedGeom_succ, ih]
    exact (Finset.sum_range_succ _ _).symm

/-- ECON Result (17.37 Nickell inconsistency of fixed effects in dynamic panel AR(1)).
The number of lag pairs yields the weighted geometric sum in the
population within-score bias. -/
theorem nickell_triangle_sum (m : ℕ) (α : ℝ) :
    (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range i, α ^ (i - 1 - j)) =
      weightedGeom m α := by
  rw [weightedGeom_eq_sum_prefix]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [Nat.sub_sub] using (Finset.sum_range_reflect (fun j => α ^ j) i)

private theorem lower_triangle_geom (m : ℕ) (α : ℝ) :
    (∑ r ∈ Finset.range (m + 1), ∑ s ∈ Finset.range (m + 1),
      if s < r then α ^ (r - 1 - s) else 0) = weightedGeom m α := by
  rw [← nickell_triangle_sum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [← Finset.sum_filter]
  congr 1
  ext s
  have h : r < m + 1 := Finset.mem_range.mp hr
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

private theorem toeplitz_geom_sum (m : ℕ) (α : ℝ) :
    (∑ r ∈ Finset.range (m + 1), ∑ s ∈ Finset.range (m + 1),
      α ^ (r - s + (s - r))) = (m + 1 : ℕ) + 2 * α * weightedGeom m α := by
  let L := fun r s : ℕ => if s < r then α ^ (r - 1 - s) else 0
  have hL (r s : ℕ) :
      α ^ (r - s + (s - r)) =
        (if r = s then (1 : ℝ) else 0) + (α * L r s + α * L s r) := by
    rcases lt_trichotomy r s with h | h | h
    · have hEq : r - s + (s - r) = (s - 1 - r) + 1 := by omega
      rw [hEq, pow_succ]
      simp [L, h, h.ne, Nat.not_lt_of_ge h.le, mul_comm]
    · subst s
      simp [L]
    · have hEq : r - s + (s - r) = (r - 1 - s) + 1 := by omega
      rw [hEq, pow_succ]
      simp [L, h, h.ne.symm, Nat.not_lt_of_ge h.le, mul_comm]
  simp_rw [hL]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hD : (∑ r ∈ Finset.range (m + 1), ∑ s ∈ Finset.range (m + 1),
      if r = s then (1 : ℝ) else 0) = (m + 1 : ℕ) := by
    calc
      _ = ∑ _r ∈ Finset.range (m + 1), (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro r hr
        rw [Finset.sum_eq_single r]
        · simp
        · intro s _ hs
          exact ite_eq_right (Ne.symm hs)
        · exact fun h => (h hr).elim
      _ = _ := by simp
  rw [hD]
  have heq :
      (∑ r ∈ Finset.range (m + 1), ∑ s ∈ Finset.range (m + 1), L r s) = weightedGeom m α :=
    lower_triangle_geom m α
  rw [heq, show (∑ r ∈ Finset.range (m + 1), ∑ s ∈ Finset.range (m + 1), L s r) =
    weightedGeom m α by rw [Finset.sum_comm, heq]]
  ring

def groupMean (m : ℕ) (x : ℕ → ℝ) : ℝ :=
  (∑ t ∈ Finset.range (m + 1), x t) / (m + 1 : ℕ)

def withinSignal (m : ℕ) (x w : ℕ → ℝ) : ℝ :=
  ∑ t ∈ Finset.range (m + 1), (x t - groupMean m x) * w t

private theorem withinSignal_constant (m : ℕ) (x : ℕ → ℝ) (c : ℝ) :
    withinSignal m x (fun _ => c) = 0 := by
  unfold withinSignal
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  have h : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  dsimp [groupMean]
  field_simp
  ring

private theorem withinSignal_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (m : ℕ) (x w : Ω → ℕ → ℝ) (hx : ∀ t < m + 1, MemLp (fun ω => x ω t) 2 P)
    (hw : ∀ t < m + 1, MemLp (fun ω => w ω t) 2 P) :
    Integrable (fun ω => withinSignal m (x ω) (w ω)) P ∧
    (∫ ω, withinSignal m (x ω) (w ω) ∂P) =
      (∑ t ∈ Finset.range (m + 1), ∫ ω, x ω t * w ω t ∂P) -
      ((m + 1 : ℕ) : ℝ)⁻¹ * (∑ t ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (m + 1),
        ∫ ω, x ω r * w ω t ∂P) := by
  let J := Finset.range (m + 1)
  let xw := fun r t ω => x ω r * w ω t
  have hInt (r t : ℕ) (hr : r ∈ J) (ht : t ∈ J) : Integrable (xw r t) P :=
    (hx r (Finset.mem_range.mp hr)).integrable_mul (hw t (Finset.mem_range.mp ht))
  have hArr (ω : Ω) : withinSignal m (x ω) (w ω) =
      (∑ t ∈ J, xw t t ω) -
        ((m + 1 : ℕ) : ℝ)⁻¹ * (∑ t ∈ J, ∑ r ∈ J, xw r t ω) := by
    simp only [withinSignal, groupMean, sub_mul, Finset.sum_sub_distrib, div_eq_inv_mul, J]
    congr 1
    simp only [mul_assoc, ← Finset.mul_sum, Finset.sum_mul, xw]
  have hD := integrable_finsetSum J (fun t ht => hInt t t ht ht)
  have hC := integrable_finsetSum J (fun t ht => integrable_finsetSum J (fun r hr => hInt r t hr ht))
  constructor
  · simp_rw [hArr]
    exact hD.sub (hC.const_mul _)
  · simp_rw [hArr]
    rw [integral_sub hD (hC.const_mul _), integral_const_mul,
      integral_finsetSum _ (fun t ht => hInt t t ht ht),
      integral_finsetSum _ (fun t ht => integrable_finsetSum J (fun r hr => hInt r t hr ht))]
    congr 2
    exact Finset.sum_congr rfl fun t ht => integral_finsetSum _ fun r hr => hInt r t hr ht

private theorem nickell_moment_algebra (m : ℕ) {a v : ℝ} (ha : |a| < 1)
    (hv : 0 < v)
    (hG : v / (1 - a ^ 2) *
      ((m : ℝ) - (2 * a / (m + 1 : ℕ)) * weightedGeom m a) ≠ 0) :
    let A := 1 - (1 - a ^ (m + 1)) / ((m + 1 : ℕ) * (1 - a))
    (-(v / (m + 1 : ℕ)) * weightedGeom m a) /
      (v / (1 - a ^ 2) * ((m : ℝ) - (2 * a / (m + 1 : ℕ)) * weightedGeom m a)) =
      (1 + a) / (2 * a / (1 - a) - (m : ℝ) / A) := by
  intro A
  have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h1 : 1 - a ≠ 0 := by linarith [(abs_lt.mp ha).2]
  have h2 : 1 + a ≠ 0 := by linarith [(abs_lt.mp ha).1]
  have h3 : 1 - a ^ 2 ≠ 0 := by
    have he : 1 - a ^ 2 = (1 - a) * (1 + a) := by ring
    rw [he]
    exact mul_ne_zero h1 h2
  have hw' := nickell_weightedGeom_formula m (α := a)
    (by intro hab; exact h1 (by rw [hab, sub_self]))
  have hw : weightedGeom m a = (m + 1 : ℕ) * A / (1 - a) := by
    apply (eq_div_iff h1).mpr
    rw [mul_comm _ (1 - a), hw']
    dsimp [A]
    field_simp
  by_cases hA : A = 0
  · have hW : weightedGeom m a = 0 := by rw [hw, hA, mul_zero, zero_div]
    have hm0 : (m : ℝ) ≠ 0 := by
      intro h
      apply hG
      rw [h, hW, mul_zero, sub_zero, mul_zero]
    have hmPos : 0 < m := Nat.pos_of_ne_zero (by exact_mod_cast hm0)
    have hS : (∑ j ∈ Finset.range (m + 1), a ^ j) < (m + 1 : ℕ) := by
      have hBound (i : ℕ) : a ^ i ≤ 1 :=
        (le_abs_self _).trans (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) ha.le)
      have hOne : 1 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
      calc
        _ < ∑ _j ∈ Finset.range (m + 1), (1 : ℝ) :=
          Finset.sum_lt_sum (fun i _ => hBound i) ⟨1, hOne, by simpa using (abs_lt.mp ha).2⟩
        _ = _ := by simp
    have hh := weightedGeom_mul_sub m a
    rw [hW, mul_zero] at hh
    linarith
  · have hp : 2 * a / (1 - a) - (m : ℝ) / A ≠ 0 := by
      intro h
      apply hG
      have hR : (m : ℝ) = (2 * a / (m + 1 : ℕ)) * weightedGeom m a := by
        rw [hw]
        have hd := sub_eq_zero.mp h
        field_simp [hm, h1, hA] at hd ⊢
        linarith
      rw [hR, sub_self, mul_zero]
    rw [hw]
    field_simp [hm, h1, h2, h3, hv.ne', hA, hp, hG]
    have hNeg : A * a * 2 - (1 - a) * (m : ℝ) =
        -((1 - a) * (m : ℝ) - A * a * 2) := by ring
    rw [hNeg, div_neg, show (1 - a) * (1 + a) = 1 - a ^ 2 by ring]

/-- ECON Result (17.37 Nickell inconsistency of fixed effects in dynamic panel AR(1)).
For independent stationary units, the within estimator converges to the
autoregressive coefficient plus the finite-time Nickell bias. The moment
hypotheses are the stationary lag-level and predetermined-innovation
identities. The index m plus one counts the observed regression periods. -/
theorem result_17_37_nickell_inconsistency_fixed_effects {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (m : ℕ) (hm : 0 < m)
    (Z : ℕ → Ω → (ℕ → ℝ) × (ℕ → ℝ)) (hZ : ∀ i, Measurable (Z i))
    (hIndep : iIndepFun Z P) (hId : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    {a v τ : ℝ} (ha : |a| < 1) (hv : 0 < v)
    (hX : ∀ t < m + 1, MemLp (fun ω => (Z 0 ω).1 t) 2 P)
    (hE : ∀ t < m + 1, MemLp (fun ω => (Z 0 ω).2 t) 2 P)
    (hXX : ∀ r < m + 1, ∀ t < m + 1,
      (∫ ω, (Z 0 ω).1 r * (Z 0 ω).1 t ∂P) = τ + v / (1 - a ^ 2) * a ^ (r - t + (t - r)))
    (hXE : ∀ r < m + 1, ∀ t < m + 1,
      (∫ ω, (Z 0 ω).1 r * (Z 0 ω).2 t ∂P) = if t < r then v * a ^ (r - 1 - t) else 0)
    (u : ℕ → Ω → ℝ)
    (hGram : (∫ ω, withinSignal m (Z 0 ω).1 (Z 0 ω).1 ∂P) ≠ 0) :
    let A := 1 - (1 - a ^ (m + 1)) / ((m + 1 : ℕ) * (1 - a))
    let N := fun i ω => withinSignal m (Z i ω).1
      (fun t => a * (Z i ω).1 t + u i ω + (Z i ω).2 t)
    let D := fun i ω => withinSignal m (Z i ω).1 (Z i ω).1
    TendstoInMeasure P (fun (n : ℕ) ω =>
      (∑ i ∈ Finset.range n, N i ω) / (∑ i ∈ Finset.range n, D i ω) - a) atTop
      (fun _ => (1 + a) / (2 * a / (1 - a) - (m : ℝ) / A)) := by
  intro A N D
  let f := fun z : (ℕ → ℝ) × (ℕ → ℝ) => withinSignal m z.1 z.2
  let g := fun z : (ℕ → ℝ) × (ℕ → ℝ) => withinSignal m z.1 z.1
  have hf : Measurable f := by unfold f withinSignal groupMean; fun_prop
  have hg : Measurable g := by unfold g withinSignal groupMean; fun_prop
  obtain ⟨hfI, hfMean⟩ := withinSignal_integral m (fun ω => (Z 0 ω).1)
    (fun ω => (Z 0 ω).2) hX hE
  obtain ⟨hgI, hgMean⟩ := withinSignal_integral m (fun ω => (Z 0 ω).1)
    (fun ω => (Z 0 ω).1) hX hX
  have hh (r t : ℕ) (hr : r ∈ Finset.range (m + 1)) (ht : t ∈ Finset.range (m + 1)) :=
    hXE r (Finset.mem_range.mp hr) t (Finset.mem_range.mp ht)
  have hf0 : (∫ ω, f (Z 0 ω) ∂P) = -(v / (m + 1 : ℕ)) * weightedGeom m a := by
    change (∫ ω, withinSignal m (Z 0 ω).1 (Z 0 ω).2 ∂P) = _
    rw [hfMean]
    have hDiag : (∑ t ∈ Finset.range (m + 1), ∫ ω, (Z 0 ω).1 t * (Z 0 ω).2 t ∂P) = 0 := by
      apply Finset.sum_eq_zero
      intro t ht
      simp [hh t t ht ht]
    have hCross : (∑ t ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (m + 1),
        ∫ ω, (Z 0 ω).1 r * (Z 0 ω).2 t ∂P) = v * weightedGeom m a := by
      rw [Finset.sum_comm, ← lower_triangle_geom]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun t ht => ?_
      rw [hh r t hr ht]
      split <;> simp_all
    rw [hDiag, hCross]
    ring
  have hg0 : (∫ ω, g (Z 0 ω) ∂P) = v / (1 - a ^ 2) *
      ((m : ℝ) - (2 * a / (m + 1 : ℕ)) * weightedGeom m a) := by
    change (∫ ω, withinSignal m (Z 0 ω).1 (Z 0 ω).1 ∂P) = _
    rw [hgMean]
    let c := v / (1 - a ^ 2)
    have hDiag : (∑ t ∈ Finset.range (m + 1), ∫ ω, (Z 0 ω).1 t * (Z 0 ω).1 t ∂P) =
        (m + 1 : ℕ) * (τ + c) := by
      calc
        _ = ∑ _t ∈ Finset.range (m + 1), (τ + c) := by
          refine Finset.sum_congr rfl fun t ht => ?_
          rw [hXX t (Finset.mem_range.mp ht) t (Finset.mem_range.mp ht)]
          simp [c]
        _ = _ := by simp; ring
    have hCov : (∑ t ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (m + 1),
        ∫ ω, (Z 0 ω).1 r * (Z 0 ω).1 t ∂P) =
      ((m + 1 : ℕ) : ℝ) ^ 2 * τ + c * ((m + 1 : ℕ) + 2 * a * weightedGeom m a) := by
      rw [← toeplitz_geom_sum]
      nth_rw 1 [Finset.sum_comm]
      have hEq : (∑ r ∈ Finset.range (m + 1), ∑ t ∈ Finset.range (m + 1),
          ∫ ω, (Z 0 ω).1 r * (Z 0 ω).1 t ∂P) =
          ∑ r ∈ Finset.range (m + 1), ∑ t ∈ Finset.range (m + 1), (τ + c * a ^ (r - t + (t - r))) := by
        refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun t ht => ?_
        exact hXX r (Finset.mem_range.mp hr) t (Finset.mem_range.mp ht)
      rw [hEq]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      ring
    rw [hDiag, hCov]
    change _ = c * _
    have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hne]
    push_cast
    ring
  have hReg (i : ℕ) (ω : Ω) : N i ω = a * g (Z i ω) + f (Z i ω) := by
    let x := (Z i ω).1
    let y := (Z i ω).2
    have h0 : withinSignal m x (fun _ => u i ω) = 0 := withinSignal_constant m x _
    change withinSignal m x (fun t => a * x t + u i ω + y t) =
      a * withinSignal m x x + withinSignal m x y
    have hp (t : ℕ) :
        (x t - groupMean m x) * (a * x t + u i ω + y t) =
        (a * ((x t - groupMean m x) * x t) + (x t - groupMean m x) * u i ω) +
          (x t - groupMean m x) * y t := by ring
    simp only [withinSignal, hp, Finset.sum_add_distrib, ← Finset.mul_sum]
    simpa only [withinSignal, add_zero] using congrArg (fun r =>
      a * (∑ t ∈ Finset.range (m + 1), (x t - groupMean m x) * x t) + r +
        ∑ t ∈ Finset.range (m + 1), (x t - groupMean m x) * y t) h0
  let L := fun n ω => (∑ i ∈ Finset.range n, N i ω) / (∑ i ∈ Finset.range n, D i ω) - a
  have hmL (n : ℕ) : AEStronglyMeasurable (L n) P := by
    simp only [L, hReg, D]
    exact ((Finset.measurable_sum _ fun i _ =>
        ((hg.comp (hZ i)).const_mul a).add (hf.comp (hZ i))).div
      (Finset.measurable_sum _ fun i _ => hg.comp (hZ i))).sub_const a |>.aestronglyMeasurable
  have hPow := (show (∫ ω, g (Z 0 ω) ∂P) ≠ 0 from hGram)
  have hL (w : (ℕ → ℝ) × (ℕ → ℝ) → ℝ) (hw : Measurable w)
      (hi : Integrable (w ∘ Z 0) P) :
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, w (Z i ω)) / n) atTop
        (𝓝 (∫ ω, w (Z 0 ω) ∂P)) :=
    strong_law_ae_real (fun i => w ∘ Z i) hi
      (fun _ _ hh => (hIndep.indepFun hh).comp hw hw) (fun i => (hId i).comp hw)
  apply tendstoInMeasure_of_tendsto_ae hmL
  filter_upwards [hL f hf hfI, hL g hg hgI] with ω hF hG
  have hn : ∀ᶠ n : ℕ in atTop, (∑ i ∈ Finset.range n, g (Z i ω)) ≠ 0 := by
    have hNe := hG.eventually (p := fun x => x ≠ 0)
      ((isClosed_singleton (x := (0 : ℝ))).isOpen_compl.mem_nhds hPow)
    exact hNe.mono fun n hn h0 => hn (by rw [h0, zero_div])
  have hBias := hF.div hG hPow
  have hEq := nickell_moment_algebra m ha hv (by rwa [← hg0])
  rw [hf0, hg0, hEq] at hBias
  refine hBias.congr' ?_
  filter_upwards [hn, eventually_gt_atTop (0 : ℕ)] with n hg' hn'
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn'.ne'
  change ((∑ i ∈ Finset.range n, f (Z i ω)) / n) /
    ((∑ i ∈ Finset.range n, g (Z i ω)) / n) =
      (∑ i ∈ Finset.range n, N i ω) / (∑ i ∈ Finset.range n, D i ω) - a
  simp only [hReg, show ∀ i ω, D i ω = g (Z i ω) from fun _ _ => rfl,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [div_div_div_cancel_right₀ hn0, add_div, mul_div_cancel_right₀ _ hg']
  ring

/-- ECON Result (17.37 Nickell inconsistency of fixed effects in dynamic panel AR(1)).
The population within Gram of a stationary AR(1) lag is positive whenever there
are at least two regression periods. -/
theorem result_17_37_nickell_inconsistency_fixed_effects_gram_pos (m : ℕ) (hm : 0 < m) {a v : ℝ} (ha : |a| < 1) (hv : 0 < v) :
    0 < v / (1 - a ^ 2) * ((m : ℝ) - (2 * a / (m + 1 : ℕ)) * weightedGeom m a) := by
  have hal := abs_lt.mp ha
  have h1 : 0 < 1 - a := by linarith
  have h2 : 0 < 1 - a ^ 2 := by nlinarith
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hpow (j : ℕ) : a ^ j ≤ 1 :=
    (le_abs_self _).trans (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) ha.le)
  have hWle : ∀ r : ℕ, weightedGeom r a ≤ (r : ℝ) * (r + 1) / 2 := by
    intro r
    induction r with
    | zero => simp [weightedGeom]
    | succ r ih =>
      rw [weightedGeom_succ]
      have hs : (∑ j ∈ Finset.range (r + 1), a ^ j) ≤ (r + 1 : ℝ) := by
        calc _ ≤ ∑ _j ∈ Finset.range (r + 1), (1 : ℝ) := Finset.sum_le_sum fun j _ => hpow j
          _ = (r + 1 : ℝ) := by simp
      push_cast
      nlinarith
  have hpos : 0 < (m : ℝ) - (2 * a / (m + 1 : ℕ)) * weightedGeom m a := by
    have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    by_cases ha0 : 0 < a
    · have hb : (2 * a / (m + 1 : ℕ)) * weightedGeom m a ≤ a * m := by
        calc (2 * a / (m + 1 : ℕ)) * weightedGeom m a
            ≤ (2 * a / (m + 1 : ℕ)) * ((m : ℝ) * (m + 1) / 2) :=
              mul_le_mul_of_nonneg_left (hWle m) (by positivity)
          _ = a * m := by push_cast; field_simp
      nlinarith
    · have hW0 : 0 ≤ weightedGeom m a := by
        have hf := nickell_weightedGeom_formula m (α := a) (by intro h; linarith)
        have hq : (1 - a ^ (m + 1)) / (1 - a) ≤ 2 := by
          rw [div_le_iff₀ h1]
          have := hpow (m + 1)
          have hneg : -a ^ (m + 1) ≤ 1 := by
            have := neg_abs_le (a ^ (m + 1))
            rw [abs_pow] at this
            have : |a| ^ (m + 1) ≤ 1 := pow_le_one₀ (abs_nonneg _) ha.le
            linarith
          linarith
        have : 0 ≤ (1 - a) * weightedGeom m a := by
          rw [hf]; push_cast; linarith
        by_contra hneg
        have := mul_neg_of_pos_of_neg h1 (not_le.mp hneg)
        linarith
      have : (2 * a / (m + 1 : ℕ)) * weightedGeom m a ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith) hm1.le) hW0
      linarith
  exact mul_pos (div_pos hv h2) hpos

/-- ECON Result (17.37 Nickell inconsistency of fixed effects in dynamic panel AR(1)).
The Nickell limit without the separate Gram nondegeneracy hypothesis: for at least
two regression periods (`0 < m`) the stationary moments force a positive within Gram. -/
theorem result_17_37_nickell_inconsistency_fixed_effects_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (m : ℕ) (hm : 0 < m)
    (Z : ℕ → Ω → (ℕ → ℝ) × (ℕ → ℝ)) (hZ : ∀ i, Measurable (Z i))
    (hIndep : iIndepFun Z P) (hId : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    {a v τ : ℝ} (ha : |a| < 1) (hv : 0 < v)
    (hX : ∀ t < m + 1, MemLp (fun ω => (Z 0 ω).1 t) 2 P)
    (hE : ∀ t < m + 1, MemLp (fun ω => (Z 0 ω).2 t) 2 P)
    (hXX : ∀ r < m + 1, ∀ t < m + 1,
      (∫ ω, (Z 0 ω).1 r * (Z 0 ω).1 t ∂P) = τ + v / (1 - a ^ 2) * a ^ (r - t + (t - r)))
    (hXE : ∀ r < m + 1, ∀ t < m + 1,
      (∫ ω, (Z 0 ω).1 r * (Z 0 ω).2 t ∂P) = if t < r then v * a ^ (r - 1 - t) else 0)
    (u : ℕ → Ω → ℝ) :
    let A := 1 - (1 - a ^ (m + 1)) / ((m + 1 : ℕ) * (1 - a))
    let N := fun i ω => withinSignal m (Z i ω).1
      (fun t => a * (Z i ω).1 t + u i ω + (Z i ω).2 t)
    let D := fun i ω => withinSignal m (Z i ω).1 (Z i ω).1
    TendstoInMeasure P (fun (n : ℕ) ω =>
      (∑ i ∈ Finset.range n, N i ω) / (∑ i ∈ Finset.range n, D i ω) - a) atTop
      (fun _ => (1 + a) / (2 * a / (1 - a) - (m : ℝ) / A)) := by
  obtain ⟨_, hgMean⟩ := withinSignal_integral m (fun ω => (Z 0 ω).1)
    (fun ω => (Z 0 ω).1) hX hX
  have hg0 : (∫ ω, withinSignal m (Z 0 ω).1 (Z 0 ω).1 ∂P) = v / (1 - a ^ 2) *
      ((m : ℝ) - (2 * a / (m + 1 : ℕ)) * weightedGeom m a) := by
    rw [hgMean]
    let c := v / (1 - a ^ 2)
    have hDiag : (∑ t ∈ Finset.range (m + 1), ∫ ω, (Z 0 ω).1 t * (Z 0 ω).1 t ∂P) =
        (m + 1 : ℕ) * (τ + c) := by
      calc
        _ = ∑ _t ∈ Finset.range (m + 1), (τ + c) := by
          refine Finset.sum_congr rfl fun t ht => ?_
          rw [hXX t (Finset.mem_range.mp ht) t (Finset.mem_range.mp ht)]
          simp [c]
        _ = _ := by simp; ring
    have hCov : (∑ t ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (m + 1),
        ∫ ω, (Z 0 ω).1 r * (Z 0 ω).1 t ∂P) =
      ((m + 1 : ℕ) : ℝ) ^ 2 * τ + c * ((m + 1 : ℕ) + 2 * a * weightedGeom m a) := by
      rw [← toeplitz_geom_sum]
      nth_rw 1 [Finset.sum_comm]
      have hEq : (∑ r ∈ Finset.range (m + 1), ∑ t ∈ Finset.range (m + 1),
          ∫ ω, (Z 0 ω).1 r * (Z 0 ω).1 t ∂P) =
          ∑ r ∈ Finset.range (m + 1), ∑ t ∈ Finset.range (m + 1),
            (τ + c * a ^ (r - t + (t - r))) := by
        refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun t ht => ?_
        exact hXX r (Finset.mem_range.mp hr) t (Finset.mem_range.mp ht)
      rw [hEq]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      ring
    rw [hDiag, hCov]
    change _ = c * _
    have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hne]
    push_cast
    ring
  have hGram : (∫ ω, withinSignal m (Z 0 ω).1 (Z 0 ω).1 ∂P) ≠ 0 := by
    rw [hg0]
    exact (result_17_37_nickell_inconsistency_fixed_effects_gram_pos m hm ha hv).ne'
  exact result_17_37_nickell_inconsistency_fixed_effects m hm Z hZ hIndep hId ha hv hX hE hXX hXE
    u hGram

/-- ECON Result (17.37 Nickell inconsistency of fixed effects in dynamic panel AR(1)).
With three outcome dates there are two lagged regressions per unit, and the
finite-time bias is minus one half of one plus the autoregressive coefficient. -/
theorem nickell_three_dates {a : ℝ} (ha : |a| < 1) :
    let A := 1 - (1 - a ^ 2) / (2 * (1 - a))
    (1 + a) / (2 * a / (1 - a) - 1 / A) = -(1 + a) / 2 := by
  intro A
  have h : 1 - a ≠ 0 := by linarith [(abs_lt.mp ha).2]
  have hA : A = (1 - a) / 2 := by
    dsimp [A]
    field_simp
    ring
  have hD : 2 * a / (1 - a) - 1 / A = -2 := by
    rw [hA]
    field_simp
    ring
  rw [hD]
  ring

end Hansen_METRICS.Ch17
