import Hansen_METRICS.Ch14.Stationarity
import StatLean.TimeSeries.Stationarity.ARMAExistence

/-! # ECON Chapter 14: Stable Autoregressive Moving-Average Processes -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open StatLean.TimeSeries
open scoped ENNReal Topology Matrix

noncomputable section

namespace Hansen_METRICS.Ch14

/-- The finite autoregressive and moving-average lag polynomials applied
to the outcome and innovations, with intercept `c`. -/
def SatisfiesARMA {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {p q : ℕ} (b : Fin p → ℝ) (a : Fin q → ℝ) (c : ℝ) (Y e : ℤ → Ω → ℝ) : Prop :=
  ∀ t : ℤ, (fun ω => ∑ k ∈ Finset.range (p + 1), (arPoly b).coeff k * Y (t - (k : ℤ)) ω) =ᵐ[P]
    fun ω => c + ∑ k ∈ Finset.range (q + 1), (maPoly a).coeff k * e (t - (k : ℤ)) ω

private lemma ar_coefficient {p : ℕ} (b : Fin p → ℝ) (n : ℕ) :
    (arPoly b).coeff n =
      (if n = 0 then (1 : ℝ) else 0) - ∑ i : Fin p, if n = (i : ℕ) + 1 then b i else 0 := by
  simp [arPoly, Polynomial.coeff_one, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, mul_ite]

private lemma ma_coefficient {q : ℕ} (a : Fin q → ℝ) (n : ℕ) :
    (maPoly a).coeff n =
      (if n = 0 then (1 : ℝ) else 0) + ∑ i : Fin q, if n = (i : ℕ) + 1 then a i else 0 := by
  simp [maPoly, Polynomial.coeff_one, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, mul_ite]

private lemma ar_coeff_of_lt {p : ℕ} (b : Fin p → ℝ) {n : ℕ} (hn : p < n) :
    (arPoly b).coeff n = 0 := by
  rw [ar_coefficient, ite_eq_right (by omega)]
  simp only [zero_sub, neg_eq_zero]
  apply Finset.sum_eq_zero
  intro i _
  exact ite_eq_right (by omega)

private lemma ma_coeff_of_lt {q : ℕ} (a : Fin q → ℝ) {n : ℕ} (hn : q < n) :
    (maPoly a).coeff n = 0 := by
  rw [ma_coefficient, ite_eq_right (by omega), zero_add]
  apply Finset.sum_eq_zero
  intro i _
  exact ite_eq_right (by omega)

private lemma ar_coeff_sum {p : ℕ} (b : Fin p → ℝ) :
    (∑ k ∈ Finset.range (p + 1), (arPoly b).coeff k) = 1 - ∑ i, b i := by
  simp_rw [ar_coefficient, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := Finset.range (p + 1)) (t := Finset.univ)]
  simp only [Finset.sum_ite_eq', Finset.mem_range, Nat.zero_lt_succ, ite_true]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by simp [i.isLt]

private lemma ar_intercept_denominator_ne_zero {p : ℕ} {b : Fin p → ℝ} (hB : NoRootClosedDisc b) :
    1 - (∑ i, b i) ≠ 0 := by
  intro h
  apply hB 1 (by simp)
  have hh := congrArg (algebraMap ℝ ℂ) h
  simpa [arPoly] using hh

private lemma shifted_series {u : ℤ → ℝ} {w : ℕ → ℝ} (t : ℤ) (k : ℕ)
    (h : Summable (fun j : ℕ => w j * u (t - (k : ℤ) - (j : ℤ)))) :
    let v := fun n : ℕ => if k ≤ n then w (n - k) * u (t - (n : ℤ)) else 0
    Summable v ∧ (∑' n, v n) = ∑' j : ℕ, w j * u (t - (k : ℤ) - (j : ℤ)) := by
  intro v
  have hT (j : ℕ) : v (j + k) = w j * u (t - (k : ℤ) - (j : ℤ)) := by
    unfold v
    rw [ite_eq_left (by omega), Nat.add_sub_cancel, Nat.cast_add]
    congr 2
    ring
  have hv : Summable v := (summable_nat_add_iff k).mp (h.congr fun j => (hT j).symm)
  refine ⟨hv, ?_⟩
  have hStart : (∑ n ∈ Finset.range k, v n) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    exact ite_eq_right (not_le.mpr (Finset.mem_range.mp hn))
  rw [← hv.sum_add_tsum_nat_add k, hStart, zero_add]
  exact tsum_congr hT

private lemma lag_transfer_recursion {p q : ℕ} (b : Fin p → ℝ) (a : Fin q → ℝ)
    (u : ℤ → ℝ) (t : ℤ)
    (hs : ∀ s : ℤ, Summable (fun j : ℕ => armaPsi b a j * u (s - (j : ℤ)))) :
    (∑ k ∈ Finset.range (p + 1), (arPoly b).coeff k *
      ∑' j : ℕ, armaPsi b a j * u (t - (k : ℤ) - (j : ℤ))) =
      ∑ k ∈ Finset.range (q + 1), (maPoly a).coeff k * u (t - (k : ℤ)) := by
  let v := fun k n : ℕ => if k ≤ n then armaPsi b a (n - k) * u (t - (n : ℤ)) else 0
  have hvS (k : ℕ) : Summable (v k) :=
    (shifted_series t k (hs (t - (k : ℤ)))).1
  have hvT (k : ℕ) : (∑' n, v k n) = ∑' j : ℕ, armaPsi b a j * u (t - (k : ℤ) - (j : ℤ)) :=
    (shifted_series t k (hs (t - (k : ℤ)))).2
  simp_rw [← hvT, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun k _ => (hvS k).mul_left ((arPoly b).coeff k))]
  have hvTerm (n : ℕ) : (∑ k ∈ Finset.range (p + 1), (arPoly b).coeff k * v k n) =
      (maPoly a).coeff n * u (t - (n : ℤ)) := by
    have hTrunc : (∑ k ∈ Finset.range (p + 1),
        if k ≤ n then (arPoly b).coeff k * armaPsi b a (n - k) else 0) =
        ∑ k ∈ Finset.range (n + 1), (arPoly b).coeff k * armaPsi b a (n - k) := by
      rcases le_total n p with hnp | hpn
      · have h₁ : (∑ k ∈ Finset.range (n + 1),
            if k ≤ n then (arPoly b).coeff k * armaPsi b a (n - k) else 0) =
            ∑ k ∈ Finset.range (p + 1),
              if k ≤ n then (arPoly b).coeff k * armaPsi b a (n - k) else 0 :=
          Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hnp)) fun k _ hk =>
            ite_eq_right (by simpa [Finset.mem_range] using hk)
        rw [← h₁]
        exact Finset.sum_congr rfl fun k hk => ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
      · have h₂ : (∑ k ∈ Finset.range (p + 1), (arPoly b).coeff k * armaPsi b a (n - k)) =
            ∑ k ∈ Finset.range (n + 1), (arPoly b).coeff k * armaPsi b a (n - k) :=
          Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hpn)) fun k _ hk => by
            rw [ar_coeff_of_lt b (by simpa [Finset.mem_range] using hk), zero_mul]
        rw [← h₂]
        exact Finset.sum_congr rfl fun k hk =>
          ite_eq_left ((Nat.le_of_lt_succ (Finset.mem_range.mp hk)).trans hpn)
    rw [← arPoly_conv_armaPsi b a n, ← hTrunc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold v
    by_cases hk : k ≤ n
    · simp [hk, mul_assoc]
    · simp [hk]
  simp_rw [hvTerm]
  exact tsum_eq_sum (fun n hn => by
    rw [ma_coeff_of_lt a (by simpa [Finset.mem_range] using hn), zero_mul])

private lemma stable_arma_construction {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p q : ℕ} {e : ℤ → Ω → ℝ} (hMeas : ∀ t, Measurable (e t))
    (hErg : ErgodicProcess P e) (hInt : Integrable (e 0) P)
    {b : Fin p → ℝ} (hB : NoRootClosedDisc b) (a : Fin q → ℝ) (c : ℝ) :
    let Y := fun t ω => c / (1 - ∑ i, b i) + linearFilter (armaPsi b a) e t ω
    (∀ᵐ ω ∂P, ∀ t : ℤ, Summable (fun j : ℕ => armaPsi b a j * e (t - j) ω)) ∧
    StrictlyStationary P Y ∧ ErgodicProcess P Y ∧ SatisfiesARMA P b a c Y e := by
  intro Y
  have hAbs := summable_abs_armaPsi a hB
  obtain ⟨hS, _, _⟩ := theorem_14_6 hMeas hErg hInt hAbs
  let m := c / (1 - ∑ i, b i)
  let ψ := fun z : ℕ → ℝ => m + ∑' j : ℕ, armaPsi b a j * z j
  have hψ : Measurable ψ :=
    measurable_const.add (Measurable.tsum fun j => measurable_const.mul (measurable_pi_apply j))
  refine ⟨hS, theorem_14_2 hMeas hErg.toMeasurePreserving hψ, theorem_14_5 hMeas hErg hψ, ?_⟩
  intro t
  filter_upwards [hS] with ω hω
  change (∑ k ∈ Finset.range (p + 1), (arPoly b).coeff k *
    (m + ∑' j : ℕ, armaPsi b a j * e (t - (k : ℤ) - (j : ℤ)) ω)) =
    c + ∑ k ∈ Finset.range (q + 1), (maPoly a).coeff k * e (t - (k : ℤ)) ω
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [lag_transfer_recursion b a (fun t => e t ω) t hω, ar_coeff_sum]
  have hm : (1 - ∑ i, b i) * m = c := by
    unfold m
    field_simp [ar_intercept_denominator_ne_zero hB]
  rw [hm]

/-- ECON Theorem 14.25.
When the AR polynomial has no roots in the closed unit disc, its ARMA
transfer coefficients decay geometrically. The resulting causal process
solves the ARMA equation and is strictly stationary and ergodic. -/
theorem theorem_14_25 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p q : ℕ} {e : ℤ → Ω → ℝ} (hMeas : ∀ t, Measurable (e t))
    (hErg : ErgodicProcess P e) (hInt : Integrable (e 0) P)
    {b : Fin p → ℝ} (hB : NoRootClosedDisc b) (a : Fin q → ℝ) (c : ℝ) :
    let Y := fun t ω => c / (1 - ∑ i, b i) + linearFilter (armaPsi b a) e t ω
    (∀ᵐ ω ∂P, ∀ t : ℤ, Summable (fun j : ℕ => armaPsi b a j * e (t - j) ω)) ∧
    StrictlyStationary P Y ∧ ErgodicProcess P Y ∧ SatisfiesARMA P b a c Y e ∧
    Summable (fun j => |armaPsi b a j|) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ j : ℕ, |armaPsi b a j| ≤ C * r ^ j := by
  obtain ⟨hS, hStat, hE, hEq⟩ := stable_arma_construction hMeas hErg hInt hB a c
  exact ⟨hS, hStat, hE, hEq, summable_abs_armaPsi a hB, exists_geometric_bound_armaPsi a hB⟩

end Hansen_METRICS.Ch14
