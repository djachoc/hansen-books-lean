import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Moments.Variance

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace Hansen_METRICS.Ch29

private theorem descFactorial_ratio_le_pow {n s j : ℕ} (hs : s ≤ n) (hj : j ≤ s) :
    (s.descFactorial j : ℝ) / n.descFactorial j ≤ ((s : ℝ) / n) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hjs : j < s := hj
    have hjn : j < n := hjs.trans_le hs
    have hnj : 0 < (n : ℝ) - j := sub_pos.mpr (by exact_mod_cast hjn)
    have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hjn
    have hsn : (s : ℝ) ≤ n := by exact_mod_cast hs
    have hfactor : ((s : ℝ) - j) / ((n : ℝ) - j) ≤ (s : ℝ) / n := by
      apply (div_le_div_iff₀ hnj hn).mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr hsn) (Nat.cast_nonneg j : 0 ≤ (j : ℝ))]
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub hjs.le, Nat.cast_sub hjn.le, mul_div_mul_comm, pow_succ, mul_comm]
    exact mul_le_mul (ih hjs.le) hfactor
      (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hjs.le)) hnj.le) (by positivity)

/-- The probability that a uniform size-`s` subsample contains a given
`j`-set is at most the `j`th power of the sampling fraction. -/
theorem forest_subsample_order_weight {n s j : ℕ} (hs : s ≤ n) (hj : j ≤ s) :
    (s.choose j : ℝ) / n.choose j ≤ ((s : ℝ) / n) ^ j := by
  have hfact : (j.factorial : ℝ) ≠ 0 := by positivity
  have h := descFactorial_ratio_le_pow hs hj
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ hfact] at h
  exact h

/-- For each order above the first Hájek projection, the Hoeffding
variance weight is at most the squared sampling fraction. -/
theorem forest_subsample_remainder_weight {n s j : ℕ} (hs : s ≤ n) (h₂ : 2 ≤ j)
    (hj : j ≤ s) :
    (s.choose j : ℝ) / n.choose j ≤ ((s : ℝ) / n) ^ 2 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hw : (s : ℝ) / n ≤ 1 := (div_le_one hn).mpr (by exact_mod_cast hs)
  exact (forest_subsample_order_weight hs hj).trans
    (pow_le_pow_of_le_one (by positivity) hw h₂)

/-- A finite Hoeffding variance decomposition contracts all orders above the
first projection by the squared sampling fraction. The input energies are
the contributions to the variance of one size-`s` kernel. -/
theorem forest_hoeffding_remainder_bound {n s : ℕ} (hs : s ≤ n)
    (energy : ℕ → ℝ) (henergy : ∀ j, 0 ≤ energy j) :
    (∑ j ∈ Finset.Icc 2 s, ((s.choose j : ℝ) / n.choose j) * energy j) ≤
      ((s : ℝ) / n) ^ 2 * ∑ j ∈ Finset.Icc 1 s, energy j := by
  calc
    _ ≤ ∑ j ∈ Finset.Icc 2 s, ((s : ℝ) / n) ^ 2 * energy j :=
      Finset.sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_right
          (forest_subsample_remainder_weight hs (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2)
          (henergy j)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj => Finset.mem_Icc.mpr
          ⟨le_trans (by decide : 1 ≤ 2) (Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2⟩)
        (fun j _ _ => henergy j)

/-- Averaging the sum of first-order scores over all size-`s` embeddings
gives exactly `s / n` times the score sum on the full sample. -/
theorem forest_average_first_order_scores {n s : ℕ} (hs : s ≤ n) (g : Fin n → ℝ) :
    (Fintype.card (Fin s ↪ Fin n) : ℝ)⁻¹ *
      (∑ e : Fin s ↪ Fin n, ∑ i : Fin s, g (e i)) =
        ((s : ℝ) / n) * ∑ j : Fin n, g j := by
  classical
  by_cases hn : n = 0
  · subst n
    have hzero : s = 0 := by omega
    subst s
    simp
  let E := Fin s ↪ Fin n
  let N := Fintype.card E
  have hN : (N : ℝ) ≠ 0 := by
    let _ : Nonempty E := ⟨Fin.castLEEmb hs⟩
    exact_mod_cast Fintype.card_ne_zero
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hFixed (i : Fin s) :
      (N : ℝ)⁻¹ * (∑ e : E, g (e i)) = (∑ j : Fin n, g j) / n := by
    let T (x : E × Fin n) : E × Fin n :=
      (x.1.trans (Equiv.swap (x.1 i) x.2).toEmbedding, x.1 i)
    have hT (x : E × Fin n) (j : Fin s) :
        (T x).1 j = Equiv.swap (x.1 i) x.2 (x.1 j) := rfl
    have hTi (x : E × Fin n) : (T x).1 i = x.2 := (hT x i).trans (Equiv.swap_apply_left _ _)
    have hTsnd (x : E × Fin n) : (T x).2 = x.1 i := rfl
    have hInv : Function.Involutive T := by
      intro x
      apply Prod.ext
      · apply Function.Embedding.ext
        intro j
        rw [hT, hTi, hTsnd, hT, Equiv.swap_comm x.2 (x.1 i)]
        exact Equiv.swap_apply_self _ _ _
      · exact hTi x
    let σ := hInv.toPerm T
    have hEq :
        (∑ x : E × Fin n, g x.2) = ∑ x : E × Fin n, g (x.1 i) :=
      Fintype.sum_equiv σ _ _ fun x => congrArg g (hTi x).symm
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hEq
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum] at hEq
    change (N : ℝ) * (∑ j : Fin n, g j) = (n : ℝ) * (∑ e : E, g (e i)) at hEq
    field_simp
    linarith only [hEq]
  change (N : ℝ)⁻¹ * (∑ e : E, ∑ i : Fin s, g (e i)) = _
  rw [Finset.sum_comm, Finset.mul_sum]
  simp only [hFixed, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Exact finite-sample variance of the first projected forest sum in terms
of the variance of a single observation's score. -/
theorem honestForestProjection_variance {Ω Obs : Type*} [MeasurableSpace Ω] [MeasurableSpace Obs]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Z : ℕ → Ω → Obs) (hInd : iIndepFun Z μ)
    (hId : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    (ψ : Obs → ℝ) (hψ : Measurable ψ) (hL2 : MemLp (ψ ∘ Z 0) 2 μ)
    (n s : ℕ) :
    Var[fun ω => ((s : ℝ) / n) * ∑ i ∈ Finset.range n, ψ (Z i ω); μ] =
      ((s : ℝ) ^ 2 / n) * Var[ψ ∘ Z 0; μ] := by
  let X (i : ℕ) : Ω → ℝ := ψ ∘ Z i
  have hLaw (i : ℕ) : IdentDistrib (X i) (X 0) μ μ := (hId i).comp hψ
  have hSum :
      variance (∑ i ∈ Finset.range n, X i) μ = ∑ i ∈ Finset.range n, variance (X i) μ := by
    apply IndepFun.variance_sum
    · exact fun i _ => (hLaw i).memLp_iff.2 hL2
    · intro i _ j _ hij
      exact (hInd.indepFun hij).comp hψ hψ
  have hSumApply : (fun ω => ∑ i ∈ Finset.range n, ψ (Z i ω)) =
      ∑ i ∈ Finset.range n, X i := by ext ω; simp [X, Finset.sum_apply]
  rw [variance_const_mul, hSumApply, hSum]
  simp_rw [fun i => (hLaw i).variance_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  by_cases hn : n = 0
  · simp [hn]
  · field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast hn]; rfl

end Hansen_METRICS.Ch29
