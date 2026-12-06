import Hansen_METRICS.Ch16.ForwardSums
import Hansen_METRICS.Ch16.MartingalePathAverages

/-! Exact grid readout and the forward-product effect of a telescoping correction. -/

noncomputable section

open Finset
open scoped Matrix ENNReal

namespace Hansen_METRICS.Ch16

/-- The sampling grid index recovers its grid location exactly. -/
theorem seriesGridIndex_unitTimeGrid (n : ℕ) (i : Fin (n+1)) :
    seriesGridIndex n (unitTimeGrid n i) = i := by
  by_cases hn : n = 0
  · subst n
    apply Fin.ext
    simp
  · apply Fin.ext
    rw [seriesGridIndex_val]
    change ⌊(n : ℝ) * ((i.val : ℝ) / n)⌋₊ = i.val
    rw [show (n : ℝ) * ((i.val : ℝ) / n) = (i.val : ℝ) by
      field_simp [(Nat.cast_ne_zero.mpr hn : (n : ℝ) ≠ 0)], Nat.floor_natCast]

/-- The path forward sum on its original grid is the sample predictable sum. -/
theorem unitForwardSum_sample {Ω : Type*} {a b : ℕ} (X : VectorSeries Ω a)
    (e : VectorSeries Ω b) (n : ℕ) (ω : Ω) :
    unitForwardSum n (seriesStepPath n (fun t => X t ω)) (normalizedPartialSumPath e n ω) =
      fun i j => (Real.sqrt n)⁻¹ * ∑ t : Fin n,
        (X t.val ω).ofLp i * (e ((t.val : ℤ)+1) ω).ofLp j := by
  ext i j
  simp only [unitForwardSum, normalizedPartialSumPath, seriesStepPath, seriesGridIndex_unitTimeGrid]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  have hstep : vectorPartialSum e (t.val+1) ω - vectorPartialSum e t.val ω =
      e ((t.val : ℤ)+1) ω := by
    simp only [vectorPartialSum, Fin.sum_univ_eq_sum_range (fun r : ℕ => e ((r : ℤ)+1) ω)]
    rw [Finset.sum_range_succ, add_sub_cancel_left]
  change (X t.val ω).ofLp i * ((Real.sqrt n)⁻¹ * (vectorPartialSum e (t.val+1) ω).ofLp j -
      (Real.sqrt n)⁻¹ * (vectorPartialSum e t.val ω).ofLp j) = _
  have h := congrArg (fun v : EuclideanSpace ℝ (Fin b) => v.ofLp j) hstep
  change (vectorPartialSum e (t.val+1) ω).ofLp j - (vectorPartialSum e t.val ω).ofLp j = _ at h
  rw [← mul_sub, h]
  ring

/-- A fixed finite forward sum is continuous in its two paths in the uniform norms. -/
theorem continuous_unitForwardSum {a b : ℕ} (n : ℕ) :
    Continuous (fun z : UnitPath a × UnitPath b => unitForwardSum n z.1 z.2) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  apply continuous_finsetSum _
  intro t _
  have hX := (lp.evalCLM ℝ (fun _ : UnitTime × Fin a => ℝ) ∞
    (unitTimeGrid n t.castSucc,i)).continuous.comp
    (continuous_fst : Continuous (Prod.fst : UnitPath a × UnitPath b → UnitPath a))
  have hB (s : Fin (n+1)) := (lp.evalCLM ℝ (fun _ : UnitTime × Fin b => ℝ) ∞
    (unitTimeGrid n s,j)).continuous.comp
    (continuous_snd : Continuous (Prod.snd : UnitPath a × UnitPath b → UnitPath b))
  exact hX.mul ((hB t.succ).sub (hB t.castSucc))

/-- The two transposed forward products sum to the terminal product minus the contemporaneous products. -/
theorem forward_product_symmetrization (n : ℕ) (u v : ℕ → ℝ) :
    (∑ t ∈ range n, (∑ i ∈ range t, u i) * v t) +
      (∑ t ∈ range n, (∑ i ∈ range t, v i) * u t) =
      (∑ i ∈ range n, u i) * (∑ i ∈ range n, v i) -
        ∑ i ∈ range n, u i * v i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ (f := fun t => (∑ i ∈ range t, u i) * v t),
      sum_range_succ (f := fun t => (∑ i ∈ range t, v i) * u t),
      sum_range_succ (f := u), sum_range_succ (f := v), sum_range_succ (f := fun i => u i * v i)]
    linear_combination ih

set_option maxHeartbeats 1400000 in
/-- Replacing each increment by a martingale increment plus a telescoping
correction gives two endpoint terms and an average of contemporaneous products. -/
theorem forward_product_coboundary {m : ℕ} (n : ℕ) (u w : ℕ → Fin m → ℝ) (i j : Fin m) :
    let z (t : ℕ) (a : Fin m) := u t a + (w (t+1) a - w t a)
    let S (t : ℕ) (a : Fin m) := ∑ s ∈ range t, u s a
    let T (t : ℕ) (a : Fin m) := ∑ s ∈ range t, z s a
    (∑ t ∈ range n, T t i * z t j) - (∑ t ∈ range n, S t i * u t j) =
      S n i * w n j - w 0 i * T n j +
        ∑ t ∈ range n, (w t i * z t j - u t i * w (t+1) j) := by
  intro z S T
  have hPre (t : ℕ) (a : Fin m) : T t a = S t a + (w t a - w 0 a) := by
    simp only [T, S, z, sum_add_distrib, sum_range_sub (fun t => w t a)]
  have hInc (t : ℕ) : S (t+1) i = S t i + u t i := sum_range_succ _ _
  have hPoint (t : ℕ) : T t i * z t j - S t i * u t j =
      (S (t+1) i*w (t+1) j - S t i*w t j) - w 0 i*z t j +
      (w t i*z t j - u t i*w (t+1) j) := by
    rw [hPre, hInc]
    dsimp only [z]
    ring
  rw [← sum_sub_distrib]
  simp_rw [hPoint]
  rw [sum_add_distrib, sum_sub_distrib, sum_range_sub (fun t => S t i*w t j), ← mul_sum]
  simp [S, T]

end Hansen_METRICS.Ch16
