import Hansen_METRICS.Ch16.ForwardSums
import Hansen_METRICS.Ch16.TrendAndKPSS
import Hansen_METRICS.Ch16.PathGridReadout

noncomputable section

open Finset
open scoped Matrix

namespace Hansen_METRICS.Ch16

private theorem nat_weighted_sum_range_sub (y : ℕ → ℝ) (n : ℕ) :
    (∑ t ∈ range n, (t:ℝ)*(y (t+1)-y t)) =
      (n:ℝ)*y n-∑ t ∈ range n, y (t+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ (fun t => (t:ℝ)*(y (t+1)-y t)), sum_range_succ (fun t => y (t+1)),
      ih, Nat.cast_succ]
    ring

private theorem unitTimeGrid_eq_levelGridTime {n : ℕ} (t : Fin (n+1)) :
    unitTimeGrid n t = levelGridTime n t.val := by
  apply Subtype.ext
  change (t.val : ℝ)/n = (↑(min n t.val):ℝ)/n
  rw [min_eq_right (Nat.le_of_lt_succ t.isLt)]

/-- ECON Theorem 16.19. A deterministic time regressor has a forward sum
equal to the terminal path value minus its mean over the right grid. -/
theorem forward_grid_time_summation_by_parts {m : ℕ} (p : UnitPath m) {n : ℕ}
    (hn : 0 < n) (j : Fin m) :
    (∑ t : Fin n, ((unitTimeGrid n t.castSucc : UnitTime):ℝ) *
      (p (unitTimeGrid n t.succ,j)-p (unitTimeGrid n t.castSucc,j))) =
      p (⟨1,by simp [UnitTime]⟩,j) -
        (weightedLevelGridReadout (fun _ => 1) n 0 n n p).ofLp j := by
  let y (t : ℕ) : ℝ := p (levelGridTime n t,j)
  have hEnd : levelGridTime n n = (⟨1,by simp [UnitTime]⟩ : UnitTime) := by
    apply Subtype.ext
    change (↑(min n n):ℝ)/n = 1
    rw [min_self,div_self (Nat.cast_ne_zero.mpr hn.ne')]
  have hh : p (⟨1,by simp [UnitTime]⟩,j) = y n := by simp only [y,hEnd]
  change (∑ t : Fin n, ((t.val : ℝ)/n) *
    (p (unitTimeGrid n t.succ,j)-p (unitTimeGrid n t.castSucc,j))) =
    p (⟨1,by simp [UnitTime]⟩,j) - (weightedLevelGridReadout (fun _ => 1) n 0 n n p).ofLp j
  simp_rw [unitTimeGrid_eq_levelGridTime]
  change (∑ t : Fin n, ((t.val : ℝ)/n)*(y (t.val+1)-y t.val)) =
     p (⟨1,by simp [UnitTime]⟩,j) - (n:ℝ)⁻¹*∑ t : Fin n, 1 * y (0+t.val+1)
  simp only [one_mul,Nat.zero_add]
  rw [Fin.sum_univ_eq_sum_range (fun t : ℕ => ((t:ℝ)/n)*(y (t+1)-y t)),
    Fin.sum_univ_eq_sum_range (fun t : ℕ => y (t+1)), hh]
  have he (t : ℕ) : ((t:ℝ)/n)*(y (t+1)-y t) =
      (n:ℝ)⁻¹*((t:ℝ)*(y (t+1)-y t)) := by ring
  simp_rw [he]
  rw [← mul_sum,nat_weighted_sum_range_sub]
  field_simp [Nat.cast_ne_zero.mpr hn.ne']

/-- ECON Theorem 16.19. The forward sum of constant weights is the
terminal first difference over the whole path. -/
theorem forward_grid_constant_summation {m : ℕ} (p : UnitPath m) {n : ℕ}
    (hn : 0 < n) (j : Fin m) :
    (∑ t : Fin n, (p (unitTimeGrid n t.succ,j)-p (unitTimeGrid n t.castSucc,j))) =
      p (⟨1,by simp [UnitTime]⟩,j) - p (⟨0,by simp [UnitTime]⟩,j) := by
  let y (t : ℕ) : ℝ := p (levelGridTime n t,j)
  have hEnd : levelGridTime n n = (⟨1,by simp [UnitTime]⟩ : UnitTime) := by
    apply Subtype.ext
    change (↑(min n n):ℝ)/n = 1
    rw [min_self,div_self (Nat.cast_ne_zero.mpr hn.ne')]
  have hStart : levelGridTime n 0 = (⟨0,by simp [UnitTime]⟩ : UnitTime) := by
    apply Subtype.ext
    simp [levelGridTime]
  simp_rw [unitTimeGrid_eq_levelGridTime]
  change (∑ t : Fin n, (y (t.val+1)-y t.val)) = _
  rw [Fin.sum_univ_eq_sum_range (fun t : ℕ => y (t+1)-y t), sum_range_sub y]
  simp only [y,hEnd,hStart]

end Hansen_METRICS.Ch16
