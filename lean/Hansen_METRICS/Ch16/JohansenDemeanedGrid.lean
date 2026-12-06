import Hansen_METRICS.Ch16.JohansenDeterministicSampleGrid
import Hansen_METRICS.Ch16.JohansenAffineMixedTightness

/-! Exact centering of a normalized trajectory at the observed sample dates. -/

noncomputable section

open Matrix Finset
open scoped Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. Demeaning a normalized step path agrees exactly with subtracting the
sample mean of its left-grid observations. -/
theorem johansen_scaled_demeaned_step_value {d n : ℕ} (hn : 0 < n)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (i : Fin d) (t : Fin n) :
    let p := seriesStepPath n (fun j => (Real.sqrt (n:ℝ))⁻¹ • x j)
    Real.sqrt (n:ℝ)*demeanedBrownianPath p (unitTimeGrid n t.castSucc,i) =
      (x t.val).ofLp i-(n:ℝ)⁻¹*∑ j : Fin n,(x j.val).ofLp i := by
  intro p
  let s := Real.sqrt (n:ℝ)
  let k := s⁻¹
  have hs : s ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.mpr hn)).ne'
  have hP : p (unitTimeGrid n t.castSucc,i) = k*(x t.val).ofLp i := by
    simp only [p,seriesStepPath,seriesGridIndex_unitTimeGrid,Fin.val_castSucc,
      WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul,k,s]
  have hI : (unitPathIntegral (fun _ => 1) 0 1 p).ofLp i =
      (n:ℝ)⁻¹*∑ j : Fin n,k*(x j.val).ofLp i := by
    simpa only [p,WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul,k,s] using
      johansen_step_path_integral_coordinate n hn (fun j => k • x j) i
  change s*(p (unitTimeGrid n t.castSucc,i)-(unitPathIntegral (fun _ => 1) 0 1 p).ofLp i-
    (unitTimeGrid n t.castSucc : ℝ)*0) = _
  rw [mul_zero,sub_zero,hP,hI,← mul_sum]
  calc
    _ = (s*k)*((x t.val).ofLp i-(n:ℝ)⁻¹*∑ j : Fin n,(x j.val).ofLp i) := by ring
    _ = _ := by simp only [k,mul_inv_cancel₀ hs,one_mul]

/-- ECON Theorem 16.22. The sum of the normalized centered time coordinate has only its
left-endpoint offset at any positive sample size. -/
theorem johansen_centered_time_left_grid_sum {n : ℕ} (hn : 0 < n) :
    (∑ i : Fin n, (((unitTimeGrid n i.castSucc : UnitTime) : ℝ)-1/2)) = -(1:ℝ)/2 := by
  let N := (n:ℝ)
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hInd : (∑ i ∈ range n,(i:ℝ))*2 = N*(N-1) := by
    change (∑ i ∈ range n,(i:ℝ))*2 = (n:ℝ)*((n:ℝ)-1)
    clear hN hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,Nat.cast_succ]
      linarith
  change (∑ i : Fin n, ((i.val:ℝ)/N-1/2)) = _
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (i:ℝ)/N-1/2),
    sum_sub_distrib, sum_const,card_range,nsmul_eq_mul,← sum_div]
  field_simp [hN]
  linarith

end Hansen_METRICS.Ch16
