import Hansen_METRICS.Ch16.VARGridMoments
import Hansen_METRICS.Ch16.ForwardSumExtensions
import Hansen_METRICS.Ch16.DickeyFullerStepIntegral

/-! Exact sample scaling for deterministic grid readouts. -/

noncomputable section

open Matrix Finset
open scoped Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. The mean of each coordinate of a bounded step path is its left-grid
sample mean, including for a multivariate normalized innovation path. -/
theorem johansen_step_path_integral_coordinate {m : ℕ} (n : ℕ) (hn : 0 < n)
    (x : ℕ → EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    (unitPathIntegral (fun _ => 1) 0 1 (seriesStepPath n x)).ofLp j =
      (n:ℝ)⁻¹ * ∑ t : Fin n, (x t.val).ofLp j := by
  let a (t : ℕ) := (x t).ofLp j
  rw [Fin.sum_univ_eq_sum_range a]
  have h := scalarStepPath_integral n hn a id
  have he (t : ℝ) :
      unitPathCoordinate (seriesStepPath n (fun i => WithLp.toLp 2 (fun _ : Fin 1 => a i))) 0 t =
        unitPathCoordinate (seriesStepPath n x) j t := by
    by_cases ht : t ∈ UnitTime <;> simp only [unitPathCoordinate,ht,dite_true,dite_false]
    all_goals rfl
  simp only [id_eq,he] at h
  simpa only [unitPathIntegral,WithLp.ofLp_toLp,one_mul] using h

/-- ECON Theorem 16.22. A normalized path evaluated at the sample clock has the same Gram
and innovation score as its design matrix scaled by the square root of
the sample size. -/
theorem johansen_grid_sample_gram_score {Ω : Type*} {m d n : ℕ} (hn : 0 < n)
    (e : VectorSeries Ω m) (ω : Ω) (x : UnitPath d) :
    let X : Matrix (Fin n) (Fin d) ℝ :=
      fun t j => Real.sqrt (n:ℝ)*x (unitTimeGrid n t.castSucc,j)
    let E : Matrix (Fin n) (Fin m) ℝ := fun t j => (e ((t.val:ℤ)+1) ω).ofLp j
    ((n:ℝ)⁻¹)^2 • (Xᵀ*X) = vectorVARLeftGridGram n x ∧
      (n:ℝ)⁻¹ • (Xᵀ*E) = unitForwardSum n x (normalizedPartialSumPath e n ω) := by
  intro X E
  let N := (n:ℝ)
  let s := Real.sqrt N
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hs : s^2=N := Real.sq_sqrt (Nat.cast_nonneg n)
  have hs0 : s ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.mpr hn)).ne'
  have hc : N⁻¹*s = s⁻¹ := by
    rw [← hs,← inv_pow,pow_two,mul_assoc,inv_mul_cancel₀ hs0,mul_one]
  constructor
  · ext i j
    let f (t : Fin n) := x (unitTimeGrid n t.castSucc,i)*x (unitTimeGrid n t.castSucc,j)
    change (N⁻¹)^2*(∑ t : Fin n, (s*x (unitTimeGrid n t.castSucc,i))*(s*x (unitTimeGrid n t.castSucc,j))) =
      N⁻¹*∑ t : Fin n,f t
    have he : (∑ t : Fin n, (s*x (unitTimeGrid n t.castSucc,i))*(s*x (unitTimeGrid n t.castSucc,j))) =
      ∑ t : Fin n,N*f t := by
      apply sum_congr rfl
      intro t _
      rw [← hs]
      dsimp only [f]
      ring
    rw [he,← mul_sum,pow_two,mul_assoc,← mul_assoc N⁻¹ N,inv_mul_cancel₀ hN,one_mul]
  · ext i j
    change N⁻¹*(∑ t : Fin n, (s*x (unitTimeGrid n t.castSucc,i))*(e ((t.val:ℤ)+1) ω).ofLp j) =
      unitForwardSum n x (normalizedPartialSumPath e n ω) i j
    simp only [unitForwardSum,normalizedPartialSumPath,seriesStepPath,seriesGridIndex_unitTimeGrid]
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro t _
    have hstep : vectorPartialSum e (t.val+1) ω - vectorPartialSum e t.val ω =
        e ((t.val:ℤ)+1) ω := by
      simp only [vectorPartialSum,Fin.sum_univ_eq_sum_range (fun r : ℕ => e ((r:ℤ)+1) ω)]
      rw [sum_range_succ,add_sub_cancel_left]
    have he := congrArg (fun v : EuclideanSpace ℝ (Fin m) => v.ofLp j) hstep
    change (vectorPartialSum e (t.val+1) ω).ofLp j - (vectorPartialSum e t.val ω).ofLp j =
      (e ((t.val:ℤ)+1) ω).ofLp j at he
    change N⁻¹*(s*x (unitTimeGrid n t.castSucc,i)*(e ((t.val:ℤ)+1) ω).ofLp j) =
      x (unitTimeGrid n t.castSucc,i)*
        (s⁻¹*(vectorPartialSum e (t.val+1) ω).ofLp j-s⁻¹*(vectorPartialSum e t.val ω).ofLp j)
    rw [← mul_sub,he,← mul_assoc N⁻¹,← mul_assoc N⁻¹,hc]
    ring

end Hansen_METRICS.Ch16
