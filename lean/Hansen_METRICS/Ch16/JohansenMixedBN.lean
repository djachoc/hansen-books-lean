import Hansen_METRICS.Ch16.CointegratingCovariance
import Hansen_METRICS.Ch16.ForwardSumExtensions

/-! Exact mixed moment identity for a finite-lag state correction. -/

noncomputable section

open Matrix Finset
open scoped Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. The random-walk cross moment against a contemporaneous innovation
plus a first difference splits into the forward score, contemporaneous
covariance, endpoint term, and a predictable cross moment. -/
theorem johansen_mixed_bn_cross_sample {Ω : Type*} {m d : ℕ}
    (e : VectorSeries Ω m) (V : VectorSeries Ω d) (C : Matrix (Fin d) (Fin m) ℝ)
    (n : ℕ) (ω : Ω) :
    let P (t : ℕ) := vectorPartialSum e t ω
    let w := normalizedPartialSumPath e n ω
    let s (t : ℕ) := C *ᵥ (e ((t:ℤ)+1) ω).ofLp + (V ((t:ℤ)+1) ω).ofLp - (V (t:ℤ) ω).ofLp
    ((n:ℝ)⁻¹ • (∑ t : Fin n, Matrix.vecMulVec (P (t.val+1)).ofLp (s t.val))) =
      ((unitForwardSum n w w + cointegratingContemporaryProduct e n ω)*Cᵀ) +
        (n:ℝ)⁻¹ • Matrix.vecMulVec (P n).ofLp (V (n:ℤ) ω).ofLp -
        (n:ℝ)⁻¹ • (∑ t : Fin n,
          Matrix.vecMulVec (e ((t.val:ℤ)+1) ω).ofLp (V (t.val:ℤ) ω).ofLp) := by
  intro P w s
  let x (t : ℕ) := (P t).ofLp
  let y (t : ℕ) := (e ((t:ℤ)+1) ω).ofLp
  let v (t : ℕ) := (V (t:ℤ) ω).ofLp
  have hx (t : ℕ) : x (t+1) = x t + y t := by
    have he : P (t+1) = P t + e ((t:ℤ)+1) ω := by
      simp only [P,vectorPartialSum,Fin.sum_univ_eq_sum_range (fun k : ℕ => e ((k:ℤ)+1) ω),
        sum_range_succ]
    exact congrArg WithLp.ofLp he
  have hx₀ : x 0 = 0 := by simp [x,P,vectorPartialSum]
  have hgrid : unitForwardSum n w w =
      fun i j => (n:ℝ)⁻¹ * ∑ t : Fin n, x t.val i * y t.val j := by
    let D : VectorSeries Ω m := fun t ω => (Real.sqrt n)⁻¹ • vectorPartialSum e t.toNat ω
    have hp : seriesStepPath n (fun t => D t ω) = w := by
      simp only [D,w,normalizedPartialSumPath,Int.toNat_natCast]
    calc
      _ = unitForwardSum n (seriesStepPath n (fun t => D t ω)) w :=
        congrArg (fun q => unitForwardSum n q w) hp.symm
      _ = _ := by
        rw [unitForwardSum_sample D e]
        ext i j
        simp only [D,Int.toNat_natCast,WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul,x,P,y]
        have hs : (Real.sqrt (n:ℝ))⁻¹ * (Real.sqrt (n:ℝ))⁻¹ = (n:ℝ)⁻¹ := by
          rw [← pow_two,inv_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
        rw [← hs, Finset.mul_sum, Finset.mul_sum]
        apply sum_congr rfl
        intro t _
        ring
  ext i j
  have hparts :
      (∑ t : Fin n, x (t.val+1) i * (v (t.val+1) j - v t.val j)) =
        x n i * v n j - ∑ t : Fin n, y t.val i * v t.val j := by
    simp_rw [Fin.sum_univ_eq_sum_range (fun t : ℕ => x (t+1) i * (v (t+1) j - v t j)),
      Fin.sum_univ_eq_sum_range (fun t : ℕ => y t i * v t j)]
    have he (t : ℕ) :
        x (t+1) i * (v (t+1) j - v t j) =
          (x (t+1) i * v (t+1) j - x t i * v t j) - y t i * v t j := by
      rw [hx,Pi.add_apply]
      ring
    simp_rw [he]
    rw [sum_sub_distrib,sum_range_sub (fun t => x t i * v t j),hx₀,Pi.zero_apply,zero_mul,sub_zero]
  have hInnov :
      ((unitForwardSum n w w+cointegratingContemporaryProduct e n ω)*Cᵀ) i j =
        (n:ℝ)⁻¹ * ∑ t : Fin n, x (t.val+1) i * (C *ᵥ y t.val) j := by
    change (∑ k, (unitForwardSum n w w i k + cointegratingContemporaryProduct e n ω i k)*C j k) = _
    calc
      _ = ∑ k, ((n:ℝ)⁻¹ * ∑ t : Fin n, x (t.val+1) i * y t.val k)*C j k := by
        apply sum_congr rfl
        intro k _
        rw [hgrid]
        change ((n:ℝ)⁻¹ * (∑ t : Fin n, x t.val i*y t.val k) +
            (n:ℝ)⁻¹ * (∑ t : Fin n, y t.val i*y t.val k))*C j k = _
        rw [← mul_add, ← sum_add_distrib]
        congr 2
        apply sum_congr rfl
        intro t _
        rw [hx,Pi.add_apply,add_mul]
      _ = (n:ℝ)⁻¹ * ∑ k : Fin m, ∑ t : Fin n, (x (t.val+1) i*y t.val k)*C j k := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [← sum_mul,mul_assoc]
      _ = _ := by
        rw [Finset.sum_comm]
        apply congrArg ((n:ℝ)⁻¹ * ·)
        refine sum_congr rfl fun t _ => ?_
        rw [Matrix.mulVec,dotProduct,Finset.mul_sum]
        exact sum_congr rfl fun k _ => by ring
  simp only [Matrix.smul_apply,Matrix.sub_apply,Matrix.add_apply,Matrix.sum_apply,
    Matrix.vecMulVec_apply,smul_eq_mul]
  rw [hInnov]
  change (n:ℝ)⁻¹ * (∑ t : Fin n, x (t.val+1) i * ((C *ᵥ y t.val) j + v (t.val+1) j-v t.val j)) =
    (n:ℝ)⁻¹ * (∑ t : Fin n, x (t.val+1) i * (C *ᵥ y t.val) j) +
      (n:ℝ)⁻¹ * (x n i * v n j) - (n:ℝ)⁻¹ * (∑ t : Fin n, y t.val i*v t.val j)
  simp_rw [add_sub_assoc,mul_add,sum_add_distrib,hparts]
  ring

end Hansen_METRICS.Ch16
