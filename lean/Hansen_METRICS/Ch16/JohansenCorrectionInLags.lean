import Hansen_METRICS.Ch16.JohansenPermanentWalk
import Hansen_METRICS.Ch16.JohansenSampleBlocks

/-! The stationary part of a permanent level is absorbed by the short-run controls. -/

noncomputable section

open Matrix Finset
open scoped Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. The contemporaneous lag controls alone, before adding any intercept. -/
def johansenLagDesign {m : ℕ} (n p : ℕ) (Y : ℤ → EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin n) (Fin p × Fin m) ℝ :=
  fun i j => (Y ((i.val:ℤ)+p-j.1.val) - Y ((i.val:ℤ)+p-j.1.val-1)).ofLp j.2

/-- ECON Theorem 16.22. The finite stationary correction to the permanent coordinate belongs
to the column space of the lagged differences at the sample dates. -/
theorem johansen_permanent_correction_in_lag_span {Ω : Type*} {m r p n : ℕ}
    (Y : VectorSeries Ω m) (G : Fin p → Matrix (Fin m) (Fin m) ℝ)
    (L : Matrix (Fin r) (Fin m) ℝ) (ω : Ω) :
    let T : Matrix (Fin p × Fin m) (Fin r) ℝ :=
      fun i j => ∑ k : Fin p, if i.1 ≤ k then (L*G k) j i.2 else 0
    (fun (i : Fin n) (j : Fin r) =>
      (L *ᵥ (vectorVARLevelCorrection Y G ((i.val:ℤ)+p) ω).ofLp) j) =
      johansenLagDesign n p (fun t => Y t ω) * T := by
  intro T
  ext i j
  let Δ (k : ℕ) := Y ((i.val:ℤ)+p-k) ω-Y ((i.val:ℤ)+p-k-1) ω
  have hT (k : Fin p) :
      (∑ l ∈ range (k.val+1), Δ l) = ∑ l : Fin p, if l ≤ k then Δ l.val else 0 := by
    simp only [Fin.le_iff_val_le_val]
    rw [Fin.sum_univ_eq_sum_range (fun l => if l ≤ k.val then Δ l else 0)]
    rw [← Finset.sum_subset (s₁:=range (k.val+1)) (range_mono (Nat.succ_le_of_lt k.isLt))]
    · exact sum_congr rfl fun l hl => by simp [Nat.le_of_lt_succ (mem_range.mp hl)]
    · intro l _ h
      exact ite_eq_right (by simpa only [mem_range,Nat.lt_succ_iff] using h)
  have hCorr : (vectorVARLevelCorrection Y G ((i.val:ℤ)+p) ω).ofLp =
      ∑ k : Fin p, G k *ᵥ (∑ l : Fin p, if l ≤ k then (Δ l.val).ofLp else 0) := by
    change (∑ k, Matrix.toEuclideanCLM (𝕜:=ℝ) (G k) (∑ l ∈ range (k.val+1), Δ l)).ofLp = _
    simp only [hT,WithLp.ofLp_sum,Matrix.ofLp_toEuclideanCLM]
    apply sum_congr rfl
    intro k _
    congr 1
    exact sum_congr rfl fun l _ => by split <;> simp_all
  rw [hCorr,Matrix.mulVec_sum]
  simp only [Matrix.mulVec_mulVec,Matrix.mulVec_sum,Finset.sum_apply]
  change (∑ k : Fin p, ∑ l : Fin p, ((L*G k) *ᵥ (if l ≤ k then (Δ l.val).ofLp else 0)) j) =
    (johansenLagDesign n p (fun t => Y t ω)*T) i j
  rw [Finset.sum_comm]
  change _ = ∑ l : Fin p × Fin m, (Δ l.1.val).ofLp l.2 *
    (∑ k : Fin p, if l.1 ≤ k then (L*G k) j l.2 else 0)
  simp only [Fintype.sum_prod_type,Finset.mul_sum]
  apply sum_congr rfl
  intro l _
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro k _
  by_cases h : l ≤ k <;> simp [h,dotProduct,Matrix.mulVec,mul_comm]

/-- ECON Theorem 16.22. On the event of a nonsingular short Gram, subtracting any lag
combination from the integrated regressors leaves their residuals unchanged. -/
theorem johansen_short_residualize_sub_lag_span {n r : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (Z : Matrix (Fin n) ι ℝ) (X : Matrix (Fin n) (Fin r) ℝ) (R : Matrix ι (Fin r) ℝ)
    (hZ : IsUnit (Zᵀ*Z)) :
    johansenResidualizer Z * (X-Z*R) = johansenResidualizer Z * X := by
  have hM : johansenResidualizer Z * Z = 0 := by
    rw [johansenResidualizer, Matrix.sub_mul, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
    rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hZ), Matrix.mul_one, sub_self]
  rw [Matrix.mul_sub,← Matrix.mul_assoc,hM,Matrix.zero_mul,sub_zero]

end Hansen_METRICS.Ch16
