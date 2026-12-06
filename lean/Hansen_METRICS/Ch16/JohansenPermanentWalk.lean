import Hansen_METRICS.Ch16.JohansenPermanentLevels

/-! The permanent finite-lag Johansen coordinate as an innovation walk. -/

noncomputable section

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. The permanent sample coordinates split into an arbitrary initial
level, a complementary innovation walk, the drift, and a finite lag
correction. The identity requires no bounded initial state or past. -/
theorem johansen_permanent_level_representation {Ω : Type*} {m r p : ℕ}
    (Y e : VectorSeries Ω m) (A B : Matrix (Fin m) (Fin r) ℝ)
    (L : Matrix (Fin (m-r)) (Fin m) ℝ) (G : Fin p → Matrix (Fin m) (Fin m) ℝ)
    (a b : EuclideanSpace ℝ (Fin m)) (hA : L*A = 0) (hb : L *ᵥ b.ofLp = 0)
    (ω : Ω)
    (hRec : ∀ t : ℤ, Y t ω - Y (t-1) ω =
      Matrix.toEuclideanCLM (𝕜:=ℝ) (A*Bᵀ) (Y (t-1) ω) + (a+(t:ℝ) • b) + e t ω +
        ∑ j, Matrix.toEuclideanCLM (𝕜:=ℝ) (G j)
          (Y (t-j.val-1) ω - Y (t-j.val-2) ω)) :
    let D := L*(1-∑ j, G j)
    let R (t : ℤ) := L *ᵥ (vectorVARLevelCorrection Y G t ω).ofLp
    ∀ t : ℕ, D *ᵥ (Y (t:ℤ) ω).ofLp =
      (D *ᵥ (Y 0 ω).ofLp+R 0) + L *ᵥ (vectorPartialSum e t ω).ofLp +
        (t:ℝ) • (L *ᵥ a.ofLp) - R (t:ℤ) := by
  intro D R
  let X (t : ℤ) := D *ᵥ (Y t ω).ofLp + R t
  let u := L *ᵥ a.ofLp
  have hX : ∀ t : ℤ, X t - X (t-1) = u + L *ᵥ (e t ω).ofLp := by
    have h := johansen_permanent_increment Y e A B L G a b hA hb ω hRec
    intro t
    simpa only [X,D,R,u,Matrix.mulVec_add,WithLp.ofLp_add,Matrix.ofLp_toEuclideanCLM,
      Matrix.mulVec_mulVec] using h t
  have hSum : ∀ t : ℕ, X (t:ℤ) = X 0 + L *ᵥ (vectorPartialSum e t ω).ofLp + (t:ℝ) • u := by
    intro t
    induction t with
    | zero => simp [vectorPartialSum]
    | succ t ht =>
      have hStep := hX ((t:ℤ)+1)
      rw [Int.add_sub_cancel] at hStep
      have hPS : vectorPartialSum e (t+1) ω = vectorPartialSum e t ω+e ((t:ℤ)+1) ω := by
        simp only [vectorPartialSum,Fin.sum_univ_eq_sum_range (fun j : ℕ => e ((j:ℤ)+1) ω),
          Finset.sum_range_succ]
      simp only [Nat.cast_succ,hPS,WithLp.ofLp_add, Matrix.mulVec_add,add_smul,one_smul]
      rw [show X ((t:ℤ)+1) = X (t:ℤ)+(u+L *ᵥ (e ((t:ℤ)+1) ω).ofLp) by
        rw [← hStep,add_sub_cancel]]
      rw [ht]
      abel
  intro t
  have ht := hSum t
  change D *ᵥ (Y (t:ℤ) ω).ofLp+R (t:ℤ) =
    (D *ᵥ (Y 0 ω).ofLp+R 0)+L *ᵥ (vectorPartialSum e t ω).ofLp+(t:ℝ) • u at ht
  rw [← ht,add_sub_cancel_right]

end Hansen_METRICS.Ch16
