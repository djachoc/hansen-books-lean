import Hansen_METRICS.Ch16.EngleGrangerGrowingGram

noncomputable section

open Matrix Set
open scoped Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. All zero-padded shifts of a sample, including the boundary rows. -/
def engleGrangerPaddedLagMatrix (u : ℤ → ℝ) (n q : ℕ) : Matrix (Fin (n+q)) (Fin q) ℝ :=
  fun i j => u ((i.val : ℤ)-j.val)

/-- ECON Theorem 16.20. With zero padding, the positive full lag Gram is the Toeplitz matrix
of sample autocovariances. Its interior rows are the usual lag design. -/
theorem engleGranger_padded_lag_gram_toeplitz (u : ℤ → ℝ) (n q : ℕ)
    (hu : ∀ t : ℤ, t < 0 ∨ (n : ℤ) ≤ t → u t = 0) :
    let X := engleGrangerPaddedLagMatrix u n q
    Xᵀ * X = fun i j => ∑' t : ℤ, u t * u (t + ((i.val : ℤ)-j.val)) := by
  intro X
  ext i j
  let e : Fin (n+q) ↪ ℤ := ⟨fun k => k.val, fun x y h => by
    apply Fin.ext
    change (x.val : ℤ) = (y.val : ℤ) at h
    omega⟩
  let S := Finset.univ.map e
  let F (t : ℤ) := u (t-i.val) * u (t-j.val)
  have hSupport (t : ℤ) (ht : t ∉ S) : F t = 0 := by
    have hNot : ¬(0 ≤ t ∧ t < (n+q : ℕ)) := by
      intro h
      let k : Fin (n+q) := ⟨t.toNat, by omega⟩
      refine ht (Finset.mem_map.mpr ⟨k,Finset.mem_univ _,?_⟩)
      exact Int.toNat_of_nonneg h.1
    have hOut : t < 0 ∨ (n+q : ℕ) ≤ t := by omega
    have hOut' : t-(i.val : ℤ) < 0 ∨ (n : ℤ) ≤ t-(i.val : ℤ) := by
      have hi := i.isLt
      omega
    simp only [F, hu _ hOut', zero_mul]
  have hSum : (∑ k : Fin (n+q), F (k.val : ℤ)) = ∑' t : ℤ, F t := by
    rw [tsum_eq_sum hSupport]
    simp only [S, Finset.sum_map]
    rfl
  calc
    _ = ∑ k : Fin (n+q), F (k.val : ℤ) := rfl
    _ = ∑' t : ℤ, F t := hSum
    _ = ∑' t : ℤ, F ((Equiv.addRight (i.val : ℤ)) t) :=
      ((Equiv.addRight (i.val : ℤ)).tsum_eq F).symm
    _ = _ := by
      apply tsum_congr
      intro t
      change u (t+(i.val : ℤ)-i.val) * u (t+(i.val : ℤ)-j.val) =
        u t * u (t+((i.val : ℤ)-j.val))
      congr 2 <;> omega

end Hansen_METRICS.Ch16
