import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real

noncomputable section

open Filter Function Set
open scoped Topology

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. Summing the positive-lag Yule-Walker equations
identifies the serial covariance correction in the integrated-level score.
The coefficients `a j` are indexed starting at lag one. -/
theorem engleGranger_yuleWalker_score_correction (a : ℕ → ℝ) (γ : ℤ → ℝ)
    (ha : Summable fun j => |a j|) (hγ : Summable fun k => |γ k|)
    (hSym : ∀ k, γ (-k) = γ k)
    (hYW : ∀ k : ℕ, γ ((k:ℤ)+1) = ∑' j : ℕ, a j * γ ((k:ℤ)-j)) :
    (∑' j : ℕ, a j * (∑ k ∈ Finset.range (j+1), γ (k:ℤ))) =
      (1 - ∑' j : ℕ, a j) * (∑' k : ℕ, γ ((k:ℤ)+1)) := by
  classical
  let s := ∑' k : ℕ, γ ((k:ℤ)+1)
  let c (j : ℕ) := ∑ k ∈ Finset.range (j+1), γ (k:ℤ)
  let f (x : ℕ × ℕ) := a x.1 * γ ((x.2:ℤ)-x.1)
  have hprod : Summable (fun x : ℕ × ℤ => |a x.1| * |γ x.2|) := by
    refine (summable_prod_of_nonneg (f := fun x : ℕ × ℤ => |a x.1| * |γ x.2|)
      (fun x => mul_nonneg (abs_nonneg (a x.1)) (abs_nonneg (γ x.2)))).2
      ⟨fun j => hγ.mul_left |a j|,?_⟩
    simp_rw [tsum_mul_left]
    exact ha.mul_right _
  have habs : Summable (fun x => ‖f x‖) := by
    let e (x : ℕ × ℕ) : ℕ × ℤ := (x.1, (x.2:ℤ)-x.1)
    have he : Injective e := by
      rintro ⟨j,k⟩ ⟨j',k'⟩ eq
      have hj : j = j' := congrArg Prod.fst eq
      subst j'
      have hk : (k:ℤ)-j = (k':ℤ)-j := congrArg Prod.snd eq
      congr 1
      omega
    have h := hprod.comp_injective he
    change Summable (fun x : ℕ × ℕ => |a x.1| * |γ ((x.2:ℤ)-x.1)|) at h
    simpa only [f,Real.norm_eq_abs,abs_mul] using h
  have hf : Summable f := habs.of_norm
  have hγi : Summable γ := Summable.of_norm (by simpa only [Real.norm_eq_abs] using hγ)
  have hai : Summable a := Summable.of_norm (by simpa only [Real.norm_eq_abs] using ha)
  have hsum (j : ℕ) : (∑' k : ℕ, γ ((k:ℤ)-j)) = c j + s := by
    have hrow : Summable (fun k : ℕ => γ ((k:ℤ)-j)) := hγi.comp_injective (i := fun k : ℕ => (k:ℤ)-j) (by
      intro k k' h
      change (k:ℤ)-j = (k':ℤ)-j at h
      omega)
    rw [← hrow.sum_add_tsum_nat_add (j+1)]
    congr 1
    · calc
        _ = ∑ k ∈ Finset.range (j+1), γ (((j+1-1-k:ℕ):ℤ)) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk' := Finset.mem_range.mp hk
          rw [← hSym ((k:ℤ)-j)]
          congr 1
          omega
        _ = _ := Finset.sum_range_reflect (fun k : ℕ => γ (k:ℤ)) (j+1)
    · unfold s
      apply tsum_congr
      intro k
      congr 1
      push_cast
      omega
  have hγabs : Summable (fun k : ℕ => |γ (k:ℤ)|) :=
    hγ.comp_injective Int.ofNat_injective
  have hC : Summable (fun j => a j * c j) := by
    refine Summable.of_norm_bounded (ha.mul_right (∑' k : ℕ, |γ (k:ℤ)|)) (fun j => ?_)
    rw [Real.norm_eq_abs,abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (hγabs.sum_le_tsum _ fun k _ => abs_nonneg _)
  have hRev : s = ∑' j : ℕ, ∑' k : ℕ, a j * γ ((k:ℤ)-j) := by
    unfold s
    simp_rw [hYW]
    exact hf.tsum_comm
  have heq : s = (∑' j : ℕ, a j * c j) + (∑' j : ℕ, a j) * s := calc
    _ = ∑' j : ℕ, ∑' k : ℕ, a j * γ ((k:ℤ)-j) := hRev
    _ = ∑' j : ℕ, a j * (c j + s) := by simp_rw [tsum_mul_left,hsum]
    _ = _ := by simp_rw [mul_add]; rw [hC.tsum_add (hai.mul_right s),tsum_mul_right]
  change (∑' j : ℕ, a j * c j) = (1-∑' j : ℕ, a j)*s
  linarith

end Hansen_METRICS.Ch16
