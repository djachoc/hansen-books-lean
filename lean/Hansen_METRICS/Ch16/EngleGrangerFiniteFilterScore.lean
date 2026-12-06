import Hansen_METRICS.Ch16.EngleGrangerFiniteFilterReadout
import Hansen_METRICS.Ch16.EngleGrangerYuleWalker

noncomputable section

open Filter Function

namespace Hansen_METRICS.Ch16

private theorem egFiniteScore_summable_finset {ι : Type*} (s : Finset ι) (F : ι → ℕ → ℝ)
    (h : ∀ j ∈ s, Summable (F j)) :
    Summable (fun k => ∑ j ∈ s, F j k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact (h j (Finset.mem_insert_self _ _)).add
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem egFiniteScore_shift_summable {γ : ℤ → ℝ}
    (hγ : Summable (fun k => |γ k|)) (j : ℤ) :
    Summable (fun k : ℕ => |γ ((k:ℤ)+1-j)|) := by
  refine hγ.comp_injective (i := fun k : ℕ => (k:ℤ)+1-j) ?_
  intro i k h
  change (i:ℤ)+1-j = (k:ℤ)+1-j at h
  omega

private theorem egFiniteScore_shift_sum {γ : ℤ → ℝ} (hγ : Summable (fun k => |γ k|))
    (hs : ∀ k, γ (-k) = γ k) (j : ℕ) :
    (∑' k : ℕ, γ ((k:ℤ)-j)) =
      (∑ k ∈ Finset.range (j+1), γ (k:ℤ))+(∑' k : ℕ, γ ((k:ℤ)+1)) := by
  have hg : Summable γ := Summable.of_norm (by simpa only [Real.norm_eq_abs] using hγ)
  have hrow : Summable (fun k : ℕ => γ ((k:ℤ)-j)) := by
    apply hg.comp_injective (i := fun k : ℕ => (k:ℤ)-j)
    intro k l h
    change (k:ℤ)-j = (l:ℤ)-j at h
    omega
  rw [← hrow.sum_add_tsum_nat_add (j+1)]
  congr 1
  · calc
      _ = ∑ k ∈ Finset.range (j+1), γ (((j+1-1-k:ℕ):ℤ)) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' := Finset.mem_range.mp hk
        rw [← hs ((k:ℤ)-j)]
        congr 1
        omega
      _ = _ := Finset.sum_range_reflect (fun k : ℕ => γ (k:ℤ)) (j+1)
  · apply tsum_congr
    intro k
    congr 1
    push_cast
    ring

set_option maxHeartbeats 2300000 in
/-- ECON Theorem 16.20. In the fitted integrated score, the finite filter
gain multiplies the squared endpoint change less the long-run variance.
The only remainder is the sum of the unexplained positive-lag cross
covariances between finite predictor residuals and past observations. -/
theorem engleGranger_finite_filter_score_error {q : ℕ} (a : Fin q → ℝ)
    (γ : ℤ → ℝ) (hγ : Summable (fun k => |γ k|)) (hs : ∀ k, γ (-k) = γ k)
    (D : ℝ) :
    let f := engleGrangerBilateralFiniteFilter a
    let ψ (h : ℤ) := ∑' j : ℤ, f j*γ (h-j)
    let b := (D-γ 0)/2
    let F := 1-∑ j, a j
    |(b-∑ j, a j*(b+∑ k ∈ Finset.range (j.val+1), γ (k:ℤ))) -
      F*(D-(∑' k : ℤ, γ k))/2| ≤ ∑' k : ℕ, |ψ ((k:ℤ)+1)| := by
  intro f ψ b F
  let S := ∑' k : ℕ, γ ((k:ℤ)+1)
  let C (j : Fin q) := ∑ k ∈ Finset.range (j.val+1), γ (k:ℤ)
  have hp₀ : Summable (fun k : ℕ => |γ ((k:ℤ)+1)|) := by
    simpa only [sub_zero] using egFiniteScore_shift_summable hγ 0
  have hp : Summable (fun k : ℕ => γ ((k:ℤ)+1)) := Summable.of_norm (by simpa only [Real.norm_eq_abs] using hp₀)
  have hn : Summable (fun k : ℕ => γ (-((k:ℤ)+1))) := by simpa only [hs] using hp
  have hΓ : (∑' k : ℤ, γ k) = γ 0 + 2*S := by
    rw [tsum_of_add_one_of_neg_add_one (f := γ) hp hn]
    simp only [hs]
    change S+γ 0+S = _
    ring
  have hψ (k : ℤ) : ψ k = γ k - ∑ j : Fin q, a j*γ (k-((j.val:ℤ)+1)) :=
    ((engleGranger_bilateral_finite_filter_sum a (fun j => γ (k-j))).2.1).trans (by rw [sub_zero])
  have hRow (j : Fin q) : Summable (fun k : ℕ => a j*γ ((k:ℤ)+1-((j.val:ℤ)+1))) := by
    have h : Summable (fun k : ℕ => γ ((k:ℤ)+1-((j.val:ℤ)+1))) := by
      apply Summable.of_norm
      simpa only [Real.norm_eq_abs] using egFiniteScore_shift_summable hγ ((j.val:ℤ)+1)
    exact h.mul_left (a j)
  have hSigma : (∑' k : ℕ, ψ ((k:ℤ)+1)) = F*S-∑ j : Fin q, a j*C j := by
    simp_rw [hψ]
    rw [Summable.tsum_sub hp (egFiniteScore_summable_finset Finset.univ _ fun j _ => hRow j),
      Summable.tsum_finsetSum (fun j _ => hRow j)]
    have he (j : Fin q) : (∑' k : ℕ, a j*γ ((k:ℤ)+1-((j.val:ℤ)+1))) = a j*(C j+S) := by
      rw [tsum_mul_left]
      simp_rw [show ∀ k : ℕ, (k:ℤ)+1-((j.val:ℤ)+1) = (k:ℤ)-j.val by intro; ring]
      rw [egFiniteScore_shift_sum hγ hs]
    simp_rw [he,mul_add,Finset.sum_add_distrib,← Finset.sum_mul]
    change S - ((∑ j, a j*C j)+(∑ j, a j)*S) = _
    unfold F
    ring
  have hExpr : (b-∑ j, a j*(b+C j)) - F*(D-(∑' k : ℤ, γ k))/2 =
      ∑' k : ℕ, ψ ((k:ℤ)+1) := by
    rw [hSigma,hΓ]
    simp_rw [mul_add,Finset.sum_add_distrib,← Finset.sum_mul]
    unfold b F
    ring
  change |(b-∑ j, a j*(b+C j)) - F*(D-(∑' k : ℤ, γ k))/2| ≤ _
  rw [hExpr,← Real.norm_eq_abs]
  apply norm_tsum_le_tsum_norm
  simp only [Real.norm_eq_abs,hψ]
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => (abs_sub _ _).trans
    (add_le_add (le_refl _) (Finset.abs_sum_le_sum_abs _ _))) ?_
  refine hp₀.add (egFiniteScore_summable_finset Finset.univ _ fun j _ => ?_)
  simp only [abs_mul]
  exact (egFiniteScore_shift_summable hγ ((j.val:ℤ)+1)).mul_left _

end Hansen_METRICS.Ch16
