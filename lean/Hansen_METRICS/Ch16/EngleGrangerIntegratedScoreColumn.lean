import Hansen_METRICS.Ch16.EngleGrangerLagScore
import Hansen_METRICS.Ch16.EngleGrangerLagColumnNorm
import Hansen_METRICS.Ch16.ADFDesignSplit

noncomputable section

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. A scalar residual level score over a contiguous
window is half the change in squared endpoints minus half the increment energy. -/
theorem engleGranger_level_score_endpoints (R : ℤ → ℝ) (s : ℤ) (n : ℕ) :
    let d (t : ℤ) := R (t+1) - R t
    2*(∑ t ∈ Finset.range n, R (s+t)*d (s+t)) =
      (R (s+n))^2-(R s)^2-∑ t ∈ Finset.range n, (d (s+t))^2 := by
  intro d
  have hTel : (∑ t ∈ Finset.range n, ((R (s+t+1))^2-(R (s+t))^2)) =
      (R (s+n))^2-(R s)^2 := by
    have h := Finset.sum_range_sub (fun t : ℕ => (R (s+t))^2) n
    simpa only [Nat.cast_zero,add_zero,Nat.cast_succ,add_assoc] using h
  rw [← hTel,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  unfold d
  ring_nf

end Hansen_METRICS.Ch16

open Matrix
open scoped Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. The integrated level-increment score at lag j. -/
def engleGrangerIntegratedScore (q N : ℕ) (s : ℝ) (R : ℤ → ℝ) (j : ℕ) : ℝ :=
  s * ∑ t ∈ Finset.range N, R ((q:ℤ)+t) *
    (R ((q:ℤ)+t-j+1)-R ((q:ℤ)+t-j))

/-- ECON Theorem 16.20. The covariance corrections for all integrated
scores are controlled by individual columns of the actual augmented lag
Gram. The window and coordinates are the same as those in the fitted test. -/
theorem engleGranger_integrated_score_column_bound {q N j : ℕ} (hj : j ≤ q) (s : ℝ)
    (R : ℤ → ℝ) (γ : ℕ → ℝ) :
    let A := adfLagMatrix (q+1) N R
    let G : Matrix (Fin (q+1)) (Fin (q+1)) ℝ := fun i j => γ ((i.val:ℤ)-j.val).natAbs
    let d (t : ℤ) := R (t+1)-R t
    let C (k : ℕ) := s * ∑ t ∈ Finset.range N, d ((q:ℤ)-j+t+k)*d ((q:ℤ)-j+t)
    ∑ k ∈ Finset.range (j+1), |C k-γ k| ≤ engleGrangerLagColumnNorm (s • (Aᵀ*A)-G) := by
  intro A G d C
  let J : Fin (q+1) := ⟨j,by omega⟩
  let e : Fin (j+1) ↪ Fin (q+1) :=
    ⟨fun k => ⟨j-k.val,by omega⟩,by
      intro a b he
      have hh := congrArg Fin.val he
      change j-a.val=j-b.val at hh
      exact Fin.ext (by omega)⟩
  let E := s • (Aᵀ*A)-G
  have he (k : Fin (j+1)) : C k.val-γ k.val = E (e k) J := by
    have hk : k.val ≤ j := by omega
    have hidx : ((j-k.val:ℕ):ℤ) = (j:ℤ)-k.val := Int.ofNat_sub hk
    have hCov : ((e k).val:ℤ)-J.val = -(k.val:ℤ) := by
      change ((j-k.val:ℕ):ℤ)-(j:ℤ) = _
      rw [hidx]
      ring_nf
    have hGram : E (e k) J = s*(∑ t : Fin N, d ((q:ℤ)-j+t.val+k.val)*d ((q:ℤ)-j+t.val))-γ k.val := by
      change s*(∑ t : Fin N, A t (e k)*A t J)-γ (((e k).val:ℤ)-J.val).natAbs = _
      rw [hCov,Int.natAbs_neg,Int.natAbs_natCast]
      congr 2
      apply Finset.sum_congr rfl
      intro t _
      have hA₁ : A t (e k) = d ((q:ℤ)-j+t.val+k.val) := by
        change R ((t.val:ℤ)+((q+1:ℕ):ℤ)+1-(((j-k.val)+1:ℕ):ℤ))-
          R ((t.val:ℤ)+((q+1:ℕ):ℤ)+1-(((j-k.val)+1:ℕ):ℤ)-1) = _
        simp only [Nat.cast_add,Nat.cast_one,hidx,d]
        congr 2 <;> omega
      have hA₂ : A t J = d ((q:ℤ)-j+t.val) := by
        change R ((t.val:ℤ)+((q+1:ℕ):ℤ)+1-((j+1:ℕ):ℤ))-
          R ((t.val:ℤ)+((q+1:ℕ):ℤ)+1-((j+1:ℕ):ℤ)-1) = _
        simp only [Nat.cast_add,Nat.cast_one,d]
        congr 2 <;> omega
      rw [hA₁,hA₂]
    rw [hGram,Fin.sum_univ_eq_sum_range (fun t : ℕ => d ((q:ℤ)-j+t+k.val)*d ((q:ℤ)-j+t))]
  calc
    _ = ∑ k : Fin (j+1), |C k.val-γ k.val| := (Fin.sum_univ_eq_sum_range _ _).symm
    _ = ∑ k : Fin (j+1), |E (e k) J| := Finset.sum_congr rfl fun k _ => congrArg abs (he k)
    _ = ∑ k ∈ Finset.univ.map e, |E k J| := (Finset.sum_map Finset.univ e (fun k => |E k J|)).symm
    _ ≤ ∑ k : Fin (q+1), |E k J| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => abs_nonneg _)
    _ ≤ _ := engleGranger_lag_column_le E J

/-- ECON Theorem 16.20. At every lag, the fitted integrated score equals
half the normalized squared endpoint change plus its population covariance
correction, up to the fitted augmented Gram error. -/
theorem engleGranger_integrated_score_endpoints_bound {q N j : ℕ} (hj : j ≤ q)
    (s : ℝ) (R : ℤ → ℝ) (γ : ℕ → ℝ) :
    let A := adfLagMatrix (q+1) N R
    let G : Matrix (Fin (q+1)) (Fin (q+1)) ℝ := fun i j => γ ((i.val:ℤ)-j.val).natAbs
    |engleGrangerIntegratedScore q N s R j -
      ((s*(R ((q:ℤ)-j+N)^2-R ((q:ℤ)-j)^2)-γ 0)/2 + ∑ k ∈ Finset.range j, γ k)| ≤
      engleGrangerLagColumnNorm (s • (Aᵀ*A)-G) := by
  intro A G
  let d (t : ℤ) := R (t+1)-R t
  let C (k : ℕ) := s * ∑ t ∈ Finset.range N, d ((q:ℤ)-j+t+k)*d ((q:ℤ)-j+t)
  have hread : engleGrangerIntegratedScore q N s R j =
      (s*(R ((q:ℤ)-j+N)^2-R ((q:ℤ)-j)^2)-C 0)/2 + ∑ k ∈ Finset.range j, C k := by
    unfold engleGrangerIntegratedScore
    change s*(∑ t ∈ Finset.range N, R ((q:ℤ)+t)*d ((q:ℤ)+t-j)) = _
    rw [engleGranger_shifted_level_score]
    have hidx (t : ℕ) : (q:ℤ)+t-j = (q:ℤ)-j+t := by ring
    simp_rw [hidx]
    have hEnd := engleGranger_level_score_endpoints R ((q:ℤ)-j) N
    change 2*(∑ t ∈ Finset.range N, R ((q:ℤ)-j+t)*d ((q:ℤ)-j+t)) = _ at hEnd
    dsimp only [C,Nat.cast_zero,add_zero]
    rw [← Finset.mul_sum,mul_add]
    change s*(∑ t ∈ Finset.range N, R ((q:ℤ)-j+t)*d ((q:ℤ)-j+t))+s*(∑ k ∈ Finset.range j, ∑ t ∈ Finset.range N, d ((q:ℤ)-j+t+k)*d ((q:ℤ)-j+t)) = _
    have hSum : (∑ t ∈ Finset.range N, R ((q:ℤ)-j+t)*d ((q:ℤ)-j+t)) =
        (R ((q:ℤ)-j+N)^2-R ((q:ℤ)-j)^2-∑ t ∈ Finset.range N, d ((q:ℤ)-j+t)^2)/2 := by
      linarith only [hEnd]
    rw [hSum]
    have hSq : (∑ t ∈ Finset.range N, d ((q:ℤ)-j+t)^2) =
        ∑ t ∈ Finset.range N, d ((q:ℤ)-j+t)*d ((q:ℤ)-j+t) := by simp only [pow_two]
    simp_rw [hSq]
    ring_nf
  rw [hread]
  let e (k : ℕ) := C k-γ k
  have hDiff :
      (s*(R ((q:ℤ)-j+N)^2-R ((q:ℤ)-j)^2)-C 0)/2 + (∑ k ∈ Finset.range j, C k) -
        ((s*(R ((q:ℤ)-j+N)^2-R ((q:ℤ)-j)^2)-γ 0)/2+(∑ k ∈ Finset.range j, γ k)) =
      -(e 0)/2+∑ k ∈ Finset.range j, e k := by
    simp only [e,Finset.sum_sub_distrib]
    ring_nf
  rw [hDiff]
  have hCol := engleGranger_integrated_score_column_bound (N := N) hj s R γ
  change (∑ k ∈ Finset.range (j+1), |e k|) ≤ _ at hCol
  by_cases hj₀ : j=0
  · subst j
    simp only [Finset.range_zero,Finset.sum_empty,add_zero,abs_div,abs_neg,
      abs_of_pos (by norm_num : (0:ℝ)<2)] at *
    simp only [Nat.zero_add,Finset.sum_range_one] at hCol
    exact (by linarith [abs_nonneg (e 0)] : |e 0|/2 ≤ |e 0|).trans hCol
  · have hmem : 0 ∈ Finset.range j := Finset.mem_range.mpr (Nat.pos_of_ne_zero hj₀)
    rw [← Finset.sum_erase_add _ _ hmem]
    have he₂ : |e 0-(e 0)/2| ≤ |e 0| := by
      rw [show e 0-e 0/2 = e 0/2 by ring,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith [abs_nonneg (e 0)]
    rw [show -(e 0)/2+((∑ k ∈ (Finset.range j).erase 0, e k)+e 0) =
      (e 0-e 0/2)+(∑ k ∈ (Finset.range j).erase 0, e k) by ring]
    calc
      _ ≤ |e 0|+∑ k ∈ (Finset.range j).erase 0, |e k| := (abs_add_le _ _).trans
        (add_le_add he₂ (Finset.abs_sum_le_sum_abs _ _))
      _ = ∑ k ∈ Finset.range j, |e k| := by rw [add_comm,Finset.sum_erase_add _ _ hmem]
      _ ≤ ∑ k ∈ Finset.range (j+1), |e k| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun k _ _ => abs_nonneg _)
      _ ≤ _ := hCol

end Hansen_METRICS.Ch16
