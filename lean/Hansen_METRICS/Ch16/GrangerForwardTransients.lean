
import Hansen_METRICS.Ch16.GrangerAnalyticInverse

/-! Forward transients for finite-lag stable vector recurrences. -/

noncomputable section

open Matrix MeasureTheory Finset
open scoped Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

set_option maxHeartbeats 1200000 in
/-- ECON Theorem 16.22. A homogeneous forward solution of a finite stable vector recurrence is
absolutely summable in L². The initial values can be arbitrary L² variables. -/
theorem granger_forward_homogeneous_summable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m q : ℕ} (A C : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (hA : ∀ j, q < j → A j = 0) (hC : Summable (fun j => ‖C j‖))
    (hCoeff : ∀ n, ∑ p ∈ antidiagonal n, C p.1 * A p.2 = if n = 0 then 1 else 0)
    (U : ℤ → TimeSeriesL2 P m)
    (hRec : ∀ t : ℤ, (q : ℤ) ≤ t →
      ∑ j ∈ range (q+1), woldApply (A j) (U (t-j)) = 0) :
    Summable (fun n : ℕ => ‖U (n : ℤ)‖) := by
  have hAabs : Summable (fun j => ‖A j‖) := by
    apply summable_of_ne_finset_zero (s := range (q+1))
    intro j hj
    have hj' : q < j := by simpa only [mem_range, not_lt, Nat.succ_le_iff] using hj
    rw [hA j hj', norm_zero]
  let Upos (t : ℤ) := if 0 ≤ t then U t else 0
  let F (t : ℤ) := ∑ j ∈ range (q+1), woldApply (A j) (Upos (t-j))
  have hFneg (t : ℤ) (ht : t < 0) : F t = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have hj : ¬0 ≤ t-(j:ℤ) := by omega
    rw [show Upos (t-j) = 0 from ite_eq_right hj]
    exact (grangerWoldCLM (P := P) (A j)).map_zero
  have hFpos (t : ℤ) (ht : (q:ℤ) ≤ t) : F t = 0 := by
    rw [← hRec t ht]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : 0 ≤ t-(j:ℤ) := by
      have hjq := mem_range.mp hj
      omega
    rw [show Upos (t-j) = U (t-j) from ite_eq_left hj']
  have hRep (n : ℕ) : U (n:ℤ) =
      ∑ j ∈ range (n+1), woldApply (C j) (F ((n:ℤ)-j)) := by
    let V (t : ℤ) := if 0 ≤ t ∧ t ≤ n then U t else 0
    let W (t : ℤ) := ∑ j ∈ range (q+1), woldApply (A j) (V (t-j))
    let b := ∑ t ∈ range (n+1), ‖U (t:ℤ)‖
    have hb : 0 ≤ b := sum_nonneg fun _ _ => norm_nonneg _
    have hV (t : ℤ) : ‖V t‖ ≤ b := by
      by_cases ht : 0 ≤ t ∧ t ≤ n
      · have ht' : t.toNat ∈ range (n+1) := mem_range.mpr (by omega)
        simpa only [V, ite_eq_left ht, Int.toNat_of_nonneg ht.1] using
          (single_le_sum (f := fun s : ℕ => ‖U (s:ℤ)‖) (fun _ _ => norm_nonneg _) ht')
      · simpa only [V, ite_eq_right ht, norm_zero] using hb
    have hW (t : ℤ) : HasSum (fun j => woldApply (A j) (V (t-j))) (W t) := by
      apply hasSum_sum_of_ne_finset_zero
      intro j hj
      have hj' : q < j := by simpa only [mem_range, not_lt, Nat.succ_le_iff] using hj
      rw [hA j hj', granger_wold_zero]
    have hs := granger_apply_convolution_inverse hC hAabs hCoeff V W hb hV hW (n:ℤ)
    have hWV (j : ℕ) : W ((n:ℤ)-j) = F ((n:ℤ)-j) := by
      apply Finset.sum_congr rfl
      intro k _
      have hk : (n:ℤ)-j-k ≤ n := by omega
      simp only [V,Upos,hk,and_true]
    have hs' : HasSum (fun j : ℕ => woldApply (C j) (F ((n:ℤ)-j))) (U (n:ℤ)) := by
      simpa only [hWV, V, Int.natCast_nonneg, le_refl, and_self, ite_true] using hs
    rw [← hs'.tsum_eq]
    apply tsum_eq_sum
    intro j hj
    have hj' : ((n:ℤ)-j) < 0 := by have hh := not_lt.mp (mem_range.not.mp hj); omega
    rw [hFneg _ hj']
    exact (grangerWoldCLM (P := P) (C j)).map_zero
  let v (n a : ℕ) := ‖C (n-a)‖ * ‖F (a:ℤ)‖
  let f (n a : ℕ) := if a ≤ n then v n a else 0
  have hFs (a : ℕ) : Summable (fun n => f n a) := by
    apply (summable_nat_add_iff a).mp
    simpa only [f, v, Nat.le_add_left, ite_true, Nat.add_sub_cancel] using
      (hC.mul_right ‖F (a:ℤ)‖)
  have hSum : Summable (fun n => ∑ a ∈ range q, f n a) :=
    summable_sum fun a _ => hFs a
  apply hSum.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro n
  calc
    ‖U (n:ℤ)‖ ≤ ∑ j ∈ range (n+1), ‖woldApply (C j) (F ((n:ℤ)-j))‖ := by
      rw [hRep]
      exact norm_sum_le _ _
    _ ≤ ∑ j ∈ range (n+1), ‖C j‖ * ‖F ((n:ℤ)-j)‖ :=
      sum_le_sum fun _ _ => granger_wold_norm _ _
    _ = ∑ a ∈ range (n+1), v n a := by
      rw [← sum_range_reflect (fun j => ‖C j‖ * ‖F ((n:ℤ)-j)‖) (n+1)]
      apply sum_congr rfl
      intro a ha
      have ha' := mem_range.mp ha
      have he : (n:ℤ) - ↑(n-a) = a := by omega
      simp only [Nat.add_sub_cancel, he, v]
    _ = ∑ a ∈ range q, f n a := by
      by_cases hq : q ≤ n+1
      · have he := sum_subset (range_subset_range.mpr hq)
          (f := v n) (fun a _ ha => by
            have ha' : (q:ℤ) ≤ a := by have hh := not_lt.mp (mem_range.not.mp ha); omega
            simp only [v,hFpos _ ha',norm_zero,mul_zero])
        rw [← he]
        apply sum_congr rfl
        intro a ha
        have ha' := mem_range.mp ha
        rw [show f n a = v n a from ite_eq_left (by omega)]
      · have he := sum_subset (range_subset_range.mpr (Nat.le_of_not_ge hq))
          (f := f n) (fun a _ ha => ite_eq_right (by
            have ha' := not_lt.mp (mem_range.not.mp ha)
            omega))
        rw [← he]
        apply sum_congr rfl
        intro a ha
        have ha' := mem_range.mp ha
        rw [show f n a = v n a from ite_eq_left (by omega)]


set_option maxHeartbeats 1200000 in
/-- ECON Theorem 16.22. A finite stable recurrence with stationary forcing equals its causal
stationary solution up to a forward absolutely summable L² remainder. -/
theorem granger_finite_causal_plus_transient_with_recurrence {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m q : ℕ}
    (A : ℕ → Matrix (Fin m) (Fin m) ℝ) (hA : ∀ j, q < j → A j = 0)
    (hInv : ∀ z : ℂ, ‖z‖ ≤ 1 → IsUnit ((∑' n : ℕ, z ^ n • (A n).map Complex.ofReal).det))
    (U e : ℤ → TimeSeriesL2 P m) (he : StrictStationaryL2 e)
    (hRec : ∀ t : ℤ, (∑ j ∈ range (q+1), woldApply (A j) (U (t-j))) = e t) :
    ∃ (C : ℕ → Matrix (Fin m) (Fin m) ℝ) (V : ℤ → TimeSeriesL2 P m),
      Summable (fun j => ‖C j‖) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → grangerEval C z = (grangerEval A z)⁻¹) ∧
      (∀ t : ℤ, HasSum (fun j : ℕ => woldApply (C j) (e (t-j))) (V t)) ∧
      StrictStationaryL2 V ∧
      (∀ t : ℤ, (∑ j ∈ range (q+1), woldApply (A j) (V (t-j))) = e t) ∧
      Summable (fun n : ℕ => ‖U (n:ℤ) - V (n:ℤ)‖) := by
  have hAabs : Summable (fun j => ‖A j‖) := by
    apply summable_of_ne_finset_zero (s := range (q+1))
    intro j hj
    have hj' : q < j := by simpa only [mem_range, not_lt, Nat.succ_le_iff] using hj
    rw [hA j hj', norm_zero]
  obtain ⟨C,hC',hCA,hAC,hVal⟩ := Hansen_METRICS.Ch14.exists_weighted_real_matrix_causal_inverse
    0 A (fun i j => by simpa only [pow_zero, one_mul] using granger_entry_abs_summable hAabs i j) hInv
  have hC : Summable (fun j => ‖C j‖) :=
    granger_abs_summable_of_entries
      (fun i j => by simpa only [pow_zero, one_mul] using hC' i j)
  let series (D : ℕ → Matrix (Fin m) (Fin m) ℝ) :
      Matrix (Fin m) (Fin m) (PowerSeries ℝ) :=
    Matrix.of fun i j => PowerSeries.mk (fun n => D n i j)
  have hCoeff (D E : ℕ → Matrix (Fin m) (Fin m) ℝ) (h : series D * series E = 1)
      (n : ℕ) : ∑ p ∈ antidiagonal n, D p.1 * E p.2 = if n = 0 then 1 else 0 := by
    ext i j
    have hh := congrArg (fun M : Matrix (Fin m) (Fin m) (PowerSeries ℝ) =>
      PowerSeries.coeff n (M i j)) h
    simp only [series, Matrix.mul_apply, map_sum, Matrix.of_apply, PowerSeries.coeff_mul,
      PowerSeries.coeff_mk] at hh
    have hRhs : PowerSeries.coeff n ((1 : Matrix (Fin m) (Fin m) (PowerSeries ℝ)) i j) =
        (if n = 0 then (1 : Matrix (Fin m) (Fin m) ℝ) else 0) i j := by
      by_cases hn : n = 0 <;> by_cases hij : i = j <;>
        simp [Matrix.one_apply, PowerSeries.coeff_one, hn, hij]
    rw [hRhs, Finset.sum_comm] at hh
    simpa only [Matrix.sum_apply, Matrix.mul_apply] using hh
  have hebound (t : ℤ) : ‖e t‖ ≤ ‖e 0‖ := by
    simp only [Lp.norm_def, (stationary_L2_identDistrib e he t).eLpNorm_eq, le_refl]
  let V (t : ℤ) : TimeSeriesL2 P m := ∑' j : ℕ, woldApply (C j) (e (t-j))
  have hV (t : ℤ) : HasSum (fun j : ℕ => woldApply (C j) (e (t-j))) (V t) := by
    refine ((hC.mul_right ‖e 0‖).of_norm_bounded fun j => ?_).hasSum
    exact (granger_wold_norm (C j) _).trans
      (mul_le_mul_of_nonneg_left (hebound _) (norm_nonneg _))
  have hVrec (t : ℤ) :
      (∑ j ∈ range (q+1), woldApply (A j) (V (t-j))) = e t := by
    have hs := granger_apply_convolution_inverse hAabs hC (hCoeff A C hAC) e V
      (norm_nonneg _) hebound hV t
    rw [← hs.tsum_eq]
    symm
    apply tsum_eq_sum
    intro j hj
    have hj' : q < j := by simpa only [mem_range, not_lt, Nat.succ_le_iff] using hj
    rw [hA j hj', granger_wold_zero]
  refine ⟨C,V,hC,hVal,hV,strictlyStationary_wold_filter C e V hC he hV,hVrec,?_⟩
  apply granger_forward_homogeneous_summable A C hA hC (hCoeff C A hCA) (fun t => U t - V t)
  intro t _
  simp only [granger_wold_map_sub, sum_sub_distrib, hRec, hVrec, sub_self]

/-- ECON Theorem 16.22. The stationary causal solution and transient, without unpacking the recurrence. -/
theorem granger_finite_causal_plus_transient {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m q : ℕ}
    (A : ℕ → Matrix (Fin m) (Fin m) ℝ) (hA : ∀ j, q < j → A j = 0)
    (hInv : ∀ z : ℂ, ‖z‖ ≤ 1 → IsUnit ((∑' n : ℕ, z ^ n • (A n).map Complex.ofReal).det))
    (U e : ℤ → TimeSeriesL2 P m) (he : StrictStationaryL2 e)
    (hRec : ∀ t : ℤ, (∑ j ∈ range (q+1), woldApply (A j) (U (t-j))) = e t) :
    ∃ (C : ℕ → Matrix (Fin m) (Fin m) ℝ) (V : ℤ → TimeSeriesL2 P m),
      Summable (fun j => ‖C j‖) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → grangerEval C z = (grangerEval A z)⁻¹) ∧
      (∀ t : ℤ, HasSum (fun j : ℕ => woldApply (C j) (e (t-j))) (V t)) ∧
      StrictStationaryL2 V ∧
      Summable (fun n : ℕ => ‖U (n:ℤ) - V (n:ℤ)‖) := by
  obtain ⟨C,V,hC,hVal,hV,hStat,_,hErr⟩ :=
    granger_finite_causal_plus_transient_with_recurrence A hA hInv U e he hRec
  exact ⟨C,V,hC,hVal,hV,hStat,hErr⟩

end Hansen_METRICS.Ch16
