import Hansen_METRICS.Ch16.EngleGrangerYuleWalker

noncomputable section

open Filter Function
open scoped Topology

namespace Hansen_METRICS.Ch16

private theorem egShiftedBilateralProduct {f g : ℤ → ℝ}
    (hf : Summable (fun j => |f j|)) (hg : Summable (fun j => |g j|)) (s : ℤ → ℤ) :
    Summable (fun p : ℤ × ℤ => |f p.1*g (p.2+s p.1)|) := by
  have hprod : Summable (fun p : ℤ × ℤ => |f p.1| * |g p.2|) := by
    apply (summable_prod_of_nonneg (fun p => mul_nonneg (abs_nonneg (f p.1)) (abs_nonneg (g p.2)))).2
    refine ⟨fun i => hg.mul_left |f i|,?_⟩
    simp_rw [tsum_mul_left]
    exact hf.mul_right _
  let F (p : ℤ × ℤ) := (p.1,p.2+s p.1)
  have hF : Injective F := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    have hi : i = k := congrArg Prod.fst h
    subst k
    have hj : j+s i = l+s i := congrArg Prod.snd h
    congr 1
    omega
  simpa only [Function.comp_def,F,abs_mul] using hprod.comp_injective hF

set_option maxHeartbeats 500000 in
/-- ECON Theorem 16.20. Absolute summability of a filtered covariance
sequence and its exact bilateral sum follow by absolute Fubini. -/
theorem engleGranger_bilateral_filter_covariance_sum {f g : ℤ → ℝ}
    (hf : Summable (fun j => |f j|)) (hg : Summable (fun j => |g j|)) (s : ℤ → ℤ) :
    let ψ (h : ℤ) := ∑' j : ℤ, f j * g (h+s j)
    Summable (fun h => |ψ h|) ∧ (∑' h, ψ h) = (∑' j, f j) * ∑' h, g h := by
  intro ψ
  have hAbs := egShiftedBilateralProduct hf hg s
  have hProd : Summable (fun p : ℤ × ℤ => f p.1*g (p.2+s p.1)) :=
    Summable.of_norm (by simpa only [Real.norm_eq_abs] using hAbs)
  have hg' : Summable g := Summable.of_norm (by simpa only [Real.norm_eq_abs] using hg)
  have hCol (j : ℤ) : (∑' h : ℤ, g (h+s j)) = ∑' h, g h := by
    simpa only [Equiv.coe_addRight] using (Equiv.addRight (s j)).tsum_eq g
  have hFlipped : Summable (fun p : ℤ × ℤ => |f p.2*g (p.1+s p.2)|) :=
    hAbs.comp_injective Prod.swap_injective
  refine ⟨?_,?_⟩
  · refine Summable.of_nonneg_of_le (fun h => abs_nonneg _) (fun h => ?_) hFlipped.prod
    have hRow := hFlipped.prod_factor h
    rw [← Real.norm_eq_abs]
    exact norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using hRow)
  · calc
      _ = ∑' j : ℤ, ∑' h : ℤ, f j*g (h+s j) := hProd.tsum_comm
      _ = _ := by simp_rw [tsum_mul_left,hCol,tsum_mul_right]

set_option maxHeartbeats 500000 in
/-- ECON Theorem 16.20. For an absolutely summable solution of the scalar
prediction equations, the innovation variance equals the original long-run
variance times the squared filter sum. All coefficients use bilateral
integer lags with nonnegative support and leading coefficient one. -/
theorem engleGranger_yuleWalker_innovation_longRun {f γ : ℤ → ℝ}
    (hf : Summable (fun j => |f j|)) (hγ : Summable (fun j => |γ j|))
    (hf0 : f 0 = 1) (hfNeg : ∀ j < 0, f j = 0) (hγSym : ∀ j, γ (-j) = γ j)
    (hPred : ∀ h > 0, (∑' j : ℤ, f j * γ (h-j)) = 0) :
    (∑' j : ℤ, f j * γ (-j)) = (∑' j, f j)^2 * ∑' j, γ j := by
  let ψ (h : ℤ) := ∑' j : ℤ, f j*γ (h-j)
  let R (h : ℤ) := ∑' j : ℤ, f j*ψ (h+j)
  have hψ := engleGranger_bilateral_filter_covariance_sum hf hγ (fun j => -j)
  simp only [← sub_eq_add_neg] at hψ
  have hR := engleGranger_bilateral_filter_covariance_sum hf hψ.1 id
  have hSum : (∑' h, R h) = (∑' j, f j)^2 * ∑' j, γ j := by
    rw [show (∑' h, R h) = (∑' j, f j)*∑' h, ψ h from hR.2]
    rw [show (∑' h, ψ h) = (∑' j, f j)*∑' h, γ h from hψ.2]
    ring
  have hPos (h : ℤ) (hh : 0 < h) : R h = 0 := by
    unfold R
    calc
      _ = ∑' _j : ℤ, (0:ℝ) := by
        apply tsum_congr
        intro j
        by_cases hj : j < 0
        · rw [hfNeg j hj,zero_mul]
        · rw [show ψ (h+j) = 0 from hPred _ (by omega),mul_zero]
      _ = 0 := tsum_zero
  have hAtZero : R 0 = ψ 0 := by
    unfold R
    rw [tsum_eq_single 0]
    · simp only [hf0,add_zero,one_mul]
    · intro j hj
      by_cases hj' : j < 0
      · rw [hfNeg j hj',zero_mul]
      · rw [show ψ (0+j) = 0 from hPred _ (by omega),mul_zero]
  have hSym (h : ℤ) : R (-h) = R h := by
    have habs : Summable (fun p : ℤ × ℤ => |f p.1 * f p.2 * γ ((-h+p.1)-p.2)|) := by
      have hf' : Summable (fun p : ℤ × ℤ => |f p.1| * |f p.2|) := by
        apply (summable_prod_of_nonneg (fun p => mul_nonneg (abs_nonneg (f p.1)) (abs_nonneg (f p.2)))).2
        refine ⟨fun i => hf.mul_left |f i|,?_⟩
        simp_rw [tsum_mul_left]
        exact hf.mul_right _
      let M := ∑' j : ℤ, |γ j|
      refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun p => ?_) (hf'.mul_right M)
      simp only [abs_mul]
      exact mul_le_mul_of_nonneg_left (hγ.le_tsum ((-h+p.1)-p.2) fun i _ => abs_nonneg _) (by positivity)
    have hs : Summable (fun p : ℤ × ℤ => f p.1 * f p.2 * γ ((-h+p.1)-p.2)) :=
      Summable.of_norm (by simpa only [Real.norm_eq_abs] using habs)
    calc
      _ = ∑' j : ℤ, ∑' k : ℤ, f j * f k * γ ((-h+j)-k) := by
        simp only [R,ψ,← tsum_mul_left,mul_assoc]
      _ = ∑' k : ℤ, ∑' j : ℤ, f j * f k * γ ((-h+j)-k) := hs.tsum_comm.symm
      _ = R h := by
        dsimp [R,ψ]
        simp only [← tsum_mul_left]
        apply tsum_congr
        intro k
        apply tsum_congr
        intro j
        rw [← hγSym ((-h+j)-k),show -((-h+j)-k) = (h+k)-j by ring]
        ring
  rw [tsum_eq_single 0] at hSum
  · rw [hAtZero] at hSum
    simpa only [ψ,zero_sub] using hSum
  · intro h hh
    by_cases hlt : h < 0
    · exact (hSym h).symm.trans (hPos (-h) (by omega))
    · exact hPos h (by omega)

end Hansen_METRICS.Ch16

noncomputable section

open Filter Function
open scoped Topology

namespace Hansen_METRICS.Ch16

private theorem egFilterPositiveLagSummable {g : ℤ → ℝ} (hg : Summable (fun j => |g j|)) (s : ℤ) :
    Summable (fun k : ℕ => |g ((k:ℤ)+1+s)|) := by
  refine hg.comp_injective (i := fun k : ℕ => (k:ℤ)+1+s) ?_
  intro i j h
  change (i:ℤ)+1+s = (j:ℤ)+1+s at h
  omega

private theorem egFilterSignedPositiveLagSummable {g : ℤ → ℝ} (hg : Summable (fun j => |g j|)) :
    Summable (fun k : ℕ => g ((k:ℤ)+1)) := by
  refine Summable.of_norm ?_
  simpa only [Real.norm_eq_abs,add_zero] using egFilterPositiveLagSummable hg 0

set_option maxHeartbeats 650000 in
/-- ECON Theorem 16.20. The unexplained positive-lag covariance of a
finite predictor controls the discrepancy between its innovation variance
and the squared filter gain times the original long-run variance. -/
theorem engleGranger_finite_filter_longRun_error {f γ : ℤ → ℝ} {q : ℕ}
    (hf : Summable (fun j => |f j|)) (hγ : Summable (fun j => |γ j|))
    (hf0 : f 0 = 1) (hfNeg : ∀ j < 0, f j = 0) (hfTail : ∀ j : ℤ, q < j → f j = 0)
    (hγSym : ∀ j, γ (-j) = γ j)
    (hPred : ∀ h : ℤ, 0 < h → h ≤ q → (∑' j : ℤ, f j * γ (h-j)) = 0) :
    let ψ (h : ℤ) := ∑' j : ℤ, f j * γ (h-j)
    |ψ 0 - (∑' j, f j)^2*(∑' j, γ j)| ≤
      2*(∑' j, |f j|)*∑' k : ℕ, |ψ ((k:ℤ)+1)| := by
  intro ψ
  let R (h : ℤ) := ∑' j : ℤ, f j*ψ (h+j)
  have hψ := engleGranger_bilateral_filter_covariance_sum hf hγ (fun j => -j)
  simp only [← sub_eq_add_neg] at hψ
  have hR := engleGranger_bilateral_filter_covariance_sum hf hψ.1 id
  have hRabs : Summable (fun h : ℤ => |R h|) := hR.1
  have hSum : (∑' h, R h) = (∑' j, f j)^2 * ∑' j, γ j := by
    rw [show (∑' h, R h) = (∑' j, f j)*∑' h, ψ h from hR.2]
    rw [show (∑' h, ψ h) = (∑' j, f j)*∑' h, γ h from hψ.2]
    ring
  have hAtZero : R 0 = ψ 0 := by
    unfold R
    rw [tsum_eq_single 0]
    · simp only [hf0,add_zero,one_mul]
    · intro j hj
      by_cases hn : j < 0
      · rw [hfNeg j hn,zero_mul]
      by_cases hq : q < j
      · rw [hfTail j hq,zero_mul]
      · rw [show ψ (0+j) = 0 from hPred _ (by omega) (by omega),mul_zero]
  have hSym (h : ℤ) : R (-h) = R h := by
    have habs : Summable (fun p : ℤ × ℤ => |f p.1 * f p.2 * γ ((-h+p.1)-p.2)|) := by
      have hf' : Summable (fun p : ℤ × ℤ => |f p.1| * |f p.2|) := by
        apply (summable_prod_of_nonneg (fun p => mul_nonneg (abs_nonneg (f p.1)) (abs_nonneg (f p.2)))).2
        refine ⟨fun i => hf.mul_left |f i|,?_⟩
        simp_rw [tsum_mul_left]
        exact hf.mul_right _
      let M := ∑' j : ℤ, |γ j|
      refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun p => ?_) (hf'.mul_right M)
      simp only [abs_mul]
      exact mul_le_mul_of_nonneg_left (hγ.le_tsum ((-h+p.1)-p.2) fun i _ => abs_nonneg _) (by positivity)
    have hs : Summable (fun p : ℤ × ℤ => f p.1 * f p.2 * γ ((-h+p.1)-p.2)) :=
      Summable.of_norm (by simpa only [Real.norm_eq_abs] using habs)
    calc
      _ = ∑' j : ℤ, ∑' k : ℤ, f j * f k * γ ((-h+j)-k) := by
        simp only [R,ψ,← tsum_mul_left,mul_assoc]
      _ = ∑' k : ℤ, ∑' j : ℤ, f j * f k * γ ((-h+j)-k) := hs.tsum_comm.symm
      _ = R h := by
        dsimp [R,ψ]
        simp only [← tsum_mul_left]
        apply tsum_congr
        intro k
        apply tsum_congr
        intro j
        rw [← hγSym ((-h+j)-k),show -((-h+j)-k) = (h+k)-j by ring]
        ring
  let T := ∑' k : ℕ, |ψ ((k:ℤ)+1)|
  have ht : Summable (fun k : ℕ => |ψ ((k:ℤ)+1)|) := by
    simpa only [add_zero] using egFilterPositiveLagSummable hψ.1 0
  have hShift (j : ℤ) (hj : 0 ≤ j) : (∑' k : ℕ, |ψ ((k:ℤ)+1+j)|) ≤ T := by
    have h := ht.sum_add_tsum_nat_add j.toNat
    have he : (∑' k : ℕ, |ψ ((k:ℤ)+1+j)|) = ∑' k : ℕ, |ψ (((k+j.toNat:ℕ):ℤ)+1)| := by
      apply tsum_congr
      intro k
      rw [Nat.cast_add,Int.toNat_of_nonneg hj]
      rw [add_right_comm]
    rw [he]
    change (∑' k : ℕ, |ψ (((k+j.toNat:ℕ):ℤ)+1)|) ≤ ∑' k : ℕ, |ψ ((k:ℤ)+1)|
    linarith [Finset.sum_nonneg (s := Finset.range j.toNat) (fun k _ => abs_nonneg (ψ ((k:ℤ)+1)))]
  let K (p : ℤ × ℕ) := |f p.1*ψ ((p.2:ℤ)+1+p.1)|
  have hK : Summable K := by
    let e (p : ℤ × ℕ) : ℤ × ℤ := (p.1,(p.2:ℤ)+1)
    have he : Injective e := by
      rintro ⟨j,k⟩ ⟨j',k'⟩ h
      have hj := congrArg Prod.fst h
      have hk := congrArg Prod.snd h
      change (k:ℤ)+1 = (k':ℤ)+1 at hk
      exact Prod.ext hj (by omega)
    exact (egShiftedBilateralProduct hf hψ.1 id).comp_injective he
  have hKswap : Summable (fun p : ℕ × ℤ => K (p.2,p.1)) := hK.comp_injective Prod.swap_injective
  have hPos (k : ℕ) : |R ((k:ℤ)+1)| ≤ ∑' j : ℤ, K (j,k) := by
    rw [← Real.norm_eq_abs]
    apply norm_tsum_le_tsum_norm
    simpa only [Real.norm_eq_abs,K] using hKswap.prod_factor k
  have hRow (j : ℤ) : (∑' k : ℕ, K (j,k)) ≤ |f j| * T := by
    simp only [K,abs_mul,tsum_mul_left]
    by_cases hj : 0 ≤ j
    · exact mul_le_mul_of_nonneg_left (hShift j hj) (abs_nonneg _)
    · rw [hfNeg j (lt_of_not_ge hj),abs_zero,zero_mul,zero_mul]
  have hRpos : Summable (fun k : ℕ => |R ((k:ℤ)+1)|) := by
    simpa only [add_zero] using egFilterPositiveLagSummable hRabs 0
  have hInt : (∑' k : ℕ, |R ((k:ℤ)+1)|) ≤ (∑' j, |f j|)*T := by
    calc
      _ ≤ ∑' k : ℕ, ∑' j : ℤ, K (j,k) := hRpos.tsum_le_tsum hPos hKswap.prod
      _ = ∑' j : ℤ, ∑' k : ℕ, K (j,k) := hK.tsum_comm
      _ ≤ ∑' j : ℤ, |f j| * T := hK.prod.tsum_le_tsum hRow (hf.mul_right T)
      _ = _ := tsum_mul_right
  have hp := egFilterSignedPositiveLagSummable hRabs
  have hn : Summable (fun k : ℕ => R (-((k:ℤ)+1))) := by simpa only [hSym] using hp
  rw [tsum_of_add_one_of_neg_add_one (f := R) hp hn,hAtZero] at hSum
  simp only [hSym] at hSum
  rw [← hSum,show ψ 0-((∑' k : ℕ, R ((k:ℤ)+1))+ψ 0+∑' k : ℕ, R ((k:ℤ)+1)) =
    (-2)*(∑' k : ℕ, R ((k:ℤ)+1)) by ring]
  rw [abs_mul,show |(-2:ℝ)| = 2 by norm_num]
  have hA : |∑' k : ℕ, R ((k:ℤ)+1)| ≤ ∑' k : ℕ, |R ((k:ℤ)+1)| := by
    simpa only [Real.norm_eq_abs] using
      (norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using hRpos) :
        ‖∑' k : ℕ, R ((k:ℤ)+1)‖ ≤ ∑' k : ℕ, ‖R ((k:ℤ)+1)‖)
  exact (mul_le_mul_of_nonneg_left (hA.trans hInt) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end Hansen_METRICS.Ch16

noncomputable section

open Filter Function
open scoped Topology

namespace Hansen_METRICS.Ch16

private theorem egFilterPositiveTail_le {g : ℤ → ℝ} (hg : Summable (fun j => |g j|))
    {a b : ℤ} (hab : a ≤ b) :
    (∑' k : ℕ, |g ((k:ℤ)+1+b)|) ≤ ∑' k : ℕ, |g ((k:ℤ)+1+a)| := by
  let d := (b-a).toNat
  have hd : (d:ℤ) = b-a := Int.toNat_of_nonneg (sub_nonneg.mpr hab)
  have ha := egFilterPositiveLagSummable hg a
  have h := ha.sum_add_tsum_nat_add d
  have he : (∑' k : ℕ, |g ((k:ℤ)+1+b)|) = ∑' k : ℕ, |g (((k+d:ℕ):ℤ)+1+a)| := by
    apply tsum_congr
    intro k
    rw [Nat.cast_add,hd]
    congr 2
    ring
  rw [he]
  linarith [Finset.sum_nonneg (s := Finset.range d) (fun k _ => abs_nonneg (g ((k:ℤ)+1+a)))]

set_option maxHeartbeats 650000 in
/-- ECON Theorem 16.20. The remaining predictive covariances after a
finite Yule-Walker fit are bounded by a covariance tail and a coefficient
tail, for any split of the available lag order. -/
theorem engleGranger_finite_filter_covariance_tail_bound {f γ : ℤ → ℝ} {q K : ℕ} (_hK : K ≤ q)
    (hf : Summable (fun j => |f j|)) (hγ : Summable (fun j => |γ j|))
    (hfNeg : ∀ j < 0, f j = 0) (hfTail : ∀ j : ℤ, q < j → f j = 0)
    (hPred : ∀ h : ℤ, 0 < h → h ≤ q → (∑' j : ℤ, f j*γ (h-j)) = 0) :
    let ψ (h : ℤ) := ∑' j : ℤ, f j*γ (h-j)
    (∑' k : ℕ, |ψ ((k:ℤ)+1)|) ≤
      (∑' j : ℤ, |f j|)*(∑' k : ℕ, |γ ((k:ℤ)+1+((q:ℤ)-K))|) +
      (∑' j : ℤ, if (K:ℤ) < j then |f j| else 0)*(∑' k : ℕ, |γ ((k:ℤ)+1)|) := by
  intro ψ
  let T (s : ℤ) := ∑' k : ℕ, |γ ((k:ℤ)+1+s)|
  have hT (s : ℤ) : 0 ≤ T s := tsum_nonneg fun _ => abs_nonneg _
  have hψ := engleGranger_bilateral_filter_covariance_sum hf hγ (fun j => -j)
  simp only [← sub_eq_add_neg] at hψ
  have hψabs : Summable (fun h : ℤ => |ψ h|) := hψ.1
  have hp : Summable (fun k : ℕ => |ψ ((k:ℤ)+1)|) := by
    simpa only [add_zero] using egFilterPositiveLagSummable hψabs 0
  have hShift : (∑' k : ℕ, |ψ ((k:ℤ)+1)|) = ∑' k : ℕ, |ψ ((k:ℤ)+1+q)| := by
    rw [← hp.sum_add_tsum_nat_add q]
    have hZ : (∑ k ∈ Finset.range q, |ψ ((k:ℤ)+1)|) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      rw [show ψ ((k:ℤ)+1) = 0 from hPred _ (by omega) (by omega),abs_zero]
    rw [hZ,zero_add]
    apply tsum_congr
    intro k
    rw [Nat.cast_add,add_right_comm]
  let B (p : ℤ × ℕ) := |f p.1*γ ((p.2:ℤ)+1+q-p.1)|
  have hB : Summable B := by
    let e (p : ℤ × ℕ) : ℤ × ℤ := (p.1,(p.2:ℤ)+1+q)
    have he : Injective e := by
      rintro ⟨j,k⟩ ⟨j',k'⟩ h
      have hj := congrArg Prod.fst h
      have hk := congrArg Prod.snd h
      change (k:ℤ)+1+q = (k':ℤ)+1+q at hk
      exact Prod.ext hj (by omega)
    simpa only [Function.comp_def,B,e,← sub_eq_add_neg] using
      (egShiftedBilateralProduct hf hγ (fun j => -j)).comp_injective he
  have hBS : Summable (fun p : ℕ × ℤ => B (p.2,p.1)) := hB.comp_injective Prod.swap_injective
  have hEach (k : ℕ) : |ψ ((k:ℤ)+1+q)| ≤ ∑' j : ℤ, B (j,k) := by
    rw [← Real.norm_eq_abs]
    apply norm_tsum_le_tsum_norm
    simpa only [Real.norm_eq_abs,B] using hBS.prod_factor k
  let U (j : ℤ) := if (K:ℤ) < j then |f j| else 0
  have hU : Summable U := by
    apply Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) hf <;> unfold U <;> split <;> simp
  have hRow (j : ℤ) : (∑' k : ℕ, B (j,k)) ≤ |f j| * T ((q:ℤ)-K)+U j*T 0 := by
    by_cases hj0 : j < 0
    · simp only [B,hfNeg j hj0,zero_mul,abs_zero,tsum_zero,U,ite_self,add_zero,le_refl]
    by_cases hjq : q < j
    · simp only [B,hfTail j hjq,zero_mul,abs_zero,tsum_zero,U,ite_self,add_zero,le_refl]
    have hEq : (∑' k : ℕ, B (j,k)) = |f j| * T ((q:ℤ)-j) := by
      unfold T
      rw [← tsum_mul_left]
      apply tsum_congr
      intro k
      have he : (k:ℤ)+1+q-j = (k:ℤ)+1+((q:ℤ)-j) := by ring
      simp only [B,abs_mul,he]
    rw [hEq]
    by_cases hjK : (K:ℤ) < j
    · have he : T ((q:ℤ)-j) ≤ T 0 := egFilterPositiveTail_le hγ (by omega)
      have hm := mul_le_mul_of_nonneg_left he (abs_nonneg (f j))
      rw [show U j = |f j| from ite_eq_left hjK]
      exact hm.trans (le_add_of_nonneg_left (mul_nonneg (abs_nonneg _) (hT _)))
    · have he : T ((q:ℤ)-j) ≤ T ((q:ℤ)-K) := egFilterPositiveTail_le hγ (by omega)
      simpa only [U,ite_eq_right hjK,zero_mul,add_zero] using
        mul_le_mul_of_nonneg_left he (abs_nonneg (f j))
  rw [hShift]
  have hs := egFilterPositiveLagSummable hψabs q
  calc
    _ ≤ ∑' k : ℕ, ∑' j : ℤ, B (j,k) := hs.tsum_le_tsum hEach hBS.prod
    _ = ∑' j : ℤ, ∑' k : ℕ, B (j,k) := hB.tsum_comm
    _ ≤ ∑' j : ℤ, (|f j| * T ((q:ℤ)-K)+U j*T 0) :=
      hB.prod.tsum_le_tsum hRow ((hf.mul_right _).add (hU.mul_right _))
    _ = _ := by rw [Summable.tsum_add (hf.mul_right _) (hU.mul_right _),tsum_mul_right,tsum_mul_right]
                simp only [T,U,add_zero]

end Hansen_METRICS.Ch16
