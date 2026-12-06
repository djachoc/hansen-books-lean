import Hansen_METRICS.Ch16.VARStationaryDifferences
import Hansen_METRICS.Ch16.GrangerVECMTransfer
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Exact permanent coordinates of a finite VECM. -/

noncomputable section

open Matrix Finset MeasureTheory
open scoped Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. Cointegrating rows and the adjusted complementary rows constitute a
nonsingular long-regressor recoding under the non-I(2) condition. -/
theorem johansen_permanent_recoding_isUnit {m r : ℕ} (hr : r ≤ m)
    (B : Matrix (Fin m) (Fin r) ℝ) (Ap Bp : Matrix (Fin m) (Fin (m-r)) ℝ)
    (D : Matrix (Fin m) (Fin m) ℝ)
    (hB : B.rank = r) (hOrth : Bᵀ*Bp = 0)
    (hD : IsUnit (Apᵀ*D*Bp)) :
    let F : Matrix (Fin r ⊕ Fin (m-r)) (Fin m) ℝ := Matrix.fromRows Bᵀ (Apᵀ*D)
    let E : Fin (r+(m-r)) ≃ Fin m := finCongr (Nat.add_sub_of_le hr)
    let I : Fin r ⊕ Fin (m-r) ≃ Fin m := finSumFinEquiv.trans E
    IsUnit (F.submatrix I.symm id) := by
  intro F E I
  let H := Matrix.fromCols B Bp
  have hBlock : F * H = Matrix.fromBlocks (Bᵀ*B) 0 (Apᵀ*D*B) (Apᵀ*D*Bp) := by
    simp only [F,H,Matrix.fromRows_mul_fromCols,hOrth]
  have hFH : IsUnit (F*H) := by
    rw [hBlock]
    exact Matrix.isUnit_fromBlocks_zero₁₂.mpr ⟨
      (Matrix.isUnit_iff_isUnit_det _).mpr (granger_gram_inv B hB),hD⟩
  have heq : F.submatrix I.symm id * H.submatrix id I.symm = (F*H).submatrix I.symm I.symm := by
    exact Matrix.submatrix_mul_equiv F H I.symm (Equiv.refl (Fin m)) I.symm
  have hU := (Matrix.isUnit_submatrix_equiv I.symm I.symm).2 hFH
  rw [← heq] at hU
  exact isUnit_of_mul_isUnit_left hU

/-- ECON Theorem 16.22. The permanent linear combination of levels, after a finite lag
correction, has the complementary innovations and deterministic drift as its
exact increments. -/
theorem johansen_permanent_increment {Ω : Type*} {m r p : ℕ}
    (Y e : VectorSeries Ω m) (A B : Matrix (Fin m) (Fin r) ℝ)
    (L : Matrix (Fin (m-r)) (Fin m) ℝ) (G : Fin p → Matrix (Fin m) (Fin m) ℝ)
    (a b : EuclideanSpace ℝ (Fin m)) (hA : L*A = 0) (hb : L *ᵥ b.ofLp = 0)
    (ω : Ω)
    (hRec : ∀ t : ℤ, Y t ω - Y (t-1) ω =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (A*Bᵀ) (Y (t-1) ω) + (a+(t:ℝ) • b) + e t ω +
      ∑ j, Matrix.toEuclideanCLM (𝕜 := ℝ) (G j) (Y (t-j.val-1) ω - Y (t-j.val-2) ω)) :
    let P (t : ℤ) := L *ᵥ
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (1-∑ j, G j) (Y t ω) +
        vectorVARLevelCorrection Y G t ω).ofLp
    ∀ t : ℤ, P t - P (t-1) = L *ᵥ a.ofLp + L *ᵥ (e t ω).ofLp := by
  intro P t
  let d (s : ℤ) := Y s ω - Y (s-1) ω
  let C (j : Fin p) := Matrix.toEuclideanCLM (𝕜 := ℝ) (G j)
  have hsum (k : ℕ) :
      (∑ i ∈ range k, d (t-(i:ℤ))) - (∑ i ∈ range k, d (t-1-(i:ℤ))) =
        d t - d (t-(k:ℤ)) := by
    have hStep (i : ℕ) : d (t-1-(i:ℤ)) = d (t-((i+1:ℕ):ℤ)) := by congr 1; omega
    simp_rw [hStep]
    rw [← neg_sub,← sum_sub_distrib, sum_range_sub (fun i : ℕ => d (t-i)) k]
    simp
  have hCorr : vectorVARLevelCorrection Y G t ω - vectorVARLevelCorrection Y G (t-1) ω =
      ∑ j, C j (d t - d (t-j.val-1)) := by
    unfold vectorVARLevelCorrection
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    change C j (∑ i ∈ range (j.val+1), d (t-i)) -
      C j (∑ i ∈ range (j.val+1), d (t-1-i)) = _
    rw [← map_sub, hsum]
    congr 3
    omega
  have hd : d t - (∑ j, C j (d (t-j.val-1))) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (A*Bᵀ) (Y (t-1) ω) + (a+(t:ℝ) • b) + e t ω := by
    have hs (j : Fin p) : t-j.val-1-1 = t-j.val-2 := by omega
    rw [show d t = _ from hRec t]
    simpa only [C,d,hs] using add_sub_cancel_right
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (A*Bᵀ) (Y (t-1) ω) + (a+(t:ℝ) • b) + e t ω)
      (∑ j, Matrix.toEuclideanCLM (𝕜 := ℝ) (G j) (Y (t-j.val-1) ω - Y (t-j.val-2) ω))
  have hD : Matrix.toEuclideanCLM (𝕜 := ℝ) (1-∑ j, G j) = 1-∑ j, C j := by
    simp only [C,map_sub,map_one,map_sum]
  have he :
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (1-∑ j, G j) (Y t ω) +
        vectorVARLevelCorrection Y G t ω) -
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (1-∑ j, G j) (Y (t-1) ω) +
        vectorVARLevelCorrection Y G (t-1) ω) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (A*Bᵀ) (Y (t-1) ω) + (a+(t:ℝ) • b) + e t ω := by
    rw [add_sub_add_comm,← map_sub,hCorr,hD]
    change (1-∑ j, C j) (d t) + ∑ j, C j (d t - d (t-j.val-1)) = _
    simp only [_root_.sub_apply, one_apply_eq_self, _root_.sum_apply, map_sub, sum_sub_distrib]
    calc
      _ = d t - ∑ j, C j (d (t-j.val-1)) := by abel
      _ = _ := hd
  change L *ᵥ _ - L *ᵥ _ = _
  rw [← Matrix.mulVec_sub,← WithLp.ofLp_sub,he]
  simp only [WithLp.ofLp_add,WithLp.ofLp_smul,Matrix.mulVec_add,Matrix.mulVec_smul,
    Matrix.ofLp_toEuclideanCLM,Matrix.mulVec_mulVec,← Matrix.mul_assoc,hA,Matrix.zero_mul,
    Matrix.zero_mulVec,hb,smul_zero,add_zero,zero_add]

/-- ECON Theorem 16.22. The Beveridge-Nelson correction of a finite stable recurrence is a finite
lagged linear combination of its state. -/
theorem granger_finite_bn_state {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m q : ℕ} (K : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (V f : ℤ → TimeSeriesL2 P m)
    (hRec : ∀ t : ℤ, (∑ j ∈ range (q+1), woldApply (K j) (V (t-j))) = f t)
    (hD : IsUnit (∑ j ∈ range (q+1), K j)) :
    let D := ∑ j ∈ range (q+1), K j
    let J (t : ℤ) := ∑ j ∈ range (q+1), woldApply (K j) (∑ i ∈ range j, V (t-i))
    ∀ t : ℤ, V t = woldApply D⁻¹ (f t) + woldApply D⁻¹ (J t - J (t-1)) := by
  intro D J t
  have hSum (j : ℕ) :
      (∑ i ∈ range j, V (t-i)) - (∑ i ∈ range j, V (t-1-i)) = V t-V (t-j) := by
    have hShift (i : ℕ) : t-1-(i:ℤ) = t-((i+1:ℕ):ℤ) := by omega
    simp_rw [hShift]
    rw [← neg_sub,← sum_sub_distrib,sum_range_sub (fun i : ℕ => V (t-i)) j]
    simp
  have hJ : J t - J (t-1) =
      ∑ j ∈ range (q+1), (woldApply (K j) (V t) - woldApply (K j) (V (t-j))) := by
    change (∑ j ∈ range (q+1), woldApply (K j) (∑ i ∈ range j, V (t-i))) -
        (∑ j ∈ range (q+1), woldApply (K j) (∑ i ∈ range j, V (t-1-i))) = _
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← granger_wold_map_sub,hSum,granger_wold_map_sub]
  have hDV : woldApply D (V t) = f t + (J t - J (t-1)) := by
    change (grangerWoldCoefficientCLM (V t)) (∑ j ∈ range (q+1), K j) = _
    rw [map_sum,hJ,sum_sub_distrib]
    change (∑ j ∈ range (q+1), woldApply (K j) (V t)) = f t +
      ((∑ j ∈ range (q+1), woldApply (K j) (V t)) -
        (∑ j ∈ range (q+1), woldApply (K j) (V (t-j))))
    rw [hRec]
    abel_nf
  have hd := congrArg (woldApply D⁻¹) hDV
  rwa [← granger_wold_mul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hD),
    granger_wold_one, granger_wold_map_add] at hd

end Hansen_METRICS.Ch16
