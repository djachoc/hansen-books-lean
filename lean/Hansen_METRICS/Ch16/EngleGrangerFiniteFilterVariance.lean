import Hansen_METRICS.Ch16.EngleGrangerFinitePredictor
import Mathlib.Topology.Order.IntermediateValue

noncomputable section

open Matrix Set
open scoped Matrix Topology

namespace Hansen_METRICS.Ch16

private theorem egFiniteFilterRootFactor {q : ℕ} (φ : Fin (q+1) → ℝ) {r : ℝ} (hr : r ≠ 0)
    (hRoot : (∑ i : Fin (q+1), φ i*r^i.val) = 0) :
    ∃ a : Fin (q+1) → ℝ, a (Fin.last q) = 0 ∧ φ 0 = a 0 ∧
      ∀ j : Fin q, φ j.succ = a j.succ-r⁻¹*a j.castSucc := by
  let Φ (i : ℕ) := if hi : i < q+1 then φ ⟨i,hi⟩ else 0
  let a (i : Fin (q+1)) := (r⁻¹)^i.val*∑ k ∈ Finset.range (i.val+1), Φ k*r^k
  refine ⟨a,?_,?_,?_⟩
  · change (r⁻¹)^q*(∑ k ∈ Finset.range (q+1), Φ k*r^k) = 0
    rw [← Fin.sum_univ_eq_sum_range (fun k => Φ k*r^k)]
    have h (k : Fin (q+1)) : Φ k.val = φ k := dite_eq_left k.isLt
    rw [show (∑ k : Fin (q+1), Φ k.val*r^k.val) = 0 by simpa only [h] using hRoot,mul_zero]
  · change φ 0 = (r⁻¹)^0*(∑ k ∈ Finset.range 1, Φ k*r^k)
    simp only [pow_zero,Finset.sum_range_one,mul_one,one_mul]
    dsimp only [Φ]
    rw [dite_eq_left (show 0 < q+1 by omega)]
    rfl
  · intro j
    have hj : j.val+1 < q+1 := by have := j.isLt; omega
    have he : Φ (j.val+1) = φ j.succ := dite_eq_left hj
    have hPow : (r⁻¹)^(j.val+1)*r^(j.val+1) = 1 := by
      rw [← mul_pow,inv_mul_cancel₀ hr,one_pow]
    change φ j.succ = (r⁻¹)^(j.val+1)*(∑ k ∈ Finset.range (j.val+1+1), Φ k*r^k)-
      r⁻¹*((r⁻¹)^j.val*∑ k ∈ Finset.range (j.val+1), Φ k*r^k)
    rw [Finset.sum_range_succ,he,mul_add,show (r⁻¹)^(j.val+1)*(φ j.succ*r^(j.val+1)) = φ j.succ by
      rw [mul_left_comm,hPow,mul_one],pow_succ']
    ring

/-- ECON Theorem 16.20. A finite residual filter with leading coefficient
one that is orthogonal to its fitted lags has positive value at one when
the underlying Toeplitz Gram is positive definite. -/
theorem engleGranger_finite_filter_sum_pos {q : ℕ} (γ : ℤ → ℝ)
    (hSym : ∀ k, γ (-k) = γ k) (φ : Fin (q+1) → ℝ) (hφ : φ 0 = 1)
    (hP : (engleGrangerPopulationLagGram γ (q+1)).PosDef)
    (hPred : ∀ j : Fin q, (engleGrangerPopulationLagGram γ (q+1) *ᵥ φ) j.succ = 0) :
    0 < ∑ j, φ j := by
  let G := engleGrangerPopulationLagGram γ (q+1)
  let C (a b : Fin (q+1) → ℝ) := a ⬝ᵥ (G *ᵥ b)
  have hφ0 : φ ≠ 0 := by intro h; simp [h] at hφ
  have hPos : 0 < C φ φ := by
    have h := hP.dotProduct_mulVec_pos (x := φ) (by simpa using hφ0)
    simpa only [C,G,star_trivial] using h
  let f (r : ℝ) := ∑ j : Fin (q+1), φ j*r^j.val
  have hf : Continuous f := continuous_finsetSum _ (fun j _ => continuous_const.mul (continuous_id.pow _))
  have hf0 : f 0 = 1 := by
    dsimp [f]
    rw [Fin.sum_univ_succ]
    simp [hφ,Fin.val_succ]
  have hf1 : f 1 = ∑ j, φ j := by simp [f]
  by_contra! h
  have h01 : (0:ℝ) ∈ Icc (f 1) (f 0) := by rw [hf0,hf1]; exact ⟨h,zero_le_one⟩
  obtain ⟨r,hr,hRoot⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ 1 by norm_num) hf.continuousOn h01
  have hr0 : 0 < r := by
    apply lt_of_le_of_ne hr.1
    intro e
    rw [← e,hf0] at hRoot
    norm_num at hRoot
  obtain ⟨a,haLast,haHead,ha⟩ := egFiniteFilterRootFactor φ hr0.ne' hRoot
  let b : Fin (q+1) → ℝ := Fin.cases 0 (fun j => a j.castSucc)
  have hFactor : φ = a-r⁻¹ • b := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [b] using haHead
    · simpa [b] using ha j
  have hShift : C a a = C b b := by
    unfold C G engleGrangerPopulationLagGram
    simp only [dotProduct,Matrix.mulVec]
    rw [Fin.sum_univ_castSucc (fun i => a i*∑ j, γ ((i.val:ℤ)-j.val)*a j),
      Fin.sum_univ_succ (fun i => b i*∑ j, γ ((i.val:ℤ)-j.val)*b j)]
    simp only [haLast,zero_mul,b,Fin.cases_zero,Fin.cases_succ,add_zero,zero_add,Fin.val_castSucc,Fin.val_succ]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    rw [Fin.sum_univ_castSucc (fun j => γ ((i.val:ℤ)-j.val)*a j),
      Fin.sum_univ_succ (fun j => γ ((((i.val+1:ℕ):ℤ))-j.val)*Fin.cases 0 (fun j => a j.castSucc) j)]
    simp only [haLast,mul_zero,add_zero,zero_add,Fin.cases_zero,Fin.cases_succ,Fin.val_castSucc,Fin.val_succ]
    apply Finset.sum_congr rfl
    intro j _
    congr 2
    push_cast
    ring
  have hSymC (x y : Fin (q+1) → ℝ) : C x y = C y x := by
    unfold C G engleGrangerPopulationLagGram
    simp only [dotProduct,Matrix.mulVec,Finset.mul_sum]
    nth_rw 1 [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [← hSym ((j.val:ℤ)-i.val),neg_sub]
    ring
  have hbOrth : C b φ = 0 := by
    dsimp only [C]
    rw [dotProduct,Fin.sum_univ_succ]
    simp [b,G,hPred]
  have hOrth : C φ b = 0 := (hSymC φ b).trans hbOrth
  have hLin₁ (x y z : Fin (q+1) → ℝ) (d : ℝ) : C (x-d • y) z = C x z-d*C y z := by
    unfold C
    rw [sub_dotProduct,smul_dotProduct]
    rfl
  have hLin₂ (x y z : Fin (q+1) → ℝ) (d : ℝ) : C x (y-d • z) = C x y-d*C x z := by
    rw [hSymC,hLin₁,hSymC y x,hSymC z x]
  have hCross : C a b = r⁻¹*C b b := by
    rw [hFactor,hLin₁] at hOrth
    exact sub_eq_zero.mp hOrth
  have hBB : 0 ≤ C b b := by
    have h := hP.posSemidef.dotProduct_mulVec_nonneg (x := b)
    simpa only [C,G,star_trivial] using h
  have hInv : 1 ≤ r⁻¹ := by simpa only [one_div] using (one_le_div hr0).2 hr.2
  have hInvSq : 1 ≤ (r⁻¹)^2 := by nlinarith only [hInv,sq_nonneg (r⁻¹-1)]
  have hEnergy : C φ φ = (1-r⁻¹^2)*C b b := by
    rw [hFactor,hLin₁,hLin₂,hLin₂,hShift,hCross,hSymC b a,hCross]
    ring
  rw [hEnergy] at hPos
  exact (not_le_of_gt hPos) (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hInvSq) hBB)

end Hansen_METRICS.Ch16


noncomputable section

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. The population finite-predictor residual filter
is orthogonal to all fitted lags, and its normalized residual energy is
the lag-zero score. -/
theorem engleGranger_finite_filter_normal_equations (γ : ℤ → ℝ)
    (hSym : ∀ k, γ (-k) = γ k) (q : ℕ) (hG : IsUnit (engleGrangerPopulationLagGram γ q).det) :
    let x := engleGrangerFinitePredictor γ q
    let φ : Fin (q+1) → ℝ := Fin.cases 1 (fun j => -x j)
    let G := engleGrangerPopulationLagGram γ (q+1)
    (∀ j : Fin q, (G *ᵥ φ) j.succ = 0) ∧
    φ ⬝ᵥ (G *ᵥ φ) = γ 0 - ∑ j : Fin q, γ ((j.val:ℤ)+1)*x j := by
  intro x φ G
  let A := engleGrangerPopulationLagGram γ q
  let y (j : Fin q) := γ ((j.val:ℤ)+1)
  have hA : A *ᵥ x = y := by
    change A *ᵥ (A⁻¹ *ᵥ y) = y
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hG,Matrix.one_mulVec]
  have hTail : ∀ j : Fin q, (G *ᵥ φ) j.succ = 0 := by
    intro j
    change (∑ i : Fin (q+1), γ ((j.succ.val:ℤ)-i.val)*φ i) = _
    rw [Fin.sum_univ_succ]
    simp only [φ,Fin.cases_zero,Fin.cases_succ,Fin.val_zero,Fin.val_succ,Nat.cast_zero,Nat.cast_add,
      Nat.cast_one,sub_zero,mul_one,mul_neg,Finset.sum_neg_distrib]
    have he (i : Fin q) : (j.val:ℤ)+1-((i.val:ℤ)+1) = (j.val:ℤ)-i.val := by ring
    simp only [he]
    exact sub_eq_zero.mpr (congrFun hA j).symm
  refine ⟨hTail,?_⟩
  have hHead : (G *ᵥ φ) 0 = γ 0 - ∑ j : Fin q, γ ((j.val:ℤ)+1)*x j := by
    change (∑ i : Fin (q+1), γ ((0:ℤ)-i.val)*φ i) = _
    rw [Fin.sum_univ_succ]
    simp only [φ,Fin.cases_zero,Fin.cases_succ,Fin.val_zero,Fin.val_succ,Nat.cast_zero,
      Nat.cast_add,Nat.cast_one,sub_zero,zero_sub,mul_one,mul_neg,Finset.sum_neg_distrib,hSym]
    rfl
  rw [dotProduct,Fin.sum_univ_succ]
  simp only [φ,Fin.cases_zero,one_mul,hHead,hTail,mul_zero,Finset.sum_const_zero,add_zero]

/-- ECON Theorem 16.20. The finite predictor's filter sum is positive and
its innovation variance inherits the population's uniform quadratic lower
bound. -/
theorem engleGranger_finite_predictor_sign_variance (γ : ℤ → ℝ)
    (hSym : ∀ k, γ (-k) = γ k) (q : ℕ) (hG : IsUnit (engleGrangerPopulationLagGram γ q).det)
    {d : ℝ} (hd : 0 < d) (hP : (engleGrangerPopulationLagGram γ (q+1)).PosDef)
    (hBound : ∀ v : Fin (q+1) → ℝ, d*(∑ j, (v j)^2) ≤
      v ⬝ᵥ (engleGrangerPopulationLagGram γ (q+1) *ᵥ v)) :
    let x := engleGrangerFinitePredictor γ q
    0 < 1-∑ j, x j ∧ d ≤ γ 0-∑ j : Fin q, γ ((j.val:ℤ)+1)*x j := by
  intro x
  let φ : Fin (q+1) → ℝ := Fin.cases 1 (fun j => -x j)
  have h := engleGranger_finite_filter_normal_equations γ hSym q hG
  have hs : 0 < ∑ j, φ j := engleGranger_finite_filter_sum_pos γ hSym φ rfl hP h.1
  rw [Fin.sum_univ_succ] at hs
  simp only [φ,Fin.cases_zero,Fin.cases_succ,Finset.sum_neg_distrib] at hs
  have hE := hBound φ
  rw [h.2] at hE
  have hOne : 1 ≤ ∑ j, (φ j)^2 := by
    rw [Fin.sum_univ_succ]
    simp only [φ,Fin.cases_zero,one_pow,le_add_iff_nonneg_right]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact ⟨by simpa only [sub_eq_add_neg] using hs,
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hOne hd.le : d ≤ d*(∑ j, (φ j)^2)).trans hE⟩

end Hansen_METRICS.Ch16
