import Hansen_METRICS.Ch16.EngleGrangerFinitePredictor
import Mathlib.Topology.Algebra.InfiniteSum.Real

noncomputable section

open Function Filter
open scoped Topology Matrix

namespace Hansen_METRICS.Ch16

open Matrix

/-- The bilateral filter associated with a finite predictor.
It has unit leading coefficient and negative predictor coefficients. -/
def engleGrangerBilateralFiniteFilter {q : ℕ} (a : Fin q → ℝ) : ℤ → ℝ
  | Int.ofNat 0 => 1
  | Int.ofNat (j+1) => if h : j < q then -(a ⟨j,h⟩) else 0
  | Int.negSucc _ => 0

theorem engleGranger_bilateral_finite_filter_zero {q : ℕ} (a : Fin q → ℝ) :
    engleGrangerBilateralFiniteFilter a 0 = 1 := rfl

theorem engleGranger_bilateral_finite_filter_succ {q : ℕ} (a : Fin q → ℝ) (j : ℕ) :
    engleGrangerBilateralFiniteFilter a ((j:ℤ)+1) = if h : j < q then -(a ⟨j,h⟩) else 0 := by
  rw [show (j:ℤ)+1 = ((j+1:ℕ):ℤ) by push_cast; ring]
  rfl

theorem engleGranger_bilateral_finite_filter_neg {q : ℕ} (a : Fin q → ℝ) {j : ℤ} (hj : j < 0) :
    engleGrangerBilateralFiniteFilter a j = 0 := by
  cases j
  · exact False.elim ((not_lt_of_ge (Int.natCast_nonneg _)) hj)
  · rfl

theorem engleGranger_bilateral_finite_filter_tail {q : ℕ} (a : Fin q → ℝ) {j : ℤ} (hj : q < j) :
    engleGrangerBilateralFiniteFilter a j = 0 := by
  let k := j.toNat-1
  have hk : j = (k:ℤ)+1 := by dsimp [k]; omega
  rw [hk,engleGranger_bilateral_finite_filter_succ,dite_eq_right (by omega)]

/-- ECON Theorem 16.20. A bilateral finite filter acts by its current
coefficient and its finite ordinary-lag sum. -/
theorem engleGranger_bilateral_finite_filter_sum {q : ℕ} (a : Fin q → ℝ) (g : ℤ → ℝ) :
    Summable (fun j : ℤ => |engleGrangerBilateralFiniteFilter a j*g j|) ∧
    ((∑' j : ℤ, engleGrangerBilateralFiniteFilter a j*g j) =
      g 0-∑ j : Fin q, a j*g ((j.val:ℤ)+1)) ∧
    ((∑' j : ℤ, |engleGrangerBilateralFiniteFilter a j*g j|) =
      |g 0|+∑ j : Fin q, |a j*g ((j.val:ℤ)+1)|) := by
  let f (j : ℤ) := engleGrangerBilateralFiniteFilter a j*g j
  let v (k : ℕ) := f ((k:ℤ)+1)
  have hv₀ (k : ℕ) (hk : k < q) : v k = -(a ⟨k,hk⟩*g ((k:ℤ)+1)) := by
    simp only [v,f,engleGranger_bilateral_finite_filter_succ,dite_eq_left hk,neg_mul]
  have hv₁ (k : ℕ) (hk : ¬k < q) : v k = 0 := by
    simp only [v,f,engleGranger_bilateral_finite_filter_succ,dite_eq_right hk,zero_mul]
  have hp : Summable v := summable_of_ne_finset_zero (s := Finset.range q) fun k hk =>
    hv₁ k (fun h => hk (Finset.mem_range.mpr h))
  have hpa : Summable (fun k : ℕ => |v k|) := summable_of_ne_finset_zero (s := Finset.range q) fun k hk => by
    rw [hv₁ k (fun h => hk (Finset.mem_range.mpr h)),abs_zero]
  have hz (k : ℕ) : f (-((k:ℤ)+1)) = 0 := by
    simp only [f,engleGranger_bilateral_finite_filter_neg a (by omega : -((k:ℤ)+1)<0),zero_mul]
  have hn : Summable (fun k : ℕ => f (-((k:ℤ)+1))) := by simp only [hz,summable_zero]
  have hna : Summable (fun k : ℕ => |f (-((k:ℤ)+1))|) := by simp only [hz,abs_zero,summable_zero]
  have hf₀ : f 0 = g 0 := by simp only [f,engleGranger_bilateral_finite_filter_zero,one_mul]
  refine ⟨Summable.of_add_one_of_neg_add_one hpa hna,?_ ,?_⟩
  · change (∑' j : ℤ, f j) = _
    rw [tsum_of_add_one_of_neg_add_one (f := f) hp hn]
    simp only [hz,hf₀,tsum_zero,add_zero]
    change (∑' k : ℕ, v k)+g 0 = _
    rw [tsum_eq_sum (s := Finset.range q) (fun k hk => hv₁ k (fun h => hk (Finset.mem_range.mpr h))),
      ← Fin.sum_univ_eq_sum_range v]
    simp only [hv₀ _ (Fin.isLt _),Finset.sum_neg_distrib]
    ring
  · change (∑' j : ℤ, |f j|) = _
    rw [tsum_of_add_one_of_neg_add_one (f := fun j => |f j|) hpa hna]
    simp only [hz,hf₀,abs_zero,tsum_zero,add_zero]
    change (∑' k : ℕ, |v k|)+|g 0| = _
    rw [tsum_eq_sum (s := Finset.range q) (fun k hk => by rw [hv₁ k (fun h => hk (Finset.mem_range.mpr h)),abs_zero]),
      ← Fin.sum_univ_eq_sum_range (fun k : ℕ => |v k|)]
    simp only [hv₀ _ (Fin.isLt _),abs_neg]
    exact add_comm _ _

/-- ECON Theorem 16.20. The finite Yule-Walker predictor kills the
first q positive covariances of its residual against past observations. -/
theorem engleGranger_finite_predictor_cross_covariance_zero (γ : ℤ → ℝ)
    {q : ℕ} (hG : IsUnit (engleGrangerPopulationLagGram γ q).det)
    {h : ℤ} (hpos : 0 < h) (hle : h ≤ q) :
    (∑' j : ℤ, engleGrangerBilateralFiniteFilter (engleGrangerFinitePredictor γ q) j*γ (h-j)) = 0 := by
  let a := engleGrangerFinitePredictor γ q
  let k := h.toNat-1
  have hk : k < q := by dsimp [k]; omega
  have hkh : h = (k:ℤ)+1 := by dsimp [k]; omega
  let G := engleGrangerPopulationLagGram γ q
  have ha : G *ᵥ a = (fun i : Fin q => γ ((i.val:ℤ)+1)) := by
    dsimp only [a,engleGrangerFinitePredictor,G]
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hG,Matrix.one_mulVec]
  have hEq := congrFun ha (⟨k,hk⟩ : Fin q)
  rw [(engleGranger_bilateral_finite_filter_sum a (fun j => γ (h-j))).2.1]
  simp only [sub_zero]
  rw [hkh]
  have hArg (j : Fin q) : (k:ℤ)+1-((j.val:ℤ)+1) = (k:ℤ)-j.val := by ring
  simp_rw [hArg]
  change γ ((k:ℤ)+1) - (∑ j : Fin q, a j*γ ((k:ℤ)-j.val)) = 0
  apply sub_eq_zero.mpr
  simpa only [G,Matrix.mulVec,dotProduct,engleGrangerPopulationLagGram,mul_comm] using hEq.symm

end Hansen_METRICS.Ch16
