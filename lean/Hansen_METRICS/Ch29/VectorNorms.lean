import StatLean.HighDimensionalStatistics.ForMathlib.VecNorms
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic

noncomputable section

open StatLean.HighDimensionalStatistics
open scoped ENNReal InnerProductSpace

namespace Hansen_METRICS.Ch29

/-- ECON Result (29.4 p-norm additivity). The sum of powers over concatenated
coordinates splits into the sums over the two blocks. -/
theorem result_29_4_p_norm_additivity {m n : ℕ} (p : ℝ)
    (a : Fin m → ℝ) (b : Fin n → ℝ) :
    (∑ i : Fin (m + n), |Fin.append a b i| ^ p) =
      (∑ i : Fin m, |a i| ^ p) + ∑ i : Fin n, |b i| ^ p := by
  rw [Fin.sum_univ_add]
  simp

/-- ECON Result (29.4 Holder inequality). Both the finite conjugate-exponent
bound and its ℓ¹-ℓ∞ endpoint hold for the coordinate scalar product. -/
theorem result_29_4_holder_inequality {n : ℕ} {p q : ℝ}
    (hpq : Real.HolderConjugate p q) (a b : EuclideanSpace ℝ (Fin n)) :
    |∑ i, a.ofLp i * b.ofLp i| ≤
      (∑ i, |a.ofLp i| ^ p) ^ (1 / p) * (∑ i, |b.ofLp i| ^ q) ^ (1 / q) ∧
    |∑ i, a.ofLp i * b.ofLp i| ≤ l1Norm a * linfNorm b := by
  refine ⟨?_, abs_sum_mul_le_l1Norm_mul_linfNorm a b⟩
  calc
    |∑ i, a.ofLp i * b.ofLp i| ≤ ∑ i, |a.ofLp i| * |b.ofLp i| := by
      simpa only [abs_mul] using Finset.abs_sum_le_sum_abs
        (fun i => a.ofLp i * b.ofLp i) Finset.univ
    _ ≤ _ := by
      simpa only [abs_abs] using Real.inner_le_Lp_mul_Lq Finset.univ
        (fun i => |a.ofLp i|) (fun i => |b.ofLp i|) hpq

/-- ECON Result (29.4 Minkowski inequality). The coordinate norm satisfies the
triangle inequality at every exponent from one through infinity. -/
theorem result_29_4_minkowski_inequality {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (a b : PiLp p (fun _ : Fin n => ℝ)) : ‖a + b‖ ≤ ‖a‖ + ‖b‖ :=
  norm_add_le a b

/-- ECON Result (29.4 p-norm monotonicity). The maximum coordinate norm is
bounded by the Euclidean norm, which is bounded by the sum of absolute coordinates. -/
theorem result_29_4_p_norm_monotonicity {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) :
    linfNorm a ≤ ‖a‖ ∧ ‖a‖ ≤ l1Norm a := by
  constructor
  · by_cases hn : Nonempty (Fin n)
    · have : Nonempty (Fin n) := hn
      unfold linfNorm
      exact ciSup_le fun i => by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le a i
    · have : IsEmpty (Fin n) := not_nonempty_iff.mp hn
      change sSup (Set.range (fun i : Fin n => |a.ofLp i|)) ≤ ‖a‖
      rw [Set.range_eq_empty_iff.mpr this, Real.sSup_empty]
      exact norm_nonneg _
  · have h (i : Fin n) : |a.ofLp i| ≤ l1Norm a :=
      Finset.single_le_sum (fun j _ => abs_nonneg (a.ofLp j)) (Finset.mem_univ i)
    have hsq : (∑ i, |a.ofLp i| ^ 2) ≤ (l1Norm a) ^ 2 := by
      calc
        _ ≤ ∑ i, |a.ofLp i| * l1Norm a := Finset.sum_le_sum fun i _ => by
          rw [pow_two]
          exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)
        _ = _ := by rw [← Finset.sum_mul, ← l1Norm, pow_two]
    rw [EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (l1Norm_nonneg a))

/-- ECON Result (29.4 1-norm bound via 2-norm and 0-norm). The sum of absolute
coordinates is bounded by the Euclidean norm times the square root of support size. -/
theorem result_29_4_1_norm_bound_via {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) :
    l1Norm a ≤ ‖a‖ * Real.sqrt ((Finset.univ.filter (fun i => a.ofLp i ≠ 0)).card : ℝ) := by
  classical
  let S := Finset.univ.filter (fun i => a.ofLp i ≠ 0)
  have hrestrict : restrict S a = a := by
    ext i
    rw [restrict_ofLp_apply]
    by_cases hi : a.ofLp i = 0 <;> simp [S, hi]
  have h := l1Norm_restrict_le_sqrt_card_mul_norm S a
  rw [mul_comm ‖a‖]
  simpa only [hrestrict] using h

end Hansen_METRICS.Ch29

