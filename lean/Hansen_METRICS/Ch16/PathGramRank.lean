import Hansen_METRICS.Ch16.SpuriousMoments
import Mathlib.LinearAlgebra.Matrix.PosDef

noncomputable section

open MeasureTheory Set Matrix
open scoped Matrix

namespace Hansen_METRICS.Ch16

/-- A continuous vector path has a positive definite integrated Gram
matrix if its coordinate functions have no nonzero linear dependence. -/
theorem unitPathCrossMoment_posDef_of_no_linear_combination {m : ℕ} {p : UnitPath m}
    (hp : ∀ i : Fin m, Continuous (fun t : UnitTime => p (t,i)))
    (hind : ∀ c : Fin m → ℝ, (∀ t : UnitTime, (∑ i, c i * p (t,i)) = 0) → c = 0) :
    (unitPathCrossMoment p p).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  constructor
  · change (unitPathCrossMoment p p)ᴴ = unitPathCrossMoment p p
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, unitPathCrossMoment,
      mul_comm (unitPathCoordinate p j _)]
  · intro c hc
    have hstar : star c = c := by ext i; simp
    rw [hstar]
    let f (i : Fin m) (t : ℝ) := unitPathCoordinate p i t
    let F (t : ℝ) := ∑ i, c i * f i t
    have hf (i : Fin m) : ContinuousOn (f i) (Icc (0 : ℝ) 1) :=
      interval_unitPathCoordinate_continuousOn hp i
    have htermC (i j : Fin m) :
        ContinuousOn (fun t => c i * (f i t * f j t) * c j) (Icc (0 : ℝ) 1) :=
      (continuousOn_const.mul ((hf i).mul (hf j))).mul continuousOn_const
    have hterm (i j : Fin m) :
        IntervalIntegrable (fun t => c i * (f i t * f j t) * c j) volume 0 1 :=
      (htermC i j).intervalIntegrable_of_Icc zero_le_one
    have hterms (i : Fin m) :
        IntervalIntegrable (fun t => ∑ j : Fin m, c i * (f i t * f j t) * c j) volume 0 1 :=
      (continuousOn_finsetSum _ fun j _ => htermC i j).intervalIntegrable_of_Icc zero_le_one
    have hQ : c ⬝ᵥ (unitPathCrossMoment p p *ᵥ c) = (∫ t in (0 : ℝ)..1, F t ^ 2) := by
      calc
        _ = ∑ i : Fin m, ∑ j : Fin m, c i * (∫ t in (0 : ℝ)..1, f i t * f j t) * c j := by
          simp only [dotProduct, Matrix.mulVec, unitPathCrossMoment, f, Finset.mul_sum, mul_assoc]
        _ = ∑ i : Fin m, ∑ j : Fin m, ∫ t in (0 : ℝ)..1, c i * (f i t * f j t) * c j := by
          simp_rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
        _ = ∫ t in (0 : ℝ)..1, ∑ i : Fin m, ∑ j : Fin m, c i * (f i t * f j t) * c j := by
          rw [intervalIntegral.integral_finsetSum (fun i _ => hterms i)]
          apply Finset.sum_congr rfl
          intro i _
          exact (intervalIntegral.integral_finsetSum fun j _ => hterm i j).symm
        _ = _ := by
          apply intervalIntegral.integral_congr
          intro t _
          simp only [F, pow_two, Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          ring
    rw [hQ]
    have hF : ContinuousOn F (Icc (0 : ℝ) 1) :=
      continuousOn_finsetSum _ (fun i _ => continuousOn_const.mul (hf i))
    obtain ⟨t, ht⟩ : ∃ t : UnitTime, (∑ i, c i * p (t,i)) ≠ 0 := by
      by_contra! H
      exact hc (hind c H)
    have ht' : F t ≠ 0 := by simpa only [F, f, unitPathCoordinate, dite_eq_left t.property] using ht
    have hpos := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      zero_lt_one (continuousOn_const (c := (0 : ℝ))) (hF.pow 2)
      (fun x _ => sq_nonneg (F x)) ⟨t, t.property, sq_pos_of_ne_zero ht'⟩
    simpa only [intervalIntegral.integral_zero, Pi.pow_apply] using hpos

end Hansen_METRICS.Ch16
