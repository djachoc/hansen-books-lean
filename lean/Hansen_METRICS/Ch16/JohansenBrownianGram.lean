import Hansen_METRICS.Ch16.BrownianAffineRank
import Hansen_METRICS.Ch16.JohansenBrownianScore
import Hansen_METRICS.Ch16.PathGramRank

noncomputable section

open MeasureTheory
open scoped Matrix

namespace Hansen_METRICS.Ch16

private def pathMean {d : ℕ} (p : UnitPath d) (i : Fin d) : ℝ :=
  (unitPathIntegral (fun _ => 1) 0 1 p).ofLp i

private theorem demeaned_coord {d : ℕ} (p : UnitPath d) (t : UnitTime) (i : Fin d) :
    demeanedBrownianPath p (t,i) = p (t,i) - pathMean p i := by
  change p (t,i) - pathMean p i - (t : ℝ) * 0 = _
  ring

private theorem affine_residual_weights {d : ℕ} {p : UnitPath d}
    (hRank : ∀ c : Fin d → ℝ,
      (∃ a b : ℝ, ∀ t : UnitTime, (∑ i, c i * p (t,i)) = a + (t : ℝ) * b) → c = 0)
    (c μ : Fin d → ℝ) (a b : ℝ)
    (h : ∀ t : UnitTime, (∑ i, c i * (p (t,i) - μ i)) + a + (t : ℝ) * b = 0) :
    c = 0 ∧ a = 0 ∧ b = 0 := by
  have hzero : c = 0 := hRank c ⟨(∑ i, c i * μ i) - a, -b, fun t => by
    have ht := h t
    simp_rw [mul_sub, Finset.sum_sub_distrib] at ht
    linarith⟩
  have h0 := h ⟨0, by norm_num [UnitTime]⟩
  have h1 := h ⟨1, by norm_num [UnitTime]⟩
  simp only [hzero, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add] at h0 h1
  have ha : a = 0 := by simpa only [add_zero] using h0
  have hb : b = 0 := by
    change a + (1 : ℝ) * b = 0 at h1
    simpa only [ha, one_mul, zero_add] using h1
  exact ⟨hzero, ha, hb⟩

private theorem continuous_johansen_regressor {d : ℕ} {p : UnitPath d}
    (hp : ∀ i, Continuous (fun t : UnitTime => p (t,i)))
    (model : JohansenDeterministic) (drift : Bool) (i : Fin (d+model.longColumns)) :
    Continuous (fun t : UnitTime => johansenLimitRegressor model drift p (t,i)) := by
  have htrend : Continuous (fun t : UnitTime => (t : ℝ) - 1/2) :=
    continuous_subtype_val.sub continuous_const
  have hcenter (j : Fin d) : Continuous (fun t : UnitTime => demeanedBrownianPath p (t,j)) := by
    simp_rw [demeaned_coord]
    exact (hp j).sub continuous_const
  cases model <;> by_cases hi : i.val < d <;>
    simp only [johansenLimitRegressor_apply, hi, dite_true, dite_false]
  · exact hp _
  · exact continuous_const
  · exact hp _
  · exact continuous_const
  · by_cases hd : (drift && decide (i.val + 1 = d)) = true
    · simpa only [ite_eq_left hd] using htrend
    · simpa only [ite_eq_right hd] using hcenter ⟨i.val, hi⟩
  · exact continuous_const
  · exact hcenter _
  · exact htrend

private theorem johansen_regressor_linearly_independent {d : ℕ} {p : UnitPath d}
    (hRank : ∀ c : Fin d → ℝ,
      (∃ a b : ℝ, ∀ t : UnitTime, (∑ i, c i * p (t,i)) = a + (t : ℝ) * b) → c = 0)
    (model : JohansenDeterministic) (drift : Bool)
    (v : Fin (d+model.longColumns) → ℝ)
    (h : ∀ t : UnitTime, (∑ i, v i * johansenLimitRegressor model drift p (t,i)) = 0) :
    v = 0 := by
  cases model with
  | none =>
    apply hRank v
    refine ⟨0, 0, fun t => ?_⟩
    have hr (i : Fin d) : johansenLimitRegressor .none drift p (t,i) = p (t,i) := by
      refine (johansenLimitRegressor_apply .none drift p t i).trans ?_
      rw [dite_eq_left i.isLt]
    have hh := h t
    change (∑ i : Fin d, v i * johansenLimitRegressor .none drift p (t,i)) = 0 at hh
    simpa only [hr, mul_zero, add_zero] using hh
  | restrictedIntercept =>
    let c (i : Fin d) := v i.castSucc
    have hz := affine_residual_weights hRank c 0 (v (Fin.last d)) 0 (fun t => by
      have ht := h t
      change (∑ i : Fin (d+1), v i * johansenLimitRegressor .restrictedIntercept drift p (t,i)) = 0 at ht
      rw [Fin.sum_univ_castSucc (fun i : Fin (d+1) =>
        v i * johansenLimitRegressor .restrictedIntercept drift p (t,i))] at ht
      have hr (i : Fin d) :
          johansenLimitRegressor .restrictedIntercept drift p (t,i.castSucc) = p (t,i) := by
        refine (johansenLimitRegressor_apply .restrictedIntercept drift p t i.castSucc).trans ?_
        rw [dite_eq_left (show i.castSucc.val < d from i.isLt)]
        rfl
      have hlast : johansenLimitRegressor .restrictedIntercept drift p (t,Fin.last d) = 1 := by
        refine (johansenLimitRegressor_apply .restrictedIntercept drift p t (Fin.last d)).trans ?_
        simp
      simpa only [hr, hlast, c, Pi.zero_apply, sub_zero, mul_zero, add_zero, mul_one] using ht)
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact hz.2.1
    · exact congrFun hz.1 j
  | restrictedTrend =>
    let c (i : Fin d) := v i.castSucc
    let b := v (Fin.last d)
    have hz := affine_residual_weights hRank c (pathMean p) (-b/2) b (fun t => by
      have ht := h t
      change (∑ i : Fin (d+1), v i * johansenLimitRegressor .restrictedTrend drift p (t,i)) = 0 at ht
      rw [Fin.sum_univ_castSucc (fun i : Fin (d+1) =>
        v i * johansenLimitRegressor .restrictedTrend drift p (t,i))] at ht
      have hr (i : Fin d) :
          johansenLimitRegressor .restrictedTrend drift p (t,i.castSucc) =
            p (t,i) - pathMean p i := by
        refine (johansenLimitRegressor_apply .restrictedTrend drift p t i.castSucc).trans ?_
        rw [dite_eq_left (show i.castSucc.val < d from i.isLt)]
        exact demeaned_coord p t i
      have hlast : johansenLimitRegressor .restrictedTrend drift p (t,Fin.last d) =
          (t : ℝ) - 1/2 := by
        refine (johansenLimitRegressor_apply .restrictedTrend drift p t (Fin.last d)).trans ?_
        simp
      simp only [hr, hlast] at ht
      dsimp only [c, b]
      nlinarith [ht])
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact hz.2.2
    · exact congrFun hz.1 j
  | intercept =>
    cases drift
    · apply (affine_residual_weights hRank v (pathMean p) 0 0 (fun t => by
        have hr (i : Fin d) :
            johansenLimitRegressor .intercept false p (t,i) = p (t,i) - pathMean p i := by
          refine (johansenLimitRegressor_apply .intercept false p t i).trans ?_
          rw [dite_eq_left i.isLt]
          exact demeaned_coord p t i
        have hh := h t
        change (∑ i : Fin d, v i * johansenLimitRegressor .intercept false p (t,i)) = 0 at hh
        simpa only [hr, mul_zero, add_zero] using hh)).1
    · cases d with
      | zero =>
        funext i
        exact Fin.elim0 i
      | succ d =>
        let c : Fin (d+1) → ℝ := Fin.snoc (fun i : Fin d => v i.castSucc) 0
        let b := v (Fin.last d)
        have hz := affine_residual_weights hRank c (pathMean p) (-b/2) b (fun t => by
          have ht := h t
          change (∑ i : Fin (d+1), v i * johansenLimitRegressor .intercept true p (t,i)) = 0 at ht
          rw [Fin.sum_univ_castSucc (fun i : Fin (d+1) =>
            v i * johansenLimitRegressor .intercept true p (t,i))] at ht
          have hr (i : Fin d) :
              johansenLimitRegressor .intercept true p (t,i.castSucc) =
                p (t,i.castSucc) - pathMean p i.castSucc := by
            have hi : i.val + 1 ≠ d + 1 := by have := i.isLt; omega
            refine (johansenLimitRegressor_apply .intercept true p t i.castSucc).trans ?_
            rw [dite_eq_left (show i.castSucc.val < d+1 from i.castSucc.isLt)]
            change (if true && decide (i.val + 1 = d + 1) then _ else _) = _
            simp only [Bool.true_and, decide_eq_false hi, Bool.false_eq_true, ite_false]
            exact demeaned_coord p t i.castSucc
          have hlast : johansenLimitRegressor .intercept true p (t,Fin.last d) =
              (t : ℝ) - 1/2 := by
            refine (johansenLimitRegressor_apply .intercept true p t (Fin.last d)).trans ?_
            simp
          simp only [hr, hlast] at ht
          rw [Fin.sum_univ_castSucc]
          simp only [c, b, Fin.snoc_castSucc, Fin.snoc_last, zero_mul, add_zero]
          nlinarith [ht])
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · exact hz.2.2
        · change v j.castSucc = 0
          simpa only [c, Fin.snoc_castSucc, Pi.zero_apply] using congrFun hz.1 j.castSucc

/-- The Brownian denominator in the Johansen trace limit is positive
definite almost surely in all four deterministic specifications. -/
theorem johansen_brownian_gram_posDef {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {ν : Measure (UnitPath d)} (hB : IsVectorBrownianPathLaw S ν) (hS : S.PosDef)
    (model : JohansenDeterministic) (drift : Bool) :
    ∀ᵐ p ∂ν,
      (unitPathCrossMoment (johansenLimitRegressor model drift p)
        (johansenLimitRegressor model drift p)).PosDef := by
  filter_upwards [hB.continuous_paths, brownian_ae_no_nonzero_affine_combination hB hS]
    with p hp hRank
  exact unitPathCrossMoment_posDef_of_no_linear_combination
    (continuous_johansen_regressor hp model drift)
    (johansen_regressor_linearly_independent hRank model drift)

end Hansen_METRICS.Ch16
