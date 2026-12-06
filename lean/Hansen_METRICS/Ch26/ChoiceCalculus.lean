import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Probability.CDF

noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace Hansen_METRICS.Ch26

/-- ECON Result (26.3 multinomial logit marginal effects). Choice probability for a
finite vector of deterministic utilities. -/
def softmax {ι : Type*} [Fintype ι] (V : ι → ℝ) (j : ι) : ℝ :=
  Real.exp (V j) / ∑ l, Real.exp (V l)

private theorem expUtilitySum_pos {ι : Type*} [Fintype ι] (V : ι → ℝ) (j : ι) :
    0 < ∑ l, Real.exp (V l) := by
  classical
  exact (Real.exp_pos (V j)).trans_le
    (Finset.single_le_sum (fun l _ => (Real.exp_pos (V l)).le) (Finset.mem_univ j))

private theorem softmax_hasFDerivAt {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {V : ι → E → ℝ} {D : ι → E →L[ℝ] ℝ} {x : E}
    (hV : ∀ j, HasFDerivAt (V j) (D j) x) (j : ι) :
    HasFDerivAt (fun z => softmax (fun l => V l z) j)
      (softmax (fun l => V l x) j •
        (D j - ∑ l, softmax (fun m => V m x) l • D l)) x := by
  have hpos := expUtilitySum_pos (fun l => V l x) j
  have hsum : HasFDerivAt (fun z => ∑ l, Real.exp (V l z))
      (∑ l, Real.exp (V l x) • D l) x :=
    by
      convert (HasFDerivAt.sum (u := Finset.univ) fun l _ => (hV l).exp) using 1
      funext z
      simp only [Finset.sum_apply]
  have hinv := (hasDerivAt_inv hpos.ne').comp_hasFDerivAt x hsum
  have hprod := (hV j).exp.mul hinv
  convert hprod using 1
  · funext z
    simp [softmax, div_eq_mul_inv, Function.comp_def]
  · ext w
    simp [softmax, div_eq_mul_inv, Finset.mul_sum, mul_assoc]
    set s := ∑ l, Real.exp (V l x)
    have h₁ : (∑ l, Real.exp (V l x) * (s⁻¹ * D l w)) =
        s⁻¹ * ∑ l, Real.exp (V l x) * D l w := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    have h₂ : (∑ l, Real.exp (V j x) * ((s ^ 2)⁻¹ * (Real.exp (V l x) * D l w))) =
        (Real.exp (V j x) * (s ^ 2)⁻¹) * ∑ l, Real.exp (V l x) * D l w := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [h₁, h₂]
    field_simp [hpos.ne']
    all_goals ring

/-- ECON Result (26.3 multinomial logit marginal effects). The derivative is the
choice probability times the chosen coefficient minus the probability-weighted coefficient. -/
theorem result_26_3_multinomial_logit_marginal_effects {ι E : Type*}
    [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β : ι → E) (x : E) (j : ι) :
    HasFDerivAt (fun z => softmax (fun l => ⟪β l, z⟫_ℝ) j)
      (softmax (fun l => ⟪β l, x⟫_ℝ) j •
        innerSL ℝ (β j - ∑ l, softmax (fun m => ⟪β m, x⟫_ℝ) l • β l)) x := by
  simpa only [map_sub, map_sum, map_smul] using
    (softmax_hasFDerivAt (V := fun l z => ⟪β l, z⟫_ℝ)
      (D := fun l => innerSL ℝ (β l)) (x := x)
      (fun l => (innerSL ℝ (β l)).hasFDerivAt) j)

/-- ECON Result (26.4 conditional logit marginal effects). Varying the covariate
of alternative l gives the own and cross effects, with symmetric cross effects. -/
theorem result_26_4_conditional_logit_marginal_effects {ι E : Type*}
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (V : ι → ℝ) (γ x : E) (j l : ι) :
    let v := fun (z : E) (m : ι) => if m = l then V m + ⟪γ, z - x⟫_ℝ else V m
    let effect := fun a b => if a = b then softmax V a * (1 - softmax V a)
      else -(softmax V a * softmax V b)
    HasFDerivAt (fun z => softmax (v z) j) (effect j l • innerSL ℝ γ) x ∧
      effect j l = effect l j := by
  dsimp only
  let v := fun (z : E) (m : ι) => if m = l then V m + ⟪γ, z - x⟫_ℝ else V m
  have hvx : v x = V := by
    funext m
    by_cases h : m = l <;> simp [v, h]
  have hv m : HasFDerivAt (fun z => v z m) (if m = l then innerSL ℝ γ else 0) x := by
    by_cases h : m = l
    · subst m
      simpa only [v, ↓reduceIte, inner_sub_right, innerSL_apply_apply] using
        (((innerSL ℝ γ).hasFDerivAt (x := x)).sub_const ⟪γ, x⟫_ℝ).const_add (V l)
    · simpa [v, h] using (hasFDerivAt_const (x := x) (V m))
  refine ⟨?_, ?_⟩
  · convert softmax_hasFDerivAt hv j using 1
    rw [hvx]
    have hs : (∑ m : ι, softmax V m • (if m = l then innerSL ℝ γ else 0)) =
        softmax V l • innerSL ℝ γ := by
      simp only [smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hs]
    by_cases h : j = l
    · subst j
      simp only [↓reduceIte, smul_sub, smul_smul]
      rw [mul_sub, mul_one, sub_smul]
    · simp only [h, ↓reduceIte, zero_sub, smul_neg, smul_smul, neg_smul]
  · by_cases h : j = l
    · subst j
      rfl
    · simp [h, Ne.symm h, mul_comm]

/-- ECON Result (26.5 logit odds ratio and IIA). Choice odds depend on the two
utilities alone, and renormalization within a subset gives its own logit probabilities. -/
theorem result_26_5_logit_odds_ratio_iia {ι : Type*} [Fintype ι]
    (V : ι → ℝ) (j l : ι) (S : Finset ι) (hj : j ∈ S) :
    softmax V j / softmax V l = Real.exp (V j - V l) ∧
    softmax V j / (∑ m ∈ S, softmax V m) = Real.exp (V j) / (∑ m ∈ S, Real.exp (V m)) := by
  have hpos := expUtilitySum_pos V j
  have hsub : 0 < ∑ m ∈ S, Real.exp (V m) :=
    (Real.exp_pos (V j)).trans_le (Finset.single_le_sum (fun m _ => (Real.exp_pos (V m)).le) hj)
  constructor
  · simp only [softmax, Real.exp_sub]
    field_simp [hpos.ne', (Real.exp_pos (V l)).ne']
  · simp only [softmax, ← Finset.sum_div]
    field_simp [hpos.ne', hsub.ne']

end Hansen_METRICS.Ch26

