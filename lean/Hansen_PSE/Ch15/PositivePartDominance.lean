import Hansen_PSE.Ch15.SteinAndJamesStein
import Hansen_PSE.Ch05.MultivariateNormal
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
PSE Chapter 15, Part 4: Global-Lipschitz Shrinkage Cap and Positive-Part Strict Dominance.

Formalizes Section 15.7 of Hansen (2022):
(1) global Lipschitz shrinkage cap helpers `uCap`, `gCap`, `lipschitzWith_uCap`,
  `exists_lipschitzWith_gCap`, `jsPlus_eq_sub_gCap`,
(2) `theorem_15_6`: strict dominance of the positive-part James-Stein estimator `jsPlus V` over
  the James-Stein estimator `js V` for all `θ` when `3 ≤ K` and `V.PosDef`.
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Real Matrix
open Hansen_PSE.Common
open scoped ENNReal NNReal Topology Nat RealInnerProductSpace MatrixOrder

namespace Hansen_PSE.Ch15

/-! ### Shared Lipschitz Cap Helpers for Theorems 15.6 and 15.7 -/

/-- PSE Theorem 15.7.
Whitened radial inversion-cap `y ↦ if ‖y‖ ≤ r then y else (r² / ‖y‖²) • y`. -/
def uCap {K : ℕ} (r : ℝ) (y : EuclideanSpace ℝ (Fin K)) : EuclideanSpace ℝ (Fin K) :=
  if ‖y‖ ≤ r then y else (r ^ 2 / ‖y‖ ^ 2) • y

/-- PSE Theorem 15.7.
Ellipsoidal shrinkage cap `x ↦ if Q(x) ≤ c then x else (c / Q(x)) • x`, satisfying
`jsPlus V x = x - gCap V (K - 2) x` identically on `EuclideanSpace ℝ (Fin K)`. -/
def gCap {K : ℕ} (V : Matrix (Fin K) (Fin K) ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin K)) : EuclideanSpace ℝ (Fin K) :=
  if quadForm V x ≤ c then x else (c / quadForm V x) • x

private lemma uCap_of_ge {K : ℕ} {r : ℝ} (hr : 0 < r)
    {y : EuclideanSpace ℝ (Fin K)} (hy : r ≤ ‖y‖) :
    uCap r y = (r ^ 2 / ‖y‖ ^ 2) • y := by
  unfold uCap
  rcases eq_or_lt_of_le hy with heq | hlt
  · rw [ite_eq_left heq.symm.le, ← heq, div_self (pow_ne_zero 2 hr.ne'), one_smul]
  · exact ite_eq_right (not_le_of_gt hlt)

private lemma norm_uCap_sub_le_of_ge {K : ℕ} {r : ℝ} (hr : 0 < r)
    {y₁ y₂ : EuclideanSpace ℝ (Fin K)} (hy₁ : r ≤ ‖y₁‖) (hy₂ : r ≤ ‖y₂‖) :
    ‖uCap r y₁ - uCap r y₂‖ ≤ ‖y₁ - y₂‖ := by
  have hn1 : 0 < ‖y₁‖ := lt_of_lt_of_le hr hy₁
  have hn2 : 0 < ‖y₂‖ := lt_of_lt_of_le hr hy₂
  rw [uCap_of_ge hr hy₁, uCap_of_ge hr hy₂]
  have hsq_id : ‖(r ^ 2 / ‖y₁‖ ^ 2) • y₁ - (r ^ 2 / ‖y₂‖ ^ 2) • y₂‖ ^ 2 =
      (r ^ 2 / (‖y₁‖ * ‖y₂‖)) ^ 2 * ‖y₁ - y₂‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
      real_inner_smul_left, real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (div_pos (sq_pos_of_pos hr) (sq_pos_of_pos hn1)),
      abs_of_pos (div_pos (sq_pos_of_pos hr) (sq_pos_of_pos hn2))]
    have h1_ne : ‖y₁‖ ≠ 0 := hn1.ne'
    have h2_ne : ‖y₂‖ ≠ 0 := hn2.ne'
    field_simp [h1_ne, h2_ne]
    ring
  have hratio_le : r ^ 2 / (‖y₁‖ * ‖y₂‖) ≤ 1 := by
    rw [div_le_one (mul_pos hn1 hn2), sq]
    exact mul_le_mul hy₁ hy₂ hr.le hn1.le
  have hratio_nn : 0 ≤ r ^ 2 / (‖y₁‖ * ‖y₂‖) := by positivity
  have hsq_le : ‖(r ^ 2 / ‖y₁‖ ^ 2) • y₁ - (r ^ 2 / ‖y₂‖ ^ 2) • y₂‖ ^ 2 ≤ ‖y₁ - y₂‖ ^ 2 := by
    rw [hsq_id]
    have hpow : (r ^ 2 / (‖y₁‖ * ‖y₂‖)) ^ 2 ≤ 1 := by
      nlinarith
    nlinarith [sq_nonneg ‖y₁ - y₂‖]
  have hs := Real.sqrt_le_sqrt hsq_le
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hs

private lemma norm_uCap_sub_le_of_le_of_ge {K : ℕ} {r : ℝ} (hr : 0 < r)
    {y₁ y₂ : EuclideanSpace ℝ (Fin K)} (hy₁ : ‖y₁‖ ≤ r) (hy₂ : r ≤ ‖y₂‖) :
    ‖uCap r y₁ - uCap r y₂‖ ≤ 3 * ‖y₁ - y₂‖ := by
  have hn2 : 0 < ‖y₂‖ := lt_of_lt_of_le hr hy₂
  let z : EuclideanSpace ℝ (Fin K) := (r / ‖y₂‖) • y₂
  have hz_norm : ‖z‖ = r := by
    dsimp only [z]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr hn2), div_mul_cancel₀ _ hn2.ne']
  have h1 : ‖uCap r y₁ - uCap r z‖ = ‖y₁ - z‖ := by
    unfold uCap
    rw [ite_eq_left hy₁, ite_eq_left hz_norm.le]
  have h2 : ‖uCap r z - uCap r y₂‖ ≤ ‖z - y₂‖ :=
    norm_uCap_sub_le_of_ge hr hz_norm.ge hy₂
  have hz_y2 : ‖z - y₂‖ ≤ ‖y₁ - y₂‖ := by
    have hsub_z : z - y₂ = (r / ‖y₂‖ - 1) • y₂ := by
      dsimp only [z]; rw [sub_smul, one_smul]
    have hval : ‖z - y₂‖ = ‖y₂‖ - r := by
      rw [hsub_z, norm_smul, Real.norm_eq_abs]
      have hnonpos : r / ‖y₂‖ - 1 ≤ 0 := sub_nonpos.mpr ((div_le_one hn2).mpr hy₂)
      rw [abs_of_nonpos hnonpos]
      field_simp [hn2.ne']
      ring
    calc
      ‖z - y₂‖ = ‖y₂‖ - r := hval
      _ ≤ ‖y₂‖ - ‖y₁‖ := by linarith
      _ ≤ ‖y₂ - y₁‖ := norm_sub_norm_le y₂ y₁
      _ = ‖y₁ - y₂‖ := norm_sub_rev y₂ y₁
  have hy1_z : ‖y₁ - z‖ ≤ 2 * ‖y₁ - y₂‖ := by
    calc
      ‖y₁ - z‖ = ‖(y₁ - y₂) + (y₂ - z)‖ := by abel_nf
      _ ≤ ‖y₁ - y₂‖ + ‖y₂ - z‖ := norm_add_le _ _
      _ = ‖y₁ - y₂‖ + ‖z - y₂‖ := by rw [norm_sub_rev y₂ z]
      _ ≤ ‖y₁ - y₂‖ + ‖y₁ - y₂‖ := add_le_add le_rfl hz_y2
      _ = 2 * ‖y₁ - y₂‖ := by ring
  calc
    ‖uCap r y₁ - uCap r y₂‖
      = ‖(uCap r y₁ - uCap r z) + (uCap r z - uCap r y₂)‖ := by abel_nf
    _ ≤ ‖uCap r y₁ - uCap r z‖ + ‖uCap r z - uCap r y₂‖ := norm_add_le _ _
    _ ≤ 2 * ‖y₁ - y₂‖ + ‖y₁ - y₂‖ := add_le_add (h1.trans_le hy1_z) (h2.trans hz_y2)
    _ = 3 * ‖y₁ - y₂‖ := by ring

/-- PSE Theorem 15.7.
Global `3`-Lipschitz continuity of `uCap r` for `0 < r`. -/
theorem lipschitzWith_uCap {K : ℕ} {r : ℝ} (hr : 0 < r) :
    LipschitzWith 3 (uCap (K := K) r) := by
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ => ?_
  rw [NNReal.coe_ofNat, dist_eq_norm, dist_eq_norm]
  rcases le_total ‖y₁‖ r with hy₁ | hy₁ <;> rcases le_total ‖y₂‖ r with hy₂ | hy₂
  · unfold uCap
    rw [ite_eq_left hy₁, ite_eq_left hy₂]
    linarith [norm_nonneg (y₁ - y₂)]
  · exact norm_uCap_sub_le_of_le_of_ge hr hy₁ hy₂
  · rw [norm_sub_rev (uCap r y₁) (uCap r y₂), norm_sub_rev y₁ y₂]
    exact norm_uCap_sub_le_of_le_of_ge hr hy₂ hy₁
  · exact (norm_uCap_sub_le_of_ge hr hy₁ hy₂).trans (by linarith [norm_nonneg (y₁ - y₂)])

/-- PSE Theorem 15.7.
Global Lipschitz continuity of `gCap V c` for `V.PosDef` and `0 < c`. -/
theorem exists_lipschitzWith_gCap {K : ℕ} {V : Matrix (Fin K) (Fin K) ℝ} (hV : V.PosDef)
    {c : ℝ} (hc : 0 < c) :
    ∃ L : ℝ≥0, LipschitzWith L (gCap V c) := by
  set B : Matrix (Fin K) (Fin K) ℝ := CFC.sqrt V
  have hV_nn : 0 ≤ V := hV.posSemidef.nonneg
  have hB_sa : IsSelfAdjoint B := (CFC.sqrt_nonneg V).isSelfAdjoint
  have hBB : B * B = V := CFC.sqrt_mul_sqrt_self V
  have hB_unit : IsUnit B := CFC.isUnit_sqrt_iff_isStrictlyPositive.mpr hV.isStrictlyPositive
  have hBdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB_unit
  have hBr : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hBdet
  set A : Matrix (Fin K) (Fin K) ℝ := B⁻¹ with hA_def
  have hA_sa : IsSelfAdjoint A := by
    change star A = A
    rw [hA_def, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_nonsing_inv,
      ← Matrix.star_eq_conjTranspose, hB_sa]
  have hAA : A * A = V⁻¹ := by rw [hA_def, ← Matrix.mul_inv_rev, hBB]
  let LB : EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) B
  let LA : EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let Vinv := Matrix.toEuclideanCLM (𝕜 := ℝ) V⁻¹
  set_option backward.isDefEq.respectTransparency false in
  have hLA_sa : IsSelfAdjoint LA := hA_sa.map (Matrix.toEuclideanCLM (𝕜 := ℝ))
  have hLBLA : LB.comp LA = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin K)) := by
    change LB * LA = 1; dsimp only [LA, LB]; rw [← map_mul, hA_def, hBr, map_one]
  have hLALA : LA.comp LA = Vinv := by
    change LA * LA = Vinv; dsimp only [LA, Vinv]; rw [← map_mul, hAA]
  have hnorm_sq : ∀ x : EuclideanSpace ℝ (Fin K), ‖LA x‖ ^ 2 = quadForm V x := fun x => by
    have h := ContinuousLinearMap.adjoint_inner_left LA (LA x) x
    rw [hLA_sa.adjoint_eq] at h
    rw [← real_inner_self_eq_norm_sq, h, ← ContinuousLinearMap.comp_apply, hLALA]; rfl
  let r := Real.sqrt c
  have hr : 0 < r := Real.sqrt_pos.mpr hc
  have hr_sq : r ^ 2 = c := Real.sq_sqrt hc.le
  have hg_eq : gCap V c = fun x => LB (uCap r (LA x)) := by
    funext x
    unfold gCap uCap
    have hiff : ‖LA x‖ ≤ r ↔ quadForm V x ≤ c := by
      rw [← Real.sqrt_le_sqrt_iff hc.le, ← hnorm_sq x, Real.sqrt_sq (norm_nonneg _)]
    have hLB_LA : LB (LA x) = x :=
      congrArg (fun f : EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K) => f x) hLBLA
    by_cases hle : quadForm V x ≤ c
    · rw [ite_eq_left hle, ite_eq_left (hiff.mpr hle), hLB_LA]
    · rw [ite_eq_right hle, ite_eq_right (mt hiff.mp hle), map_smul, hLB_LA, hr_sq, hnorm_sq x]
  refine ⟨‖LB‖₊ * (3 * ‖LA‖₊), ?_⟩
  rw [hg_eq]
  exact LB.lipschitzWith.comp ((lipschitzWith_uCap hr).comp LA.lipschitzWith)

/-- PSE Theorem 15.7.
Everywhere identity `jsPlus V x = x - gCap V (K - 2) x` (including `x = 0`) for `3 ≤ K` and `V.PosDef`. -/
theorem jsPlus_eq_sub_gCap {K : ℕ} {V : Matrix (Fin K) (Fin K) ℝ} (hV : V.PosDef)
    (hK : 3 ≤ K) (x : EuclideanSpace ℝ (Fin K)) :
    jsPlus V x = x - gCap V ((K : ℝ) - 2) x := by
  set c : ℝ := (K : ℝ) - 2
  have hc : 0 < c := by
    have : (3 : ℝ) ≤ K := by exact_mod_cast hK
    dsimp only [c]; linarith
  unfold jsPlus gCap
  change max (1 - c / quadForm V x) 0 • x =
    x - (if quadForm V x ≤ c then x else (c / quadForm V x) • x)
  by_cases hle : quadForm V x ≤ c
  · rw [ite_eq_left hle, sub_self]
    by_cases hx0 : x = 0
    · subst hx0; simp
    · have hqx : 0 < quadForm V x := quadForm_pos hV hx0
      have h1 : 1 - c / quadForm V x ≤ 0 := sub_nonpos.mpr ((one_le_div hqx).mpr hle)
      rw [max_eq_right h1, zero_smul]
  · rw [ite_eq_right hle]
    have hgt : c < quadForm V x := not_le.mp hle
    have hqx : 0 < quadForm V x := lt_trans hc hgt
    have h1 : 0 ≤ 1 - c / quadForm V x := sub_nonneg.mpr ((div_le_one hqx).mpr hgt.le)
    rw [max_eq_left h1, sub_smul, one_smul]

private lemma continuous_jsPlus {K : ℕ} {V : Matrix (Fin K) (Fin K) ℝ} (hV : V.PosDef)
    (hK : 3 ≤ K) :
    Continuous (jsPlus V) := by
  have hc : (0 : ℝ) < (K : ℝ) - 2 := by
    have : (3 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  obtain ⟨L, hLip⟩ := exists_lipschitzWith_gCap hV hc
  have heq : jsPlus V = fun x => x - gCap V ((K : ℝ) - 2) x := by
    funext x; exact jsPlus_eq_sub_gCap hV hK x
  rw [heq]
  exact continuous_id.sub hLip.continuous

/-! ### Theorem 15.6 (Strict Dominance of Positive-Part James-Stein) -/

/-- PSE Theorem 15.6.
For `3 ≤ K`, `V.PosDef`, and arbitrary `θ : EuclideanSpace ℝ (Fin K)`, both the positive-part
James-Stein weighted loss `wloss V θ ∘ jsPlus V` and the James-Stein weighted loss
`wloss V θ ∘ js V` are integrable under `N = multivariateGaussian θ V`, and the positive-part
estimator strictly dominates the James-Stein estimator everywhere:
`∫ x, wloss V θ (jsPlus V x) ∂N < ∫ x, wloss V θ (js V x) ∂N`. -/
theorem theorem_15_6 {K : ℕ} (hK : 3 ≤ K) {V : Matrix (Fin K) (Fin K) ℝ} (hV : V.PosDef)
    (θ : EuclideanSpace ℝ (Fin K)) :
    let N := multivariateGaussian θ V
    Integrable (fun x => wloss V θ (jsPlus V x)) N ∧
      Integrable (fun x => wloss V θ (js V x)) N ∧
      (∫ x, wloss V θ (jsPlus V x) ∂N) < ∫ x, wloss V θ (js V x) ∂N := by
  classical
  intro N
  set c : ℝ := (K : ℝ) - 2
  have hc1 : 1 ≤ c := by
    have : (3 : ℝ) ≤ K := by exact_mod_cast hK
    dsimp only [c]; linarith
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc1
  have hint_js : Integrable (fun x => wloss V θ (js V x)) N :=
    (theorem_15_3 hK hV θ c).1.2.2
  have hint_jsPlus : Integrable (fun x => wloss V θ (jsPlus V x)) N := by
    have hcont_loss : Continuous (fun x => wloss V θ (jsPlus V x)) := by
      unfold wloss quadForm
      exact ((continuous_jsPlus hV hK).sub continuous_const).inner
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) V⁻¹).continuous.comp
          ((continuous_jsPlus hV hK).sub continuous_const))
    have hdom : Integrable (fun x => wloss V θ (js V x) + quadForm V θ) N :=
      hint_js.fun_add (integrable_const (quadForm V θ))
    refine hdom.mono' hcont_loss.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    have hw_nn : 0 ≤ wloss V θ (jsPlus V x) := quadForm_nonneg hV _
    rw [Real.norm_eq_abs, abs_of_nonneg hw_nn]
    by_cases h1 : 0 ≤ 1 - c / quadForm V x
    · have heq : jsPlus V x = js V x := by
        unfold jsPlus js stein
        change max (1 - c / quadForm V x) 0 • x = (1 - c / quadForm V x) • x
        rw [max_eq_left h1]
      rw [heq]
      linarith [quadForm_nonneg hV θ]
    · have hle0 : 1 - c / quadForm V x ≤ 0 := (not_le.mp h1).le
      have heq0 : jsPlus V x = 0 := by
        unfold jsPlus
        change max (1 - c / quadForm V x) 0 • x = 0
        rw [max_eq_right hle0, zero_smul]
      have hw0 : wloss V θ 0 = quadForm V θ := by
        unfold wloss quadForm
        rw [zero_sub, map_neg, inner_neg_left, inner_neg_right, neg_neg]
      rw [heq0, hw0]
      have hw_js : 0 ≤ wloss V θ (js V x) := quadForm_nonneg hV (js V x - θ)
      linarith
  refine ⟨hint_jsPlus, hint_js, ?_⟩
  set B_mat : Matrix (Fin K) (Fin K) ℝ := CFC.sqrt V with hB_def
  have hV_nn : 0 ≤ V := hV.posSemidef.nonneg
  have hB_sa : IsSelfAdjoint B_mat := (CFC.sqrt_nonneg V).isSelfAdjoint
  have hBB : B_mat * B_mat = V := CFC.sqrt_mul_sqrt_self V
  have hB_unit : IsUnit B_mat := CFC.isUnit_sqrt_iff_isStrictlyPositive.mpr hV.isStrictlyPositive
  have hBdet : IsUnit B_mat.det := (Matrix.isUnit_iff_isUnit_det B_mat).mp hB_unit
  have hBl : B_mat⁻¹ * B_mat = 1 := Matrix.nonsing_inv_mul B_mat hBdet
  have hBr : B_mat * B_mat⁻¹ = 1 := Matrix.mul_nonsing_inv B_mat hBdet
  set A_mat : Matrix (Fin K) (Fin K) ℝ := B_mat⁻¹ with hA_def
  have hA_sa : IsSelfAdjoint A_mat := by
    change star A_mat = A_mat
    rw [hA_def, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_nonsing_inv,
      ← Matrix.star_eq_conjTranspose, hB_sa]
  have hAA : A_mat * A_mat = V⁻¹ := by rw [hA_def, ← Matrix.mul_inv_rev, hBB]
  let LB : EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) B_mat
  let LA : EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) A_mat
  let Vinv := Matrix.toEuclideanCLM (𝕜 := ℝ) V⁻¹
  set_option backward.isDefEq.respectTransparency false in
  have hLA_sa : IsSelfAdjoint LA := hA_sa.map (Matrix.toEuclideanCLM (𝕜 := ℝ))
  have hLALB : LA.comp LB = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin K)) := by
    change LA * LB = 1; dsimp only [LA, LB]; rw [← map_mul, hA_def, hBl, map_one]
  have hLBLA : LB.comp LA = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin K)) := by
    change LB * LA = 1; dsimp only [LA, LB]; rw [← map_mul, hA_def, hBr, map_one]
  have hLALA : LA.comp LA = Vinv := by
    change LA * LA = Vinv; dsimp only [LA, Vinv]; rw [← map_mul, hAA]
  have hquad_LA : ∀ u : EuclideanSpace ℝ (Fin K), quadForm V u = ‖LA u‖ ^ 2 := fun u => by
    have h := ContinuousLinearMap.adjoint_inner_left LA (LA u) u
    rw [hLA_sa.adjoint_eq] at h
    rw [← real_inner_self_eq_norm_sq, h, ← ContinuousLinearMap.comp_apply, hLALA]; rfl
  let μ : EuclideanSpace ℝ (Fin K) := LA θ
  let eLin : EuclideanSpace ℝ (Fin K) ≃L[ℝ] EuclideanSpace ℝ (Fin K) :=
    ContinuousLinearEquiv.equivOfInverse LB LA
      (fun z => congrArg (fun f : EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K) => f z) hLALB)
      (fun x => congrArg (fun f : EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K) => f x) hLBLA)
  let eB : EuclideanSpace ℝ (Fin K) ≃ᵐ EuclideanSpace ℝ (Fin K) :=
    eLin.toHomeomorph.toMeasurableEquiv
  have heB_apply : ∀ z : EuclideanSpace ℝ (Fin K), eB z = LB z := fun _ => rfl
  let M : Measure (EuclideanSpace ℝ (Fin K)) :=
    (stdGaussian (EuclideanSpace ℝ (Fin K))).map (fun w => μ + w)
  have hmp_eB : MeasurePreserving eB M N := by
    refine ⟨eB.measurable, ?_⟩
    dsimp only [M]
    rw [Measure.map_map eB.measurable (measurable_const_add μ)]
    have hcomp : eB ∘ (fun w : EuclideanSpace ℝ (Fin K) => μ + w) =
        fun w => θ + LB w := by
      funext w
      simp only [Function.comp_apply, heB_apply, map_add, μ]
      have hθ : LB (LA θ) = θ :=
        congrArg (fun f : EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K) => f θ) hLBLA
      rw [hθ]
    rw [hcomp, show N = multivariateGaussian θ V from rfl, multivariateGaussian, ← hB_def]
  let pdfM : EuclideanSpace ℝ (Fin K) → ℝ :=
    fun z => (2 * Real.pi) ^ (-(K : ℝ) / 2) * Real.exp (-‖z - μ‖ ^ 2 / 2)
  have hpdfM_pos : ∀ z : EuclideanSpace ℝ (Fin K), 0 < pdfM z := fun z => by
    dsimp only [pdfM]; positivity
  have hpdfM_meas : Measurable pdfM := by dsimp only [pdfM]; fun_prop
  have hM_wd : M = (volume : Measure (EuclideanSpace ℝ (Fin K))).withDensity
      (fun z => ENNReal.ofReal (pdfM z)) := by
    dsimp only [M]
    rw [Hansen_PSE.Ch05.stdGaussian_eq_withDensity_euclidean K]
    ext s hs
    rw [Measure.map_apply (measurable_const_add μ) hs,
      withDensity_apply _ ((measurable_const_add μ) hs),
      withDensity_apply _ hs]
    conv_rhs => rw [← map_add_left_eq_self volume μ]
    rw [← lintegral_indicator hs,
      lintegral_map ((hpdfM_meas.ennreal_ofReal).indicator hs) (measurable_const_add μ),
      ← lintegral_indicator ((measurable_const_add μ) hs)]
    refine lintegral_congr fun w => ?_
    by_cases hw : μ + w ∈ s
    · have hw' : w ∈ (fun v => μ + v) ⁻¹' s := hw
      simp [hw, hw', pdfM]
    · have hw' : w ∉ (fun v => μ + v) ⁻¹' s := hw
      simp [hw, hw']
  let S_ball : Set (EuclideanSpace ℝ (Fin K)) :=
    {z : EuclideanSpace ℝ (Fin K) | 0 < ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 < c}
  have hS_open : IsOpen S_ball :=
    (isOpen_lt continuous_const (continuous_norm.pow 2)).inter
      (isOpen_lt (continuous_norm.pow 2) continuous_const)
  have hS_meas : MeasurableSet S_ball := hS_open.measurableSet
  let Δ₁ : EuclideanSpace ℝ (Fin K) → ℝ := fun z => (c / ‖z‖ ^ 2 - 1) ^ 2 * ‖z‖ ^ 2
  let Δ₂ : EuclideanSpace ℝ (Fin K) → ℝ := fun z => 2 * (c / ‖z‖ ^ 2 - 1) * ⟪μ, z⟫
  have hdiff_pt : ∀ z : EuclideanSpace ℝ (Fin K),
      wloss V θ (js V (eB z)) - wloss V θ (jsPlus V (eB z)) =
        S_ball.indicator Δ₁ z + S_ball.indicator Δ₂ z := by
    intro z
    have hQ_eB : quadForm V (eB z) = ‖z‖ ^ 2 := by
      rw [hquad_LA (eB z), heB_apply]
      have h1 : LA (LB z) = z :=
        congrArg (fun f : EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K) => f z) hLALB
      rw [h1]
    by_cases hzS : z ∈ S_ball
    · rw [indicator_of_mem hzS, indicator_of_mem hzS]
      obtain ⟨hz_pos, hz_lt⟩ := hzS
      have h1_lt : 1 < c / ‖z‖ ^ 2 := (one_lt_div hz_pos).mpr hz_lt
      have hneg : 1 - c / ‖z‖ ^ 2 ≤ 0 := by linarith
      have hjsP_z : jsPlus V (eB z) = 0 := by
        unfold jsPlus
        change max (1 - c / quadForm V (eB z)) 0 • eB z = 0
        rw [hQ_eB, max_eq_right hneg, zero_smul]
      have hLA_js : LA (js V (eB z) - θ) = (1 - c / ‖z‖ ^ 2) • z - μ := by
        unfold js stein
        change LA ((1 - c / quadForm V (eB z)) • eB z - θ) = _
        rw [hQ_eB, map_sub, map_smul, heB_apply]
        have h1 : LA (LB z) = z :=
          congrArg (fun f : EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K) => f z) hLALB
        rw [h1]
      have hLA_0 : LA (0 - θ) = -μ := by rw [zero_sub, map_neg]
      unfold wloss
      rw [hjsP_z, hquad_LA, hquad_LA, hLA_js, hLA_0, norm_neg]
      have hexp : ‖(1 - c / ‖z‖ ^ 2) • z - μ‖ ^ 2 =
          (c / ‖z‖ ^ 2 - 1) ^ 2 * ‖z‖ ^ 2 + 2 * (c / ‖z‖ ^ 2 - 1) * ⟪μ, z⟫ + ‖μ‖ ^ 2 := by
        have hrew : (1 - c / ‖z‖ ^ 2) • z - μ = -((c / ‖z‖ ^ 2 - 1) • z + μ) := by
          ext i; simp [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [hrew, norm_neg, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
          abs_of_pos (sub_pos.mpr h1_lt), real_inner_smul_left, real_inner_comm z μ]
        ring
      rw [hexp]
      dsimp only [Δ₁, Δ₂]
      ring
    · rw [indicator_of_notMem hzS, indicator_of_notMem hzS, add_zero]
      by_cases hz0 : z = 0
      · subst hz0
        have he0 : eB 0 = 0 := map_zero LB
        rw [he0]
        unfold jsPlus js stein
        simp
      · have hz_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz0)
        have hz_ge : c ≤ ‖z‖ ^ 2 := not_lt.mp fun hlt => hzS ⟨hz_pos, hlt⟩
        have h1_nn : 0 ≤ 1 - c / ‖z‖ ^ 2 := sub_nonneg.mpr ((div_le_one hz_pos).mpr hz_ge)
        have heq_est : jsPlus V (eB z) = js V (eB z) := by
          unfold jsPlus js stein
          change max (1 - c / quadForm V (eB z)) 0 • eB z = (1 - c / quadForm V (eB z)) • eB z
          rw [hQ_eB, max_eq_left h1_nn]
        rw [heq_est, sub_self]
  have hint_inv_normSq : Integrable (fun z : EuclideanSpace ℝ (Fin K) => (‖z‖ ^ 2)⁻¹) M := by
    obtain ⟨hint_invQ, _, _, _⟩ := integrable_and_hasSum_invQuadMoment hK hV θ
    have hcomp := (hmp_eB.integrable_comp_emb eB.measurableEmbedding).mpr hint_invQ
    refine hcomp.congr (ae_of_all _ fun z => ?_)
    dsimp only [Function.comp_apply]
    rw [hquad_LA (eB z), heB_apply]
    have h1 : LA (LB z) = z :=
      congrArg (fun f : EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K) => f z) hLALB
    rw [h1]
  have hint_Δ₁ : Integrable (S_ball.indicator Δ₁) M := by
    have hm : Measurable (S_ball.indicator Δ₁) := by
      refine Measurable.indicator ?_ hS_meas
      dsimp only [Δ₁]; fun_prop
    refine (hint_inv_normSq.const_mul (c ^ 2)).mono' hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ S_ball
    · rw [indicator_of_mem hz, Real.norm_eq_abs]
      obtain ⟨hz_pos, hz_lt⟩ := hz
      have ha_pos : 0 < c / ‖z‖ ^ 2 - 1 := sub_pos.mpr ((one_lt_div hz_pos).mpr hz_lt)
      have ha_le : c / ‖z‖ ^ 2 - 1 ≤ c / ‖z‖ ^ 2 := by linarith
      dsimp only [Δ₁]
      rw [abs_of_pos (mul_pos (sq_pos_of_pos ha_pos) hz_pos)]
      calc
        (c / ‖z‖ ^ 2 - 1) ^ 2 * ‖z‖ ^ 2
          ≤ (c / ‖z‖ ^ 2) ^ 2 * ‖z‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha_pos.le ha_le 2) hz_pos.le
        _ = c ^ 2 * (‖z‖ ^ 2)⁻¹ := by field_simp [hz_pos.ne']
    · rw [indicator_of_notMem hz, norm_zero]
      positivity
  have hint_Δ₂ : Integrable (S_ball.indicator Δ₂) M := by
    have hm : Measurable (S_ball.indicator Δ₂) := by
      refine Measurable.indicator ?_ hS_meas
      dsimp only [Δ₂]
      exact (measurable_const.mul ((measurable_const.div (continuous_norm.pow 2).measurable).sub
        measurable_const)).mul (continuous_const.inner continuous_id).measurable
    have hdom : Integrable (fun z : EuclideanSpace ℝ (Fin K) =>
        (c * ‖μ‖) * (‖z‖ ^ 2)⁻¹ + c * ‖μ‖) M :=
      (hint_inv_normSq.const_mul (c * ‖μ‖)).fun_add (integrable_const (c * ‖μ‖))
    refine hdom.mono' hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ S_ball
    · rw [indicator_of_mem hz, Real.norm_eq_abs]
      obtain ⟨hz_pos, hz_lt⟩ := hz
      have hzn_pos : 0 < ‖z‖ := norm_pos_iff.mpr fun h0 => by simp [h0] at hz_pos
      have ha_pos : 0 < c / ‖z‖ ^ 2 - 1 := sub_pos.mpr ((one_lt_div hz_pos).mpr hz_lt)
      have ha_le : c / ‖z‖ ^ 2 - 1 ≤ c / ‖z‖ ^ 2 := by linarith
      dsimp only [Δ₂]
      rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos ha_pos]
      have hcs : |⟪μ, z⟫| ≤ ‖μ‖ * ‖z‖ := abs_real_inner_le_norm μ z
      have hyoung : 2 * ‖z‖⁻¹ ≤ (‖z‖ ^ 2)⁻¹ + 1 := by
        have hsq : (‖z‖⁻¹) ^ 2 = (‖z‖ ^ 2)⁻¹ := inv_pow ‖z‖ 2
        nlinarith [sq_nonneg (‖z‖⁻¹ - 1), hsq]
      calc
        2 * (c / ‖z‖ ^ 2 - 1) * |⟪μ, z⟫|
          ≤ 2 * (c / ‖z‖ ^ 2) * (‖μ‖ * ‖z‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left ha_le zero_le_two) hcs
              (abs_nonneg _) (by positivity)
        _ = (c * ‖μ‖) * (2 * ‖z‖⁻¹) := by field_simp [hzn_pos.ne']
        _ ≤ (c * ‖μ‖) * ((‖z‖ ^ 2)⁻¹ + 1) :=
            mul_le_mul_of_nonneg_left hyoung (by positivity)
        _ = (c * ‖μ‖) * (‖z‖ ^ 2)⁻¹ + c * ‖μ‖ := by ring
    · rw [indicator_of_notMem hz, norm_zero]
      positivity
  have hpos_Δ₁ : 0 < ∫ z, S_ball.indicator Δ₁ z ∂M := by
    have hnn_Δ₁ : ∀ z, 0 ≤ S_ball.indicator Δ₁ z := fun z =>
      indicator_nonneg (fun y _ => by dsimp only [Δ₁]; positivity) z
    rw [← ENNReal.ofReal_pos, ofReal_integral_eq_lintegral_ofReal hint_Δ₁ (ae_of_all _ hnn_Δ₁),
      hM_wd, lintegral_withDensity_eq_lintegral_mul _ hpdfM_meas.ennreal_ofReal
        ((Measurable.indicator (by dsimp only [Δ₁]; fun_prop) hS_meas).ennreal_ofReal)]
    let k0 : Fin K := ⟨0, by omega⟩
    let z₀ : EuclideanSpace ℝ (Fin K) := (1 / 2 : ℝ) • EuclideanSpace.single k0 (1 : ℝ)
    have hz₀_norm : ‖z₀‖ = 1 / 2 := by
      simp [z₀, norm_smul]
    let U_ball : Set (EuclideanSpace ℝ (Fin K)) := Metric.ball z₀ (1 / 8)
    have hU_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin K))) U_ball :=
      Metric.measure_ball_pos volume z₀ (by norm_num)
    set R : ℝ := 1 + ‖z₀ - μ‖
    set c_low : ℝ := (9 / 64 : ℝ) * ((2 * Real.pi) ^ (-(K : ℝ) / 2) * Real.exp (-R ^ 2 / 2))
    have hc_low_pos : 0 < c_low := by dsimp only [c_low]; positivity
    have hpt_U : ∀ z ∈ U_ball,
        ENNReal.ofReal c_low ≤
          ENNReal.ofReal (pdfM z) * ENNReal.ofReal (S_ball.indicator Δ₁ z) := by
      intro z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hnz_lo : 3 / 8 < ‖z‖ := by
        have htri : ‖z₀‖ - ‖z‖ ≤ ‖z - z₀‖ := by
          rw [norm_sub_rev z z₀]; exact norm_sub_norm_le z₀ z
        linarith [hz₀_norm]
      have hnz_hi : ‖z‖ < 5 / 8 := by
        have htri : ‖z‖ - ‖z₀‖ ≤ ‖z - z₀‖ := norm_sub_norm_le z z₀
        linarith [hz₀_norm]
      have hsq_lo : (9 / 64 : ℝ) < ‖z‖ ^ 2 := by nlinarith
      have hsq_hi : ‖z‖ ^ 2 < (25 / 64 : ℝ) := by nlinarith
      have hz_in_S : z ∈ S_ball := ⟨by linarith, by linarith⟩
      rw [indicator_of_mem hz_in_S, ← ENNReal.ofReal_mul (hpdfM_pos z).le]
      refine ENNReal.ofReal_le_ofReal ?_
      have ha_ge1 : 1 ≤ c / ‖z‖ ^ 2 - 1 := by
        have hdiv : 2 ≤ c / ‖z‖ ^ 2 := by
          rw [le_div_iff₀ (by linarith)]
          linarith
        linarith
      have hΔ1_ge : (9 / 64 : ℝ) ≤ Δ₁ z := by
        dsimp only [Δ₁]
        have hsq1 : (1 : ℝ) ≤ (c / ‖z‖ ^ 2 - 1) ^ 2 := by nlinarith
        nlinarith
      have hdist_μ : ‖z - μ‖ ≤ R := by
        have htri : ‖z - μ‖ ≤ ‖z - z₀‖ + ‖z₀ - μ‖ := by
          calc ‖z - μ‖ = ‖(z - z₀) + (z₀ - μ)‖ := by abel_nf
            _ ≤ ‖z - z₀‖ + ‖z₀ - μ‖ := norm_add_le _ _
        dsimp only [R]; linarith
      have hexp_ge : Real.exp (-R ^ 2 / 2) ≤ Real.exp (-‖z - μ‖ ^ 2 / 2) := by
        refine Real.exp_le_exp.mpr ?_
        have hsqR : ‖z - μ‖ ^ 2 ≤ R ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hdist_μ 2
        linarith
      have hpdf_ge : (2 * Real.pi) ^ (-(K : ℝ) / 2) * Real.exp (-R ^ 2 / 2) ≤ pdfM z :=
        mul_le_mul_of_nonneg_left hexp_ge (by positivity)
      dsimp only [c_low]
      rw [mul_comm (9 / 64 : ℝ)]
      exact mul_le_mul hpdf_ge hΔ1_ge (by norm_num) (hpdfM_pos z).le
    have hle1 : (∫⁻ _ in U_ball, ENNReal.ofReal c_low) ≤
        ∫⁻ z in U_ball, ENNReal.ofReal (pdfM z) * ENNReal.ofReal (S_ball.indicator Δ₁ z) :=
      setLIntegral_mono' Metric.isOpen_ball.measurableSet hpt_U
    have hle2 : (∫⁻ z in U_ball, ENNReal.ofReal (pdfM z) * ENNReal.ofReal (S_ball.indicator Δ₁ z)) ≤
        ∫⁻ z, ((fun z => ENNReal.ofReal (pdfM z)) *
          fun z => ENNReal.ofReal (S_ball.indicator Δ₁ z)) z :=
      setLIntegral_le_lintegral _ _
    rw [setLIntegral_const] at hle1
    have hpos_const : 0 < ENNReal.ofReal c_low * volume U_ball :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc_low_pos).ne' hU_pos.ne'
    exact lt_of_lt_of_le hpos_const (le_trans hle1 hle2)
  have hnn_Δ₂ : 0 ≤ ∫ z, S_ball.indicator Δ₂ z ∂M := by
    have hg_lt : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin K))),
        ENNReal.ofReal (pdfM z) < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
    let F₂ : EuclideanSpace ℝ (Fin K) → ℝ := fun z => S_ball.indicator Δ₂ z * pdfM z
    have hF₂_int : Integrable F₂ volume := by
      have h1 := hint_Δ₂
      rw [hM_wd, integrable_withDensity_iff hpdfM_meas.ennreal_ofReal hg_lt] at h1
      refine h1.congr (ae_of_all _ fun z => ?_)
      dsimp only [F₂]
      rw [ENNReal.toReal_ofReal (hpdfM_pos z).le]
    have hM_int_eq : (∫ z, S_ball.indicator Δ₂ z ∂M) = ∫ z, F₂ z ∂volume := by
      rw [hM_wd, integral_withDensity_eq_integral_toReal_smul hpdfM_meas.ennreal_ofReal hg_lt]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      dsimp only [F₂]
      rw [ENNReal.toReal_ofReal (hpdfM_pos z).le, smul_eq_mul, mul_comm]
    have hmp_neg : MeasurePreserving (MeasurableEquiv.neg (EuclideanSpace ℝ (Fin K))) volume volume :=
      Measure.measurePreserving_neg volume
    have hneg_eq : (∫ z, F₂ (-z) ∂volume) = ∫ z, F₂ z ∂volume :=
      hmp_neg.integral_comp' F₂
    have hF₂_neg_int : Integrable (fun z => F₂ (-z)) volume :=
      (hmp_neg.integrable_comp_emb (MeasurableEquiv.neg _).measurableEmbedding).mpr hF₂_int
    have hsum_int : (∫ z, (F₂ z + F₂ (-z)) ∂volume) = 2 * ∫ z, F₂ z ∂volume := by
      rw [integral_add hF₂_int hF₂_neg_int, hneg_eq]
      ring
    have hpt_symm : ∀ z : EuclideanSpace ℝ (Fin K), 0 ≤ F₂ z + F₂ (-z) := by
      intro z
      have hS_symm : -z ∈ S_ball ↔ z ∈ S_ball := by
        simp [S_ball, norm_neg]
      by_cases hz : z ∈ S_ball
      · have hnz : -z ∈ S_ball := hS_symm.mpr hz
        dsimp only [F₂]
        rw [indicator_of_mem hz, indicator_of_mem hnz]
        have hΔ₂_odd : Δ₂ (-z) = -Δ₂ z := by
          dsimp only [Δ₂]
          rw [norm_neg, inner_neg_right]
          ring
        rw [hΔ₂_odd]
        have hfac : Δ₂ z * pdfM z + (-Δ₂ z) * pdfM (-z) =
            2 * (c / ‖z‖ ^ 2 - 1) * (⟪μ, z⟫ * (pdfM z - pdfM (-z))) := by
          dsimp only [Δ₂]; ring
        rw [hfac]
        have ha_pos : 0 < c / ‖z‖ ^ 2 - 1 := sub_pos.mpr ((one_lt_div hz.1).mpr hz.2)
        refine mul_nonneg (by positivity) ?_
        have hsq_diff : -‖z - μ‖ ^ 2 / 2 - (-‖-z - μ‖ ^ 2 / 2) = 2 * ⟪μ, z⟫ := by
          have h1 : ‖z - μ‖ ^ 2 = ‖z‖ ^ 2 - 2 * ⟪z, μ⟫ + ‖μ‖ ^ 2 := norm_sub_sq_real z μ
          have h2 : ‖-z - μ‖ ^ 2 = ‖z‖ ^ 2 + 2 * ⟪z, μ⟫ + ‖μ‖ ^ 2 := by
            have heq : -z - μ = -(z + μ) := by abel
            rw [heq, norm_neg, norm_add_sq_real]
          rw [h1, h2, real_inner_comm z μ]
          ring
        rcases le_or_gt 0 ⟪μ, z⟫ with hinner | hinner
        · have hexp_le : Real.exp (-‖-z - μ‖ ^ 2 / 2) ≤ Real.exp (-‖z - μ‖ ^ 2 / 2) :=
            Real.exp_le_exp.mpr (by linarith)
          have hpdf_diff : 0 ≤ pdfM z - pdfM (-z) := by
            dsimp only [pdfM]
            exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hexp_le (by positivity))
          exact mul_nonneg hinner hpdf_diff
        · have hexp_le : Real.exp (-‖z - μ‖ ^ 2 / 2) ≤ Real.exp (-‖-z - μ‖ ^ 2 / 2) :=
            Real.exp_le_exp.mpr (by linarith)
          have hpdf_diff : pdfM z - pdfM (-z) ≤ 0 := by
            dsimp only [pdfM]
            exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left hexp_le (by positivity))
          exact mul_nonneg_of_nonpos_of_nonpos hinner.le hpdf_diff
      · have hnz : -z ∉ S_ball := mt hS_symm.mp hz
        dsimp only [F₂]
        rw [indicator_of_notMem hz, indicator_of_notMem hnz, zero_mul, zero_mul, add_zero]
    have hnn_sum : 0 ≤ ∫ z, (F₂ z + F₂ (-z)) ∂volume := integral_nonneg hpt_symm
    rw [hM_int_eq]
    linarith
  have hdiff_int : (∫ x, wloss V θ (js V x) ∂N) - (∫ x, wloss V θ (jsPlus V x) ∂N) =
      (∫ z, S_ball.indicator Δ₁ z ∂M) + (∫ z, S_ball.indicator Δ₂ z ∂M) := by
    rw [← integral_sub hint_js hint_jsPlus,
      ← hmp_eB.integral_comp' (fun x => wloss V θ (js V x) - wloss V θ (jsPlus V x))]
    have hcongr : (fun z => wloss V θ (js V (eB z)) - wloss V θ (jsPlus V (eB z))) =
        fun z => S_ball.indicator Δ₁ z + S_ball.indicator Δ₂ z :=
      funext hdiff_pt
    rw [hcongr, integral_add hint_Δ₁ hint_Δ₂]
  linarith

end Hansen_PSE.Ch15
