import Hansen_PSE.Ch15.PositivePartDominance

/-! # ECON Chapter 28: Positive-Part Stein Shrinkage -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Real Matrix
open Hansen_PSE.Common Hansen_PSE.Ch15
open scoped ENNReal NNReal Topology Nat RealInnerProductSpace MatrixOrder

namespace Hansen_METRICS.Ch28

/-- The positive-part modification of the Stein rule with shrinkage constant `c`. -/
def positivePartStein {K : ℕ} (V : Matrix (Fin K) (Fin K) ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin K)) : EuclideanSpace ℝ (Fin K) :=
  max (1 - c / quadForm V x) 0 • x

private lemma continuous_positivePartStein {K : ℕ} {V : Matrix (Fin K) (Fin K) ℝ}
    (hV : V.PosDef) {c : ℝ} (hc : 0 < c) :
    Continuous (positivePartStein V c) := by
  obtain ⟨L, hLip⟩ := exists_lipschitzWith_gCap hV hc
  have hEq : positivePartStein V c = fun x => x - gCap V c x := by
    funext x
    unfold positivePartStein gCap
    by_cases hq : quadForm V x ≤ c
    · rw [ite_eq_left hq, sub_self]
      by_cases hx : x = 0
      · subst x
        simp
      · have hPos := quadForm_pos hV hx
        rw [max_eq_right (sub_nonpos.mpr ((one_le_div hPos).mpr hq)), zero_smul]
    · rw [ite_eq_right hq]
      have hPos := hc.trans (not_le.mp hq)
      rw [max_eq_left (sub_nonneg.mpr ((div_le_one hPos).mpr (not_le.mp hq).le)),
        sub_smul, one_smul]
  rw [hEq]
  exact continuous_id.sub hLip.continuous

/-- ECON Theorem 28.13.
For a positive shrinkage constant, taking the positive part strictly
reduces the Gaussian Stein rule's inverse-covariance weighted risk.
The proof uses the same Gaussian reflection as PSE Theorem 15.6. -/
theorem theorem_28_13 {K : ℕ} (hK : 3 ≤ K) {V : Matrix (Fin K) (Fin K) ℝ} (hV : V.PosDef)
    (θ : EuclideanSpace ℝ (Fin K)) {c : ℝ} (hc_pos : 0 < c) :
    let N := multivariateGaussian θ V
    Integrable (fun x => wloss V θ (positivePartStein V c x)) N ∧
      Integrable (fun x => wloss V θ (stein V c x)) N ∧
      (∫ x, wloss V θ (positivePartStein V c x) ∂N) < ∫ x, wloss V θ (stein V c x) ∂N := by
  classical
  intro N
  have hint_js : Integrable (fun x => wloss V θ (stein V c x)) N :=
    (theorem_15_3 hK hV θ c).1.2.2
  have hint_jsPlus : Integrable (fun x => wloss V θ (positivePartStein V c x)) N := by
    have hcont_loss : Continuous (fun x => wloss V θ (positivePartStein V c x)) := by
      unfold wloss quadForm
      exact ((continuous_positivePartStein hV hc_pos).sub continuous_const).inner
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) V⁻¹).continuous.comp
          ((continuous_positivePartStein hV hc_pos).sub continuous_const))
    have hdom : Integrable (fun x => wloss V θ (stein V c x) + quadForm V θ) N :=
      hint_js.fun_add (integrable_const (quadForm V θ))
    refine hdom.mono' hcont_loss.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    have hw_nn : 0 ≤ wloss V θ (positivePartStein V c x) := quadForm_nonneg hV _
    rw [Real.norm_eq_abs, abs_of_nonneg hw_nn]
    by_cases h1 : 0 ≤ 1 - c / quadForm V x
    · have heq : positivePartStein V c x = stein V c x := by
        unfold positivePartStein stein
        rw [max_eq_left h1]
      rw [heq]
      linarith [quadForm_nonneg hV θ]
    · have hle0 : 1 - c / quadForm V x ≤ 0 := (not_le.mp h1).le
      have heq0 : positivePartStein V c x = 0 := by
        unfold positivePartStein
        rw [max_eq_right hle0, zero_smul]
      have hw0 : wloss V θ 0 = quadForm V θ := by
        unfold wloss quadForm
        rw [zero_sub, map_neg, inner_neg_left, inner_neg_right, neg_neg]
      rw [heq0, hw0]
      have hw_js : 0 ≤ wloss V θ (stein V c x) := quadForm_nonneg hV (stein V c x - θ)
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
      wloss V θ (stein V c (eB z)) - wloss V θ (positivePartStein V c (eB z)) =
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
      have hjsP_z : positivePartStein V c (eB z) = 0 := by
        unfold positivePartStein
        rw [hQ_eB, max_eq_right hneg, zero_smul]
      have hLA_js : LA (stein V c (eB z) - θ) = (1 - c / ‖z‖ ^ 2) • z - μ := by
        unfold stein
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
        unfold positivePartStein stein
        simp
      · have hz_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz0)
        have hz_ge : c ≤ ‖z‖ ^ 2 := not_lt.mp fun hlt => hzS ⟨hz_pos, hlt⟩
        have h1_nn : 0 ≤ 1 - c / ‖z‖ ^ 2 := sub_nonneg.mpr ((div_le_one hz_pos).mpr hz_ge)
        have heq_est : positivePartStein V c (eB z) = stein V c (eB z) := by
          unfold positivePartStein stein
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
    let z₀ : EuclideanSpace ℝ (Fin K) :=
      (Real.sqrt c / 2) • EuclideanSpace.single k0 (1 : ℝ)
    have hz₀_norm : ‖z₀‖ = Real.sqrt c / 2 := by
      simp [z₀, norm_smul]
    have hz₀ : z₀ ∈ S_ball := by
      change 0 < ‖z₀‖ ^ 2 ∧ ‖z₀‖ ^ 2 < c
      rw [hz₀_norm, div_pow, Real.sq_sqrt hc_pos.le]
      constructor <;> linarith
    have hS_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin K))) S_ball :=
      hS_open.measure_pos volume ⟨z₀, hz₀⟩
    have hMeas : Measurable (fun z => ENNReal.ofReal (pdfM z) *
        ENNReal.ofReal (S_ball.indicator Δ₁ z)) :=
      hpdfM_meas.ennreal_ofReal.mul
        ((Measurable.indicator (by dsimp only [Δ₁]; fun_prop) hS_meas).ennreal_ofReal)
    simp only [Pi.mul_apply, lintegral_pos_iff_support hMeas]
    refine hS_pos.trans_le (measure_mono ?_)
    intro z hz
    have hzPos : 0 < ‖z‖ ^ 2 := hz.1
    have haPos : 0 < c / ‖z‖ ^ 2 - 1 := sub_pos.mpr ((one_lt_div hzPos).mpr hz.2)
    have hDeltaPos : 0 < Δ₁ z := mul_pos (sq_pos_of_pos haPos) hzPos
    change ENNReal.ofReal (pdfM z) * ENNReal.ofReal (S_ball.indicator Δ₁ z) ≠ 0
    rw [indicator_of_mem hz]
    exact (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (hpdfM_pos z)).ne'
      (ENNReal.ofReal_pos.mpr hDeltaPos).ne').ne'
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
  have hdiff_int : (∫ x, wloss V θ (stein V c x) ∂N) - (∫ x, wloss V θ (positivePartStein V c x) ∂N) =
      (∫ z, S_ball.indicator Δ₁ z ∂M) + (∫ z, S_ball.indicator Δ₂ z ∂M) := by
    rw [← integral_sub hint_js hint_jsPlus,
      ← hmp_eB.integral_comp' (fun x => wloss V θ (stein V c x) - wloss V θ (positivePartStein V c x))]
    have hcongr : (fun z => wloss V θ (stein V c (eB z)) - wloss V θ (positivePartStein V c (eB z))) =
        fun z => S_ball.indicator Δ₁ z + S_ball.indicator Δ₂ z :=
      funext hdiff_pt
    rw [hcongr, integral_add hint_Δ₁ hint_Δ₂]
  linarith


end Hansen_METRICS.Ch28
