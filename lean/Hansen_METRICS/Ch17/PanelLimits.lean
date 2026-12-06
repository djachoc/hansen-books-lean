import Hansen_METRICS.Ch17.Within
import Hansen_METRICS.Ch06.AsymptoticReview
import Hansen_PSE.Ch10.AsymptoticNormalityAndVariance
import StatLean.AsymptoticStatistics.ForMathlib.GaussianMGF
import Mathlib.Probability.StrongLaw
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Tactic

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Hansen_PSE.Common
open scoped ENNReal NNReal Topology Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch17

private theorem matrix_iid_average {Ω Ζ a b : Type*} [MeasurableSpace Ω] [MeasurableSpace Ζ]
    [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ℕ → Ω → Ζ} (hZ : ∀ i, Measurable (Z i))
    (hIndep : iIndepFun Z μ) (hIdent : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    (f : Ζ → Matrix a b ℝ) (hf : Measurable f) (hInt : Integrable (f ∘ Z 0) μ) :
    TendstoInMeasure μ (fun (n : ℕ) ω =>
      (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, f (Z i ω)) atTop (fun _ => ∫ ω, f (Z 0 ω) ∂μ) := by
  let G := fun i => f ∘ Z i
  have hi : iIndepFun G μ := hIndep.comp (fun _ => f) (fun _ => hf)
  have hid : ∀ i, IdentDistrib (G i) (G 0) μ μ := fun i => (hIdent i).comp hf
  apply tendstoInMeasure_of_tendsto_ae
  · intro n
    exact ((Finset.measurable_sum _ fun i _ => hf.comp (hZ i)).const_smul
      ((n : ℝ)⁻¹)).aestronglyMeasurable
  · exact strong_law_ae G hInt (fun _ _ h => hi.indepFun h) hid

private theorem matrix_inv_measurable {k : ℕ} :
    Measurable (fun A : Matrix (Fin k) (Fin k) ℝ => A⁻¹) := by
  simp_rw [Matrix.inv_def, Ring.inverse_eq_inv]
  exact continuous_id.matrix_det.measurable.inv.smul continuous_id.matrix_adjugate.measurable

private theorem iid_score_limit {Ω Ζ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ζ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ℕ → Ω → Ζ}
    (hIndep : iIndepFun Z μ) (hIdent : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    {ℓ : ℕ} (score : Ζ → EuclideanSpace ℝ (Fin ℓ)) (hScore : Measurable score)
    (hL : MemLp (score ∘ Z 0) 2 μ) (hMean : (∫ ω, score (Z 0 ω) ∂μ) = 0) :
    let V := covMatrix (score ∘ Z 0) μ
    V.PosSemidef ∧
    TendstoInDistribution (fun (n : ℕ) ω =>
      (Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n, score (Z i ω)) atTop
      (id : EuclideanSpace ℝ (Fin ℓ) → _) (fun _ => μ) (multivariateGaussian 0 V) := by
  intro V
  let G := fun i => score ∘ Z i
  have hi : iIndepFun G μ := hIndep.comp (fun _ => score) (fun _ => hScore)
  have hid : ∀ i, IdentDistrib (G i) (G 0) μ μ := fun i => (hIdent i).comp hScore
  have hLaw : HasLaw (id : EuclideanSpace ℝ (Fin ℓ) → _)
      (multivariateGaussian 0 V) (multivariateGaussian 0 V) :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have hh := Ch06.result_6_4_singular_covariance_clt hi hid hL hLaw
  refine ⟨hh.1, ?_⟩
  have h0 : (∫ ω, G 0 ω ∂μ) = 0 := hMean
  have H := hh.2
  rw [h0] at H
  simpa only [nsmul_zero, sub_zero, G, Function.comp_apply] using H

private theorem score_times_matrix_limit {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℓ k : ℕ}
    {S : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)} {V : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hV : V.PosSemidef)
    (hS : TendstoInDistribution S atTop (id : EuclideanSpace ℝ (Fin ℓ) → _)
      (fun _ => μ) (multivariateGaussian 0 V))
    {A : ℕ → Ω → Matrix (Fin k) (Fin ℓ) ℝ} {L : Matrix (Fin k) (Fin ℓ) ℝ}
    (hA : TendstoInMeasure μ A atTop (fun _ => L)) (hAm : ∀ n, AEMeasurable (A n) μ) :
    TendstoInDistribution (fun n ω => WithLp.toLp 2 ((A n ω) *ᵥ (S n ω).ofLp)) atTop
      (id : EuclideanSpace ℝ (Fin k) → _) (fun _ => μ) (multivariateGaussian 0 (L * V * Lᵀ)) := by
  let F := fun p : EuclideanSpace ℝ (Fin ℓ) × Matrix (Fin k) (Fin ℓ) ℝ =>
    WithLp.toLp 2 (p.2 *ᵥ p.1.ofLp)
  have hF : Continuous F := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)).comp
    change Continuous (fun p : EuclideanSpace ℝ (Fin ℓ) × Matrix (Fin k) (Fin ℓ) ℝ =>
      fun a => ∑ b, p.2 a b * p.1.ofLp b)
    fun_prop
  have h := hS.continuous_comp_prodMk_of_tendstoInMeasure_const hF hA hAm
  refine ⟨h.forall_aemeasurable, measurable_id.aemeasurable, ?_⟩
  have he : (multivariateGaussian 0 V).map (fun w => F (id w, L)) =
      multivariateGaussian 0 (L * V * Lᵀ) := by
    change (multivariateGaussian 0 V).map (matrixToEuclideanCLMRect L) = _
    rw [multivariateGaussian_map_rectangular L 0 hV, map_zero]
  have hμ : (⟨(multivariateGaussian 0 V).map (fun w => F (id w, L)),
        ⟨by rw [Measure.map_apply_of_aemeasurable h.aemeasurable_limit MeasurableSet.univ,
          Set.preimage_univ, measure_univ]⟩⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin k))) =
      ⟨multivariateGaussian 0 (L * V * Lᵀ), inferInstance⟩ := Subtype.ext he
  have ht := h.tendsto
  rw [hμ] at ht
  simpa only [Measure.map_id] using ht

def matrixMean {Ω a b : Type*} [Fintype a] [Fintype b]
    (G : ℕ → Ω → Matrix a b ℝ) (n : ℕ) (ω : Ω) : Matrix a b ℝ :=
  (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, G i ω

def vectorMean {Ω : Type*} {k : ℕ}
    (S : ℕ → Ω → EuclideanSpace ℝ (Fin k)) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin k) :=
  (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, S i ω

def feEstimatorErrorRepresentation {Ω : Type*} {k : ℕ}
    (G : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ) (S : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (β : EuclideanSpace ℝ (Fin k)) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin k) :=
  let Q := matrixMean G n ω
  WithLp.toLp 2 (Q⁻¹ *ᵥ (Q *ᵥ β.ofLp + (vectorMean S n ω).ofLp))

private theorem sqrt_mul_nat_inv (n : ℕ) :
    Real.sqrt (n : ℝ) * (n : ℝ)⁻¹ = (Real.sqrt (n : ℝ))⁻¹ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hh := Real.sq_sqrt hn'.le
    field_simp [hn'.ne', (Real.sqrt_pos.mpr hn').ne']
    nlinarith

def normalEquations {Ω : Type*} {k : ℕ}
    (G : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ)
    (U : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (β : EuclideanSpace ℝ (Fin k)) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 ((G n ω)⁻¹ *ᵥ (G n ω *ᵥ β.ofLp + (U n ω).ofLp))

private theorem normalEquations_limit {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {k : ℕ}
    (G : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ)
    (U S : ℕ → Ω → EuclideanSpace ℝ (Fin k)) (β : EuclideanSpace ℝ (Fin k))
    (Q V : Matrix (Fin k) (Fin k) ℝ)
    (hQ : Q.PosDef) (hV : V.PosSemidef)
    (hG : TendstoInMeasure μ G atTop (fun _ => Q))
    (hGm : ∀ n, Measurable (G n)) (hU : ∀ n, Measurable (U n))
    (hScale : ∀ n ω, S n ω = Real.sqrt (n : ℝ) • U n ω)
    (hS : TendstoInDistribution S atTop (id : EuclideanSpace ℝ (Fin k) → _)
      (fun _ => μ) (multivariateGaussian 0 V)) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n • (normalEquations G U β n ω - β))
      atTop (id : EuclideanSpace ℝ (Fin k) → _) (fun _ => μ) (multivariateGaussian 0 (Q⁻¹ * V * Q⁻¹)) := by
  let W := fun (n : ℕ) ω => WithLp.toLp 2 ((G n ω)⁻¹ *ᵥ (S n ω).ofLp)
  let Y := fun (n : ℕ) ω => Real.sqrt n • (normalEquations G U β n ω - β)
  have hInv := Hansen_PSE.Ch10.tendstoInMeasure_matrix_inv
    ((Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit) hG
  have hW := score_times_matrix_limit hV hS hInv
    (fun n => (matrix_inv_measurable.comp (hGm n)).aemeasurable)
  have hQinv_symm : Q⁻¹ᵀ = Q⁻¹ := by
    simpa only [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hQ.inv.isHermitian
  rw [hQinv_symm] at hW
  have hdet : TendstoInMeasure μ (fun n ω => (G n ω).det) atTop (fun _ => Q.det) :=
    Hansen_PSE.Common.tendstoInMeasure_comp_continuousAt_const continuous_id.matrix_det.continuousAt hG
  have hEq {n : ℕ} (hn : 0 < n) (ω : Ω) (hOk : IsUnit (G n ω).det) : Y n ω = W n ω := by
    have hS' := hScale n ω
    dsimp only [Y, normalEquations, W]
    change Real.sqrt (n : ℝ) •
      (WithLp.toLp 2 ((G n ω)⁻¹ *ᵥ (G n ω *ᵥ β.ofLp + (U n ω).ofLp)) - β) =
        WithLp.toLp 2 ((G n ω)⁻¹ *ᵥ (S n ω).ofLp)
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec β.ofLp, Matrix.nonsing_inv_mul _ hOk,
      Matrix.one_mulVec, hS']
    change Real.sqrt (n : ℝ) • (β + WithLp.toLp 2 ((G n ω)⁻¹ *ᵥ (U n ω).ofLp) - β) = _
    rw [add_sub_cancel_left]
    apply (WithLp.equiv 2 (Fin k → ℝ)).injective
    change Real.sqrt (n : ℝ) • ((G n ω)⁻¹ *ᵥ (U n ω).ofLp) =
      (G n ω)⁻¹ *ᵥ (Real.sqrt (n : ℝ) • U n ω).ofLp
    rw [WithLp.ofLp_smul, Matrix.mulVec_smul]
  have hm (n : ℕ) : AEMeasurable (Y n) μ := by
    have hGM := hGm n
    have hUM := hU n
    have hInvm := matrix_inv_measurable.comp hGM
    apply Measurable.aemeasurable
    dsimp only [Y, normalEquations]
    change Measurable (fun ω => Real.sqrt (n : ℝ) •
      (WithLp.toLp 2 ((G n ω)⁻¹ *ᵥ (G n ω *ᵥ β.ofLp + (U n ω).ofLp)) - β))
    have hPi : Measurable (fun ω => fun a =>
        ∑ b, ((G n ω)⁻¹) a b * ((∑ j, (G n ω) b j * β.ofLp j) + (U n ω).ofLp b)) := by
      exact measurable_pi_iff.mpr fun a => Finset.measurable_sum _ fun b _ =>
        ((measurable_pi_apply b).comp ((measurable_pi_apply a).comp hInvm)).mul
          ((Finset.measurable_sum _ fun j _ =>
            (((measurable_pi_apply j).comp ((measurable_pi_apply b).comp hGM)).mul_const
              (β.ofLp j))).add ((PiLp.continuous_apply 2 _ b).measurable.comp hUM))
    change Measurable ((Real.sqrt (n : ℝ)) • (fun ω =>
      WithLp.toLp 2 ((G n ω)⁻¹ *ᵥ (G n ω *ᵥ β.ofLp + (U n ω).ofLp)) - β))
    exact (((PiLp.continuous_toLp 2 _).measurable.comp hPi).sub measurable_const).const_smul _
  apply tendstoInDistribution_of_tendstoInMeasure_sub Y id hW _ hm
  rw [tendstoInMeasure_iff_norm]
  intro ε hε

  have hbad := (tendstoInMeasure_iff_norm.mp hdet) (Q.det / 2) (half_pos hQ.det_pos)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbad
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  refine measure_mono fun ω hω => ?_
  by_contra hc
  have hClose : |(G n ω).det - Q.det| < Q.det / 2 := by
    simpa only [Set.mem_ofPred_eq, Real.norm_eq_abs, not_le] using hc
  have hPos : 0 < (G n ω).det := by linarith [(abs_lt.mp hClose).1, hQ.det_pos]
  have he : Y n ω = W n ω := hEq hn ω (isUnit_iff_ne_zero.mpr hPos.ne')
  change ε ≤ ‖Y n ω - W n ω - 0‖ at hω
  simp only [he, sub_self, norm_zero, not_le.mpr hε] at hω

private theorem finite_panel_fe_limit {Ω Ζ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ζ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ℕ → Ω → Ζ}
    (hZ : ∀ i, Measurable (Z i))
    (hIndep : iIndepFun Z μ) (hIdent : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    {k : ℕ} (gram : Ζ → Matrix (Fin k) (Fin k) ℝ)
    (hGram : Measurable gram) (hGramInt : Integrable (gram ∘ Z 0) μ)
    (hQ : (∫ ω, gram (Z 0 ω) ∂μ).PosDef)
    (score : Ζ → EuclideanSpace ℝ (Fin k)) (hScore : Measurable score)
    (hScoreL2 : MemLp (score ∘ Z 0) 2 μ) (hScoreMean : (∫ ω, score (Z 0 ω) ∂μ) = 0)
    (β : EuclideanSpace ℝ (Fin k)) :
    let Q := ∫ ω, gram (Z 0 ω) ∂μ
    let V := covMatrix (score ∘ Z 0) μ
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n •
      (feEstimatorErrorRepresentation (fun i => gram ∘ Z i) (fun i => score ∘ Z i) β n ω - β))
      atTop (id : EuclideanSpace ℝ (Fin k) → _) (fun _ => μ) (multivariateGaussian 0 (Q⁻¹ * V * Q⁻¹)) := by
  intro Q V
  let G := matrixMean (fun i => gram ∘ Z i)
  let U := vectorMean (fun i => score ∘ Z i)
  let S := fun (n : ℕ) ω => (Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n, score (Z i ω)
  have hG : TendstoInMeasure μ G atTop (fun _ => Q) :=
    matrix_iid_average hZ hIndep hIdent gram hGram hGramInt
  have hGm (n : ℕ) : Measurable (G n) := by
    dsimp [G, matrixMean]
    exact (Finset.measurable_sum _ fun i _ => hGram.comp (hZ i)).const_smul ((n : ℝ)⁻¹)
  have hU (n : ℕ) : Measurable (U n) := by
    dsimp [U, vectorMean]
    exact (Finset.measurable_sum _ fun i _ => hScore.comp (hZ i)).const_smul ((n : ℝ)⁻¹)
  obtain ⟨hV, hS⟩ := iid_score_limit hIndep hIdent score hScore hScoreL2 hScoreMean
  have hScale (n : ℕ) (ω : Ω) : S n ω = Real.sqrt (n : ℝ) • U n ω := by
    dsimp [S, U, vectorMean]
    rw [smul_smul, sqrt_mul_nat_inv]
  exact normalEquations_limit G U S β Q V hQ hV hG hGm hU hScale hS

/-- ECON Assumption 17.2. Independent balanced-panel units have finite
fourth moments and cross-period regressor-error orthogonality. The population
within Gram identifies the slope. -/
structure Assumption17_2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {T k : ℕ} (Z : ℕ → Ω → Matrix (Fin T) (Fin k) ℝ × (Fin T → ℝ)) : Prop where
  count : 2 ≤ T
  measurable_data : ∀ i, Measurable (Z i)
  independent : iIndepFun Z P
  identical : ∀ i, IdentDistrib (Z i) (Z 0) P P
  regressors_fourth : ∀ t a, MemLp (fun ω => (Z 0 ω).1 t a) 4 P
  errors_fourth : ∀ t, MemLp (fun ω => (Z 0 ω).2 t) 4 P
  orthogonal : ∀ s t a, (∫ ω, (Z 0 ω).1 s a * (Z 0 ω).2 t ∂P) = 0
  gram_posDef :
    (∫ ω, (withinOp T * (Z 0 ω).1)ᵀ * (withinOp T * (Z 0 ω).1) ∂P).PosDef

/-- ECON Assumption 17.3. Independent unbalanced-panel units include the
observation mask. The error is centered conditionally on regressors and the
mask, including the latter's random contribution to the unit size. -/
structure Assumption17_3 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {T k : ℕ} (Z : ℕ → Ω → (Fin T → Bool) × Matrix (Fin T) (Fin k) ℝ × (Fin T → ℝ)) : Prop where
  count : 2 ≤ T
  measurable_data : ∀ i, Measurable (Z i)
  independent : iIndepFun Z P
  identical : ∀ i, IdentDistrib (Z i) (Z 0) P P
  regressors_fourth : ∀ t a, MemLp (fun ω => (Z 0 ω).2.1 t a) 4 P
  errors_fourth : ∀ t, MemLp (fun ω => (Z 0 ω).2.2 t) 4 P
  orthogonal : ∀ t, P[fun ω => (Z 0 ω).2.2 t |
    MeasurableSpace.comap (fun ω => ((Z 0 ω).1, (Z 0 ω).2.1)) inferInstance] =ᵐ[P] 0
  gram_posDef :
    (∫ ω, let X := selectionWithin (Z 0 ω).1 * (Z 0 ω).2.1; Xᵀ * X ∂P).PosDef

/-- ECON Assumption 17.4. The balanced-panel instrument Gram is positive
definite, its cross Gram with the within regressors identifies the slope,
and the instruments are orthogonal to the errors across all observed periods. -/
structure Assumption17_4 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {T k ℓ : ℕ} (Z : ℕ → Ω →
      Matrix (Fin T) (Fin k) ℝ × Matrix (Fin T) (Fin ℓ) ℝ × (Fin T → ℝ)) : Prop where
  count : 2 ≤ T
  measurable_data : ∀ i, Measurable (Z i)
  independent : iIndepFun Z P
  identical : ∀ i, IdentDistrib (Z i) (Z 0) P P
  regressors_second : ∀ t a, MemLp (fun ω => (Z 0 ω).1 t a) 2 P
  instruments_fourth : ∀ t a, MemLp (fun ω => (Z 0 ω).2.1 t a) 4 P
  errors_fourth : ∀ t, MemLp (fun ω => (Z 0 ω).2.2 t) 4 P
  orthogonal : ∀ s t a, (∫ ω, (Z 0 ω).2.1 s a * (Z 0 ω).2.2 t ∂P) = 0
  instrument_gram_posDef :
    (∫ ω, let W := withinOp T * (Z 0 ω).2.1; Wᵀ * W ∂P).PosDef
  cross_rank : (∫ ω, (withinOp T * (Z 0 ω).2.1)ᵀ * (withinOp T * (Z 0 ω).1) ∂P).rank = k

private theorem mul_left_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T r k : ℕ} (A : Matrix (Fin r) (Fin T) ℝ) (X : Ω → Matrix (Fin T) (Fin k) ℝ)
    {s : ℝ≥0∞} (hX : ∀ t j, MemLp (fun ω => X ω t j) s P) (t : Fin r) (j : Fin k) :
    MemLp (fun ω => (A * X ω) t j) s P := by
  change MemLp (fun ω => ∑ u : Fin T, A t u * X ω u j) s P
  exact memLp_finsetSum _ fun u _ => (hX u j).const_mul (A t u)

private theorem cross_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T k ℓ : ℕ} (X : Ω → Matrix (Fin T) (Fin k) ℝ) (W : Ω → Matrix (Fin T) (Fin ℓ) ℝ)
    (hX : ∀ t j, MemLp (fun ω => X ω t j) 2 P)
    (hW : ∀ t j, MemLp (fun ω => W ω t j) 2 P) :
    Integrable (fun ω => (W ω)ᵀ * X ω) P := by
  let F : (Fin ℓ → Fin k → ℝ) →L[ℝ] Matrix (Fin ℓ) (Fin k) ℝ :=
    (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  have hI : Integrable (fun (ω : Ω) (a : Fin ℓ) (b : Fin k) =>
    ∑ t, W ω t a * X ω t b) P := by
    apply Integrable.of_eval
    intro a
    apply Integrable.of_eval
    intro b
    exact integrable_finsetSum _ fun t _ => (hW t a).integrable_mul (hX t b)
  exact F.integrable_comp hI

private theorem l2_mul_fourth {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 4 P) (hg : MemLp g 4 P) :
    MemLp (fun ω => f ω * g ω) 2 P := by
  let hH : ENNReal.HolderTriple 4 4 2 := ⟨by
    have h : (4 : ℝ≥0)⁻¹ + (4 : ℝ≥0)⁻¹ = (2 : ℝ≥0)⁻¹ := by norm_num
    simpa only [ENNReal.coe_add, ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
      ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat] using
        congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) h⟩
  exact hf.mul hg

private theorem observed_score_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T k : ℕ} (X : Ω → Matrix (Fin T) (Fin k) ℝ) (e : Ω → Fin T → ℝ)
    (hX : ∀ t j, MemLp (fun ω => X ω t j) 4 P)
    (he : ∀ t, MemLp (fun ω => e ω t) 4 P) :
    MemLp (fun ω => WithLp.toLp 2 ((X ω)ᵀ *ᵥ e ω)) 2 P := by
  apply MemLp.of_eval_piLp
  intro j
  change MemLp (fun ω => ∑ t : Fin T, X ω t j * e ω t) 2 P
  exact memLp_finsetSum _ fun t _ => l2_mul_fourth (hX t j) (he t)

private theorem transformed_error_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ} (A : Matrix (Fin T) (Fin T) ℝ) (e : Ω → Fin T → ℝ)
    {s : ℝ≥0∞} (he : ∀ t, MemLp (fun ω => e ω t) s P) (t : Fin T) :
    MemLp (fun ω => (A *ᵥ e ω) t) s P := by
  change MemLp (fun ω => ∑ u : Fin T, A t u * e ω u) s P
  exact memLp_finsetSum _ fun u _ => (he u).const_mul (A t u)

private theorem transformed_score_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {T k : ℕ} (A : Matrix (Fin T) (Fin T) ℝ)
    (X : Ω → Matrix (Fin T) (Fin k) ℝ) (e : Ω → Fin T → ℝ)
    (hX : ∀ t j, MemLp (fun ω => X ω t j) 4 P)
    (he : ∀ t, MemLp (fun ω => e ω t) 4 P)
    (h0 : ∀ s t a, (∫ ω, X ω s a * e ω t ∂P) = 0) :
    (∫ ω, WithLp.toLp 2 ((A * X ω)ᵀ *ᵥ (A *ᵥ e ω)) ∂P) = 0 := by
  let V := fun ω => WithLp.toLp 2 ((A * X ω)ᵀ *ᵥ (A *ᵥ e ω))
  have hI := (observed_score_memLp (fun ω => A * X ω) (fun ω => A *ᵥ e ω)
    (mul_left_memLp A X hX) (transformed_error_memLp A e he)).integrable one_le_two
  change (∫ ω, V ω ∂P) = 0
  ext a
  rw [eval_integral_piLp (fun j => hI.eval_piLp j)]
  change (∫ ω, ∑ r : Fin T, (∑ s : Fin T, A r s * X ω s a) *
    (∑ t : Fin T, A r t * e ω t) ∂P) = 0
  have hExpr (ω : Ω) : (∑ r : Fin T, (∑ s : Fin T, A r s * X ω s a) *
      (∑ t : Fin T, A r t * e ω t)) =
      ∑ r, ∑ s, ∑ t, (A r s * A r t) * (X ω s a * e ω t) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  simp_rw [hExpr]
  have hInt (r s t : Fin T) : Integrable (fun ω => (A r s * A r t) * (X ω s a * e ω t)) P :=
    ((l2_mul_fourth (hX s a) (he t)).integrable one_le_two).const_mul _
  rw [integral_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ =>
    integrable_finsetSum _ fun t _ => hInt r s t]
  simp_rw [integral_finsetSum _ (fun _ _ => integrable_finsetSum _ (fun _ _ => hInt _ _ _)),
    integral_finsetSum _ (fun _ _ => hInt _ _ _), integral_const_mul, h0, mul_zero, Finset.sum_const_zero]

/-- ECON Theorem 17.2. IID balanced panel units give the Gaussian fixed-effects

limit, retaining arbitrary within-unit covariance through the cluster score. -/
theorem theorem_17_2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T k : ℕ} (Z : ℕ → Ω → Matrix (Fin T) (Fin k) ℝ × (Fin T → ℝ))
    (h : Assumption17_2 P Z) (β : EuclideanSpace ℝ (Fin k)) :
    let G := fun i ω => (withinOp T * (Z i ω).1)ᵀ * (withinOp T * (Z i ω).1)
    let S := fun i ω => WithLp.toLp 2 ((withinOp T * (Z i ω).1)ᵀ *ᵥ (withinOp T *ᵥ (Z i ω).2))
    let Q := ∫ ω, G 0 ω ∂P
    let V := covMatrix (S 0) P
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n •
      (feEstimatorErrorRepresentation G S β n ω - β)) atTop
      (id : EuclideanSpace ℝ (Fin k) → _) (fun _ => P) (multivariateGaussian 0 (Q⁻¹ * V * Q⁻¹)) := by
  intro G S Q V
  let X := fun ω => (Z 0 ω).1
  let e := fun ω => (Z 0 ω).2
  let A := withinOp T
  let g : Matrix (Fin T) (Fin k) ℝ × (Fin T → ℝ) → Matrix (Fin k) (Fin k) ℝ :=
    fun z => (A * z.1)ᵀ * (A * z.1)
  let s : Matrix (Fin T) (Fin k) ℝ × (Fin T → ℝ) → EuclideanSpace ℝ (Fin k) :=
    fun z => WithLp.toLp 2 ((A * z.1)ᵀ *ᵥ (A *ᵥ z.2))
  have hg : Measurable g := by
    apply Continuous.measurable
    change Continuous (fun z : Matrix (Fin T) (Fin k) ℝ × (Fin T → ℝ) =>
      (A * z.1)ᵀ * (A * z.1))
    fun_prop
  have hs : Measurable s := by
    apply (PiLp.continuous_toLp 2 _).measurable.comp
    change Measurable (fun z : Matrix (Fin T) (Fin k) ℝ × (Fin T → ℝ) => fun a => ∑ t : Fin T,
      (∑ r : Fin T, A t r * z.1 r a) * (∑ r : Fin T, A t r * z.2 r))
    fun_prop
  have hX (t : Fin T) (j : Fin k) : MemLp (fun ω => X ω t j) 4 P := h.regressors_fourth t j
  have he (t : Fin T) : MemLp (fun ω => e ω t) 4 P := h.errors_fourth t
  have hXt2 := fun (t : Fin T) (j : Fin k) =>
    (mul_left_memLp A X hX t j).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
  have hGi : Integrable (g ∘ Z 0) P :=
    cross_integrable (fun ω => A * X ω) (fun ω => A * X ω) hXt2 hXt2
  have hS₂ : MemLp (s ∘ Z 0) 2 P :=
    observed_score_memLp (fun ω => A * X ω) (fun ω => A *ᵥ e ω)
      (mul_left_memLp A X hX) (transformed_error_memLp A e he)
  have hS₁ : (∫ ω, s (Z 0 ω) ∂P) = 0 := transformed_score_zero A X e hX he h.orthogonal
  exact finite_panel_fe_limit h.measurable_data h.independent h.identical g hg hGi h.gram_posDef s
    hs hS₂ hS₁ β

/-- ECON Theorem 17.2. Scaling a Gram matrix and its moment vector by the same
nonzero factor leaves the normal-equation solution unchanged. -/
theorem theorem_17_2_smul_inv_mulVec_smul {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (v : Fin k → ℝ) {c : ℝ} (hc : c ≠ 0) :
    (c • A)⁻¹ *ᵥ (c • v) = A⁻¹ *ᵥ v := by
  by_cases hA : IsUnit A.det
  · have hinv : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
      apply Matrix.inv_eq_left_inv
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul,
        Matrix.nonsing_inv_mul _ hA]
    rw [hinv, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hc,
      one_smul]
  · have hA' : ¬ IsUnit (c • A).det := by
      rw [Matrix.det_smul]
      intro h
      apply hA
      rw [isUnit_iff_ne_zero] at h ⊢
      intro h0
      exact h (by rw [h0, mul_zero])
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hA, Matrix.nonsing_inv_apply_not_isUnit _ hA']
    simp

/-- ECON Theorem 17.2. The centred representation used in `theorem_17_2` is the
fixed-effects estimator computed from the observed outcomes
`Y_i = X_i β + u_i 1 + ε_i`, for arbitrary unit effects `u_i`. -/
theorem theorem_17_2_fe_estimator {Ω : Type*} {T k : ℕ}
    (Z : ℕ → Ω → Matrix (Fin T) (Fin k) ℝ × (Fin T → ℝ)) (u : ℕ → Ω → ℝ)
    (β : EuclideanSpace ℝ (Fin k)) (n : ℕ) (hn : 0 < n) (ω : Ω) :
    let G := fun i ω => (withinOp T * (Z i ω).1)ᵀ * (withinOp T * (Z i ω).1)
    let S := fun i ω => WithLp.toLp 2 ((withinOp T * (Z i ω).1)ᵀ *ᵥ (withinOp T *ᵥ (Z i ω).2))
    let Y := fun i ω => (Z i ω).1 *ᵥ β.ofLp + u i ω • (fun _ => (1 : ℝ)) + (Z i ω).2
    feEstimatorErrorRepresentation G S β n ω =
      WithLp.toLp 2 ((∑ i ∈ Finset.range n, G i ω)⁻¹ *ᵥ
        ∑ i ∈ Finset.range n, (withinOp T * (Z i ω).1)ᵀ *ᵥ (withinOp T *ᵥ Y i ω)) := by
  intro G S Y
  have hc : ((n : ℝ)⁻¹) ≠ 0 := inv_ne_zero (by exact_mod_cast hn.ne')
  have hY (i : ℕ) : (withinOp T * (Z i ω).1)ᵀ *ᵥ (withinOp T *ᵥ Y i ω) =
      G i ω *ᵥ β.ofLp + (S i ω).ofLp := by
    simp only [Y]
    rw [result_17_8_elimination_individual_effect_within]
    simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, G, S]
  have hsum (s : Finset ℕ) (b : Fin k → ℝ) :
      (∑ i ∈ s, G i ω) *ᵥ b = ∑ i ∈ s, G i ω *ᵥ b := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_mulVec, ih]
  have hS : (vectorMean S n ω).ofLp = (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, (S i ω).ofLp := by
    simp only [vectorMean, WithLp.ofLp_smul, WithLp.ofLp_sum]
  simp only [feEstimatorErrorRepresentation, matrixMean]
  rw [hS, Finset.sum_congr rfl (fun i _ => hY i), Finset.sum_add_distrib, ← hsum,
    Matrix.smul_mulVec, ← smul_add, theorem_17_2_smul_inv_mulVec_smul _ _ hc]

/-- ECON Theorem 17.2. The transformed cluster score has mean zero when the
regressors and errors are square integrable and orthogonal, given an integrable
score. -/
private theorem transformed_score_zero_l2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {T k : ℕ} (A : Matrix (Fin T) (Fin T) ℝ)
    (X : Ω → Matrix (Fin T) (Fin k) ℝ) (e : Ω → Fin T → ℝ)
    (hX : ∀ t j, MemLp (fun ω => X ω t j) 2 P)
    (he : ∀ t, MemLp (fun ω => e ω t) 2 P)
    (hI : Integrable (fun ω => WithLp.toLp 2 ((A * X ω)ᵀ *ᵥ (A *ᵥ e ω))) P)
    (h0 : ∀ s t a, (∫ ω, X ω s a * e ω t ∂P) = 0) :
    (∫ ω, WithLp.toLp 2 ((A * X ω)ᵀ *ᵥ (A *ᵥ e ω)) ∂P) = 0 := by
  ext a
  rw [eval_integral_piLp (fun j => hI.eval_piLp j)]
  change (∫ ω, ∑ r : Fin T, (∑ s : Fin T, A r s * X ω s a) *
    (∑ t : Fin T, A r t * e ω t) ∂P) = 0
  have hExpr (ω : Ω) : (∑ r : Fin T, (∑ s : Fin T, A r s * X ω s a) *
      (∑ t : Fin T, A r t * e ω t)) =
      ∑ r, ∑ s, ∑ t, (A r s * A r t) * (X ω s a * e ω t) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  simp_rw [hExpr]
  have hInt (r s t : Fin T) : Integrable (fun ω => (A r s * A r t) * (X ω s a * e ω t)) P :=
    ((hX s a).integrable_mul (he t)).const_mul _
  rw [integral_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ =>
    integrable_finsetSum _ fun t _ => hInt r s t]
  simp_rw [integral_finsetSum _ (fun _ _ => integrable_finsetSum _ (fun _ _ => hInt _ _ _)),
    integral_finsetSum _ (fun _ _ => hInt _ _ _), integral_const_mul, h0, mul_zero,
    Finset.sum_const_zero]

/-- ECON Theorem 17.2. The fixed-effects limit under second moments only:
square-integrable regressors and errors and a square-integrable cluster score
`Ẋᵢ'εᵢ` (the remark's weakening of parts 5 and 6 of Assumption 17.2). -/
theorem theorem_17_2_second_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T k : ℕ} (Z : ℕ → Ω → Matrix (Fin T) (Fin k) ℝ × (Fin T → ℝ))
    (hZ : ∀ i, Measurable (Z i)) (hIndep : iIndepFun Z P)
    (hIdent : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    (hX : ∀ t a, MemLp (fun ω => (Z 0 ω).1 t a) 2 P)
    (he : ∀ t, MemLp (fun ω => (Z 0 ω).2 t) 2 P)
    (hScore : MemLp (fun ω => WithLp.toLp 2
      ((withinOp T * (Z 0 ω).1)ᵀ *ᵥ (withinOp T *ᵥ (Z 0 ω).2))) 2 P)
    (hOrth : ∀ s t a, (∫ ω, (Z 0 ω).1 s a * (Z 0 ω).2 t ∂P) = 0)
    (hQ : (∫ ω, (withinOp T * (Z 0 ω).1)ᵀ * (withinOp T * (Z 0 ω).1) ∂P).PosDef)
    (β : EuclideanSpace ℝ (Fin k)) :
    let G := fun i ω => (withinOp T * (Z i ω).1)ᵀ * (withinOp T * (Z i ω).1)
    let S := fun i ω => WithLp.toLp 2 ((withinOp T * (Z i ω).1)ᵀ *ᵥ (withinOp T *ᵥ (Z i ω).2))
    let Q := ∫ ω, G 0 ω ∂P
    let V := covMatrix (S 0) P
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n •
      (feEstimatorErrorRepresentation G S β n ω - β)) atTop
      (id : EuclideanSpace ℝ (Fin k) → _) (fun _ => P) (multivariateGaussian 0 (Q⁻¹ * V * Q⁻¹)) := by
  intro G S Q V
  let A := withinOp T
  let g : Matrix (Fin T) (Fin k) ℝ × (Fin T → ℝ) → Matrix (Fin k) (Fin k) ℝ :=
    fun z => (A * z.1)ᵀ * (A * z.1)
  let s : Matrix (Fin T) (Fin k) ℝ × (Fin T → ℝ) → EuclideanSpace ℝ (Fin k) :=
    fun z => WithLp.toLp 2 ((A * z.1)ᵀ *ᵥ (A *ᵥ z.2))
  have hg : Measurable g := by
    apply Continuous.measurable
    change Continuous (fun z : Matrix (Fin T) (Fin k) ℝ × (Fin T → ℝ) =>
      (A * z.1)ᵀ * (A * z.1))
    fun_prop
  have hs : Measurable s := by
    apply (PiLp.continuous_toLp 2 _).measurable.comp
    change Measurable (fun z : Matrix (Fin T) (Fin k) ℝ × (Fin T → ℝ) => fun a => ∑ t : Fin T,
      (∑ r : Fin T, A t r * z.1 r a) * (∑ r : Fin T, A t r * z.2 r))
    fun_prop
  have hXt2 := mul_left_memLp A (fun ω => (Z 0 ω).1) hX
  have hGi : Integrable (g ∘ Z 0) P :=
    cross_integrable (fun ω => A * (Z 0 ω).1) (fun ω => A * (Z 0 ω).1) hXt2 hXt2
  have hS₁ : (∫ ω, s (Z 0 ω) ∂P) = 0 :=
    transformed_score_zero_l2 A (fun ω => (Z 0 ω).1) (fun ω => (Z 0 ω).2) hX he
      (hScore.integrable one_le_two) hOrth
  exact finite_panel_fe_limit hZ hIndep hIdent g hg hGi hQ s hs hScore hS₁ β

private theorem finite_selection_measurable {T : ℕ} :
    Measurable (selectionWithin : (Fin T → Bool) → Matrix (Fin T) (Fin T) ℝ) :=
  measurable_of_countable _

private theorem selection_coordinate_mul_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ} (mask : Ω → Fin T → Bool) (hm : Measurable mask)
    {f : Ω → ℝ} {p : ℝ≥0∞} (hf : MemLp f p P) (r t : Fin T) :
    MemLp (fun ω => selectionWithin (mask ω) r t * f ω) p P := by
  let C := ∑ m : Fin T → Bool, |selectionWithin m r t|
  have hA : Measurable (fun ω => selectionWithin (mask ω) r t) :=
    (measurable_pi_apply t).comp ((measurable_pi_apply r).comp (finite_selection_measurable.comp hm))
  have hProd := (hf.norm.const_mul C).mono'
    (hA.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  apply hProd
  refine Eventually.of_forall fun ω => ?_
  have hj : |selectionWithin (mask ω) r t| ≤ C :=
    Finset.single_le_sum (f := fun m : Fin T → Bool => |selectionWithin m r t|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ (mask ω))
  change ‖selectionWithin (mask ω) r t * f ω‖ ≤ C * ‖f ω‖
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hj (abs_nonneg _)

private theorem maskWithin_mul_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T k : ℕ} (mask : Ω → Fin T → Bool) (hm : Measurable mask)
    (X : Ω → Matrix (Fin T) (Fin k) ℝ) {p : ℝ≥0∞}
    (hX : ∀ t a, MemLp (fun ω => X ω t a) p P) (r : Fin T) (a : Fin k) :
    MemLp (fun ω => (selectionWithin (mask ω) * X ω) r a) p P := by
  change MemLp (fun ω => ∑ t, selectionWithin (mask ω) r t * X ω t a) p P
  exact memLp_finsetSum _ fun t _ => selection_coordinate_mul_memLp mask hm (hX t a) r t

private theorem maskWithin_mulVec_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ} (mask : Ω → Fin T → Bool) (hm : Measurable mask)
    (e : Ω → Fin T → ℝ) {p : ℝ≥0∞}
    (he : ∀ t, MemLp (fun ω => e ω t) p P) (r : Fin T) :
    MemLp (fun ω => (selectionWithin (mask ω) *ᵥ e ω) r) p P := by
  change MemLp (fun ω => ∑ t, selectionWithin (mask ω) r t * e ω t) p P
  exact memLp_finsetSum _ fun t _ => selection_coordinate_mul_memLp mask hm (he t) r t

private theorem masked_score_zero {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T k : ℕ}
    (mask : Ω → Fin T → Bool) (hm : Measurable mask)
    (X : Ω → Matrix (Fin T) (Fin k) ℝ) (hXm : Measurable X)
    (e : Ω → Fin T → ℝ)
    (hX : ∀ t a, MemLp (fun ω => X ω t a) 4 P)
    (he : ∀ t, MemLp (fun ω => e ω t) 4 P)
    (hOrth : ∀ t,
      P[fun ω => e ω t | MeasurableSpace.comap (fun ω => (mask ω, X ω)) inferInstance] =ᵐ[P] 0) :
    (∫ ω, WithLp.toLp 2 ((selectionWithin (mask ω) * X ω)ᵀ *ᵥ
      (selectionWithin (mask ω) *ᵥ e ω)) ∂P) = 0 := by
  let G := fun ω => (mask ω, X ω)
  let M := fun ω => selectionWithin (mask ω)
  let Xt := fun ω => M ω * X ω
  let f := fun ω => WithLp.toLp 2 ((Xt ω)ᵀ *ᵥ (M ω *ᵥ e ω))
  have hM : Measurable M := finite_selection_measurable.comp hm
  have hGm : Measurable G := hm.prodMk hXm
  have hGle : MeasurableSpace.comap G inferInstance ≤ mΩ := hGm.comap_le
  have : IsFiniteMeasure (P.trim hGle) := isFiniteMeasure_trim hGle
  have hXt4 := maskWithin_mul_memLp mask hm X hX
  have hE4 := maskWithin_mulVec_memLp mask hm e he
  have hf : Integrable f P :=
    (observed_score_memLp Xt (fun ω => M ω *ᵥ e ω) hXt4 hE4).integrable one_le_two
  change (∫ ω, f ω ∂P) = 0
  ext a
  rw [eval_integral_piLp (fun j => hf.eval_piLp j)]
  change (∫ ω, ∑ r : Fin T, Xt ω r a * ∑ t : Fin T, M ω r t * e ω t ∂P) = 0
  have hExp (ω : Ω) (r : Fin T) : Xt ω r a * (∑ t, M ω r t * e ω t) =
      ∑ t, (M ω r t * Xt ω r a) * e ω t := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  simp_rw [hExp]
  let w := fun (r t : Fin T) (ω : Ω) => M ω r t * Xt ω r a
  change (∫ ω, ∑ r : Fin T, ∑ t : Fin T, w r t ω * e ω t ∂P) = 0
  have hprod (r t : Fin T) : Integrable (fun ω => w r t ω * e ω t) P := by
    have hh := selection_coordinate_mul_memLp mask hm (hXt4 r a) r t
    exact (l2_mul_fourth hh (he t)).integrable one_le_two
  have hZero (r t : Fin T) : (∫ ω, w r t ω * e ω t ∂P) = 0 := by
    let v := fun (z : (Fin T → Bool) × Matrix (Fin T) (Fin k) ℝ) =>
      selectionWithin z.1 r t * (selectionWithin z.1 * z.2) r a
    have hSel : Measurable (fun z : (Fin T → Bool) × Matrix (Fin T) (Fin k) ℝ =>
      selectionWithin z.1) := finite_selection_measurable.comp measurable_fst
    have hv : Measurable v := by
      dsimp [v]
      change Measurable (fun z : (Fin T → Bool) × Matrix (Fin T) (Fin k) ℝ =>
        selectionWithin z.1 r t * (∑ j, selectionWithin z.1 r j * z.2 j a))
      fun_prop
    have hw : StronglyMeasurable[MeasurableSpace.comap G inferInstance] (w r t) :=
      (hv.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
    change (∫ ω, (w r t * (fun ω => e ω t)) ω ∂P) = 0
    rw [← integral_condExp hGle]
    calc
      _ = ∫ ω, w r t ω * P[(fun v => e v t) | MeasurableSpace.comap G inferInstance] ω ∂P :=
        integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hw (hprod r t)
          ((he t).integrable (by norm_num)))
      _ = ∫ _ω : Ω, (0 : ℝ) ∂P := integral_congr_ae (by
        filter_upwards [hOrth t] with ω hω
        have hz : P[(fun v => e v t) | MeasurableSpace.comap G inferInstance] ω = 0 :=
          hω
        rw [hz, mul_zero])
      _ = 0 := integral_zero _ _
  rw [integral_finsetSum _ fun r _ => integrable_finsetSum _ fun t _ => hprod r t]
  simp_rw [integral_finsetSum _ (fun _ _ => hprod _ _), hZero, Finset.sum_const_zero]

/-- ECON Theorem 17.3. With random masks and strict exogeneity conditional on
the observed design and mask, the unbalanced fixed-effects estimate has
the sandwich Gaussian limit. -/
theorem theorem_17_3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T k : ℕ} (Z : ℕ → Ω → (Fin T → Bool) × Matrix (Fin T) (Fin k) ℝ × (Fin T → ℝ))
    (h : Assumption17_3 P Z) (β : EuclideanSpace ℝ (Fin k)) :
    let G := fun i ω =>
      let X := selectionWithin (Z i ω).1 * (Z i ω).2.1
      Xᵀ * X
    let S := fun i ω =>
      let M := selectionWithin (Z i ω).1
      WithLp.toLp 2 ((M * (Z i ω).2.1)ᵀ *ᵥ (M *ᵥ (Z i ω).2.2))
    let Q := ∫ ω, G 0 ω ∂P
    let V := covMatrix (S 0) P
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n •
      (feEstimatorErrorRepresentation G S β n ω - β)) atTop
      (id : EuclideanSpace ℝ (Fin k) → _) (fun _ => P) (multivariateGaussian 0 (Q⁻¹ * V * Q⁻¹)) := by
  intro G S Q V
  let Data := (Fin T → Bool) × Matrix (Fin T) (Fin k) ℝ × (Fin T → ℝ)
  let g : Data → Matrix (Fin k) (Fin k) ℝ := fun z =>
    let X := selectionWithin z.1 * z.2.1
    Xᵀ * X
  let s : Data → EuclideanSpace ℝ (Fin k) := fun z =>
    let M := selectionWithin z.1
    WithLp.toLp 2 ((M * z.2.1)ᵀ *ᵥ (M *ᵥ z.2.2))
  have hSel : Measurable (fun z : Data => selectionWithin z.1) :=
    finite_selection_measurable.comp measurable_fst
  have hSel' (t r : Fin T) : Measurable (fun z : Data => selectionWithin z.1 t r) :=
    (measurable_pi_apply r).comp ((measurable_pi_apply t).comp hSel)
  have hg : Measurable g := by
    dsimp [g]
    have hXdata : Measurable (fun z : Data => z.2.1) :=

      measurable_fst.comp (measurable_snd : Measurable (Prod.snd : Data → _))
    have hCont : Continuous (fun p : Matrix (Fin T) (Fin T) ℝ ×
        Matrix (Fin T) (Fin k) ℝ => p.1 * p.2) := by fun_prop
    have hXt : Measurable (fun z : Data => selectionWithin z.1 * z.2.1) :=
      hCont.measurable.comp (hSel.prodMk hXdata)
    have hGramC : Continuous (fun A : Matrix (Fin T) (Fin k) ℝ => Aᵀ * A) := by fun_prop
    exact hGramC.measurable.comp hXt
  have hs : Measurable s := by
    apply (PiLp.continuous_toLp 2 _).measurable.comp
    change Measurable (fun z : Data => fun a => ∑ t : Fin T,
      (∑ r : Fin T, selectionWithin z.1 t r * z.2.1 r a) *
      (∑ r : Fin T, selectionWithin z.1 t r * z.2.2 r))
    fun_prop
  let mask := fun ω => (Z 0 ω).1
  let X := fun ω => (Z 0 ω).2.1
  let e := fun ω => (Z 0 ω).2.2
  have hm : Measurable mask := measurable_fst.comp (h.measurable_data 0)
  have hXm : Measurable X := measurable_fst.comp (measurable_snd.comp (h.measurable_data 0))
  have hXt := maskWithin_mul_memLp mask hm X h.regressors_fourth
  have hEt := maskWithin_mulVec_memLp mask hm e h.errors_fourth
  have hXt2 := fun (t : Fin T) (a : Fin k) =>
    (hXt t a).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
  have hGi : Integrable (g ∘ Z 0) P :=
    cross_integrable (fun ω => selectionWithin (mask ω) * X ω)
      (fun ω => selectionWithin (mask ω) * X ω) hXt2 hXt2
  have hS₂ : MemLp (s ∘ Z 0) 2 P := observed_score_memLp
    (fun ω => selectionWithin (mask ω) * X ω) (fun ω => selectionWithin (mask ω) *ᵥ e ω) hXt hEt
  have hS₁ : (∫ ω, s (Z 0 ω) ∂P) = 0 :=
    masked_score_zero mask hm X hXm e h.regressors_fourth h.errors_fourth h.orthogonal
  exact finite_panel_fe_limit h.measurable_data h.independent h.identical g hg hGi h.gram_posDef s
    hs hS₂ hS₁ β

/-- ECON Theorem 17.3. The centred representation used in `theorem_17_3` is the
unbalanced fixed-effects estimator computed from the latent outcomes
`Y_i = X_i β + u_i 1 + ε_i` through the selection-within operator, for arbitrary `u_i`. -/
theorem theorem_17_3_fe_estimator {Ω : Type*} {T k : ℕ}
    (Z : ℕ → Ω → (Fin T → Bool) × Matrix (Fin T) (Fin k) ℝ × (Fin T → ℝ))
    (u : ℕ → Ω → ℝ) (β : EuclideanSpace ℝ (Fin k)) (n : ℕ) (hn : 0 < n) (ω : Ω) :
    let G := fun i ω =>
      let X := selectionWithin (Z i ω).1 * (Z i ω).2.1
      Xᵀ * X
    let S := fun i ω =>
      let M := selectionWithin (Z i ω).1
      WithLp.toLp 2 ((M * (Z i ω).2.1)ᵀ *ᵥ (M *ᵥ (Z i ω).2.2))
    let Y := fun i ω => (Z i ω).2.1 *ᵥ β.ofLp + u i ω • (fun _ => (1 : ℝ)) + (Z i ω).2.2
    feEstimatorErrorRepresentation G S β n ω =
      WithLp.toLp 2 ((∑ i ∈ Finset.range n, G i ω)⁻¹ *ᵥ
        ∑ i ∈ Finset.range n, (selectionWithin (Z i ω).1 * (Z i ω).2.1)ᵀ *ᵥ
          (selectionWithin (Z i ω).1 *ᵥ Y i ω)) := by
  intro G S Y
  have hc : ((n : ℝ)⁻¹) ≠ 0 := inv_ne_zero (by exact_mod_cast hn.ne')
  have hY (i : ℕ) : (selectionWithin (Z i ω).1 * (Z i ω).2.1)ᵀ *ᵥ
      (selectionWithin (Z i ω).1 *ᵥ Y i ω) = G i ω *ᵥ β.ofLp + (S i ω).ofLp := by
    simp only [Y]
    rw [selectionWithin_elimination]
    simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, G, S]
  have hsum (s : Finset ℕ) (b : Fin k → ℝ) :
      (∑ i ∈ s, G i ω) *ᵥ b = ∑ i ∈ s, G i ω *ᵥ b := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_mulVec, ih]
  have hS : (vectorMean S n ω).ofLp = (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, (S i ω).ofLp := by
    simp only [vectorMean, WithLp.ofLp_smul, WithLp.ofLp_sum]
  simp only [feEstimatorErrorRepresentation, matrixMean]
  rw [hS, Finset.sum_congr rfl (fun i _ => hY i), Finset.sum_add_distrib, ← hsum,
    Matrix.smul_mulVec, ← smul_add, theorem_17_2_smul_inv_mulVec_smul _ _ hc]


set_option maxHeartbeats 1200000 in
private theorem twoSLS_normalEquations_limit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k ℓ : ℕ}
    (C : ℕ → Ω → Matrix (Fin ℓ) (Fin k) ℝ)
    (J : ℕ → Ω → Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (s r : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ))
    (C₀ : Matrix (Fin ℓ) (Fin k) ℝ) (J₀ V : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (hC : Function.Injective C₀.mulVec) (hJpos : J₀.PosDef) (hV : V.PosSemidef)
    (hClim : TendstoInMeasure P C atTop (fun _ => C₀))
    (hJlim : TendstoInMeasure P J atTop (fun _ => J₀))
    (hCm : ∀ n, Measurable (C n)) (hJm : ∀ n, Measurable (J n))
    (hsm : ∀ n, Measurable (s n)) (hScale : ∀ n ω, r n ω = Real.sqrt (n : ℝ) • s n ω)
    (hCLT : TendstoInDistribution r atTop (id : EuclideanSpace ℝ (Fin ℓ) → _)
      (fun _ => P) (multivariateGaussian 0 V)) (β : EuclideanSpace ℝ (Fin k)) :
    let Bhat := fun n ω => (C n ω)ᵀ * (J n ω)⁻¹
    let Ahat := fun n ω => Bhat n ω * C n ω
    let shat := fun n ω => WithLp.toLp 2 (Bhat n ω *ᵥ (s n ω).ofLp)
    let B := C₀ᵀ * J₀⁻¹
    let A := B * C₀
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n • (normalEquations Ahat shat β n ω - β))
      atTop (id : EuclideanSpace ℝ (Fin k) → _) (fun _ => P)
      (multivariateGaussian 0 (A⁻¹ * (B * V * Bᵀ) * A⁻¹)) := by
  intro Bhat Ahat shat B A
  have hJlimInv := Hansen_PSE.Ch10.tendstoInMeasure_matrix_inv
    ((Matrix.isUnit_iff_isUnit_det _).mp hJpos.isUnit) hJlim
  let b : Matrix (Fin ℓ) (Fin k) ℝ × Matrix (Fin ℓ) (Fin ℓ) ℝ → Matrix (Fin k) (Fin ℓ) ℝ :=
    fun p => p.1ᵀ * p.2
  have hb : Continuous b := continuous_fst.matrix_transpose.matrix_mul continuous_snd
  have hJinv : TendstoInMeasure P (fun n ω => (J n ω)⁻¹) atTop (fun _ => J₀⁻¹) := hJlimInv
  have hPair : TendstoInMeasure P (fun n ω => (C n ω, (J n ω)⁻¹)) atTop
      (fun _ => (C₀, J₀⁻¹)) := tendstoInMeasure_prodMk_const hClim hJinv
  have hBlim : TendstoInMeasure P Bhat atTop (fun _ => B) := by
    have hT := tendstoInMeasure_comp_continuousAt_const (h := b) (c := (C₀, J₀⁻¹))
      (Z := fun n ω => (C n ω, (J n ω)⁻¹)) hb.continuousAt hPair
    exact hT
  let f : Matrix (Fin k) (Fin ℓ) ℝ × Matrix (Fin ℓ) (Fin k) ℝ → Matrix (Fin k) (Fin k) ℝ :=
    fun p => p.1 * p.2
  have hf : Continuous f := continuous_fst.matrix_mul continuous_snd
  have hPair' : TendstoInMeasure P (fun n ω => (Bhat n ω, C n ω)) atTop
      (fun _ => (B, C₀)) := tendstoInMeasure_prodMk_const hBlim hClim
  have hAlim : TendstoInMeasure P Ahat atTop (fun _ => A) := by
    have hT := tendstoInMeasure_comp_continuousAt_const (h := f) (c := (B, C₀))
      (Z := fun n ω => (Bhat n ω, C n ω)) hf.continuousAt hPair'
    exact hT
  have hApos : A.PosDef := by
    change (C₀ᵀ * J₀⁻¹ * C₀).PosDef
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hJpos.inv.conjTranspose_mul_mul_same hC
  have hBm (n : ℕ) : Measurable (Bhat n) :=
    hb.measurable.comp ((hCm n).prodMk (matrix_inv_measurable.comp (hJm n)))
  have hAm (n : ℕ) : Measurable (Ahat n) := hf.measurable.comp ((hBm n).prodMk (hCm n))
  have hshatm (n : ℕ) : Measurable (shat n) := by
    apply (PiLp.continuous_toLp 2 _).measurable.comp
    change Measurable (fun ω => fun a => ∑ t : Fin ℓ, Bhat n ω a t * (s n ω).ofLp t)
    exact measurable_pi_iff.mpr fun a => Finset.measurable_sum _ fun t _ =>
      ((measurable_pi_apply t).comp ((measurable_pi_apply a).comp (hBm n))).mul
        ((PiLp.continuous_apply 2 _ t).measurable.comp (hsm n))
  let R := fun (n : ℕ) ω => WithLp.toLp 2 (Bhat n ω *ᵥ (r n ω).ofLp)
  have hCLT' : TendstoInDistribution R atTop (id : EuclideanSpace ℝ (Fin k) → _)
      (fun _ => P) (multivariateGaussian 0 (B * V * Bᵀ)) :=
    score_times_matrix_limit hV hCLT hBlim (fun n => (hBm n).aemeasurable)
  have hV' : (B * V * Bᵀ).PosSemidef := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hV.mul_mul_conjTranspose_same B
  have hR (n : ℕ) (ω : Ω) : R n ω = Real.sqrt (n : ℝ) • shat n ω := by
    change WithLp.toLp 2 (Bhat n ω *ᵥ (r n ω).ofLp) = _
    rw [hScale n ω, WithLp.ofLp_smul, Matrix.mulVec_smul]
    rfl
  exact normalEquations_limit Ahat shat R β A (B * V * Bᵀ) hApos hV' hAlim hAm hshatm hR hCLT'

set_option maxHeartbeats 1200000 in
/-- ECON Theorem 17.4. The fixed-effects 2SLS estimator has the Gaussian
limit obtained from the within instruments' cluster score and both
population first-stage Gram matrices. -/
theorem theorem_17_4 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T k ℓ : ℕ}
    (Z : ℕ → Ω → Matrix (Fin T) (Fin k) ℝ × Matrix (Fin T) (Fin ℓ) ℝ × (Fin T → ℝ))
    (h : Assumption17_4 P Z) (β : EuclideanSpace ℝ (Fin k)) :
    let X := fun i ω => withinOp T * (Z i ω).1
    let W := fun i ω => withinOp T * (Z i ω).2.1
    let e := fun i ω => withinOp T *ᵥ (Z i ω).2.2
    let J := fun i ω => (W i ω)ᵀ * (W i ω)
    let C := fun i ω => (W i ω)ᵀ * (X i ω)
    let s := fun i ω => WithLp.toLp 2 ((W i ω)ᵀ *ᵥ (e i ω))
    let Bhat := fun n ω => (matrixMean C n ω)ᵀ * (matrixMean J n ω)⁻¹
    let Ahat := fun n ω => Bhat n ω * matrixMean C n ω
    let shat := fun n ω => WithLp.toLp 2 (Bhat n ω *ᵥ (vectorMean s n ω).ofLp)
    let J₀ := ∫ ω, J 0 ω ∂P
    let C₀ := ∫ ω, C 0 ω ∂P
    let B := C₀ᵀ * J₀⁻¹
    let A := B * C₀
    let V := covMatrix (s 0) P
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n • (normalEquations Ahat shat β n ω - β))
      atTop (id : EuclideanSpace ℝ (Fin k) → _) (fun _ => P)
      (multivariateGaussian 0 (A⁻¹ * (B * V * Bᵀ) * A⁻¹)) := by
  intro X W e J C s Bhat Ahat shat J₀ C₀ B A V
  let M := withinOp T
  let Data := Matrix (Fin T) (Fin k) ℝ × Matrix (Fin T) (Fin ℓ) ℝ × (Fin T → ℝ)
  let j : Data → Matrix (Fin ℓ) (Fin ℓ) ℝ := fun z => (M * z.2.1)ᵀ * (M * z.2.1)
  let c : Data → Matrix (Fin ℓ) (Fin k) ℝ := fun z => (M * z.2.1)ᵀ * (M * z.1)
  let g : Data → EuclideanSpace ℝ (Fin ℓ) :=
    fun z => WithLp.toLp 2 ((M * z.2.1)ᵀ *ᵥ (M *ᵥ z.2.2))
  have hj : Measurable j := by
    have hCont : Continuous (fun z : Matrix (Fin T) (Fin k) ℝ ×
        Matrix (Fin T) (Fin ℓ) ℝ × (Fin T → ℝ) => (M * z.2.1)ᵀ * (M * z.2.1)) := by fun_prop
    exact hCont.measurable
  have hc : Measurable c := by
    have hCont : Continuous (fun z : Matrix (Fin T) (Fin k) ℝ ×
        Matrix (Fin T) (Fin ℓ) ℝ × (Fin T → ℝ) => (M * z.2.1)ᵀ * (M * z.1)) := by fun_prop
    exact hCont.measurable
  have hg : Measurable g := by
    apply (PiLp.continuous_toLp 2 _).measurable.comp
    change Measurable (fun z : Matrix (Fin T) (Fin k) ℝ × Matrix (Fin T) (Fin ℓ) ℝ ×
        (Fin T → ℝ) => fun a =>
      ∑ t : Fin T, (∑ r : Fin T, M t r * z.2.1 r a) * (∑ r : Fin T, M t r * z.2.2 r))
    fun_prop
  have hX := mul_left_memLp M (fun ω => (Z 0 ω).1) h.regressors_second
  have hW := mul_left_memLp M (fun ω => (Z 0 ω).2.1) h.instruments_fourth
  have hE := transformed_error_memLp M (fun ω => (Z 0 ω).2.2) h.errors_fourth
  have hW₂ (t : Fin T) (a : Fin ℓ) := (hW t a).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
  have hJI : Integrable (j ∘ Z 0) P := cross_integrable (W 0) (W 0) hW₂ hW₂
  have hCI : Integrable (c ∘ Z 0) P := cross_integrable (X 0) (W 0) hX hW₂
  have hGI : MemLp (g ∘ Z 0) 2 P := observed_score_memLp (W 0) (e 0) hW hE
  have hG0 : (∫ ω, g (Z 0 ω) ∂P) = 0 := transformed_score_zero M (fun ω => (Z 0 ω).2.1)
    (fun ω => (Z 0 ω).2.2) h.instruments_fourth h.errors_fourth h.orthogonal
  have hJlim : TendstoInMeasure P (matrixMean J) atTop (fun _ => J₀) :=
    matrix_iid_average h.measurable_data h.independent h.identical j hj hJI
  have hClim : TendstoInMeasure P (matrixMean C) atTop (fun _ => C₀) :=
    matrix_iid_average h.measurable_data h.independent h.identical c hc hCI
  have hJpos : J₀.PosDef := h.instrument_gram_posDef
  have hCfull : (C₀ᵀ * C₀).PosDef :=
    (Ch03.posDef_transpose_mul_self_iff_rank C₀).mpr (by simpa only [Fintype.card_fin] using h.cross_rank)
  have hCinj : Function.Injective C₀.mulVec := (Ch03.posDef_transpose_mul_self_iff C₀).mp hCfull
  have hJm (n : ℕ) : Measurable (matrixMean J n) := by
    change Measurable (fun ω => (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, j (Z i ω))
    exact (Finset.measurable_sum (Finset.range n) fun i _ =>
      hj.comp (h.measurable_data i)).const_smul ((n : ℝ)⁻¹)
  have hCm (n : ℕ) : Measurable (matrixMean C n) := by
    change Measurable (fun ω => (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, c (Z i ω))
    exact (Finset.measurable_sum (Finset.range n) fun i _ =>
      hc.comp (h.measurable_data i)).const_smul ((n : ℝ)⁻¹)
  have hsm (n : ℕ) : Measurable (vectorMean s n) := by
    change Measurable (fun ω => (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, g (Z i ω))
    exact (Finset.measurable_sum (Finset.range n) fun i _ =>
      hg.comp (h.measurable_data i)).const_smul ((n : ℝ)⁻¹)
  obtain ⟨hV, hCLT⟩ := iid_score_limit h.independent h.identical g hg hGI hG0
  let r := fun (n : ℕ) ω => (Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n, s i ω
  have hScale (n : ℕ) (ω : Ω) : r n ω = Real.sqrt (n : ℝ) • vectorMean s n ω := by
    dsimp [r, vectorMean]
    rw [smul_smul, sqrt_mul_nat_inv]
  exact twoSLS_normalEquations_limit (matrixMean C) (matrixMean J) (vectorMean s) r C₀ J₀ V
    hCinj hJpos hV hClim hJlim hCm hJm hsm hScale hCLT β



/-- The within 2SLS limit stated for a fit to observed panel outcomes. -/
theorem theorem_17_4_fe_2sls_estimator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T k ℓ : ℕ}
    (Z : ℕ → Ω → Matrix (Fin T) (Fin k) ℝ × Matrix (Fin T) (Fin ℓ) ℝ × (Fin T → ℝ))
    (h : Assumption17_4 P Z) (β : EuclideanSpace ℝ (Fin k))
    (Y : ℕ → Ω → Fin T → ℝ) (u : ℕ → Ω → ℝ)
    (hY : ∀ i ω, Y i ω = (Z i ω).1 *ᵥ β.ofLp + (fun _ => u i ω) + (Z i ω).2.2) :
    let X := fun i ω => withinOp T * (Z i ω).1
    let W := fun i ω => withinOp T * (Z i ω).2.1
    let J := fun i ω => (W i ω)ᵀ * (W i ω)
    let C := fun i ω => (W i ω)ᵀ * (X i ω)
    let s := fun i ω => WithLp.toLp 2 ((W i ω)ᵀ *ᵥ (withinOp T *ᵥ (Z i ω).2.2))
    let Bhat := fun n ω => (matrixMean C n ω)ᵀ * (matrixMean J n ω)⁻¹
    let Ahat := fun n ω => Bhat n ω * matrixMean C n ω
    let zy := fun i ω => WithLp.toLp 2 ((W i ω)ᵀ *ᵥ (withinOp T *ᵥ Y i ω))
    let fit := fun n ω => WithLp.toLp 2 ((Ahat n ω)⁻¹ *ᵥ
      (Bhat n ω *ᵥ (vectorMean zy n ω).ofLp))
    let J₀ := ∫ ω, J 0 ω ∂P
    let C₀ := ∫ ω, C 0 ω ∂P
    let B := C₀ᵀ * J₀⁻¹
    let A := B * C₀
    let V := covMatrix (s 0) P
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n • (fit n ω - β))
      atTop (id : EuclideanSpace ℝ (Fin k) → _) (fun _ => P)
      (multivariateGaussian 0 (A⁻¹ * (B * V * Bᵀ) * A⁻¹)) := by
  intro X W J C s Bhat Ahat zy fit J₀ C₀ B A V
  have hWithin (a : ℝ) : withinOp T *ᵥ (fun _ => a) = 0 := by
    have hConst : (fun _ : Fin T => a) = a • (fun _ : Fin T => (1 : ℝ)) := by
      ext t
      simp
    rw [hConst, Matrix.mulVec_smul, withinOp_mulVec_one, smul_zero]
  have hEq (n : ℕ) (ω : Ω) :
      (vectorMean zy n ω).ofLp = matrixMean C n ω *ᵥ β.ofLp + (vectorMean s n ω).ofLp := by
    have hi (i : ℕ) : (zy i ω).ofLp = C i ω *ᵥ β.ofLp + (s i ω).ofLp := by
      dsimp only [zy, C, X, s, WithLp.ofLp_toLp]
      rw [hY]
      simp only [Matrix.mulVec_add, hWithin, add_zero, Matrix.mulVec_mulVec]
    simp only [vectorMean, WithLp.ofLp_smul, WithLp.ofLp_sum, matrixMean]
    rw [Finset.sum_congr rfl (fun i _ => hi i), Finset.sum_add_distrib,
      Matrix.smul_mulVec, Matrix.sum_mulVec, smul_add]
  convert theorem_17_4 Z h β using 1
  funext n ω
  change Real.sqrt n • (fit n ω - β) = Real.sqrt n •
    (normalEquations Ahat (fun n ω => WithLp.toLp 2 (Bhat n ω *ᵥ (vectorMean s n ω).ofLp)) β n ω - β)
  simp only [fit, normalEquations, hEq, Matrix.mulVec_add, Matrix.mulVec_mulVec, Ahat]


end Hansen_METRICS.Ch17
