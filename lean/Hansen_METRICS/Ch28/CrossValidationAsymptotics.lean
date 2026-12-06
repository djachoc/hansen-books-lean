import Hansen_METRICS.Ch07.ConsistencyAndCLT
import StatLean.AsymptoticStatistics.ForMathlib.MeanVarConvergence

/-! # ECON Chapter 28: Asymptotic Cross-Validation and Shibata Criteria -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter MeasureTheory ProbabilityTheory Set
open Hansen_METRICS.Ch07 Hansen_PSE.Common
open AsymptoticStatistics
open scoped Matrix Matrix.Norms.Frobenius ENNReal ProbabilityTheory Topology RealInnerProductSpace

noncomputable section

namespace Hansen_METRICS.Ch28

private lemma inverse_square_remainder {h H : ℝ} (hh : 0 ≤ h) (hH : h ≤ H)
    (hHalf : H ≤ 1 / 2) :
    0 ≤ (1 - h)⁻¹ ^ 2 - 1 - 2 * h ∧
      (1 - h)⁻¹ ^ 2 - 1 - 2 * h ≤ 12 * H * h := by
  have hPos : 0 < 1 - h := by linarith
  have hHnonneg : 0 ≤ H := hh.trans hH
  have hNumer : 0 ≤ 3 - 2 * h := by linarith
  have hId : (1 - h)⁻¹ ^ 2 - 1 - 2 * h = h ^ 2 * (3 - 2 * h) / (1 - h) ^ 2 := by
    field_simp [hPos.ne']
    ring
  rw [hId]
  have hDen : (1 / 4 : ℝ) ≤ (1 - h) ^ 2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/2)
      (show (1 / 2 : ℝ) ≤ 1 - h by linarith) 2
    norm_num at h ⊢
    exact h
  refine ⟨by positivity, (div_le_iff₀ (sq_pos_of_pos hPos)).mpr ?_⟩
  calc
    h ^ 2 * (3 - 2 * h) ≤ h ^ 2 * 3 :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    _ ≤ 3 * H * h := by
      nlinarith [mul_le_mul_of_nonneg_right hH hh]
    _ = (12 * H * h) * (1 / 4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hDen (by positivity)

section OLS

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {k : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}

omit mΩ in
private lemma leverage_nonneg (n i : ℕ) (ω : Ω) : 0 ≤ leverage X n i ω := by
  let G := ∑ j ∈ Finset.range n, Matrix.of fun a b => X j ω a * X j ω b
  have hG : G.PosSemidef := by
    unfold G
    apply Matrix.posSemidef_sum
    intro j _
    exact Matrix.posSemidef_vecMulVec_self_star (X j ω).ofLp
  simpa [leverage, G] using hG.inv.dotProduct_mulVec_nonneg (X i ω).ofLp

omit [MeasurableSpace Ω] in
private lemma trace_weighted_leverages {n : ℕ} (hn : 0 < n) (ω : Ω) :
    (∑ i ∈ Finset.range n, leverage X n i ω * (olsResidual Y X n i ω) ^ 2) =
      ((sampleGram X n ω)⁻¹ * omegaHat Y X n ω).trace := by
  let G := ∑ j ∈ Finset.range n, Matrix.of fun a b => X j ω a * X j ω b
  let H := ∑ j ∈ Finset.range n, (olsResidual Y X n j ω) ^ 2 •
    Matrix.of fun a b => X j ω a * X j ω b
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  change _ = (((n : ℝ)⁻¹ • G)⁻¹ * ((n : ℝ)⁻¹ • H)).trace
  rw [matrix_smul_inv (inv_ne_zero hn0), inv_inv, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, mul_inv_cancel₀ hn0, one_smul]
  unfold H
  rw [Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ((X i ω).ofLp ⬝ᵥ (G⁻¹ *ᵥ (X i ω).ofLp)) * (olsResidual Y X n i ω) ^ 2 =
    (G⁻¹ * ((olsResidual Y X n i ω) ^ 2 •
      Matrix.vecMulVec (X i ω).ofLp (X i ω).ofLp)).trace
  rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec]
  simp only [smul_eq_mul]
  rw [dotProduct_comm]
  ring

private lemma homoskedastic_score_covariance (h : Assumption7_2 P Y X)
    (hX : Measurable (X 0)) (σSq : ℝ)
    (hHomo : P[(fun ω => (obsError P Y X 0 ω) ^ 2) |
      MeasurableSpace.comap (X 0) inferInstance] =ᵐ[P] fun _ => σSq) :
    popErrorVar P (Y 0) (X 0) = σSq ∧
      scoreCov P (Y 0) (X 0) = σSq • popGram P (X 0) := by
  let e := obsError P Y X 0
  let m : Unit → MeasurableSpace Ω := fun _ => MeasurableSpace.comap (X 0) inferInstance
  have hm : m () ≤ mΩ := hX.comap_le
  let C := innerSL ℝ (projCoef P (Y 0) (X 0))
  have hC : MemLp (fun ω => C (X 0 ω)) 4 P := C.comp_memLp' h.memLp_X
  have he : MemLp e 4 P := by
    refine MemLp.ae_eq (ae_of_all _ fun ω => ?_) (MemLp.sub h.memLp_Y hC)
    simp only [e, Pi.sub_apply, obsError, C, innerSL_apply_apply, real_inner_comm]
  let _ : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4),
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  have heSq : MemLp (fun ω => (e ω) ^ 2) 2 P := by
    simpa only [pow_two] using he.fun_mul he
  change P[(fun ω => (e ω) ^ 2) | m ()] =ᵐ[P] fun _ => σSq at hHomo
  refine ⟨?_, ?_⟩
  · change (∫ ω, (e ω) ^ 2 ∂P) = σSq
    rw [← integral_condExp (μ := P) (f := fun ω => (e ω) ^ 2) hm,
      integral_congr_ae hHomo, integral_const, probReal_univ, one_smul]
  · ext a b
    let f := fun ω => X 0 ω a * X 0 ω b
    let g := fun ω => (e ω) ^ 2
    have hf : MemLp f 2 P := (h.memLp_X.eval_piLp a).fun_mul (h.memLp_X.eval_piLp b)
    have hfM : StronglyMeasurable[m ()] f := by
      have hMeas : Measurable (fun x : EuclideanSpace ℝ (Fin k) => x a * x b) := by fun_prop
      exact (hMeas.comp (@Measurable.of_comap_le Ω _ (m ()) _ (X 0) le_rfl)).stronglyMeasurable
    have hpull := condExp_mul_of_stronglyMeasurable_left (m := m ()) hfM
      (hf.integrable_mul heSq) (heSq.integrable (by norm_num))
    have hEq : P[f * g | m ()] =ᵐ[P] fun ω => σSq * f ω := by
      filter_upwards [hpull, hHomo] with ω hω hs
      change P[f * g | m ()] ω = _
      change P[f * g | m ()] ω = f ω * P[g | m ()] ω at hω
      rw [hω, hs, mul_comm]
    change (∫ ω, (f * g) ω ∂P) = σSq * ∫ ω, f ω ∂P
    rw [← integral_condExp (μ := P) (f := f * g) hm, integral_congr_ae hEq, integral_const_mul]

omit [IsProbabilityMeasure P] in
set_option maxHeartbeats 800000 in
/-- ECON Result (28.10 homoskedastic approximation of cross-validation).
With i.i.d. data, finite fourth moments and conditional homoskedasticity,
unnormalized leave-one-out CV and the rescaled Shibata criterion both have
the in-sample residual sum of squares plus the asymptotically correct
`2kσ²` adjustment. -/
theorem result_28_10_homoskedastic_approximation_cross_validation
    (h : Assumption7_2 P Y X) (hX : Measurable (X 0)) (σSq : ℝ)
    (_hMean : P[obsError P Y X 0 | MeasurableSpace.comap (X 0) inferInstance] =ᵐ[P] 0)
    (hHomo : P[(fun ω => (obsError P Y X 0 ω) ^ 2) |
      MeasurableSpace.comap (X 0) inferInstance] =ᵐ[P] fun _ => σSq) :
    let cv := fun n ω => ∑ i ∈ Finset.range n,
      (1 - leverage X n i ω)⁻¹ ^ 2 * (olsResidual Y X n i ω) ^ 2
    let shibata := fun (n : ℕ) ω => sigmaHatSq Y X n ω * (1 + 2 * (k : ℝ) / (n : ℝ))
    TendstoInMeasure P (fun (n : ℕ) ω => cv n ω - (n : ℝ) * sigmaHatSq Y X n ω -
      2 * (k : ℝ) * σSq) atTop 0 ∧
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ) * shibata n ω -
      (n : ℝ) * sigmaHatSq Y X n ω - 2 * (k : ℝ) * σSq) atTop 0 := by
  intro cv shibata
  let _ : IsProbabilityMeasure P := h.indep.isProbabilityMeasure
  obtain ⟨hsig, hΩ⟩ := homoskedastic_score_covariance h hX σSq hHomo
  let Q := popGram P (X 0)
  let W := fun n ω => ∑ i ∈ Finset.range n, leverage X n i ω * (olsResidual Y X n i ω) ^ 2
  let M := maxLeverage X
  have hPos (n : ℕ) (ω : Ω) : 0 ≤ W n ω :=
    Finset.sum_nonneg fun i _ => mul_nonneg (leverage_nonneg n i ω) (sq_nonneg _)
  have hS := (theorem_7_4 h.toAssumption7_1).1
  rw [hsig] at hS
  have hΩhat := (theorem_7_6 h).1
  rw [hΩ] at hΩhat
  have hInv := (theorem_7_1 h.toAssumption7_1).2.2.1
  have hMean : (Q⁻¹ * (σSq • Q)).trace = (k : ℝ) * σSq := by
    have hUnit : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp h.posDef_Q.isUnit
    rw [Matrix.mul_smul, Matrix.nonsing_inv_mul _ hUnit, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_comm]
  have hW : TendstoInMeasure P W atTop (fun _ => (k : ℝ) * σSq) := by
    let f := fun p : Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ =>
      (p.1 * p.2).trace
    have hf : Continuous f :=
      (Matrix.traceLinearMap (n := Fin k) (R := ℝ) (α := ℝ)).continuous_of_finiteDimensional.comp
        (continuous_fst.mul continuous_snd)
    let m := Matrix (Fin k) (Fin k) ℝ
    have hInputs : TendstoInMeasure P (fun n ω =>
        ((sampleGram X n ω)⁻¹, omegaHat Y X n ω) : ℕ → Ω → m × m) atTop
        (fun _ => (Q⁻¹, σSq • Q)) :=
      tendstoInMeasure_prodMk_const
        (X := fun n ω => (sampleGram X n ω)⁻¹)
        (Y := fun n ω => omegaHat Y X n ω) (c₁ := Q⁻¹) (c₂ := σSq • Q) hInv hΩhat
    have hCM : TendstoInMeasure P (fun n ω =>
        ((sampleGram X n ω)⁻¹ * omegaHat Y X n ω).trace) atTop
        (fun _ => (Q⁻¹ * (σSq • Q)).trace) := by
      change TendstoInMeasure P (fun n ω => f ((sampleGram X n ω)⁻¹, omegaHat Y X n ω))
        atTop (fun _ => f (Q⁻¹, σSq • Q))
      exact tendstoInMeasure_comp_continuousAt_const
        (h := f) (c := (Q⁻¹, σSq • Q)) hf.continuousAt hInputs
    rw [tendstoInMeasure_iff_norm] at hCM ⊢
    intro ε hε
    apply (hCM ε hε).congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    congr 1
    ext ω
    simp only [mem_ofPred_eq]
    rw [hMean, show W n ω = _ from trace_weighted_leverages (Y := Y) (X := X) hn ω]
  have hXind : iIndepFun X P := h.indep.comp (fun _ => Prod.snd) (fun _ => measurable_snd)
  have hXid (i : ℕ) : IdentDistrib (X i) (X 0) P P := (h.ident i).comp measurable_snd
  have hM : TendstoInMeasure P M atTop (fun _ => (0 : ℝ)) := by
    have h2 : MemLp (X 0) (ENNReal.ofReal 2) P := by simpa using h.toAssumption7_1.memLp_X
    simpa [M] using (theorem_7_17 hXind hXid h.posDef_Q (by norm_num : (2 : ℝ) ≤ 2) h2).1
  have hMW : TendstoInMeasure P (fun n ω => 12 * M n ω * W n ω) atTop (fun _ => (0 : ℝ)) := by
    let f := fun p : ℝ × ℝ => 12 * p.1 * p.2
    have hf : Continuous f := by unfold f; fun_prop
    simpa [f] using tendstoInMeasure_comp_continuousAt_const (h := f) hf.continuousAt
      (tendstoInMeasure_prodMk_const hM hW)
  let rem := fun n ω => cv n ω - (∑ i ∈ Finset.range n, (olsResidual Y X n i ω) ^ 2) - 2 * W n ω
  have hRem : TendstoInMeasure P rem atTop (fun _ => (0 : ℝ)) := by
    rw [tendstoInMeasure_iff_norm] at hM hMW ⊢
    intro ε hε
    have hSum := (hM (1 / 2) (by norm_num)).add (hMW ε hε)
    rw [zero_add] at hSum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSum
      (fun _ => zero_le) fun n => ?_
    refine (measure_mono (t := {ω | (1 / 2 : ℝ) ≤ ‖M n ω - 0‖} ∪
      {ω | ε ≤ ‖12 * M n ω * W n ω - 0‖}) ?_).trans (measure_union_le _ _)
    intro ω hω
    by_cases hMω : (1 / 2 : ℝ) ≤ ‖M n ω - 0‖
    · exact Or.inl hMω
    right
    have hHalf : M n ω ≤ 1 / 2 := by
      rw [sub_zero, Real.norm_eq_abs] at hMω
      exact ((le_abs_self _).trans (le_of_not_ge hMω))
    have hBound (i : ℕ) (hi : i ∈ Finset.range n) : leverage X n i ω ≤ M n ω := by
      exact (le_abs_self _).trans (show |leverage X n i ω| ≤ M n ω from
        Finset.le_sup (f := fun i => ‖leverage X n i ω‖₊) hi)
    have hR : rem n ω = ∑ i ∈ Finset.range n,
        ((1 - leverage X n i ω)⁻¹ ^ 2 - 1 - 2 * leverage X n i ω) *
          (olsResidual Y X n i ω) ^ 2 := by
      unfold rem cv W
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hNonneg : 0 ≤ rem n ω := by
      rw [hR]
      exact Finset.sum_nonneg fun i hi =>
        mul_nonneg (inverse_square_remainder (leverage_nonneg n i ω) (hBound i hi) hHalf).1
          (sq_nonneg _)
    have hUpper : rem n ω ≤ 12 * M n ω * W n ω := by
      rw [hR]
      unfold W
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi => by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (inverse_square_remainder (leverage_nonneg n i ω) (hBound i hi) hHalf).2 (sq_nonneg _)
    change ε ≤ ‖rem n ω - 0‖ at hω
    rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg hNonneg] at hω
    change ε ≤ ‖12 * M n ω * W n ω - 0‖
    have hMnonneg : 0 ≤ M n ω := NNReal.coe_nonneg _
    rw [sub_zero, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hMnonneg) (hPos n ω))]
    exact hω.trans hUpper
  have hRss (n : ℕ) (hn : 0 < n) (ω : Ω) :
      (n : ℝ) * sigmaHatSq Y X n ω = ∑ i ∈ Finset.range n, (olsResidual Y X n i ω) ^ 2 := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    simp only [sigmaHatSq, ← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
  constructor
  · have h := tendstoInMeasure_add hRem
      (tendstoInMeasure_const_mul 2 (tendstoInMeasure_add hW
        (tendstoInMeasure_const (-(k : ℝ) * σSq) (P := P))))
    have h0 : ((0 : ℝ) + 2 * ((k : ℝ) * σSq + -(k : ℝ) * σSq)) = 0 := by ring
    rw [h0] at h
    exact h.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      exact ae_of_all _ fun ω => by dsimp only [rem]; rw [hRss _ hn]; ring)
      (ae_of_all _ fun _ => rfl)
  · let f := fun z : ℝ => 2 * (k : ℝ) * (z - σSq)
    have hf : Continuous f := by unfold f; fun_prop
    have h := tendstoInMeasure_comp_continuousAt_const (h := f) hf.continuousAt hS
    exact h.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      exact ae_of_all _ fun ω => by
        unfold f shibata
        field_simp [Nat.cast_ne_zero.2 hn.ne']
        ring)
      (ae_of_all _ fun _ => by simp [f])

omit [IsProbabilityMeasure P] in
set_option maxHeartbeats 800000 in
/-- ECON Result (28.10 homoskedastic approximation of cross-validation).
Heteroskedasticity-robust form (part (2) of the remark): under Assumption 7.2
alone, unnormalized leave-one-out CV equals the in-sample residual sum of
squares plus the Takeuchi/Andrews penalty `2 tr(Q⁻¹ Ω)`, up to `o_p(1)`. -/
theorem result_28_10_homoskedastic_approximation_cross_validation_robust
    (h : Assumption7_2 P Y X) :
    let cv := fun n ω => ∑ i ∈ Finset.range n,
      (1 - leverage X n i ω)⁻¹ ^ 2 * (olsResidual Y X n i ω) ^ 2
    TendstoInMeasure P (fun (n : ℕ) ω => cv n ω - (n : ℝ) * sigmaHatSq Y X n ω -
      2 * ((popGram P (X 0))⁻¹ * scoreCov P (Y 0) (X 0)).trace) atTop 0 := by
  intro cv
  let _ : IsProbabilityMeasure P := h.indep.isProbabilityMeasure
  let W := fun n ω => ∑ i ∈ Finset.range n, leverage X n i ω * (olsResidual Y X n i ω) ^ 2
  let M := maxLeverage X
  have hPos (n : ℕ) (ω : Ω) : 0 ≤ W n ω :=
    Finset.sum_nonneg fun i _ => mul_nonneg
      (leverage_nonneg n i ω)
      (sq_nonneg _)
  have hΩhat := (theorem_7_6 h).1
  have hInv := (theorem_7_1 h.toAssumption7_1).2.2.1
  have hW : TendstoInMeasure P W atTop
      (fun _ => ((popGram P (X 0))⁻¹ * scoreCov P (Y 0) (X 0)).trace) := by
    let f := fun p : Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ =>
      (p.1 * p.2).trace
    have hf : Continuous f :=
      (Matrix.traceLinearMap (n := Fin k) (R := ℝ) (α := ℝ)).continuous_of_finiteDimensional.comp
        (continuous_fst.mul continuous_snd)
    let m := Matrix (Fin k) (Fin k) ℝ
    have hInputs : TendstoInMeasure P (fun n ω =>
        ((sampleGram X n ω)⁻¹, omegaHat Y X n ω) : ℕ → Ω → m × m) atTop
        (fun _ => ((popGram P (X 0))⁻¹, scoreCov P (Y 0) (X 0))) :=
      tendstoInMeasure_prodMk_const
        (X := fun n ω => (sampleGram X n ω)⁻¹)
        (Y := fun n ω => omegaHat Y X n ω) (c₁ := (popGram P (X 0))⁻¹)
        (c₂ := scoreCov P (Y 0) (X 0)) hInv hΩhat
    have hCM : TendstoInMeasure P (fun n ω =>
        ((sampleGram X n ω)⁻¹ * omegaHat Y X n ω).trace) atTop
        (fun _ => ((popGram P (X 0))⁻¹ * scoreCov P (Y 0) (X 0)).trace) := by
      change TendstoInMeasure P (fun n ω => f ((sampleGram X n ω)⁻¹, omegaHat Y X n ω))
        atTop (fun _ => f ((popGram P (X 0))⁻¹, scoreCov P (Y 0) (X 0)))
      exact tendstoInMeasure_comp_continuousAt_const
        (h := f) (c := ((popGram P (X 0))⁻¹, scoreCov P (Y 0) (X 0))) hf.continuousAt hInputs
    rw [tendstoInMeasure_iff_norm] at hCM ⊢
    intro ε hε
    apply (hCM ε hε).congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    congr 1
    ext ω
    simp only [mem_ofPred_eq]
    rw [show W n ω = _ from
      trace_weighted_leverages (Y := Y) (X := X) hn ω]
  have hXind : iIndepFun X P := h.indep.comp (fun _ => Prod.snd) (fun _ => measurable_snd)
  have hXid (i : ℕ) : IdentDistrib (X i) (X 0) P P := (h.ident i).comp measurable_snd
  have hM : TendstoInMeasure P M atTop (fun _ => (0 : ℝ)) := by
    have h2 : MemLp (X 0) (ENNReal.ofReal 2) P := by simpa using h.toAssumption7_1.memLp_X
    simpa [M] using (theorem_7_17 hXind hXid h.posDef_Q (by norm_num : (2 : ℝ) ≤ 2) h2).1
  have hMW : TendstoInMeasure P (fun n ω => 12 * M n ω * W n ω) atTop (fun _ => (0 : ℝ)) := by
    let f := fun p : ℝ × ℝ => 12 * p.1 * p.2
    have hf : Continuous f := by unfold f; fun_prop
    simpa [f] using tendstoInMeasure_comp_continuousAt_const (h := f) hf.continuousAt
      (tendstoInMeasure_prodMk_const hM hW)
  let rem := fun n ω => cv n ω - (∑ i ∈ Finset.range n, (olsResidual Y X n i ω) ^ 2) - 2 * W n ω
  have hRem : TendstoInMeasure P rem atTop (fun _ => (0 : ℝ)) := by
    rw [tendstoInMeasure_iff_norm] at hM hMW ⊢
    intro ε hε
    have hSum := (hM (1 / 2) (by norm_num)).add (hMW ε hε)
    rw [zero_add] at hSum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSum
      (fun _ => zero_le) fun n => ?_
    refine (measure_mono (t := {ω | (1 / 2 : ℝ) ≤ ‖M n ω - 0‖} ∪
      {ω | ε ≤ ‖12 * M n ω * W n ω - 0‖}) ?_).trans (measure_union_le _ _)
    intro ω hω
    by_cases hMω : (1 / 2 : ℝ) ≤ ‖M n ω - 0‖
    · exact Or.inl hMω
    right
    have hHalf : M n ω ≤ 1 / 2 := by
      rw [sub_zero, Real.norm_eq_abs] at hMω
      exact ((le_abs_self _).trans (le_of_not_ge hMω))
    have hBound (i : ℕ) (hi : i ∈ Finset.range n) : leverage X n i ω ≤ M n ω := by
      exact (le_abs_self _).trans (show |leverage X n i ω| ≤ M n ω from
        Finset.le_sup (f := fun i => ‖leverage X n i ω‖₊) hi)
    have hR : rem n ω = ∑ i ∈ Finset.range n,
        ((1 - leverage X n i ω)⁻¹ ^ 2 - 1 - 2 * leverage X n i ω) *
          (olsResidual Y X n i ω) ^ 2 := by
      unfold rem cv W
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hNonneg : 0 ≤ rem n ω := by
      rw [hR]
      exact Finset.sum_nonneg fun i hi =>
        mul_nonneg (inverse_square_remainder
          (leverage_nonneg n i ω)
          (hBound i hi) hHalf).1 (sq_nonneg _)
    have hUpper : rem n ω ≤ 12 * M n ω * W n ω := by
      rw [hR]
      unfold W
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi => by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (inverse_square_remainder
            (leverage_nonneg n i ω)
            (hBound i hi) hHalf).2 (sq_nonneg _)
    change ε ≤ ‖rem n ω - 0‖ at hω
    rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg hNonneg] at hω
    change ε ≤ ‖12 * M n ω * W n ω - 0‖
    have hMnonneg : 0 ≤ M n ω := NNReal.coe_nonneg _
    rw [sub_zero, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hMnonneg) (hPos n ω))]
    exact hω.trans hUpper
  have hRss (n : ℕ) (hn : 0 < n) (ω : Ω) :
      (n : ℝ) * sigmaHatSq Y X n ω = ∑ i ∈ Finset.range n, (olsResidual Y X n i ω) ^ 2 := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    simp only [sigmaHatSq, ← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
  have hT := tendstoInMeasure_add hRem
    (tendstoInMeasure_const_mul 2 (tendstoInMeasure_add hW
      (tendstoInMeasure_const (-((popGram P (X 0))⁻¹ * scoreCov P (Y 0) (X 0)).trace)
        (P := P))))
  have h0 : ((0 : ℝ) + 2 * (((popGram P (X 0))⁻¹ * scoreCov P (Y 0) (X 0)).trace +
      -((popGram P (X 0))⁻¹ * scoreCov P (Y 0) (X 0)).trace)) = 0 := by ring
  rw [h0] at hT
  exact hT.congr' (by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact ae_of_all _ fun ω => by dsimp only [rem]; rw [hRss _ hn]; ring)
    (ae_of_all _ fun _ => rfl)

omit [IsProbabilityMeasure P] in
/-- ECON Result (28.10 homoskedastic approximation of cross-validation).
Same conclusion as `result_28_10_homoskedastic_approximation_cross_validation`
without the hypothesis `E[e | X] = 0`, which that theorem does not use: the
projection model of Assumption 7.2 plus conditional homoskedasticity suffices. -/
theorem result_28_10_homoskedastic_approximation_cross_validation_projection
    (h : Assumption7_2 P Y X) (hX : Measurable (X 0)) (σSq : ℝ)
    (hHomo : P[(fun ω => (obsError P Y X 0 ω) ^ 2) |
      MeasurableSpace.comap (X 0) inferInstance] =ᵐ[P] fun _ => σSq) :
    let cv := fun n ω => ∑ i ∈ Finset.range n,
      (1 - leverage X n i ω)⁻¹ ^ 2 * (olsResidual Y X n i ω) ^ 2
    let shibata := fun (n : ℕ) ω => sigmaHatSq Y X n ω * (1 + 2 * (k : ℝ) / (n : ℝ))
    TendstoInMeasure P (fun (n : ℕ) ω => cv n ω - (n : ℝ) * sigmaHatSq Y X n ω -
      2 * (k : ℝ) * σSq) atTop 0 ∧
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ) * shibata n ω -
      (n : ℝ) * sigmaHatSq Y X n ω - 2 * (k : ℝ) * σSq) atTop 0 := by
  intro cv shibata
  let _ : IsProbabilityMeasure P := h.indep.isProbabilityMeasure
  obtain ⟨hsig, hΩ⟩ :=
    homoskedastic_score_covariance h hX σSq hHomo
  have hMean : 2 * ((popGram P (X 0))⁻¹ * scoreCov P (Y 0) (X 0)).trace =
      2 * (k : ℝ) * σSq := by
    have hUnit : IsUnit (popGram P (X 0)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp h.posDef_Q.isUnit
    rw [hΩ, Matrix.mul_smul, Matrix.nonsing_inv_mul _ hUnit, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    ring
  constructor
  · have hR := result_28_10_homoskedastic_approximation_cross_validation_robust h
    rw [hMean] at hR
    exact hR
  · have hS := (theorem_7_4 h.toAssumption7_1).1
    rw [hsig] at hS
    let f := fun z : ℝ => 2 * (k : ℝ) * (z - σSq)
    have hf : Continuous f := by unfold f; fun_prop
    have h' := tendstoInMeasure_comp_continuousAt_const (h := f) hf.continuousAt hS
    exact h'.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      exact ae_of_all _ fun ω => by
        unfold f shibata
        field_simp [Nat.cast_ne_zero.2 hn.ne']
        ring)
      (ae_of_all _ fun _ => by simp [f])

end OLS

end Hansen_METRICS.Ch28
