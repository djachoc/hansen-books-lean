import Hansen_METRICS.Ch14.MixingAutoregression
import Hansen_METRICS.Ch14.ARConsistency
import Hansen_METRICS.Ch14.OLSScoreLimit
import Hansen_PSE.Common.StochasticOrder
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! # ECON Chapter 14: Heteroskedasticity-Robust Autoregression Covariance -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter MeasureTheory ProbabilityTheory
open Hansen_PSE.Common
open scoped ENNReal NNReal Matrix Matrix.Norms.Frobenius RealInnerProductSpace Topology
noncomputable section
namespace Hansen_METRICS.Ch14

set_option maxHeartbeats 600000 in
/-- ECON Theorem 14.35.
An integrable measurable function of a jointly ergodic observation vector
has a consistent sample mean. -/
theorem ergodic_observation_average {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℤ → Ω → E} (hW : ∀ t, Measurable (W t))
    (hErg : ErgodicProcess P W) (g : E → ℝ) (hg : Measurable g)
    (hInt : Integrable (g ∘ W 0) P) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (W (i : ℤ) ω))
      atTop (fun _ => ∫ ω, g (W 0 ω) ∂P) := by
  let V := fun t => g ∘ W t
  have hVm (t : ℤ) : Measurable (V t) := hg.comp (hW t)
  have hVe : ErgodicProcess P V := by
    change ErgodicProcess P (fun t ω => g (W t ω))
    have hφ : Measurable (fun z : ℕ → E => g (z 0)) := hg.comp (measurable_pi_apply (0 : ℕ))
    simpa only [sub_zero, Nat.cast_zero] using theorem_14_5 hW hErg hφ
  exact tendstoInMeasure_of_tendsto_ae
    (fun n => ((Finset.measurable_sum (Finset.range n) fun (i : ℕ) _ => hVm (i : ℤ)).const_mul
      ((n : ℝ)⁻¹)).aestronglyMeasurable) (ergodicSampleMean_ae hVm hVe hInt)

private lemma residual_square_error {k : ℕ} (x b : EuclideanSpace ℝ (Fin k)) (e : ℝ) :
    |(e - ⟪x, b⟫) ^ 2 - e ^ 2| ≤ (‖b‖ + ‖b‖ ^ 2) * (e ^ 2 + ‖x‖ ^ 2) := by
  let D := ⟪x, b⟫
  have hD : |D| ≤ ‖x‖ * ‖b‖ := abs_real_inner_le_norm _ _
  change |(e - D) ^ 2 - e ^ 2| ≤ _
  rw [show (e - D) ^ 2 - e ^ 2 = D ^ 2 - 2 * (e * D) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (sq_nonneg D), abs_mul, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  have hDSq : D ^ 2 ≤ ‖x‖ ^ 2 * ‖b‖ ^ 2 := by
    rw [← mul_pow, ← sq_abs D]
    exact pow_le_pow_left₀ (abs_nonneg _) hD _
  have hCross : 2 * (|e| * |D|) ≤ ‖b‖ * (e ^ 2 + ‖x‖ ^ 2) := by
    have hE : 2 * |e| * ‖x‖ ≤ e ^ 2 + ‖x‖ ^ 2 := by
      nlinarith only [sq_nonneg (|e| - ‖x‖), sq_abs e]
    calc 2 * (|e| * |D|) ≤ 2 * (|e| * (‖x‖ * ‖b‖)) := by gcongr
      _ = (2 * |e| * ‖x‖) * ‖b‖ := by ring
      _ ≤ _ := by rw [mul_comm ‖b‖]; exact mul_le_mul_of_nonneg_right hE (norm_nonneg _)
  nlinarith only [hDSq, hCross, mul_nonneg (sq_nonneg ‖b‖) (sq_nonneg e)]

set_option maxHeartbeats 1700000 in
private theorem ar_robust_cov_consistent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℤ → Ω → ℝ} (hY : CovarianceStationary P Y)
    (hErg : ErgodicProcess P Y) (hInnov : PositiveLinearInnovations P Y)
    (p : ℕ) (hFourth : ∀ t, MemLp (Y t) 4 P) :
    let X := fun (i : ℕ) ω => WithLp.toLp 2 (lagRegressor Y p (i : ℤ) ω)
    let y := fun i : ℕ => Y (i : ℤ)
    TendstoInMeasure P (Ch07.varHatHC0 y X) atTop (fun _ => Ch07.asympVarBeta P (y 0) (X 0)) := by
  intro X y
  let k := p + 1
  let x := fun (t : ℤ) ω => WithLp.toLp 2 (lagRegressor Y p t ω)
  let W := fun t ω => (Y t ω, x t ω)
  let β := Ch07.projCoef P (y 0) (X 0)
  let φ : (ℕ → ℝ) → EuclideanSpace ℝ (Fin k) := fun v =>
    WithLp.toLp 2 (Fin.cons 1 fun j : Fin p => v ((j : ℕ) + 1))
  let ψ := fun v : ℕ → ℝ => (v 0, φ v)
  have hφ : Measurable φ := (PiLp.continuous_toLp 2 _).measurable.comp
    (measurable_pi_iff.mpr fun j => Fin.cases measurable_const (fun _ => measurable_pi_apply _) j)
  have hψ : Measurable ψ := (measurable_pi_apply 0).prodMk hφ
  have hWin (t : ℤ) (ω : Ω) : W t ω = ψ (fun j : ℕ => Y (t - j) ω) := by
    simp only [W, ψ, Nat.cast_zero, sub_zero]
    rfl
  have hWm (t : ℤ) : Measurable (W t) := by
    rw [show W t = fun ω => ψ (fun j : ℕ => Y (t - j) ω) by exact funext (hWin t)]
    exact hψ.comp (measurable_pi_iff.mpr fun j : ℕ => hY.measurable (t - j))
  have hWE : ErgodicProcess P W := by
    rw [show W = (fun t ω => ψ (fun j : ℕ => Y (t - j) ω)) from funext fun t => funext (hWin t)]
    exact theorem_14_5 hY.measurable hErg hψ
  have hX₄ : MemLp (X 0) 4 P :=
    memLp_piLp_iff.mpr fun j => Fin.cases (memLp_const 1) (fun _ => hFourth _) j
  let e := Ch07.obsError P y X
  have he₄ : MemLp (e 0) 4 P := (hFourth 0).sub (hX₄.inner_const β)
  let _ : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4),
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  let scoreCov := Ch07.scoreCov P (y 0) (X 0)
  let infeasible := fun (n : ℕ) ω => (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
    (e i ω) ^ 2 • Matrix.of fun a b => X i ω a * X i ω b
  have hf : TendstoInMeasure P infeasible atTop (fun _ => scoreCov) := by
    rw [Ch07.tendstoInMeasure_matrix_iff_entry]
    intro a b
    let g : ℝ × EuclideanSpace ℝ (Fin k) → ℝ := fun v => (v.1 - ⟪v.2, β⟫) ^ 2 * (v.2 a * v.2 b)
    have hg : Measurable g := ((continuous_fst.sub (continuous_snd.inner continuous_const)).pow 2).measurable.mul
      (((PiLp.continuous_apply 2 _ a).comp continuous_snd).mul
        ((PiLp.continuous_apply 2 _ b).comp continuous_snd)).measurable
    have hE₂ : MemLp (fun ω => (e 0 ω) ^ 2) 2 P := by
      simpa only [pow_two] using he₄.fun_mul he₄
    have hXX₂ : MemLp (fun ω => X 0 ω a * X 0 ω b) 2 P :=
      (hX₄.eval_piLp a).fun_mul (hX₄.eval_piLp b)
    have hInt : Integrable (g ∘ W 0) P := hE₂.integrable_mul hXX₂
    simpa [g, W, x, X, y, e, infeasible, scoreCov, Ch07.scoreCov, Ch07.obsError, β, Matrix.sum_apply, mul_comm] using
      ergodic_observation_average hWm hWE g hg hInt
  let g : ℝ × EuclideanSpace ℝ (Fin k) → ℝ := fun v =>
    ((v.1 - ⟪v.2, β⟫) ^ 2 + ‖v.2‖ ^ 2) * ‖v.2‖ ^ 2
  let B := fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (y i ω, X i ω)
  have hg : Continuous g := (((continuous_fst.sub (continuous_snd.inner continuous_const)).pow 2).add
    (continuous_snd.norm.pow 2)).mul (continuous_snd.norm.pow 2)
  have hB : TendstoInMeasure P B atTop (fun _ => ∫ ω, g (W 0 ω) ∂P) := by
    have h₁ : MemLp (fun ω => (e 0 ω) ^ 2) 2 P := by simpa only [pow_two] using he₄.fun_mul he₄
    have h₂ : MemLp (fun ω => ‖X 0 ω‖ ^ 2) 2 P := by
      simpa only [pow_two] using hX₄.norm.fun_mul hX₄.norm
    exact ergodic_observation_average hWm hWE g hg.measurable ((h₁.add h₂).integrable_mul h₂)
  have hβ := (theorem_14_29 hY hErg hInnov p).2.2.1
  let Δ := fun n ω => ‖Ch07.olsEstimator y X n ω - β‖
  have hΔ : TendstoInMeasure P Δ atTop (fun _ => 0) := by
    let f : EuclideanSpace ℝ (Fin k) → ℝ := fun v => ‖v - β‖
    have hf : Continuous f := (continuous_id.sub continuous_const).norm
    simpa [f] using tendstoInMeasure_comp_continuousAt_const (h := f)
      (Z := Ch07.olsEstimator y X) (c := β) hf.continuousAt hβ
  let maj := fun n ω => (Δ n ω + Δ n ω ^ 2) * B n ω
  have hMaj : TendstoInMeasure P maj atTop (fun _ => 0) := by
    let f : ℝ × ℝ → ℝ := fun v => (v.1 + v.1 ^ 2) * v.2
    have hf : Continuous f := (continuous_fst.add (continuous_fst.pow 2)).mul continuous_snd
    simpa [f] using tendstoInMeasure_comp_continuousAt_const (h := f) (Z := fun n ω => (Δ n ω, B n ω))
      (c := (0, ∫ ω, g (W 0 ω) ∂P)) hf.continuousAt (tendstoInMeasure_prodMk_const hΔ hB)
  have hError : TendstoInMeasure P (fun n ω => Ch07.omegaHat y X n ω - infeasible n ω) atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_norm] at hMaj ⊢
    intro η hη
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hMaj η hη) (fun _ => zero_le) ?_
    intro n
    refine measure_mono fun ω hω => ?_
    have hBound : ‖Ch07.omegaHat y X n ω - infeasible n ω‖ ≤ maj n ω := by
      let v := Ch07.olsEstimator y X n ω - β
      let outer := fun i => Matrix.of fun a b => X i ω a * X i ω b
      let err := fun i => (Ch07.olsResidual y X n i ω) ^ 2 - (e i ω) ^ 2
      have hEq : Ch07.omegaHat y X n ω - infeasible n ω =
          (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, err i • outer i := by
        ext a b
        simp only [Ch07.omegaHat, infeasible, err, outer, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by ring
      have hn := inv_nonneg.mpr (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      rw [hEq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hn]
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hn).trans ?_
      change _ ≤ (Δ n ω + Δ n ω ^ 2) * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (y i ω, X i ω))
      have hScale : (Δ n ω + Δ n ω ^ 2) * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (y i ω, X i ω)) =
          (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (Δ n ω + Δ n ω ^ 2) * g (y i ω, X i ω) := by
        rw [← Finset.mul_sum]
        ring
      rw [hScale]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hn
      rw [norm_smul, Real.norm_eq_abs, Ch07.frobenius_norm_outer_self]
      have hR : Ch07.olsResidual y X n i ω = e i ω - ⟪X i ω, v⟫ := by
        simp [Ch07.olsResidual, e, Ch07.obsError, v, inner_sub_right, β]
      change |(Ch07.olsResidual y X n i ω) ^ 2 - (e i ω) ^ 2| * ‖X i ω‖ ^ 2 ≤ _
      rw [hR]
      exact (mul_le_mul_of_nonneg_right (residual_square_error (X i ω) v (e i ω))
        (sq_nonneg _)).trans_eq (by simp only [g, e, Ch07.obsError, Δ, v, β]; ring)
    simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at hω ⊢
    exact (hω.trans hBound).trans (le_abs_self _)
  let addMat : Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ → Matrix (Fin k) (Fin k) ℝ :=
    fun v => v.1 + v.2
  have hOmega : TendstoInMeasure P (Ch07.omegaHat y X) atTop (fun _ => scoreCov) := by
    have h := tendstoInMeasure_comp_continuousAt_const (h := addMat)
      (Z := fun n ω => (infeasible n ω, Ch07.omegaHat y X n ω - infeasible n ω)) (c := (scoreCov, 0))
      (continuous_fst.add continuous_snd).continuousAt (tendstoInMeasure_prodMk_const hf hError)
    refine h.congr (fun n => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun _ => by simp [addMat])
    simp [addMat]
  let Q := Ch07.popGram P (X 0)
  have hInv := (theorem_14_29 hY hErg hInnov p).2.1
  let f : Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ → Matrix (Fin k) (Fin k) ℝ :=
    fun v => v.1 * v.2 * v.1
  have hf : Continuous f := (continuous_fst.mul continuous_snd).mul continuous_fst
  exact tendstoInMeasure_comp_continuousAt_const (h := f)
    (Z := fun n ω => ((Ch07.sampleGram X n ω)⁻¹, Ch07.omegaHat y X n ω)) (c := (Q⁻¹, scoreCov))
    hf.continuousAt (tendstoInMeasure_prodMk_const hInv hOmega)

private lemma ae_matrix_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {k : ℕ}
    {A B : Ω → Matrix (Fin k) (Fin k) ℝ} (hA : AEMeasurable A P) (hB : AEMeasurable B P) :
    AEMeasurable (fun ω => A ω * B ω) P := by
  refine AEMeasurable.of_eval fun i => AEMeasurable.of_eval fun j => ?_
  simp only [Matrix.mul_apply]
  exact Finset.aemeasurable_fun_sum _ (fun l _ => ((hA.eval i).eval l).mul ((hB.eval l).eval j))

private lemma studentized_gaussian_limit {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {V : Matrix (Fin k) (Fin k) ℝ} (hV : V.PosSemidef)
    {b : ℕ → Ω → EuclideanSpace ℝ (Fin k)} (hCLT : TendstoInDistribution (m := fun _ : ℕ => mΩ)
      b atTop id (fun _ : ℕ => P) (multivariateGaussian 0 V))
    {v : ℕ → Ω → ℝ} (j : Fin k) (hj : 0 < V j j)
    (hv : TendstoInMeasure P v atTop (fun _ => V j j)) (hvm : ∀ n, AEMeasurable (v n) P) :
    TendstoInDistribution (m := fun _ : ℕ => mΩ) (fun n ω => b n ω j / Real.sqrt (v n ω))
      atTop id (fun _ : ℕ => P) (gaussianReal 0 1) := by
  let f : EuclideanSpace ℝ (Fin k) × ℝ → ℝ := fun u => u.1 j / Real.sqrt u.2
  have hfm : Measurable f := ((PiLp.continuous_apply 2 _ j).comp continuous_fst).measurable.div
    (Real.continuous_sqrt.comp continuous_snd).measurable
  have hfc (x : EuclideanSpace ℝ (Fin k)) : ContinuousAt f (x, V j j) :=
    ((PiLp.continuous_apply 2 _ j).comp continuous_fst).continuousAt.div
      (Real.continuous_sqrt.comp continuous_snd).continuousAt (Real.sqrt_pos_of_pos hj).ne'
  have hJoint := hCLT.prodMk_of_tendstoInMeasure_const b v id hv hvm
  have hStd := tendstoInDistribution_comp_of_ae_continuousAt hJoint hfm (Eventually.of_forall hfc)
  let d := Real.sqrt (V j j)
  have hMap : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) V).map
      (fun w => f (w, V j j)) = gaussianReal 0 1 := by
    change (multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) V).map
      ((fun x : ℝ => x / d) ∘ (fun w : EuclideanSpace ℝ (Fin k) => w j)) = _
    have hEval := (measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (Fin k))) (i := j) hV).map_eq
    have hdm : Measurable (fun x : ℝ => x / d) := measurable_id.div measurable_const
    rw [← Measure.map_map hdm (PiLp.continuous_apply 2 _ j).measurable,
      hEval, gaussianReal_map_div_const, PiLp.zero_apply, zero_div]
    have hd : NNReal.mk (d ^ 2) (sq_nonneg d) = (V j j).toNNReal := by
      apply NNReal.eq
      change Real.sqrt (V j j) ^ 2 = ((V j j).toNNReal : ℝ)
      rw [Real.sq_sqrt hj.le, Real.coe_toNNReal _ hj.le]
    rw [hd, div_self (Real.toNNReal_pos.mpr hj).ne']
  refine ⟨hStd.forall_aemeasurable, aemeasurable_id, ?_⟩
  have hPr := isProbabilityMeasure_map_of_aemeasurable hStd.aemeasurable_limit
  have hEq : (⟨(multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) V).map
      (fun w => f (w, V j j)), hPr⟩ : ProbabilityMeasure ℝ) =
      ⟨(gaussianReal 0 1).map id, inferInstance⟩ :=
    Subtype.ext (by simpa only [Measure.map_id] using hMap)
  rw [← hEq]
  exact hStd.tendsto

set_option maxHeartbeats 1700000 in
/-- ECON Theorem 14.33.
The HC0 autoregression covariance sandwich is consistent under the
fourth-moment and stationarity conditions. With the martingale AR
coefficient CLT, each positive-variance coordinate has a standard-normal
studentized limit. -/
theorem theorem_14_33 {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℤ → Ω → ℝ} (hY : CovarianceStationary P Y)
    (hErg : ErgodicProcess P Y) (hInnov : PositiveLinearInnovations P Y)
    (p : ℕ) (hFourth : ∀ t, MemLp (Y t) 4 P) :
    let X := fun (i : ℕ) ω => WithLp.toLp 2 (lagRegressor Y p (i : ℤ) ω)
    let y := fun i : ℕ => Y (i : ℤ)
    let β := Ch07.projCoef P (y 0) (X 0)
    let V := Ch07.asympVarBeta P (y 0) (X 0)
    let Vhat := Ch07.varHatHC0 y X
    let b := fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (Ch07.olsEstimator y X n ω - β)
    TendstoInMeasure P Vhat atTop (fun _ => V) ∧
    (TendstoInDistribution (m := fun _ : ℕ => mΩ) b atTop id (fun _ : ℕ => P)
      (multivariateGaussian 0 V) →
      ∀ j : Fin (p + 1), 0 < V j j →
      TendstoInDistribution (m := fun _ : ℕ => mΩ) (fun n ω => b n ω j / Real.sqrt (Vhat n ω j j))
        atTop id (fun _ : ℕ => P) (gaussianReal 0 1)) := by
  intro X y β V Vhat b
  have hCons : TendstoInMeasure P Vhat atTop (fun _ => V) := ar_robust_cov_consistent hY hErg hInnov p hFourth
  refine ⟨hCons, fun hCLT j hj => ?_⟩
  let k := p + 1
  let Q := Ch07.popGram P (X 0)
  have hQ : Q.PosDef := (theorem_14_27 hY hInnov p 0).1
  have hQSym : Qᵀ = Q := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hQ.isHermitian.eq
  have hQInvSym : (Q⁻¹)ᵀ = Q⁻¹ := by rw [Matrix.transpose_nonsing_inv, hQSym]
  let u := fun ω => (y 0 ω - ⟪X 0 ω, β⟫) • X 0 ω
  have hX₄ : MemLp (X 0) 4 P := memLp_piLp_iff.mpr fun a =>
    Fin.cases (memLp_const 1) (fun _ => hFourth _) a
  have hE₄ : MemLp (fun ω => y 0 ω - ⟪X 0 ω, β⟫) 4 P :=
    (hFourth 0).sub (hX₄.inner_const β)
  let _ : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4),
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  have hU : MemLp u 2 P := hE₄.smul hX₄
  have hScore : (Ch07.scoreCov P (y 0) (X 0)).PosSemidef := by
    convert (Ch02.gramMatrix_posSemidef (fun a => hU.eval_piLp a)).2.2 using 1
    ext a b
    apply integral_congr_ae
    filter_upwards with ω
    simp only [u, β, PiLp.smul_apply, smul_eq_mul]
    ring
  have hV : V.PosSemidef := by
    have hh := hScore.mul_mul_conjTranspose_same Q⁻¹
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hQInvSym] at hh
  have hX (n : ℕ) : AEMeasurable (X n) P := by
    refine (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (AEMeasurable.of_eval fun a => ?_)
    exact Fin.cases aemeasurable_const (fun z => (hY.measurable _).aemeasurable) a
  have hInv (n : ℕ) : AEMeasurable (fun ω => (Ch07.sampleGram X n ω)⁻¹) P :=
    measurable_matrix_total_inverse.comp_aemeasurable (aemeasurable_sampleGram14 hX n)
  have hEst (n : ℕ) : AEMeasurable (Ch07.olsEstimator y X n) P := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hZero : Ch07.olsEstimator y X 0 = fun _ => 0 := by
        funext ω
        simp [Ch07.olsEstimator, Ch07.sampleCross]
      rw [hZero]
      exact aemeasurable_const
    · have hRoot : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos_of_pos (Nat.cast_pos.mpr hn)).ne'
      have h := ((hCLT.forall_aemeasurable n).const_smul (Real.sqrt (n : ℝ))⁻¹).add_const β
      refine h.congr (Eventually.of_forall fun ω => ?_)
      change (Real.sqrt (n : ℝ))⁻¹ • (Real.sqrt (n : ℝ) •
        (Ch07.olsEstimator y X n ω - β)) + β = _
      rw [smul_smul, inv_mul_cancel₀ hRoot, one_smul, sub_add_cancel]
  have hScoreHat (n : ℕ) : AEMeasurable (Ch07.omegaHat y X n) P := by
    refine AEMeasurable.of_eval fun a => AEMeasurable.of_eval fun c => ?_
    simp only [Ch07.omegaHat, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
    refine (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ => ?_).const_mul _
    have hInner : Continuous (fun v : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) =>
        ⟪v.1, v.2⟫) := continuous_fst.inner continuous_snd
    have he : AEMeasurable (Ch07.olsResidual y X n i) P :=
      (hY.measurable i).aemeasurable.sub (hInner.measurable.comp_aemeasurable ((hX i).prodMk (hEst n)))
    exact (he.pow_const 2).mul
      (((PiLp.continuous_apply 2 _ a).measurable.comp_aemeasurable (hX i)).mul
        ((PiLp.continuous_apply 2 _ c).measurable.comp_aemeasurable (hX i)))
  have hvA (n : ℕ) : AEMeasurable (fun ω => Vhat n ω j j) P :=
    ((ae_matrix_mul (ae_matrix_mul (hInv n) (hScoreHat n)) (hInv n)).eval j).eval j
  have hv := (Ch07.tendstoInMeasure_matrix_iff_entry.mp hCons) j j
  exact studentized_gaussian_limit hV hCLT j hj hv hvA

/-- For mixing outcomes, HC0 studentization applies when the long-run
sandwich covariance equals the contemporaneous sandwich covariance. -/
theorem theorem_14_33_mixing {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℤ → Ω → ℝ} (hY : CovarianceStationary P Y)
    (hErg : ErgodicProcess P Y) (hInnov : PositiveLinearInnovations P Y)
    (p : ℕ) (hFourth : ∀ t, MemLp (Y t) 4 P)
    {r : ℝ} (hr : 4 < r) (hY₀ : MemLp (Y 0) (ENNReal.ofReal r) P)
    (hMix : Summable (fun l => alphaMix P Y l ^ (1 - 4 / r))) :
    let X := fun (i : ℕ) ω => WithLp.toLp 2 (lagRegressor Y p (i : ℤ) ω)
    let y := fun i : ℕ => Y (i : ℤ)
    let β := Ch07.projCoef P (y 0) (X 0)
    let V := Ch07.asympVarBeta P (y 0) (X 0)
    let Vhat := Ch07.varHatHC0 y X
    let b := fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (Ch07.olsEstimator y X n ω - β)
    let Xℤ := fun t ω => WithLp.toLp 2 (lagRegressor Y p t ω)
    let Q := Ch07.popGram P (X 0)
    let u := fun t ω => (Y t ω - ⟪Xℤ t ω, β⟫) • Xℤ t ω
    let Ωscore : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
      Matrix.of fun i j => ∑' l : ℤ, cov[fun ω => u 0 ω i, fun ω => u l ω j; P]
    Q⁻¹ * Ωscore * Q⁻¹ = V →
    TendstoInMeasure P Vhat atTop (fun _ => V) ∧
    (∀ j : Fin (p + 1), 0 < V j j →
      TendstoInDistribution (m := fun _ : ℕ => mΩ) (fun n ω => b n ω j / Real.sqrt (Vhat n ω j j))
        atTop id (fun _ : ℕ => P) (gaussianReal 0 1)) := by
  intro X y β V Vhat b Xℤ Q u Ωscore hCov
  have hCLT := (theorem_14_32 hY hErg hInnov p hr hY₀ hMix).2
  change TendstoInDistribution b atTop id (fun _ => P)
    (multivariateGaussian 0 (Q⁻¹ * Ωscore * Q⁻¹)) at hCLT
  rw [hCov] at hCLT
  obtain ⟨hCons, hStudent⟩ := theorem_14_33 hY hErg hInnov p hFourth
  exact ⟨hCons, hStudent hCLT⟩


end Hansen_METRICS.Ch14
